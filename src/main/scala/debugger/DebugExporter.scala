package viper.silicon.debugger

import org.jgrapht.alg.connectivity.GabowStrongConnectivityInspector
import org.jgrapht.alg.cycle.CycleDetector
import org.jgrapht.graph.{DefaultDirectedGraph, DefaultEdge}
import org.jgrapht.traverse.TopologicalOrderIterator
import viper.silicon.debugger.ExportUtils._
import viper.silicon.Map
import viper.silicon.resources.{FieldID, PredicateID}
import viper.silicon.state.State.{DebugOldHeaps, TemporaryRecord}
import viper.silicon.state._
import viper.silicon.state.chunks._
import viper.silicon.state.terms.sorts.FieldValueFunction
import viper.silicon.state.terms.{Sort, Term, sorts}
import viper.silicon.verifier.Verifier
import viper.silver.ast
import viper.silver.ast.utility.Functions.allSubexpressions
import viper.silver.ast.utility.Simplifier
import viper.silver.ast.{Exp, PermExp, Program}
import viper.silver.utility.Common.Rational

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Paths}
import scala.annotation.tailrec
import scala.collection.mutable.{ArrayBuffer, Set => MSet}
import scala.collection.{immutable, mutable}
import scala.io.StdIn.readLine
import scala.jdk.CollectionConverters._


// Main wrapper object
object DebugExporter {
  def exportIsabelle(obl: ProofObligation): Unit = {

    val exp = obl.eAssertion.finalExp.get
    println(s"Isabelle assertion: $exp at ${exp.pos}" )

    println(s"Enter a file name:")
    val userInput = readLine()
    if (userInput.equals("q") || userInput.equals("Q")) return
    if (userInput.isEmpty) {
      println("No filename entered, export skipped.")
      return
    }

    try {
      val filepath = Paths.get(userInput)
      if (Files.exists(filepath)) {
        println("File already exists, overwrite? (y/n)")
        val overwrite = readLine()
        if (overwrite.equals("y") || overwrite.equals("Y")) {
          print("Overwriting file...")
        } else {
          println("Did not export")
          return
        }
      } else {
        print("Exporting to file...")
        Files.createFile(filepath)
      }

      val filename = filepath.getFileName.toString.split('.')(0)
      val t = new Translator(obl, filename)
      t.translateObligation()

      // Write to file
      val writer = Files.newBufferedWriter(filepath, StandardCharsets.UTF_8)
      t.strings.foreach(s => writer.write(s + "\n"))
      writer.close()
      print(" Success!\n")

    } catch {
      case e: Throwable =>
        println("Error exporting to Isabelle")
        throw e
    }
  }
}

/**
  * Generates an Isabelle lemma, corresponding to the proof obligation.
  * The result is stored in `strings`, filename is only used to title the theory.
  */
class Translator(val obl: ProofObligation, val filename: String) {
  private val state = obl.s
  private val program = obl.s.program
  private val store = obl.s.g
  private val domains = program.domains.filter(d => !d.name.endsWith("WellFoundedOrder"))
  private val membersInTranslationOrder: Seq[(MemberSeq, Seq[MemberSeq])] = memberTranslationSequence(program)

  var strings = ArrayBuffer[String]() // Strings to be written to .thy file
  // Used to remove duplicates. After renaming/replacement some PCs might collide.
  private val printedAssumptions = mutable.Set[String]()

  // Maps each debug heap label to its dominant heap label
  private val heapLabelMap: Map[String, HeapLabel] =
    ExportUtils.heapLabelMap(state.debugOldHeaps, state.temporaryHeapRecord)
  private val currentHeapLabel: HeapLabel = obl.v.getDebugHeapLabel(obl.s).getOrElse(NamedLabel("currentHeapMissing"))
  private val currentDomHeapLabel: HeapLabel = heapLabelMap.getOrElse(currentHeapLabel.label, currentHeapLabel)
  private val isabelleCurrentHeap = "h\\<^sub>c"

  // Debug labels "debug@N" are written as h_N. Named labels are kept as is.
  // The current heap (or any label whose dominant heap is the current heap) is written as isabelleCurrentHeap.
  private def printHeapLabel(label: HeapLabel): String = label match {
    case l if l == currentHeapLabel || l == currentDomHeapLabel => isabelleCurrentHeap
    case DebugLabel(n) => s"h\\<^sub>$n"
    case _ => label.label
  }

  // Isabelle heap variable for a debug heap label (any "#..." suffix is ignored).
  // Labels that cannot be resolved are written as MissingLabel, so they show up in the output.
  private def heapName(label: String): String = {
    val key = label.takeWhile(_ != '#')
    if (key == currentHeapLabel.label) isabelleCurrentHeap
    else printHeapLabel(heapLabelMap.getOrElse(key, MissingLabel))
  }

  // Definitions of fresh variables Silicon introduced, keyed by the fresh variable's term.
  // Definitions are only collected from plain groups, not from under implications or quantifiers,
  // since there they would only hold conditionally.
  private val freshVarDefinitions: immutable.Map[Term, FreshVarDefinition] = {
    def collect(node: AnyDebugNode): Iterable[(Term, FreshVarDefinition)] = node match {
      case varDef: FreshVarDefinition => Some(varDef.freshVarTerm -> varDef)
      case group: DebugGroup => group.children.flatMap(collect)
      case invariant: DebugInvariant => invariant.children.flatMap(collect)
      case _ => None
    }
    obl.assumptionsExp.toSeq.flatMap(collect).toMap
  }

  private def isFreshVar(term: Term): Boolean =
    freshVarDefinitions.contains(term)

  private def isSingletonFvfAxiom(debugExp: DebugExp): Boolean =
    debugExp.isInternal && debugExp.description.exists(_.contains("singleton-FVF"))

  // Whether `value` is a temporary that Silicon introduced for the right-hand side of an assignment to the field at `loc`.
  // Such temporaries do not occur in any source-level expression, so they can be replaced by their definition.
  private def isFieldTemporary(loc: terms.Lookup, value: Term): Boolean =
    freshVarDefinitions.get(value).exists(_.targetName == loc.field)

  // Definitions of fresh variables that are assigned to a singleton quantified field chunk.
  // The singleton-FVF axiom only equates the location with the variable, so the definition is needed for its value.
  // Excludes field temporaries, which are inlined, and variables in the store, which are defined by translateStore.
  private val singletonValueDefinitions: immutable.Set[FreshVarDefinition] = {
    def collect(node: AnyDebugNode): Iterable[FreshVarDefinition] = node match {
      case debugExp: DebugExp if isSingletonFvfAxiom(debugExp) => debugExp.term match {
        case terms.BuiltinEquals(loc: terms.Lookup, value)
          if !isFieldTemporary(loc, value) && !store.termValues.exists(_._2 == value) => freshVarDefinitions.get(value)
        case _ => None
      }
      case group: DebugGroup => group.children.flatMap(collect)
      case invariant: DebugInvariant => invariant.children.flatMap(collect)
      case implication: DebugImplication => implication.children.flatMap(collect)
      case quantifier: DebugQuantifier => quantifier.children.flatMap(collect)
      case _ => None
    }
    obl.assumptionsExp.toSeq.flatMap(collect).toSet
  }

  /** Whether `term` is a projection of a snapshot variable, i.e. of the form
    * `SortWrapper? (First|Second)* Var`, such as `First(Second(t@6))`. Such terms are created when
    * producing an assertion, rather than by a call to `fresh`, so have no `FreshVarDefinition`.
    */
  @tailrec
  private def isSnapshotPath(term: Term): Boolean = term match {
    case terms.SortWrapper(t, _) => isSnapshotPath(t)
    case terms.First(t) => isSnapshotPath(t)
    case terms.Second(t) => isSnapshotPath(t)
    case _: terms.Var => true
    case _ => false
  }

  /* Maps SSA versions of local variables to a current store variable
   * If x -> x_2; y -> y_3, z -> y_3
   * Then result maps x_2 -> x; y_3 -> y
   */
  private val storeRenames: immutable.Map[String, String] = {
    val varRenames = mutable.Map[String, String]()
    for ((lVar, term) <- obl.s.g.termValues) {
      term match {
        case terms.Var(id, _, _) =>
          if (!(varRenames contains id.name)) {
            varRenames += id.name -> safeString(lVar.name) // add if non-existent
            varRenames += nameWithoutVersion(id.name) -> safeString(lVar.name)
          } else if (idHead(id) == lVar.name) {
            varRenames(id.name) = safeString(lVar.name) // update if better match found
            varRenames(nameWithoutVersion(id.name)) = safeString(lVar.name)
          }
        case _ =>
      }
    }
    varRenames.toMap
  }

  private val heapsInCreationOrder: Seq[(HeapLabel, HeapRecord)] = {
    val (labelledHeaps, debugHeaps) = state.debugOldHeaps.toSeq.partition(_._1.isInstanceOf[NamedLabel])
    debugHeaps.sortBy { case (DebugLabel(n), _) => n } ++ labelledHeaps.sortBy(_._1.label)
  }

  /** `fieldVarDefinitions` maps field chunk snapshots that are fresh variable definitions or snapshot projections
    *   (see `isSnapshotPath`) to their first heap occurrence.
    * When printing, these terms should all be replaced by this field chunk.
    * `predicateChunks` maps predicate snapshots to their first heap occurrence.
    * `qfcSnapMapRenamings` maps snapshot maps to their first heap occurrence, and a renaming of the snapshot map that
    *   includes the field name. This does not record singleton QFCs.
    * `quantPredChunks` maps predicate snapshot maps to their first heap occurrence. Currently not used.
    * `usedVarDefinitions` notes fresh variable definitions that do not need to be printed again as a PC
    */
  private val (fieldVarDefinitions: immutable.Map[Term, (BasicChunk, HeapLabel)],
               predicateChunks: immutable.Map[Term, (BasicChunk, HeapLabel)],
               singletonQFCs: immutable.Map[Term, (QuantifiedFieldChunk, HeapLabel)],
               qfcSnapMapRenamings: immutable.Map[Term, (QuantifiedFieldChunk, String)],
               quantPredChunks: immutable.Map[Term, (QuantifiedPredicateChunk, HeapLabel)],
               usedVarDefinitions: immutable.Set[FreshVarDefinition]) = {
    val fields = mutable.Map[Term, (BasicChunk, HeapLabel)]()
    val predicates = mutable.Map[Term, (BasicChunk, HeapLabel)]()
    val singletons = mutable.Map[Term, (QuantifiedFieldChunk, HeapLabel)]()
    val quantFields = mutable.Map[Term, (QuantifiedFieldChunk, String)]()
    val qfcCounter: mutable.Map[String, Int] = mutable.Map(program.fields.map(_.name).map((_, 0)): _*)
    val quantPredicates = mutable.Map[Term, (QuantifiedPredicateChunk, HeapLabel)]()
    val usedDefs = mutable.Set[FreshVarDefinition]()

    for ((label, record) <- heapsInCreationOrder) {
      for (chunk <- record.heap.values) {
        chunk match {
          case bfc: BasicChunk if bfc.resourceID == FieldID =>
            // If the chunk's term is a fresh variable or a snapshot projection, add it to the replacements
            if (!(fields contains bfc.snap) && permIsPositive(bfc.perm)) {
              if (isFreshVar(bfc.snap)) {
                fields += bfc.snap -> (bfc, label)
                usedDefs += freshVarDefinitions(bfc.snap)
              } else if (isSnapshotPath(bfc.snap)) {
                fields += bfc.snap -> (bfc, label)
              }
            }
          case bpc: BasicChunk if bpc.resourceID == PredicateID =>
            if (!(predicates contains bpc.snap) && permIsPositive(bpc.perm))
              predicates += bpc.snap -> (bpc, label)
          case qfc: QuantifiedFieldChunk if qfc.singletonRcvr.isEmpty =>
            if (!(quantFields contains qfc.snapshotMap)) {
              val field = qfc.id.name
              val mapLabel = s"${field}Map${qfcCounter(field)}"
              qfcCounter(field) = qfcCounter(field) + 1
              quantFields += (qfc.snapshotMap -> (qfc, mapLabel))
            }
          case qfc: QuantifiedFieldChunk if qfc.singletonRcvr.isDefined =>
            if (!(singletons contains qfc.snapshotMap)) {
              // TODO: I don't check permission yet, not sure if we have to
              singletons += qfc.snapshotMap -> (qfc, label)
            }
          case qpc: QuantifiedPredicateChunk =>
            quantPredicates += (qpc.snapshotMap -> (qpc, label))
          case _ =>
        }
      }
    }
    (fields.toMap, predicates.toMap, singletons.toMap, quantFields.toMap, quantPredicates.toMap, usedDefs.toSet)
  }

  private val fieldReplacementsByName: immutable.Map[String, (BasicChunk, HeapLabel)] =
    fieldVarDefinitions.collect { case (t@terms.Var(id, _, _), loc) if isFreshVar(t) => nameWithoutVersion(id.name) -> loc }


  /* -------------------------------------------------------------------------------------------- *
   * Translation steps                                                                            *
   * -------------------------------------------------------------------------------------------- */

  def translateObligation(): Unit = {
    strings += s"theory $filename\n"
    strings += "imports \"~/Viper/isabelle/ViperTranslations\"\n"
    strings += "begin\n\n"

    declareDomainTypes()
    defineFields()
    translateMembers()
    generateLemma()

    strings += "end"
  }

  private def declareDomainTypes(): Unit = {
    if (domains.nonEmpty) {
      strings += "text \\<open>Declare domain types\\<close>\n"
      domains.foreach(d => strings += "typedecl " + d.name)
      strings += "\n"
    }
  }

  private def defineFields(): Unit = {
    if (program.fields.nonEmpty) {
      strings += "text \\<open>Declare field functions\\<close>\n"
      strings += "locale Fields ="
      val fieldLength = program.fields.map(_.name.length).max
      for (fld <- program.fields) {
        val nameString = padString(fld.name, fieldLength)
        val notation = s"(\"_:_\\<cdot>${escapeMixfix(fld.name)}\" [1000, 1000] 999)"
        strings += s"  fixes $nameString :: \"Heap $FN_ARR ref $FN_ARR ${translateType(fld.typ)}\" $notation"
      }
      strings += "\n"
    }
  }

  private def translateMembers(): Unit = {
    strings += "text \\<open>Translate domains, functions and predicates\\<close>\n"

    for ((mSeq, deps) <- membersInTranslationOrder) {
      val depLocales = (if (memberSeqIsHeapDep(mSeq)) "\n  Fields +" else "") +
        deps.map(m => s"\n  ${localeName(m)} +").mkString("")
      strings += s"locale ${localeName(mSeq)} =" + depLocales
      translateMemberSeq(mSeq)
      strings += ""
    }
    strings += ""
  }

  // Whether any member in the sequence is heap dependent
  private def memberSeqIsHeapDep(members: MemberSeq): Boolean = {
    members.exists {
      case DomainName(_) => false
      case FunctionName(name) => !program.findFunction(name).isPure
      case PredicateName(name) => !program.findPredicate(name).body.exists(_.isPure)
    }
  }

  // Translate a single collection of inter-dependent members
  private def translateMemberSeq(members: MemberSeq): Unit = {
    for (member <- members) {
      member match {
        case DomainName(name) => declareDomain(program.findDomain(name))
        case FunctionName(name) => declareFunction(program.findFunction(name))
        case PredicateName(name) => declarePredicate(program.findPredicate(name))
      }
    }
    for (member <- members) {
      member match {
        case DomainName(name) => defineDomain(program.findDomain(name))
        case FunctionName(name) => defineFunction(program.findFunction(name))
        case PredicateName(name) => definePredicate(program.findPredicate(name))
      }
    }
  }

  private def declareDomain(domain: ast.Domain): Unit = {
    domain.functions.foreach(fn => strings += s"  fixes " + functionType(fn))
  }

  private def defineDomain(domain: ast.Domain): Unit = {
    for (ax <- domain.axioms) {
      val axName = ax match {
        case ast.NamedDomainAxiom(name, _) => name + ": "
        case _ => ""
      }
      strings += s"  assumes $axName\"${translateExp(ax.exp, heap = "h")}\""
    }
  }

  private def declareFunction(fn: ast.Function): Unit = {
    strings += s"  fixes " + functionType(fn, isHeapDep = !fn.isPure)
    if (fn.pres.nonEmpty) {
      strings += s"  fixes " + functionType(fn, isPrecondition = true, isHeapDep = !fn.isPure)
    }
  }

  private def defineFunction(fn: ast.Function): Unit = {
    val args = fn.formalArgs.map(_.name)
    def fnApp(name: String, heap: String = "h"): String =
      functionApp(name, if (fn.isPure) None else Some(heap), args)
    val fnString = fnApp(fn.name)
    val argStringWTypes = argStringWithTypes(fn.formalArgs, !fn.isPure)
    val preString = if (fn.pres.nonEmpty) s"${fnApp(fn.name + "_pre")} $META_ARR " else ""

    // TODO: Pure functions can define their preconditions
    // Translate function body
    if (fn.body.isDefined) {
      val fnRHS = translateExp(fn.body.get, heap = "h")
      strings += s"  assumes ${fn.name}_def: \"$preString$fnString \\<equiv>\n    $fnRHS\""

      // Translate internal function calls
      getPrecPropagationExp(fn, obl.s.program) match {
        case None =>
        case Some(exp) =>
          strings += s"  assumes ${fn.name}_calls: \"\\<And>$argStringWTypes. ${translateExp(exp, heap = "h")}\""
      }
    }
    // Postconditions
    if (fn.posts.nonEmpty) {
      strings += s"  assumes ${fn.name}_posts: \"\\<And>$argStringWTypes. $preString"
      val postStrings = fn.posts.map(translateExp(_, heap = "h", parenthesisLevel = 35, resultString = Some(fnString)))
      val combined = "    " + postStrings.mkString("\n    \\<and> ")
      strings += combined + "\""
    }
    // Framing axioms
    if (!fn.isPure) {
      val footprint = fn.pres.filter(!_.isPure).map(translateExp(_, heap = "h", parenthesisLevel = 10, isFrameAxiom = true)).mkString(" \\<and> ")
      strings += s"  assumes ${fn.name}_framing: \"" +
        s"${fnApp(fn.name + "_pre")} \\<and> ${fnApp(fn.name + "_pre", "h'")}"
      strings += s"    \\<and> $footprint"
      strings += s"    $META_ARR $fnString = ${fnApp(fn.name, "h'")}\""
    }
  }

  private def declarePredicate(pred: ast.Predicate): Unit = {
    val typeString = s"Heap $FN_ARR " + pred.formalArgs.map(a => translateType(a.typ) + s" $FN_ARR ").mkString("")
    strings += s"  fixes ${pred.name} :: \"${typeString}bool\" ${predicateNotation(pred)}"
    strings += s"  fixes ${pred.name}_eq :: \"${predicateEqType(pred)}\""
  }

  private def definePredicate(pred: ast.Predicate): Unit = {
    pred.getPureFragment match {
      case Some(exp) =>
        val predString = predicateAccess(pred.name, "h", pred.formalArgs.map(_.name))
        val bodyString = translateExp(exp, heap = "h", parenthesisLevel = 51)
        strings += s"  assumes unfold_${pred.name}: \"" +
          s"$predString $META_ARR\n    $bodyString\""
      case None =>
    }
    pred.getAccessFragment match {
      case Some(exp) =>
        val eqString = predicateEq(pred.name, "h", "h'", pred.formalArgs.map(_.name))
        val bodyString = translateExp(exp, heap = "h", parenthesisLevel = 51, isFrameAxiom = true)
        strings += s"  assumes ${pred.name}_eq_def: \"$eqString $META_ARR"
        strings += s"    $bodyString\""
      case None =>
    }
  }

  private def generateLemma(): Unit = {
    strings += "text \\<open>Proof obligation\\<close>\n"
    strings += "locale Program ="

    val locales = mutable.Buffer[String]()
    if (program.fields.nonEmpty) locales += "  Fields"
    membersInTranslationOrder.foreach { case (mSeq, _) => locales += "  " + localeName(mSeq) }
    if (locales.isEmpty)
      strings += "  assumes True (* no program definitions *)"
    else
      strings += locales.mkString(" +\n") + '\n'

    strings += "\ncontext Program\nbegin\n\nlemma"
    translateStore()
    translateHeaps()
    strings += "  (* Assumptions *)"
    obl.assumptionsExp.toSeq.sortBy(_.id).foreach(translateDebugNode)

    strings += "  (* Proof goal *)"
    obl.eAssertion.finalExp match {
      case Some(exp) => strings += "  shows \"" + translateExp(exp, heap = isabelleCurrentHeap) + "\""
      case None => strings += "  shows \"" + translateTerm(obl.assertion) + "\""
    }
    strings += "  (* Complete proof here *)\n  sorry\n"
    strings += "end\n"
  }

  private def translateStore(): Unit = {
    strings += "  (* Local variables *)"
    for ((localVar, term) <- store.termValues) {
      strings += s"  fixes ${localVar.name} :: \"${translateSort(term.sort)}\""
    }
    for ((localVar, (term, _)) <- store.values) {
      term match {
        case _: terms.Literal =>
          val value = translateTerm(term)
          strings += s"  assumes store_${localVar.name}: \"${localVar.name} = $value\""
        case _ => freshVarDefinitions.get(term) match {
          case Some(varDef) =>
            val value = translateExp(varDef.rhsNew, heap = isabelleCurrentHeap)
            strings += s"  assumes store_${localVar.name}: \"${localVar.name} = $value\""
          case None => // No definition to print
        }
      }
    }
  }

  private def translateHeaps(): Unit = {
    // TODO: Correctly ignore unified heaps
    // Ignore any heaps (e.g. debug@0) from the precondition that are not "old"
    val heapsExclPreOld = state.debugOldHeaps.filter { case (label, record) =>
      // Remove heaps inhale pre heaps that aren't labelled 'old'
      (record.cause != InhalePre || label.label == Verifier.PRE_STATE_LABEL) &&
      // Remove heaps generated by checking loop invariants
      record.cause != ExhaleInv }
    for ((label, record) <- heapsExclPreOld) {
      if (label == currentHeapLabel) strings += s"  (* Current heap *)"
      else {
        label match {
          case DebugLabel(n) => strings += s"  (* Heap $n *)"
          case _ => strings += s"  (* Heap ${label.label} *)"
        }
      }
      for ((chunk, idx) <- record.heap.values.zipWithIndex) {
        translateChunk(chunk, label, idx)
      }
    }
  }

  // Returns the location of a chunk, e.g. "heap:x.f".
  // NOTE: assumes permission is positive.
  private def basicFieldChunkLocation(chunk: BasicChunk, heapLabel: HeapLabel): String = {
    assert(chunk.resourceID == FieldID, "basicFieldChunkLocation got the wrong chunk...")
    val ref = chunk.argsExp match {
      // I think it should always have an argsExp ???
      case Some(args) => translateExp(args.head, heap = heapName(heapLabel.label), parenthesisLevel = 100)
      case None => translateTerm(chunk.args.head, parenthesisLevel = 100)
    }
    val domHeapLabel = heapLabelMap.getOrElse(heapLabel.label, MissingLabel)
    fieldAccess(chunk.id.name, printHeapLabel(domHeapLabel), ref)
  }

  // Returns the location of a singleton quantified field chunk, e.g. "heap:x.f".
  private def singletonLocation(chunk: QuantifiedFieldChunk, heapLabel: HeapLabel): String = {
    val rcvr = translateExp(Simplifier.simplify(chunk.singletonRcvrExp.get), heap = heapName(heapLabel.label), parenthesisLevel = 100)
    val domHeapLabel = heapLabelMap.getOrElse(heapLabel.label, MissingLabel)
    fieldAccess(chunk.id.name, printHeapLabel(domHeapLabel), rcvr)
  }

  private def translateChunk(chunk: Chunk, heapLabel: HeapLabel, idx: Int): Unit = {
    chunk match {
      case basic: BasicChunk =>
        basic.resourceID match {
          case FieldID => translateBFC(basic, heapLabel, idx)
          case PredicateID => translateBPC(basic, heapLabel, idx)
        }
      case qfc: QuantifiedFieldChunk => translateQFC(qfc, heapLabel, idx)
      case qpc: QuantifiedPredicateChunk => translateQPC(qpc, heapLabel, idx)
    }
  }

  private def translateBFC(chunk: BasicChunk, heapLabel: HeapLabel, idx: Int): Unit = {
    require(chunk.args.length == 1, "Method translateChunk expected FieldChunk to have exactly one arg.")
    val assumptionName = s"${printHeapLabel(heapLabel)}_$idx"
    val locString = basicFieldChunkLocation(chunk, heapLabelMap(heapLabel.label)) // TODO: Idk what this is, simplify
    val valueString = freshVarDefinitions.get(chunk.args.head) match {
      case Some(varDef) =>
        translateExp(varDef.rhsNew, heap = isabelleCurrentHeap)
      case None =>
        chunk.snapExp match {
          case Some(exp) => translateExp(exp, heap = isabelleCurrentHeap)
          // If the snapshot was first introduced in another heap, this gives that heap's location
          // (via `fieldVarDefinitions`), e.g. h_c:x.f = h_1:x.f when x.f is unchanged since h_1.
          // At the snapshot's first occurrence this is just the chunk's own location.
          case None => translateTerm(chunk.snap)
        }
    }
    permCondSimplified(chunk.perm) match {
      case terms.True =>
        strings += s"  assumes $assumptionName: \"$locString = $valueString\""
      case cond =>
        strings += s"  assumes $assumptionName: \"${translateTerm(cond)} $META_ARR $locString = $valueString\""
    }
  }

  private def translateBPC(chunk: BasicChunk, heapLabel: HeapLabel, idx: Int): Unit = {
    def predSnapInOtherHeap(s: Term): Boolean = (predicateChunks contains s) && predicateChunks(s)._2 != heapLabel

    val domHeap = printHeapLabel(heapLabelMap(heapLabel.label))
    val args = chunk.args.map(translateTerm(_))
    val chunkString = predicateAccess(chunk.id.name, domHeap, args)
    val predEq = if (predSnapInOtherHeap(chunk.snap)) {
      val (_, otherLabel) = predicateChunks(chunk.snap)
      val eqArgs = chunk.args.map(translateTerm(_, parenthesisLevel = eqArgLevel(chunk.args.length)))
      s" \\<and> ${predicateEq(chunk.id.name, domHeap, printHeapLabel(otherLabel), eqArgs)}"
    } else ""
    strings += s"  assumes ${printHeapLabel(heapLabel)}_$idx: \"$chunkString$predEq\""
  }

  private def translateQFC(qfc: QuantifiedFieldChunk, heapLabel: HeapLabel, idx: Int): Unit = {
    val domLabel = heapLabelMap(heapLabel.label)

    qfc.singletonRcvrExp match {
      case Some(rcvr) =>
        val rcvr2 = Simplifier.simplify(rcvr)
        val perm = Simplifier.simplify(qfc.permValueExp.get.replace(qfc.quantifiedVarExps.get.head.localVar, rcvr2))
        val permCond = permCondSimpExp(perm)
        val permCondString = permCond match {
          case _: ast.TrueLit => ""
          case _ => translateExp(permCond, heap = heapName(domLabel.label)) + " \\<Longrightarrow> "
        }
        val rcvrString = translateExp(rcvr2, heap = heapName(domLabel.label), parenthesisLevel = 100)
        val default = translateTerm(qfc.fvf)
          /*qfcSnapMapRenamings.get(qfc.fvf) match {
          case Some((_, str)) => str + " " + rcvrString
          case None => translateTerm(qfc.fvf) + " " + rcvrString
        }
           */
        val eqString = s"${fieldAccess(qfc.id.name, printHeapLabel(domLabel), rcvrString)} = $default"
        strings += s"  assumes ${printHeapLabel(heapLabel)}_$idx: \"$permCondString$eqString\""
      case None =>
        val quantifiedVars = qfc.invs.headOption.map(_.qvarExps.getOrElse(Seq())).getOrElse(Seq())
        val newRenamings = quantifiedVars.map(v => (v.name, cleanName(v)))
        val newRenames = storeRenames ++ newRenamings
        val rcvr = (for (inv <- qfc.invs.headOption; exps <- inv.invertibleExps; e <- exps.headOption)
          yield translateExp(e, heap = heapName(domLabel.label), parenthesisLevel = 100, renames = newRenames)).getOrElse("missingInvExp")
        val varString = argStringWithTypes(quantifiedVars, includeHeap = false)
        val freeRef = safeString(qfc.quantifiedVarExps.get.head.name)
        val condString = translateExp(qfc.conditionExp.get, heap = heapName(domLabel.label), renames = newRenames) + s" $META_ARR"
        val permCond = permCondSimpExp(qfc.permValueExp.get) match {
          case ast.TrueLit() => ""
          case e => translateExp(e, heap = heapName(domLabel.label), renames = newRenames) + " \\<longrightarrow> "
        }
        val field = fieldAccess(qfc.id.name, printHeapLabel(domLabel), freeRef)
        val default = qfcSnapMapRenamings.get(qfc.fvf) match {
          case Some((_, snapString)) => s"$snapString $freeRef"
          case None => s"${qfc.id}_${translateTerm(qfc.fvf, renames = newRenames)} $freeRef"
        }
        val chunkString = s"\\<And>$varString. $condString\n    let r = $rcvr in $permCond$field = $default"
        strings += s"  assumes ${printHeapLabel(heapLabel)}_$idx: \"$chunkString\""
    }
  }

  private def translateQPC(qpc: QuantifiedPredicateChunk, heapLabel: HeapLabel, idx: Int): Unit = {
    def predSnapInOtherHeap(s: Term): Boolean = (predicateChunks contains s) && predicateChunks(s)._2 != heapLabel
    val domLabel = heapLabelMap(heapLabel.label)

    val condString = translateTerm(terms.And(qpc.condition, permCondSimplified(qpc.permValue)))
    val argList = qpc.quantifiedVars.map(_.id.name)
    val quantifyString = "\\<And>" + argList.mkString(" ")
    val predString = s"$quantifyString. $condString $META_ARR ${predicateAccess(qpc.id.name, printHeapLabel(domLabel), argList)}"
    strings += s"  assumes ${printHeapLabel(heapLabel)}_${idx}a: \"$predString\""
    if (predSnapInOtherHeap(qpc.snapshotMap)) {
      val (_, otherLabel) = predicateChunks(qpc.snapshotMap)
      val eqString = predicateEq(qpc.id.name, printHeapLabel(domLabel), printHeapLabel(otherLabel), argList)
      strings += s"  assumes ${printHeapLabel(heapLabel)}_${idx}b: \"$condString $META_ARR $eqString\""
    }
  }

  private def translateDebugNode(debugNode: AnyDebugNode): Unit =
    translateDebugNode(debugNode, "", "", storeRenames, inAux = false)

  private def translateDebugNode(debugNode: AnyDebugNode, prefix: String, suffix: String,
                                 renames: immutable.Map[String, String],
                                 inAux: Boolean): Unit = {
    def recordPC(assumption: String): Unit = {
      val assumptionString = prefix + assumption + suffix
      if (!(printedAssumptions contains assumptionString)) {
        strings += s"  assumes ${debugNode.id}: \"$assumptionString\""
        printedAssumptions += assumptionString
      }
    }

    debugNode match {
      case debugExp: DebugExp if debugExp.isInternal =>
        if (isSingletonFvfAxiom(debugExp)) {
          val axiom = debugExp.term match {
            case terms.BuiltinEquals(loc: terms.Lookup, value) if isFieldTemporary(loc, value) =>
              val rhs = freshVarDefinitions(value).rhsNew
              s"${translateTerm(loc, 50)} = ${translateExp(rhs, heap = isabelleCurrentHeap, parenthesisLevel = 50)}"
            case term => translateTerm(term)
          }
          strings += s"  assumes ${debugExp.id}: \"$axiom\""
        }
        // do nothing TODO: do I need to keep the quantified precs?
      case debugExp: DebugExp if !debugExp.isInternal =>
        if (descriptionContains(debugExp, "perm")) {} // do nothing
        else if (descriptionContains(debugExp, "feasible")) {} // do nothing
        else if (inAux && descriptionContains(debugExp, "branch")) {} // do nothing
        else {
          debugExp.finalExp match {
            case Some(_: ast.PermLeCmp) | Some(_: ast.PermLtCmp) | Some(_: ast.PermGeCmp) | Some(_: ast.PermGtCmp) =>
              // do nothing
            case _ =>
              recordPC(translateExp(debugExp.finalExp.getOrElse(debugExp.originalExp.get),
                heap = isabelleCurrentHeap, renames = renames))
          }
        }
      case varDef: FreshVarDefinition =>
        if ((usedVarDefinitions contains varDef) || (singletonValueDefinitions contains varDef))
          recordPC(translateExp(varDef.finalExp.get, heap = isabelleCurrentHeap, renames = renames))
      case debugPre: DebugPrecondition =>
        val function = program.findFunction(debugPre.funExp.funcname)
        val label = debugPre.heapLabel.label
        // Skip the assumption if its heap is unknown: guessing a heap could state a fact about the wrong one,
        // whereas dropping an assumption only weakens the lemma.
        if (function.pres.nonEmpty && heapLabelMap.contains(label)) {
          val heap = heapName(label)
          val heapPrefix = Option.when(!function.isPure)(heap)
          val args = debugPre.finalArgs.get.map(translateExp(_, heap = heap, parenthesisLevel = 100, renames = renames))
          recordPC(functionApp(debugPre.funExp.funcname + "_pre", heapPrefix, args))
        }
      case quantifier: DebugQuantifier =>
        val varRenames = quantifier.qvars.map(v => (v.toString, v.toString.takeWhile(c => c != '@' && c != '$')))
        val newRenames = renames ++ varRenames
        val qvarString = "\\<forall>" + varRenames.map(_._2).mkString(" ") + ". "
        quantifier.children.toSeq.sortBy(_.id) foreach {
          translateDebugNode(_, prefix + qvarString, suffix, newRenames, inAux = inAux) }
      case implication: DebugImplication =>
        val LHS = if (implication.isInternal) translateTerm(implication.condTerm, renames = renames)
        else translateExp(implication.finalExp.get, heap = isabelleCurrentHeap, renames = renames)
        implication.children.toSeq.sortBy(_.id) foreach {
          translateDebugNode(_, prefix + s"$LHS \\<longrightarrow> (", ")" + suffix, renames, inAux = inAux) }
      case invariant: DebugInvariant =>
        strings += s"  (* Begin loop invariant at ${invariant.loopPos} *)"
        invariant.children.toSeq.sortBy(_.id) foreach { translateDebugNode(_, prefix, suffix, renames, inAux) }
        strings += "  (* End loop invariant *)"
      case group: DebugGroup if group.groupDescription.contains("unfolding of") => // do nothing
      case group: DebugGroup =>
        val isAuxGroup = inAux || group.description.getOrElse("").contains("aux")
        group.children.toSeq.sortBy(_.id) foreach { translateDebugNode(_, prefix, suffix, renames, inAux = isAuxGroup) }
    }
  }

  // Main translation function
  private def translateTerm(term: Term,
                            parenthesisLevel: Int = 0,
                            renames: immutable.Map[String, String] = storeRenames
                           ): String = {
    // Recursive call, for convenience
    def rec(term2: Term, pLevel: Int): String = translateTerm(term2, pLevel, renames)
    def wrap(s: String, pLevel: Int): String = if (pLevel <= parenthesisLevel) s"($s)" else s
    def recOp(left: Term, op: String, right: Term, pLevel: Int): String = {
      wrap(rec(left, pLevel) + s" $op " + rec(right, pLevel), pLevel)
    }

    if (fieldVarDefinitions contains term) {
      val (chunk, heapLabel) = fieldVarDefinitions(term)
      return wrap(basicFieldChunkLocation(chunk, heapLabel), 100)
    } else if (singletonQFCs contains term) {
      val (chunk, heapLabel) = singletonQFCs(term)
      return wrap(singletonLocation(chunk, heapLabel), 100)
    }

    term match {
      // Functions and Applications
      case terms.Var(id, _, _) => renames.getOrElse(id.name, safeId(id))
      case terms.Let(bindings, body) =>
        val bindString = bindings.transform((bVar, bTerm) => rec(bVar, 10) + " = " + rec(bTerm, 10)).mkString("; ")
        wrap(s"let $bindString in ${rec(body, 10)}", 10)
      case terms.Null => "Null"
      case terms.Unit => "UNIT"
      case terms.App(applicable, args) =>
        if (applicable.resultSort.isInstanceOf[FieldValueFunction]) {
          // In this case there are no args and the whole term is the snapshot, which returns a function
          qfcSnapMapRenamings(term)._2
        } else {
          // TODO: if it is spurious precondition then remove it
          val og_fn = applicable.id.name.takeWhile(_ != '%')
          obl.s.program.findFunctionOptionally(og_fn) match {
            case None =>
              // E.g. domain functions
              if (args.isEmpty) safeId(applicable.id)
              else wrap(safeId(applicable.id) + args.map(" " + rec(_, 100)).mkString(""), 100)
            case Some(f) =>
              if (applicable.id.name.contains("%precondition") && f.pres.isEmpty) "True"
              else if (f.isPure)
                wrap(s"${safeId(applicable.id)}" + args.tail.map(" " + rec(_, 100)).mkString(""), 100)
              else {
                val heapLabelString: String = ??? // TODO
                wrap(functionApp(safeId(applicable.id), Some(heapLabelString), args.tail.map(rec(_, 100))), 100)
              }
          }
        }
      // Stuff
      case terms.IntLiteral(i) => s"($i::int)"
      case b: terms.BooleanLiteral => b.toString
      case terms.Quantification(q, vars, body, _, _, _, _) =>
        val varRenames = vars.map(v => (v.id.name, v.id.name.takeWhile(_ != '@')))
        val newRenames = renames ++ varRenames
        val varString = varRenames.map(_._2).mkString(" ")
        wrap(s"${quantifierToString(q)}$varString. ${translateTerm(body, 10, newRenames)}", 10)
      // Arithmetic
      case terms.Plus(left, right) => recOp(left, "+", right, 65)
      case terms.Minus(left, right) => recOp(left, "-", right, 65)
      case terms.Times(left, right) => recOp(left, "*", right, 70)
      case terms.Div(left, right) => recOp(left, "div", right, 70)
      case terms.Mod(left, right) => recOp(left, "mod", right, 70)
      // Logic
      case terms.Not(t) => t match {
        case terms.BuiltinEquals(left, right) => recOp(left, "\\<noteq>", right, 50)
        case terms.CustomEquals(left, right) => recOp(left, "\\<noteq>", right, 50)
        case terms.SeqIn(seq, elem) => recOp(elem, "\\<notin>:", seq, 51)
        case terms.SetIn(elem, set) => recOp(elem, "\\<notin>\\<^sup>+", set, 51)
        case _ => wrap("\\<not>" + rec(t, 40), 40)
      }
      case terms.Or(subterms) => subterms.map(rec(_, 30)).mkString(" \\<or> ") //seqOpToString(subterms, "\\<or>")
      case terms.And(subterms) => subterms.map(rec(_, 35)).mkString(" \\<and> ")
      case terms.Implies(left, right) => recOp(left, "\\<longrightarrow>", right, 25)
      case terms.Iff(left, right) => recOp(left, "\\<longleftrightarrow>", right, 25)
      case terms.Ite(t0, t1, t2) => wrap(s"if ${rec(t0, 10)} then ${rec(t1, 10)} else ${rec(t2, 10)}", 10)
      case terms.BuiltinEquals(left, right) => recOp(left, "=", right, 50)
      case terms.CustomEquals(left, right) => recOp(left, "=", right, 50)
      //Comparison
      case terms.Less(left, right) => recOp(left, "<", right, 51)
      case terms.AtMost(left, right) => recOp(left, "\\<le>", right, 51)
      case terms.Greater(left, right) => recOp(left, ">", right, 51)
      case terms.AtLeast(left, right) => recOp(left, "\\<ge>", right, 51)
      // Permissions
      case terms.NoPerm => "(0::perm)"
      case terms.FullPerm => "(1::perm)"
      case terms.FractionPermLiteral(r) => r.toString
      case terms.PermTimes(p0, p1) => recOp(p0, "*", p1, 70)
      case terms.IntPermTimes(p0, p1) => s"${rec(p0, 70)} * ${rec(p1, 70)}"
      case terms.PermIntDiv(p0, p1) => s"${rec(p0, 70)} / ${rec(p1, 70)}"
      case terms.PermPermDiv(p0, p1) => recOp(p0, "/", p1, 70)
      case terms.PermPlus(p0, p1) => recOp(p0, "+", p1, 65)
      case terms.PermMinus(p0, p1) => recOp(p0, "-", p1, 65)
      case terms.PermLess(p0, p1) => recOp(p0, "<", p1, 51)
      case terms.PermMin(p0, p1) => wrap(s"min ${rec(p0, 100)} ${rec(p1, 100)}", 100)
      // Sequences
      case terms.SeqRanged(from, to) => "[" + rec(from, 0) + ".." + rec(to, 0) + "]"
      case terms.SeqNil(_) => "[]" // Note: not using sort, maybe add type annotation
      case terms.SeqSingleton(elem) => "[" + rec(elem, 0) + "]"
      case terms.SeqAppend(left, right) => wrap(rec(left, 65) + "@" + rec(right, 65), 65)
      case terms.SeqDrop(seq, n) => wrap(s"drop\\<^sub>Z ${rec(n, 100)} ${rec(seq, 100)}", 100)
      case terms.SeqTake(seq, n) => wrap(s"take\\<^sub>Z ${rec(n, 100)} ${rec(seq, 100)}", 100)
      case terms.SeqLength(seq) => wrap("length\\<^sub>Z " + rec(seq, 100), 100)
      case terms.SeqAt(seq, idx) => recOp(seq, "!\\<^sub>Z", idx, 100)
      case terms.SeqIn(seq, elem) => recOp(elem, "\\<in>:", seq, 51)
      case terms.SeqInTrigger(_, _) => "error: SeqInTrigger"
      case terms.SeqUpdate(seq, idx, value) => wrap(s"list_update ${rec(seq, 100)} ${rec(idx, 100)} ${rec(value, 100)}", 100)
      // Sets
      case terms.EmptySet(_) => "{||}"
      case terms.SingletonSet(elem) => s"{|${rec(elem, 0)}|}"
      case terms.SetAdd(left, right) => wrap(s"finsert ${rec(right, 100)} ${rec(left, 100)}", 100)
      case terms.SetUnion(left, right) => recOp(left, "|\\<union>|", right, 65)
      case terms.SetIntersection(left, right) => recOp(left, "|\\<inter>|", right, 70)
      case terms.SetSubset(left, right) => recOp(left, "|\\<subset>|", right, 75)
      case terms.SetDisjoint(left, right) => wrap(s"fdisjnt ${rec(left, 100)} ${rec(right, 100)}", 100)
      case terms.SetDifference(left, right) => recOp(left, "-", right, 65)
      case terms.SetIn(elem, set) => recOp(elem, "|\\<in>|", set, 51)
      case terms.SetCardinality(set) => wrap(s"card\\<^sub>Z ${rec(set, 100)}", 100)
      // Multisets
      case terms.EmptyMultiset(_) => "{#}"
      case terms.SingletonMultiset(elem) => s"{#${rec(elem, 0)}#}"
      case terms.MultisetAdd(_, _) => "error: multiset add"
      case terms.MultisetUnion(left, right) => recOp(left, "+", right, 65)
      case terms.MultisetCardinality(mset) => wrap(s"size\\<^sub>Z ${rec(mset, 100)}", 100)
      case terms.MultisetCount(mset, elem) => wrap(s"count\\<^sub>Z ${rec(mset, 100)} ${rec(elem, 100)}", 100)
      // Maps
      case terms.EmptyMap(keySort, valueSort) => wrap(s"fmempty::(${translateSort(keySort)}, ${translateSort(valueSort)}) fmap", 1)
      case terms.MapLookup(base, key) => wrap(rec(base, 100) + "@@" + rec(key, 100), 100)
      case terms.MapCardinality(map) => wrap("fmap_card " + rec(map, 100), 100)
      case terms.MapUpdate(map, key, value) => rec(map, 100) + "(" + rec(key, 100) + "\\<mapsto>" + rec(value, 100) + ")"
      case terms.MapDomain(map) => wrap(s"fmdom ${rec(map, 100)}", 100)
      case terms.MapRange(map) => wrap(s"fmran ${rec(map, 100)}", 100)
      // Snapshots
      case terms.Combine(_, _) => "undefined"
      case terms.First(snap) => "F" + rec(snap, parenthesisLevel)
      case terms.Second(snap) => "S" + rec(snap, parenthesisLevel)
      // Quantified Permissions
      case terms.Lookup(_, fvf, at) if singletonQFCs contains fvf =>
        // A singleton snapshot map is translated to its only location, so it must not be applied to a receiver.
        // Its value at any other receiver is unspecified, so there it is left as an uninterpreted function.
        val (chunk, heapLabel) = singletonQFCs(fvf)
        if (chunk.singletonRcvr.contains(at)) wrap(singletonLocation(chunk, heapLabel), 100)
        else {
          val mapName = fvf match {
            case terms.Var(id, _, _) => safeId(id)
            case terms.App(applicable, _) => safeId(applicable.id)
            case _ => s"${chunk.id.name}_unknownMap"
          }
          wrap(s"$mapName ${rec(at, 100)}", 100)
        }
      case terms.Lookup(_, fvf, at) =>
        s"${rec(fvf, 0)} ${rec(at, 100)}"
      case terms.PermLookup(field, pm, at) => "undefined"
      case terms.Domain(field, fvf) => wrap(s"fvf_domain ${field}_${rec(fvf, 0)}", 100)
      case terms.HasDomain(field, fvf, _) => wrap(s"has_domain ${field}_${rec(fvf, 100)}", 100)
      case _: terms.FieldTrigger
           | _: terms.PredicateLookup
           | _: terms.PredicatePermLookup
           | _: terms.PredicateDomain
           | _: terms.HasPredicateDomain
           | _: terms.PredicateTrigger => "undefined"
      // Magic Wands
      case terms.MagicWandSnapshot(_) => "undefined"
      case terms.MWSFLookup(_) => "undefined"
      case terms.MagicWandChunkTerm(_) => "undefined"
      // Miscellaneous
      case terms.SortWrapper(t, _) => rec(t, parenthesisLevel)
      case terms.Distinct(_) => "undefined"
      case _ => "NOT SUPPORTED: " + term.getClass.toString + "; " + term.toString
    }
  }

  // `heap` is the Isabelle heap variable that heap-dependent subexpressions are read from:
  // "h" inside function/predicate definitions, isabelleCurrentHeap in the lemma, or heapName(label).
  private def translateExp(e: Exp,
                           heap: String,
                           parenthesisLevel: Int = 0,
                           renames: immutable.Map[String, String] = storeRenames,
                           isFrameAxiom: Boolean = false,
                           variablePrime: Boolean = false,
                           resultString: Option[String] = None): String = {
    def rec(e2: Exp, pLevel: Int): String = translateExp(e2, heap, pLevel, renames, isFrameAxiom, variablePrime, resultString)
    def wrap(s: String, pLevel: Int): String = if (pLevel <= parenthesisLevel) s"($s)" else s
    def recOp(left: Exp, op: String, right: Exp, pLevel: Int): String = {
      wrap(rec(left, pLevel) + s" $op " + rec(right, pLevel), pLevel)
    }

    e match {
      case ast.Add(left, right) => recOp(left, "+", right, 65)
      case ast.Sub(left, right) => recOp(left, "-", right, 65)
      case ast.Mul(left, right) => recOp(left, "*", right, 70)
      case ast.Div(left, right) => recOp(left, "div", right, 70)
      case ast.Mod(left, right) => recOp(left, "mod", right, 70)
      case ast.LtCmp(left, right) => recOp(left, "<", right, 51)
      case ast.LeCmp(left, right) => recOp(left, "\\<le>", right, 51)
      case ast.GtCmp(left, right) => recOp(left, ">", right, 51)
      case ast.GeCmp(left, right) => recOp(left, "\\<ge>", right, 51)
      case ast.EqCmp(left, right) => recOp(left, "=", right, 50)
      case ast.NeCmp(left, right) => recOp(left, "\\<noteq>", right, 50)

      case ast.IntLit(i) => i.toString()
      case ast.Minus(exp) => wrap("-" + rec(exp, 80), 80)
      case ast.Or(left, right) => recOp(left, "\\<or>", right, 30)
      case ast.And(left, right) if isFrameAxiom && left.isPure => rec(right, parenthesisLevel)
      case ast.And(left, right) if isFrameAxiom && right.isPure => rec(left, parenthesisLevel)
      case ast.And(left, right) =>
        val lPLevel = if (left.isInstanceOf[ast.And]) 34 else 35
        val rPLevel = if (right.isInstanceOf[ast.And]) 34 else 35
        wrap(rec(left, lPLevel) + " \\<and> " + rec(right, rPLevel), 35)
      case ast.Implies(left, right) =>
        val translation = translateExp(left, heap, 25, renames, isFrameAxiom = false, variablePrime, resultString) +
          " \\<longrightarrow> " + rec(right, 25)
        wrap(translation, 25)
      case ast.MagicWand(left, right) => rec(left, 50) + " \\<longrightarrow> " + rec(right, 50) // TODO: remove?
      case ast.Not(exp) =>
        exp match {
          case ast.EqCmp(left, right) => recOp(left, "\\<noteq>", right, 50)
          case ast.SeqContains(elem, s) => recOp(elem, "\\<notin>:", s, 51)
          case ast.AnySetContains(elem, s) =>
            // TODO: fix for multisets?? Also below
            recOp(elem, setOrMSetOp("\\<in>", s.typ), s, 51)
          case _ => wrap("\\<not>" + wrap(rec(exp, 40), 40), 40)
        }
      case ast.TrueLit() => "True"
      case ast.FalseLit() => "False"
      case ast.NullLit() => "Null"
      case ast.FieldAccessPredicate(loc, _) =>
        if (isFrameAxiom) {
          val loc1 = rec(loc.rcv, 100)
          val loc2 = translateExp(loc.rcv, heap, 100, renames, isFrameAxiom, variablePrime = true, resultString)
          s"${fieldAccess(loc.field.name, "h", loc1)} = ${fieldAccess(loc.field.name, "h'", loc2)}"
        }
        else "undefined"
      case ast.PredicateAccessPredicate(loc, _) =>
        if (isFrameAxiom){
          wrap(predicateEq(loc.predicateName, "h", "h'", loc.args.map(rec(_, eqArgLevel(loc.args.length)))), 100)
        } else {
          wrap(predicateAccess(loc.predicateName, heap, loc.args.map(rec(_, 0))), 100)
        }

      case ast.FuncApp(funcname, args) =>
        // Heap-dependent functions are prefixed with their heap
        val og_fn = funcname.takeWhile(c => c != '$' && c != '%')
        val maybeHeap = obl.s.program.findFunctionOptionally(og_fn) match {
          case Some(fn) if !fn.isPure => Some(heap)
          case _ => None
        }
        wrap(functionApp(safeString(funcname), maybeHeap, args.map(rec(_, 100))), 100)
      case ast.DomainFuncApp(funcname, args, _) =>
        wrap(funcname + " " + args.map(rec(_, 100)).mkString(" "), 100)
      case ast.FieldAccess(rcv, field) =>
        wrap(fieldAccess(field.name, heap, rec(rcv, 100)), 100)

      case ast.CondExp(cond, thn, els) => "(if " + rec(cond, 10) + " then " + rec(thn, 10) +
        " else " + rec(els, 10) + ")"
      case ast.Unfolding(_, body) => rec(body, parenthesisLevel)
      case ast.Asserting(_, body) => rec(body, parenthesisLevel)
      // Labels without a recorded debug heap print as missingHeapLabel (see heapName)
      case ast.Old(exp) =>
        translateExp(exp, heapName("old"), parenthesisLevel, renames, isFrameAxiom, variablePrime, resultString)
      case ast.LabelledOld(exp, oldLabel) =>
        translateExp(exp, heapName(oldLabel), parenthesisLevel, renames, isFrameAxiom, variablePrime, resultString)
      case ast.DebugLabelledOld(exp, oldLabel) =>
        translateExp(exp, heapName(oldLabel), parenthesisLevel, renames, isFrameAxiom, variablePrime, resultString)
      case ast.Let(variable, exp, body) =>
        wrap(s"let ${safeString(variable.name)} = ${rec(exp, 10)} in ${rec(body, 10)}", 10)
      case ast.Forall(vars, _, exp) =>
        val varRenames = vars.map(v => (v.name, cleanName(v)))
        val newRenames = renames ++ varRenames
        val varString = varRenames.map(_._2).mkString(" ")
        val bodyString = translateExp(exp, heap, 10, newRenames, isFrameAxiom, variablePrime, resultString)
        wrap(s"\\<forall>$varString. $bodyString", 10)
      case ast.Exists(variables, _, exp) =>
        wrap("\\<exists>" + variables.map(v => safeString(v.name)).mkString(" ") + ". " + rec(exp, 10), 10)
      case ast.LocalVar(name, _) =>
        val baseName = renames.getOrElse(name, safeString(name))
        baseName
      case ast.Result(_) => wrap(resultString.getOrElse("result"), 100)
      case ast.LocalVarWithVersion(name, _) if fieldReplacementsByName contains name =>
        val (chunk, heapLabel) = fieldReplacementsByName(name)
        wrap(basicFieldChunkLocation(chunk, heapLabel), 100)
      case ast.LocalVarWithVersion(name, _) =>
        renames.getOrElse(name, safeString(name))

      case ast.FullPerm() => "1"
      case ast.NoPerm() => "0"
      case ast.FractionalPerm(ast.IntLit(a), ast.IntLit(b)) =>
        if (a == b) "1"
        else if (a == 0) "0"
        else s"$a/$b"
      case ast.PermAdd(left, right) => recOp(left, "+", right, 65)
      case ast.PermSub(left, right) => recOp(left, "-", right, 65)
      case ast.PermMul(left, right) => recOp(left, "*", right, 70)
      case ast.PermLtCmp(left, right) => recOp(left, "<", right, 51)
      case ast.PermLeCmp(left, right) => recOp(left, "\\<le>", right, 51)
      case ast.PermGtCmp(left, right) => recOp(left, ">", right, 51)
      case ast.PermGeCmp(left, right) => recOp(left, "\\<ge>", right, 51)
      case ast.DebugPermMin(left, right) => wrap(s"min ${rec(left, 100)} ${rec(right, 100)}", 100)

      case ast.EmptySeq(_) => "[]"
      case ast.ExplicitSeq(elems) => "[" + elems.map(rec(_, 0)).mkString(", ") + "]"
      case ast.RangeSeq(low, high) => s"[${rec(low, 0)}..${rec(high, 0)}]"
      case ast.SeqAppend(left, right) => recOp(left, "@", right, 65)
      case ast.SeqIndex(s, idx) => recOp(s, "!\\<^sub>Z", idx, 100)
      case ast.SeqTake(s, n) => wrap("take\\<^sub>Z " + rec(n, 100) + " " + rec(s, 100), 100)
      case ast.SeqDrop(s, n) => wrap("drop\\<^sub>Z " + rec(n, 100) + " " + rec(s, 100), 100)
      case ast.SeqContains(elem, s) => recOp(elem, "\\<in>:", s, 51)
      case ast.SeqUpdate(s, idx, elem) => wrap(s"list_update\\<^sub>Z ${rec(s, 100)} ${rec(idx, 100)} ${rec(elem, 100)}", 100)
      case ast.SeqLength(s) => wrap("length\\<^sub>Z " + rec(s, 100), 100)

      case ast.EmptySet(_) => "{||}"
      case ast.ExplicitSet(elems) => "{|" + elems.map(rec(_, 0)).mkString(", ") + "|}"
      case ast.EmptyMultiset(_) => "{#}"
      case ast.ExplicitMultiset(elems) => "{#" + elems.map(rec(_, 0)).mkString(", ") + "#}"
      case ast.AnySetUnion(left, right) => left.typ match {
          case _: ast.SetType => recOp(left, "|\\<union>|", right, 65)
          case _: ast.MultisetType => recOp(left, "+", right, 65)
        }
      case ast.AnySetIntersection(left, right) => recOp(left, setOrMSetOp("\\<inter>", left.typ), right, 70)
      case ast.AnySetSubset(left, right) => recOp(left, setOrMSetOp("\\<subset>", left.typ), right, 75)
      case ast.AnySetMinus(left, right) => recOp(left, "-", right, 65)
      case ast.AnySetContains(elem, s) => recOp(elem, setOrMSetOp("\\<in>", s.typ), s, 51)
      case ast.AnySetCardinality(s) =>
        s.typ match {
          case _: ast.SetType => wrap("card\\<^sub>Z " + rec(s, 100), 100)
          case _: ast.MultisetType => wrap("size\\<^sub>Z " + rec(s, 100), 100)
        }

      case ast.EmptyMap(keyType, valueType) => wrap(s"fmempty::(${translateType(keyType)}, ${translateType(valueType)}) fmap", 1)
      case ast.ExplicitMap(elems) => "" //TODO
      case ast.Maplet(key, value) => s"[${rec(key, 0)}\\<mapsto>${rec(value, 0)}]\\<^sup>+"
      case ast.MapUpdate(base, key, value) => wrap(s"fmupd ${rec(key, 100)} ${rec(value, 100)} ${rec(base, 100)}", 100)
      case ast.MapContains(key, base) => recOp(key, "\\<in>m", base, 46)
      case ast.MapCardinality(base) => wrap("fmap_card " + rec(base, 100), 100)
      case ast.MapDomain(base) => wrap("fmdom " + rec(base, 100), 100)
      case ast.MapRange(base) => wrap("fmran " + rec(base, 100), 100)

      case todo => "TODO: " + todo.getClass + todo.toString
    }
  }
}

/** Utility functions that aren't dependent on a particular proof obligation
  */
object ExportUtils {
  /* -------------------------------------------------------------------------------------------- *
   * Notation                                                                                     *
   * -------------------------------------------------------------------------------------------- */
  val FN_ARR = "\\<Rightarrow>"
  val META_ARR = "\\<Longrightarrow>"

  def setOrMSetOp(op: String, t: ast.Type): String = {
    t match {
      case _: ast.SetType => s"|$op|"
      case _: ast.MultisetType => s"$op#"
    }
  }

  // Escapes a name for use in a mixfix template, where "_" is an argument slot unless it is quoted
  def escapeMixfix(name: String): String = name.replace("_", "'_")

  // returns "fn_name :: args* => result", with optional _pre suffix, and heap argument with its prefix notation
  def functionType(fn: ast.FuncLike, isPrecondition: Boolean = false, isHeapDep: Boolean = false): String = {
    val name = if (isPrecondition) fn.name + "_pre" else fn.name
    val maybeHeap = if (isHeapDep) s"Heap $FN_ARR " else ""
    val argString = fn.formalArgs.map(a => translateType(a.typ) + s" $FN_ARR ").mkString("")
    val typeString = if (isPrecondition) "bool" else translateType(fn.typ)
    val maybeNotation = if (isHeapDep) " " + functionNotation(name) else ""
    name + " :: \"" + maybeHeap + argString + typeString + "\"" + maybeNotation
  }

  // Defines notation for heap-dependent functions in Isabelle: `heap:foo`, which is then applied as usual.
  // The priority is 1000 since Isabelle requires that of a term in function position.
  // The quote-space splits ":" and the name into separate tokens, without printing a space. As a single token,
  // ":foo" would also match the start of other names, e.g. the receiver in `heap:fool\<cdot>f`.
  // This reserves the name, so the function can't be written without its heap prefix.
  def functionNotation(name: String): String =
    s"(\"_:' ${escapeMixfix(name)}\" [1000] 1000)"

  // Function application, using the notation from functionNotation if there is a heap: `heap:foo arg1 ... argN`.
  // NOTE: The heap and args must be atomic, so callers should translate the args with parenthesisLevel 100.
  def functionApp(name: String, heap: Option[String], args: Seq[String]): String =
    (heap.map(h => s"$h:$name").getOrElse(name) +: args).mkString(" ")

  // NOTE: Heap and ref must be atomic (priority 1000), so callers should translate the ref with parenthesisLevel 100.
  def fieldAccess(field: String, heap: String, ref: String): String =
    s"$heap:$ref\\<cdot>$field"

  // Defines predicate notation in Isabelle: `heap:P(arg1, ..., argN)`
  def predicateNotation(pred: ast.Predicate): String = {
    val argSlots = pred.formalArgs.map(_ => "_").mkString(",/ ")
    val priorities = (1000 +: pred.formalArgs.map(_ => 0)).mkString(", ")
    s"(\"_:${escapeMixfix(pred.name)}'($argSlots')\" [$priorities] 999)"
  }

  // Predicate instance using the notation declared in declarePredicate: `heap:P(arg1, ..., argN)`.
  def predicateAccess(pred: String, heap: String, args: Seq[String]): String =
    s"$heap:$pred(${args.mkString(", ")})"

  // P_eq states that two heaps agree on the footprint of the predicate instance P(args).
  // It takes the two heaps, then the arguments as a tuple if there are several: `P_eq h h' (x, y)`.
  // A single argument is passed directly (`P_eq h h' x`), so it must be atomic: translate it with
  // eqArgLevel, which gives parenthesisLevel 100 for one argument and 0 for tuple components.
  def predicateEq(pred: String, heap1: String, heap2: String, args: Seq[String]): String = args match {
    case Seq() => s"${pred}_eq $heap1 $heap2"
    case Seq(arg) => s"${pred}_eq $heap1 $heap2 $arg"
    case _ => s"${pred}_eq $heap1 $heap2 (${args.mkString(", ")})"
  }

  def eqArgLevel(numArgs: Int): Int = if (numArgs == 1) 100 else 0

  def predicateEqType(pred: ast.Predicate): String = {
    val argTypes = pred.formalArgs.map(a => translateType(a.typ))
    val argType = argTypes match {
      case Seq() => ""
      case Seq(t) => s"$t $FN_ARR "
      case _ => s"${argTypes.mkString(" \\<times> ")} $FN_ARR "
    }
    s"Heap $FN_ARR Heap $FN_ARR ${argType}bool"
  }

  /* -------------------------------------------------------------------------------------------- *
   * Permissions                                                                                  *
   * -------------------------------------------------------------------------------------------- */

  // Returns a simplified, boolean-valued term describing when p is positive
  def permCondSimplified(p: Term): Term =
    booleanSimp(isPosCond(collapseCondTerm(p)))

  def permIsPositive(p: Term): Boolean = permCondSimplified(p) == terms.True

  private def booleanSimp(c: Term): Term = {
    c match {
      case terms.Ite(c, p0, terms.False) => booleanSimp(terms.And(c, p0))
      case terms.Ite(c, terms.False, p0) => booleanSimp(terms.And())
      case terms.Ite(c, p0, terms.True) => booleanSimp(terms.Implies(c, p0))
      case terms.And(ps) => terms.And(ps.map(booleanSimp))
      case _ => c
    }
  }

  // Silicon permissions are largely of the form (c ? p : Z)
  // If these are nested we collapse them to simplify
  private def collapseCondTerm(p: Term): Term = {
    p match {
      case terms.Ite(c0, terms.Ite(c1, p1, terms.NoPerm), terms.NoPerm) =>
        collapseCondTerm(terms.Ite(terms.And(c0, c1), p1, terms.NoPerm))
      case terms.Ite(c, p0, p1) => terms.Ite(c, collapseCondTerm(p0), collapseCondTerm(p1))
      case terms.PermMinus(p0, p1) => terms.PermMinus(collapseCondTerm(p0), collapseCondTerm(p1))
      case terms.PermMin(p0, p1) => terms.PermMin(collapseCondTerm(p0), collapseCondTerm(p1))
      case _ => p
    }
  }

  // Takes a permission amount p and returns a boolean term describing when p > 0
  private def isPosCond(p: Term): Term = {
    p match {
      case terms.FullPerm => terms.True
      case terms.NoPerm => terms.False
      case terms.FractionPermLiteral(r) => if (r > Rational.zero) terms.True else terms.False
      case terms.PermMinus(terms.FullPerm, terms.NoPerm) => terms.True
      case terms.PermMinus(terms.NoPerm, terms.FullPerm) => terms.False
      case terms.PermMinus(terms.FullPerm, p0) => notFullCond(p0)
      case terms.PermMinus(p0, terms.Ite(c, p1, p2)) =>
        isPosCond(terms.Ite(c, terms.PermMinus(p0, p1), terms.PermMinus(p0, p2)))
      case terms.PermMin(p0, terms.FullPerm) => isPosCond(p0)
      case terms.PermMin(terms.Ite(c, p0, p1), p2) =>
        isPosCond(terms.Ite(c, terms.PermMin(p0, p2), terms.PermMin(p1, p2)))
      case terms.PermMin(p0, terms.Ite(c, p1, p2)) =>
        isPosCond(terms.Ite(c, terms.PermMin(p0, p1), terms.PermMin(p0, p2)))
      case terms.PermMin(p0, p1) => terms.And(isPosCond(p0), isPosCond(p1))
      case terms.Ite(c, terms.FullPerm, terms.NoPerm) => c
      case terms.Ite(c, terms.NoPerm, terms.FullPerm) => terms.Not(c)
      case terms.Ite(p0, p1, terms.FullPerm) => terms.Implies(p0, isPosCond(p1))
      case terms.Ite(p0, p1, terms.NoPerm) => terms.And(p0, isPosCond(p1))
      case terms.Ite(p0, p1, p2) => terms.Ite(p0, isPosCond(p1), isPosCond(p2))
      case _ => booleanSimp(terms.PermLess(terms.NoPerm, p))
    }
  }

  // Counterpoint to the above, describing when p < 1
  private def notFullCond(p: Term): Term = {
    p match {
      case terms.FullPerm => terms.False
      case terms.NoPerm => terms.True
      case terms.FractionPermLiteral(r) => if (r < Rational.one) terms.True else terms.False
      case terms.PermMinus(terms.FullPerm, terms.NoPerm) => terms.False
      case terms.PermMinus(terms.FullPerm, p1) => notFullCond(p1)
      case terms.PermMinus(p0, terms.Ite(c, p1, p2)) =>
        notFullCond(terms.Ite(c, terms.PermMinus(p0, p1), terms.PermMinus(p0, p2)))
      case terms.PermMin(p0, terms.FullPerm) => notFullCond(p0)
      case terms.PermMin(terms.FullPerm, p1) => notFullCond(p1)
      case terms.PermMin(p0, p1) => terms.Or(notFullCond(p0), notFullCond(p1))
      case terms.Ite(p0, terms.FullPerm, terms.NoPerm) => terms.Not(p0)
      case terms.Ite(p0, terms.NoPerm, terms.FullPerm) => p0
      case terms.Ite(p0, p1, terms.FullPerm) => terms.And(p0, notFullCond(p1))
      case terms.Ite(p0, p1, terms.NoPerm) => terms.Implies(p0, notFullCond(p1))
      case terms.Ite(p0, p1, p2) => terms.Ite(p0, notFullCond(p1), notFullCond(p2))
      case _ => terms.PermLess(p, terms.FullPerm)
    }
  }

  //
  def permCondSimpExp(e: Exp): Exp = {
    assert(e.typ == ast.Perm, s"permCondSimpExp expects a perm type but recieved ${e.typ}")
    val eSimp = Simplifier.simplify(e)
    val collapsed = collapseCondExp(eSimp)
    val collapsedSimp = Simplifier.simplify(collapsed)
    val posExp = posExpCond(collapsedSimp)
    Simplifier.simplify(posExp)
  }

  def permIsPositive(e: Exp): Boolean = {
    posExpCond(e) match {
      case _: ast.TrueLit => true
    }
  }

  // Silicon permissions are largely of the form (c ? p : Z)
  // If these are nested we collapse them to simplify
  private def collapseCondExp(p: Exp): Exp = {
    p match {
      case ast.CondExp(c0, ast.CondExp(c1, p1, ast.NoPerm()), ast.NoPerm()) =>
        collapseCondExp(ast.CondExp(ast.And(c0, c1)(), p1, ast.NoPerm()())())
      case ast.CondExp(c, p0, p1) => ast.CondExp(c, collapseCondExp(p0), collapseCondExp(p1))()
      case ast.PermSub(ast.CondExp(c, thn, els), a) =>
        val newThn = ast.PermSub(thn, a)()
        val newEls = ast.PermSub(els, a)()
        collapseCondExp(ast.CondExp(c, newThn, newEls)())
      case ast.PermSub(a, ast.CondExp(c, thn, els)) =>
        val newThn = ast.PermSub(a, thn)()
        val newEls = ast.PermSub(a, els)()
        collapseCondExp(ast.CondExp(c, newThn, newEls)())
      case ast.PermSub(p0, p1) => ast.PermSub(collapseCondExp(p0), collapseCondExp(p1))()
      case ast.DebugPermMin(p0, p1) => ast.DebugPermMin(collapseCondExp(p0), collapseCondExp(p1))()
      case _ => p
    }
  }

  // Takes a permission amount p and simplifies it to a boolean term describing when p > 0
  private def posExpCond(p: Exp): Exp = {
    p match {
      case _: ast.FullPerm => ast.TrueLit()()
      case _: ast.NoPerm => ast.FalseLit()()
      case ast.FractionalPerm(num, _) => num match {
        case ast.IntLit(i) => if (i == BigInt(0)) ast.FalseLit()() else ast.TrueLit()()
        case _ => ast.FalseLit()()
      }
      case ast.PermSub(ast.NoPerm(), _) => ast.FalseLit()()
      case ast.PermSub(ast.FullPerm(), ast.FullPerm()) => ast.FalseLit()()
      case ast.PermSub(ast.FullPerm(), ast.NoPerm()) => ast.TrueLit()()
      case ast.PermSub(ast.FullPerm(), p1) => notFullExpCond(p1)
      case ast.PermSub(p0, p1) => ast.PermLtCmp(p0, p1)()

      case ast.DebugPermMin(p0, ast.FullPerm()) => posExpCond(p0)
      case ast.DebugPermMin(p0, p1) => ast.And(posExpCond(p0), posExpCond(p1))()
      case ast.CondExp(c, ast.FullPerm(), ast.NoPerm()) => c
      case ast.CondExp(c, ast.NoPerm(), ast.FullPerm()) => ast.Not(c)()
      case ast.CondExp(p0, p1, ast.FullPerm()) => ast.Implies(p0, posExpCond(p1))()
      case ast.CondExp(p0, p1, ast.NoPerm()) => ast.And(p0, posExpCond(p1))()
      case ast.CondExp(p0, p1, p2) => ast.CondExp(p0, posExpCond(p1), posExpCond(p2))()
      case _ => Simplifier.simplify(ast.PermLtCmp(ast.NoPerm()(), p)())
    }
  }

  // Counterpoint to the above, describing when p < 1
  private def notFullExpCond(p: Exp): Exp = {
    p match {
      case ast.FullPerm() => ast.FalseLit()()
      case ast.NoPerm() => ast.TrueLit()()
      case ast.FractionalPerm(num, den) =>
        (num, den) match {
          case (ast.IntLit(x), ast.IntLit(y)) => if (x == y) ast.FalseLit()() else ast.TrueLit()()
          case _ => ast.FalseLit()()
        }
      case ast.PermSub(ast.FullPerm(), ast.NoPerm()) => ast.FalseLit()()
      case ast.PermSub(ast.NoPerm(), _) => ast.TrueLit()()
      case ast.PermSub(ast.FullPerm(), p1) => notFullExpCond(p1)
      case ast.PermSub(p0, ast.FullPerm()) => notFullExpCond(p0)
      case ast.DebugPermMin(ast.FullPerm(), p1) => notFullExpCond(p1)
      case ast.DebugPermMin(p0, p1) => ast.Or(notFullExpCond(p0), notFullExpCond(p1))()
      case ast.CondExp(p0, ast.FullPerm(), ast.NoPerm()) => ast.Not(p0)()
      case ast.CondExp(p0, ast.NoPerm(), ast.FullPerm()) => p0
      case ast.CondExp(p0, p1, ast.FullPerm()) => ast.And(p0, notFullExpCond(p1))()
      case ast.CondExp(p0, p1, ast.NoPerm()) => ast.Implies(p0, notFullExpCond(p1))()
      case ast.CondExp(p0, p1, p2) => ast.CondExp(p0, notFullExpCond(p1), notFullExpCond(p2))()
      case _ => Simplifier.simplify(ast.PermLtCmp(p, ast.FullPerm()())())
    }
  }

  /* -------------------------------------------------------------------------------------------- *
   * Other Stuff                                                                                  *
   * -------------------------------------------------------------------------------------------- */

  val varVersionRegex = """([^@]+)@(\d+)@(\d+)""".r
  def nameHead(name: String): String = name.split('@')(0)
  def idHead(id: Identifier): String = nameHead(id.name)
  def nameWithoutVersion(name: String) = name.substring(0, name.lastIndexOf("@"))

  // Removes special Isabelle chars
  def safeId(id: Identifier): String = {
    val triVar = """([^@]+)@(\d+)@(\d+)""".r
    id.name match {
      case triVar(a, b, _) => safeString(s"${a}_$b")
      case _ => safeString(id.name)
    }
  }

  // Removes special Isabelle chars
  def safeString(name: String): String = {
    var safe = name.replace('@', '_').filterNot(_ == '$')
    if (safe.contains("%precondition")) {
      safe = safe.takeWhile(_ != '%') + "_pre"
    }
    if (safe.contains("%limited")) {
      safe = safe.takeWhile(_ != '%')
    }
    safe.split('[')(0)
  }

  def padString(s: String, n: Int): String = {
    s + (" " * (n - s.length))
  }

  def matches(lVar: ast.AbstractLocalVar, id: Identifier): Boolean = {
    idHead(id) == lVar.name
  }

  def notSnap(term: Term): Boolean = {
    term match {
      case terms.BuiltinEquals(_, snap) => snap.sort != terms.sorts.Snap
      case _ => true
    }
  }

  def notPermExp(e: Exp): Boolean = {
    e match {
      case _: PermExp
           | _: ast.PermLeCmp
           | _: ast.PermLtCmp
           | _: ast.PermGeCmp
           | _: ast.PermGtCmp => false
      case ast.Forall(_, _, body) => notPermExp(body)
      case _ => true
    }
  }

  def quantifierToString(q: terms.Quantifier): String = {
    q match {
      case terms.Forall => "\\<forall>"
      case terms.Exists => "\\<exists>"
    }
  }

  def cleanName(v: ast.LocalVarDecl): String =
    v.name.takeWhile(c => c != '@' && c != '$')

  def argStringWithTypes(vars: Seq[ast.LocalVarDecl], includeHeap: Boolean): String =
    (if (includeHeap) "(h::Heap) " else "") +
      vars.map(v => s"(${cleanName(v)}::${translateType(v.typ)})").mkString(" ")

  def translateType(t: ast.Type): String = {
    t match {
      case ast.Int => "int"
      case ast.Bool => "bool"
      case ast.Perm => "perm" // TODO: maybe remove? Or make unit/error
      case ast.Ref => "ref"
      case ast.SeqType(elem) => translateType(elem) + " list"
      case ast.SetType(elem) => translateType(elem) + " fset"
      case ast.MultisetType(elementType) => translateType(elementType) + " multiset"
      case ast.MapType(keyType, valueType) => s"(${translateType(keyType)}, ${translateType(valueType)}) fmap"
      case ast.DomainType(name, vars) => name
      case ast.TypeVar(name) => "'" + name.toLowerCase()
      case _ => "other_type"
    }
  }

  def translateSort(sort: Sort): String = {
    sort match {
      case sorts.Snap => "error: Snap sort"
      case sorts.Int => "int"
      case sorts.Bool => "bool"
      case sorts.Ref => "ref"
      case sorts.Perm => "perm"
      case sorts.Unit => "unit"
      case sorts.Seq(elementsSort) => translateSort(elementsSort) + " list"
      case sorts.Set(elementsSort) => translateSort(elementsSort) + " fset"
      case sorts.Multiset(elementsSort) => translateSort(elementsSort) + " multiset"
      case sorts.Map(keySort, valueSort) => s"(${translateSort(keySort)}, ${translateSort(valueSort)}) fmap"
      case sorts.UserSort(id) => safeString(id.name)
      case sorts.SMTSort(id) => safeString(id.name)
      case sorts.FieldValueFunction(codomainSort, _) => "" // TODO
      case sorts.PredicateSnapFunction(codomainSort, _) => "" // TODO
      case sorts.MagicWandSnapFunction => "" // TODO
      case sorts.FieldPermFunction() => "" // TODO
      case sorts.PredicatePermFunction() => "" // TODO
    }
  }

  def validName(name: String): Boolean = {
    val isabelleKeywords = Seq("value")
    !isabelleKeywords.contains(name)
  }

  def getPrecPropagationExp(fn: ast.Function, p: Program): Option[Exp] = {
    fn.body match {
      case None => None
      case Some(body) =>
        val bodyExp = Simplifier.simplify(preconditionPropagationExp(body, p))
        bodyExp match {
          case ast.TrueLit() => None
          case _ =>
            if (fn.pres.nonEmpty) {
              val argsExps = fn.formalArgs.map(a =>
                ast.LocalVar(a.name, a.typ)(a.pos, a.info, a.errT)
              )
              val fnPre = ast.FuncApp(fn.name+"$_pre", argsExps)(fn.pos, fn.info, ast.Bool, fn.errT)
              Some(ast.Implies(fnPre, bodyExp)())
            } else {
              Some(bodyExp)
            }
        }
    }
  }

  /** Follows the same logic as silicon.FunctionPreconditionTransformer.transform
    *
    * This expects to only be called on function bodies, and so e should be pure.
    * It also only returns the body of the axiom, it might need to be guarded by the
    * precondition of the function itself.
    */
  def preconditionPropagationExp(e: Exp, p: Program): Exp = {
    def rec(e2: Exp): Exp = preconditionPropagationExp(e2, p)

    e match {
      case e: ast.Literal => ast.TrueLit()(e.pos, e.info, e.errT)
      case ast.And(left, right) =>
        val rhs = ast.Implies(left, rec(right))(right.pos, right.info, right.errT)
        ast.And(rec(left), rhs)(e.pos, e.info, e.errT)
      case ast.Or(left, right) =>
        val rhs = ast.Implies(ast.Not(left)(right.pos, right.info, right.errT), rec(right))(right.pos, right.info, right.errT)
        ast.And(rec(left), rhs)(e.pos, e.info, e.errT)
      case ast.Implies(left, right) =>
        val rhs = ast.Implies(left, rec(right))(right.pos, right.info, right.errT)
        ast.And(rec(left), rhs)(e.pos, e.info, e.errT)
      case ast.CondExp(cond, thn, els) =>
        val cond2 = ast.CondExp(cond, rec(thn), rec(els))(e.pos, e.info, e.errT)
        ast.And(rec(cond), cond2)(e.pos, e.info, e.errT)
      case ast.Let(variable, exp, body) =>
        val body2 = ast.Let(variable, exp, rec(body))(e.pos, e.info, e.errT)
        ast.And(rec(exp), body2)(e.pos, e.info, e.errT)
      case ast.Forall(variables, triggers, body) =>
        val body2 = rec(body)
        body2 match {
          case _: ast.TrueLit => body2
          case _ => ast.Forall(variables, triggers, exp = body2)(e.pos, e.info, e.errT)
        }
      case ast.Exists(variables, triggers, body) =>
        val body2 = rec(body)
        body2 match {
          case _: ast.TrueLit => body2
          case _ => ast.Forall(variables, triggers, exp = body2)(e.pos, e.info, e.errT)
        }

      case ast.FuncApp(funcname, args) =>
        val args2 = bigAnd(args.map(rec), e.pos, e.info, e.errT)
        val fnOpt = p.findFunctionOptionally(funcname)
        if (fnOpt.isDefined && fnOpt.get.pres.isEmpty) {
          args2
        } else {
          val fnPre = ast.FuncApp(funcname + "%precondition", args)(e.pos, e.info, ast.Bool, e.errT)
          ast.And(fnPre, args2)(e.pos, e.info, e.errT)
        }
      case other => bigAnd(other.subExps.map(rec), other.pos, other.info, other.errT)
    }
  }

  def descriptionContains(debugNode: AnyDebugNode, string: String): Boolean = {
    debugNode.description match {
      case Some(desc) => desc.toLowerCase().contains(string.toLowerCase())
      case None => false
    }
  }

  // Note, will remove Trues
  private def bigAnd(es: Seq[Exp], pos: ast.Position, info: ast.Info, errT: ast.ErrorTrafo): Exp = {
    val filtered = es.filterNot(_.isInstanceOf[ast.TrueLit])
    if (filtered.isEmpty) ast.TrueLit()(pos, info, errT)
    else if (filtered.length == 1) filtered.head
    else {
      ast.And(filtered.head, bigAnd(filtered.tail, pos, info, errT))(pos, info, errT)
    }
  }

  sealed trait MemberName {
    val name: String
  }
  case class DomainName(name: String) extends MemberName
  case class FunctionName(name: String) extends MemberName
  case class PredicateName(name: String) extends MemberName
  type MemberSeq = Seq[MemberName]

  def localeName(m: MemberSeq): String = m.head.name + m.tail.map(_.name).mkString("_")

  // Dependency graph between functions, domains and predicates
  def getDependencyGraph(program: Program): DefaultDirectedGraph[MemberName, DefaultEdge] = {
    val graph = new DefaultDirectedGraph[MemberName, DefaultEdge](classOf[DefaultEdge])
    val domains = program.domains.filter(d => !d.name.endsWith("WellFoundedOrder"))

    domains.foreach(d => graph.addVertex(DomainName(d.name)))
    program.functions.foreach(f => graph.addVertex(FunctionName(f.name)))
    program.predicates.foreach(p => graph.addVertex(PredicateName(p.name)))

    def process(caller: MemberName, e: Exp): Unit = {
      e visit {
        case df: ast.DomainFuncApp => graph.addEdge(caller, DomainName(df.domainName))
        case ast.FuncApp(funcname, _) => graph.addEdge(caller, FunctionName(funcname))
        case ast.PredicateAccessPredicate(loc, _) => graph.addEdge(caller, PredicateName(loc.predicateName))
      }
    }

    for (d <- domains) {
      d.axioms.foreach(ax => process(DomainName(d.name), ax.exp))
    }
    for (f <- program.functions) {
      allSubexpressions(f).foreach(process(FunctionName(f.name), _))
    }
    for (p <- program.predicates) {
      p.body.foreach(process(PredicateName(p.name), _))
    }

    graph
  }

  // Returns ordered list of MemberSeq and any other MemberSeqs it depends on
  // Based on Functions.heights and DefaultFunctionVerificationUnitProvider.analyze
  // This could use the chopper to slice a relevant subprogram
  def memberTranslationSequence(program: Program): Seq[(MemberSeq, Seq[MemberSeq])] = {
    // This could use the position of each member to create a unified ordering,
    // Map[MemberName, Position]
    val functionIndices = program.functions.map(_.name).zipWithIndex.toMap
    val domainIndices = program.domains.filter(d => !d.name.endsWith("WellFoundedOrder")).map(_.name).zipWithIndex.toMap
    val predicateIndices = program.predicates.map(_.name).zipWithIndex.toMap

    implicit val memberNameOrdering: Ordering[MemberName] =
      Ordering.by[MemberName, (Int, Int)] {
        case DomainName(name) => (0, domainIndices(name))
        case PredicateName(name) => (1, predicateIndices(name))
        case FunctionName(name) => (2, functionIndices(name))
      }

    implicit val memberNameSetOrdering: Ordering[MSet[MemberName]] =
      Ordering.by[MSet[MemberName], (Int, MemberName)] {
        s => (s.toList.length, s.toList.min)
      }

    val depGraph = getDependencyGraph(program)
    val stronglyConnectedSets = new GabowStrongConnectivityInspector(depGraph).stronglyConnectedSets().asScala
    val condensedCallGraph = new DefaultDirectedGraph[MSet[MemberName], DefaultEdge](classOf[DefaultEdge])
    stronglyConnectedSets.foreach(v => condensedCallGraph.addVertex(v.asScala))

    def condensationOf(func: MemberName): MSet[MemberName] =
      stronglyConnectedSets.find(_ contains func).get.asScala

    for (e <- depGraph.edgeSet().asScala) {
      val sourceSet = condensationOf(depGraph.getEdgeSource(e))
      val targetSet = condensationOf(depGraph.getEdgeTarget(e))

      if (sourceSet != targetSet)
        condensedCallGraph.addEdge(sourceSet, targetSet)
    }

    assert(!new CycleDetector(condensedCallGraph).detectCycles(),
      "Expected acyclic graph, but found at least one cycle")

    val result = mutable.Buffer[(MemberSeq, Seq[MemberSeq])]()
    for (condensation <- new TopologicalOrderIterator(condensedCallGraph, memberNameSetOrdering).asScala) {
      val deps = condensedCallGraph.outgoingEdgesOf(condensation).asScala.toList.map(
        condensedCallGraph.getEdgeTarget(_).toList.sorted)
      result.prepend((condensation.toList.sorted, deps))
    }
    result.toList
  }

  // Maps each debug heap label to its dominant heap label, possibly itself.
  // E.g. all heaps generated while inhaling preconditions are dominated by "old".
  def heapLabelMap(debugHeaps: DebugOldHeaps, tempHeaps: Option[TemporaryRecord]): Map[String, HeapLabel] = {
    def isFold(heapCause: HeapCause): Boolean = {
      heapCause match {
        case ExecStmt(s) => s match {
          case _: ast.Fold
               | _: ast.Unfold => true
          case _ => false
        }
        case _ => false
      }
    }

    // follows fold/unfold parents to find the earliest
    @tailrec
    def equiParent(label: HeapLabel): HeapLabel = {
      val heapRecord = debugHeaps(label)
      if (isFold(heapRecord.cause)) equiParent(heapRecord.parentLabel) else label
    }

    // Maps key heaps to their labelled children, when relevant, including old heaps
    val labelledHeapsMap = debugHeaps.collect {
      case (label, record) if record.cause == CreateLabel && equiParent(label).isInstanceOf[DebugLabel] =>
        (equiParent(label), label)
    } ++ debugHeaps.collect {
      case (label, record) if record.cause == InhalePre =>
        (label, NamedLabel(Verifier.PRE_STATE_LABEL))
    }

    // if a key heap is dominated by a label, use that, otherwise use the equiparent
    val keyHeapMap = debugHeaps.collect {
      case (label, _) => (label, labelledHeapsMap.getOrElse(label, equiParent(label)))
    }

    // Maps every intermediate heap to the dominator of its key heap
    val intermediateHeapMap = debugHeaps.flatMap { case (keyLabel, record) =>
      record.intermediateHeaps.map { case (interLabel, _) =>
        (interLabel, keyHeapMap(keyLabel))
      }
    }

    // TODO: I think this should always be empty for regular asserts?
    val tempIntermediates = tempHeaps match {
      case Some((_, _, _, heaps)) => heaps.map(kv => (kv._1, kv._1))
      case None => Map.empty[HeapLabel, HeapLabel]
    }

    val result = tempIntermediates ++ keyHeapMap ++ intermediateHeapMap
    result.map(kv => (kv._1.label, kv._2))
  }

  def filteredHeaps(debugHeaps: DebugOldHeaps, tempHeaps: Option[TemporaryRecord]): Map[String, String] =
    ???
}
