// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2027 ETH Zurich.

package viper.silicon.rules

import scala.collection.mutable
import viper.silicon.state.terms._

/** A wildcard below a quantifier is a single amount k > 0. Constraining it by
  *   forall rs :: condition(rs) && held(rs) != none ==> loss(rs) < held(rs)
  * is only sound if some k > 0 satisfies the constraint. Since loss is a multiple of k, this is
  * the case if loss and held only take finitely many values for all rs satisfying the condition.
  *
  * This is a syntactic (sound, but incomplete) criterion for the latter: a term has finitely many
  * values if it doesn't depend on rs, if it is Boolean, if it ranges over a finite collection or
  * interval, or if it is an application whose arguments all have finitely many values.
  */
class FiniteRange(qvars: Set[Var], macros: String => Option[MacroDecl]) {
  def apply(condition: Term, terms: Seq[Term]): Boolean = {
    val known = assuming(condition, Set.empty)
    terms.forall(finite(_, known, mutable.HashMap.empty))
  }

  /** Extends `known`, a set of terms with finitely many values, by those bounded by `condition`. */
  private def assuming(condition: Term, known: Set[Term]): Set[Term] = {
    val conjuncts = condition.topLevelConjuncts
    def isFinite(t: Term, k: Set[Term]) = finite(t, k, mutable.HashMap.empty)

    @scala.annotation.tailrec
    def iterate(k: Set[Term]): Set[Term] = {
      val lower = conjuncts.collect {
        case AtMost(b, t) if isFinite(b, k) => t
        case Less(b, t) if isFinite(b, k) => t
      }.toSet
      val upper = conjuncts.collect {
        case AtMost(t, b) if isFinite(b, k) => t
        case Less(t, b) if isFinite(b, k) => t
      }.toSet
      val bounded = (lower intersect upper).filter(_.sort == sorts.Int)
      val others = conjuncts.collect {
        case SetIn(t, s) if isFinite(s, k) => t
        case SeqIn(s, t) if isFinite(s, k) => t
        case BuiltinEquals(t, e) if isFinite(e, k) => t
        case BuiltinEquals(e, t) if isFinite(e, k) => t
      }
      /* A disjunction only bounds what each of its disjuncts bounds */
      val disjunctive = conjuncts.collect {
        case Or(ts) if ts.nonEmpty => ts.map(assuming(_, k)).reduce(_ intersect _)
      }.flatten
      val next = k ++ bounded ++ others ++ disjunctive
      if (next.size == k.size) k else iterate(next)
    }

    iterate(known)
  }

  private def finite(t: Term, known: Set[Term], cache: mutable.HashMap[Term, Boolean]): Boolean =
    cache.getOrElseUpdate(t, t match {
      case _ if t.sort == sorts.Bool || known.contains(t) => true
      case v: Var => !qvars.contains(v)
      case Ite(c, t1, t2) =>
        val known1 = assuming(c, known)
        finite(t1, known1, if (known1.size == known.size) cache else mutable.HashMap.empty) &&
          finite(t2, known, cache)
      case App(m: Macro, args) =>
        args.forall(finite(_, known, cache)) || (macros(m.id.name) match {
          case Some(decl) => finite(decl.body.replace(decl.args, args), known, cache)
          case None => false
        })
      case _: Quantification | _: Let => !t.existsDefined { case v: Var if qvars.contains(v) => }
      case _ => t.subterms.forall(finite(_, known, cache))
    })
}
