package llmaam.aam

import AbsVal.*

// Pairs and lists. A pair structure stays exact (PairVal) up to `bound` pair nodes; a larger one becomes a
// TopList of the kinds of values in it. On a TopList, an operation that is only possibly illegal returns its
// normal result; only a certainly illegal one fails.

// A TopList counts as one node, so a PairVal may hold TopLists.
def pairNodes(v: AbsVal): Int = v match
  case PairVal(a, d) => 1 + pairNodes(a) + pairNodes(d)
  case TopList(_) => 1
  case _ => 0

def isPairLike(v: AbsVal): Boolean = v match
  case PairVal(_, _) | TopList(_) => true
  case _ => false

// The kinds in a pair structure: its elements and improper tail, with nested pairs by their own kinds.
def kindsOf(v: AbsVal): Set[AbsVal] = v match
  case PairVal(a, d) => elementKinds(a) ++ tailKinds(d)
  case TopList(kinds) => kinds
  case other => throw IllegalArgumentException(s"not a pair: $other")

def elementKinds(x: AbsVal): Set[AbsVal] = if isPairLike(x) then kindsOf(x) else Set(x)

def tailKinds(d: AbsVal): Set[AbsVal] = d match
  case NilVal() => Set()
  case _ => elementKinds(d)

def cons(a: AbsVal, d: AbsVal, bound: Int): AbsVal =
  val p = PairVal(a, d)
  if pairNodes(p) <= bound then p else TopList(kindsOf(p))

def mkList(elems: List[AbsVal], bound: Int): AbsVal =
  elems.foldRight(NilVal(): AbsVal)(cons(_, _, bound))

// An element of a TopList may itself be a pair, and its tail may be any of its kinds.
def carOf(v: AbsVal): Set[AbsVal] = v match
  case PairVal(a, _) => Set(a)
  case t @ TopList(kinds) => kinds + t
  case _ => Set()

def cdrOf(v: AbsVal): Set[AbsVal] = v match
  case PairVal(_, d) => Set(d)
  case t @ TopList(kinds) => kinds + t + NilVal()
  case _ => Set()

// The letters of c[ad]+r apply right to left.
def cxrOf(op: String, v: AbsVal): Set[AbsVal] =
  op.drop(1).dropRight(1).foldRight(Set(v))((c, vs) => vs.flatMap(if c == 'a' then carOf else cdrOf))

// Some(true): a proper list, Some(false): certainly not a list, None: possibly one.
def listEnd(v: AbsVal): Option[Boolean] = v match
  case NilVal() => Some(true)
  case PairVal(_, d) => listEnd(d)
  case TopList(_) => None
  case _ => Some(false)

// None when `a` is certainly not a list.
def append2(a: AbsVal, b: AbsVal, bound: Int): Option[AbsVal] = a match
  case NilVal() => Some(b)
  case PairVal(x, d) => append2(d, b, bound).map(cons(x, _, bound))
  case TopList(kinds) => Some(TopList(kinds ++ tailKinds(b)))
  case _ => None

def appendAll(args: List[AbsVal], bound: Int): Option[AbsVal] =
  if args.isEmpty then Some(NilVal())
  else args.init.foldRight(Option(args.last))((a, acc) => acc.flatMap(append2(a, _, bound)))

// Some(true): all characters, Some(false): certainly not, None: possibly.
def allChars(v: AbsVal): Option[Boolean] = v match
  case NilVal() => Some(true)
  case PairVal(CharVal(), d) => allChars(d)
  case TopList(kinds) => if kinds(CharVal()) then None else Some(false)
  case _ => Some(false)

// One TopList for `list` or `cons` over all combinations of its arguments.
def builderSummary(op: String, argVals: List[Set[AbsVal]]): TopList = op match
  case "cons" => TopList(argVals(0).flatMap(elementKinds) ++ argVals(1).flatMap(tailKinds))
  case _ => TopList(argVals.flatten.flatMap(elementKinds).toSet)
