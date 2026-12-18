package llmaam.aam

import scala.annotation.tailrec
import llmaam.frontend.anf.AExpr
import llmaam.frontend.scm as S
import AbsVal.*

// Pairs and vectors are allocated by site and weakly updated.
// Heap fields use names or indices as address instrumentation,
// distinct from the expression-based instrumentation of allocators.

def carAddr(site: String): BAddr = BAddr(site, List("car"))
def cdrAddr(site: String): BAddr = BAddr(site, List("cdr"))
def slotAddr(site: String, i: Int): BAddr = BAddr(site, List(i))
def elementsAddr(site: String): BAddr = BAddr(site, List("*"))

private def fetch(σᵥ: BStore, addr: BAddr): Set[AbsVal] = σᵥ.getOrElse(addr, Set())

private def isPair(v: AbsVal): Boolean = v.isInstanceOf[PairVal]

def mkList(x: String, elems: List[Set[AbsVal]]): (AbsVal, BStore) =
  elems.zipWithIndex.foldRight((NilVal(): AbsVal, Map(): BStore)) { case ((vs, i), (rest, fields)) =>
    val site = s"$x.$i"
    (PairVal(site), fields ++ Map(carAddr(site) -> vs, cdrAddr(site) -> Set(rest)))
  }

// Follow cdr links through matching pairs, with cycle detection.
private def spine(vs: Set[AbsVal], σᵥ: BStore, through: String => Boolean = _ => true): Set[AbsVal] =
  @tailrec def walk(todo: List[AbsVal], seen: Set[AbsVal]): Set[AbsVal] = todo match
    case Nil => seen
    case v :: rest if seen(v) => walk(rest, seen)
    case (v @ PairVal(site)) :: rest if through(site) => walk(fetch(σᵥ, cdrAddr(site)).toList ++ rest, seen + v)
    case v :: rest => walk(rest, seen + v)
  walk(vs.toList, Set())

private def elementsOf(lists: Set[AbsVal], σᵥ: BStore): Set[AbsVal] =
  spine(lists, σᵥ).flatMap { case PairVal(site) => fetch(σᵥ, carAddr(site)); case _ => Set() }

private def maybeList(v: AbsVal, σᵥ: BStore): Boolean = spine(Set(v), σᵥ)(NilVal())

private def maybeCharList(v: AbsVal, σᵥ: BStore): Boolean =
  spine(Set(v), σᵥ, site => fetch(σᵥ, carAddr(site))(CharVal()))(NilVal())

// Whether a list in vs may end in a value other than '(). A cyclic list has no end.
private def maybeImproper(vs: Set[AbsVal], σᵥ: BStore): Boolean = spine(vs, σᵥ).exists(v => !isPair(v) && v != NilVal())

// Merge element fields when the length is unknown or exceeds the bound.
def vectorFields(site: String, size: Option[Int], vectorBound: Int): List[BAddr] = size match
  case Some(n) if n <= vectorBound => List.tabulate(n)(slotAddr(site, _))
  case _ => List(elementsAddr(site))

// Possible target fields; empty for a definitely invalid index.
def accessed(site: String, size: Option[Int], index: Option[Int], vectorBound: Int): List[BAddr] = (size, index) match
  case (_, Some(i)) if i < 0 || size.exists(i >= _) => Nil
  case (Some(n), Some(i)) if n <= vectorBound => List(slotAddr(site, i))
  case _ => vectorFields(site, size, vectorBound)

// Summarize the copied prefix with one pair, preserving the final tail.
private def append(x: String, vss: List[Set[AbsVal]], σᵥ: BStore): (Set[AbsVal], Boolean, BStore) =
  val lists = vss.init.map(_.filter(maybeList(_, σᵥ)))
  val failed = lists.zip(vss.init).exists(_.size != _.size)
  val pairs = spine(lists.flatten.toSet, σᵥ).collect { case PairVal(site) => site }
  val shared = if lists.forall(_(NilVal())) then vss.last else Set()
  if lists.exists(_.isEmpty) then (Set(), failed, Map())
  else if pairs.isEmpty then (shared, failed, Map())
  else
    // the copy has several pairs if two of l1 ... ln may be nonempty or one may have two pairs
    val several = lists.count(_.exists(isPair)) > 1 || pairs.exists(site => fetch(σᵥ, cdrAddr(site)).exists(isPair))
    val cdrs = if several then vss.last + PairVal(x) else vss.last
    val elems = pairs.flatMap(site => fetch(σᵥ, carAddr(site)))
    (shared + PairVal(x), failed, Map(carAddr(x) -> elems, cdrAddr(x) -> cdrs))

// Returns possible values, whether the application may fail, and heap writes.
def heapPrimitive(op: String, x: String, args: List[AExpr], vss: List[Set[AbsVal]], σᵥ: BStore, vectorBound: Int)
    : (Set[AbsVal], Boolean, BStore) =
  // f gives the values and written fields for one value of vs and is undefined for an illegal one.
  def each(vs: Set[AbsVal])(f: PartialFunction[AbsVal, (Set[AbsVal], BStore)]): (Set[AbsVal], Boolean, BStore) =
    val results = vs.toList.map(f.lift)
    val (values, written) = results.flatten.unzip
    (values.flatten.toSet, results.contains(None), written.foldLeft(Map(): BStore)(_ ⊔ _))
  // Vector lengths and indices must be exact nonnegative integers.
  def literal(i: Int): Option[Int] = args.lift(i).collect { case AExpr.IntLit(n) => n }
  def inexact(i: Int): Boolean = args.lift(i).exists {
    case AExpr.FloatLit(_) | AExpr.ComplexLit(_, _) => true
    case _ => false }
  val index = literal(1)
  def read(site: String, size: Option[Int]): Set[AbsVal] =
    accessed(site, size, index, vectorBound).flatMap(fetch(σᵥ, _)).toSet
  def indexed(result: (Set[AbsVal], Boolean, BStore)): (Set[AbsVal], Boolean, BStore) =
    val (values, failed, written) = result
    if vss(1)(Num()) && !inexact(1) then (values, failed || vss(1).exists(_ != Num()), written)
    else (Set(), true, Map())
  val result: (Set[AbsVal], Boolean, BStore) = (op, vss) match
    case ("cons", List(a, d)) => (Set(PairVal(x)), false, Map(carAddr(x) -> a, cdrAddr(x) -> d))
    case ("list", _) =>
      val (list, fields) = mkList(x, vss)
      (Set(list), false, fields)
    case (c, List(vs)) if c == "car" || c == "cdr" || cxrs(c) =>
      // The letters of c[ad]+r apply right to left.
      val (values, failed) = c.drop(1).dropRight(1).foldRight((vs, false)) { case (letter, (current, failed)) =>
        val next = current.flatMap {
          case PairVal(site) => fetch(σᵥ, if letter == 'a' then carAddr(site) else cdrAddr(site))
          case _ => Set()
        }
        (next, failed || !current.forall(isPair))
      }
      (values, failed, Map())
    case ("set-car!" | "set-cdr!", List(ps, v)) => each(ps) {
      case PairVal(site) => (Set(UnitVal()), Map((if op == "set-car!" then carAddr(site) else cdrAddr(site)) -> v)) }
    case ("length", List(ls)) => each(ls) { case l if maybeList(l, σᵥ) => (Set(Num()), Map()) }
    case ("list->string", List(ls)) => each(ls) { case l if maybeCharList(l, σᵥ) => (Set(StrVal()), Map()) }
    case ("append", Nil) => (Set(NilVal()), false, Map())
    case ("append", _) => append(x, vss, σᵥ)
    case ("vector", _) =>
      // element i goes where an access at index i reads
      val size = Some(vss.size)
      val fields = vss.zipWithIndex.map((vs, i) => accessed(x, size, Some(i), vectorBound).map(_ -> vs).toMap)
      (Set(VecVal(x, size)), false, fields.foldLeft(Map(): BStore)(_ ⊔ _))
    case ("make-vector", lengths :: fill) if fill.size <= 1 =>
      val size = literal(0)
      // the default fill is 0, as in Racket
      val elems = fill.headOption.getOrElse(Set(Num()))
      each(lengths) { case Num() if size.forall(_ >= 0) && !inexact(0) =>
        (Set(VecVal(x, size)), vectorFields(x, size, vectorBound).map(_ -> elems).toMap) }
    case ("vector-ref", List(vs, _)) => indexed(each(vs) {
      case VecVal(site, size) if read(site, size).nonEmpty => (read(site, size), Map()) })
    case ("vector-set!", List(vs, _, v)) => indexed(each(vs) {
      case VecVal(site, size) if read(site, size).nonEmpty =>
        (Set(UnitVal()), accessed(site, size, index, vectorBound).map(_ -> v).toMap) })
    case ("vector-length", List(vs)) => each(vs) { case VecVal(_, _) => (Set(Num()), Map()) }
    case ("list->vector", List(ls)) => each(ls) {
      case l if maybeList(l, σᵥ) => (Set(VecVal(x, None)), Map(elementsAddr(x) -> elementsOf(Set(l), σᵥ))) }
    case ("vector->list", List(vs)) => each(vs) {
      case VecVal(site, size) =>
        // one pair at site x stands for every pair of the copy
        val elems = vectorFields(site, size, vectorBound).flatMap(fetch(σᵥ, _)).toSet
        val empty: Set[AbsVal] = if size.forall(_ == 0) then Set(NilVal()) else Set()
        if elems.isEmpty then (empty, Map())
        else (empty + PairVal(x), Map(carAddr(x) -> elems, cdrAddr(x) -> Set(PairVal(x), NilVal()))) }
    case _ => (Set(), true, Map())
  // Additional errors that cannot be ruled out by the abstraction.
  val mayFail = (op, vss) match
    case ("length" | "list->vector", List(ls)) => maybeImproper(ls, σᵥ)
    case ("list->string", List(ls)) => maybeImproper(ls, σᵥ) || elementsOf(ls, σᵥ).exists(_ != CharVal())
    case ("append", lists :+ _) => lists.exists(maybeImproper(_, σᵥ))
    case ("make-vector", _) => literal(0).isEmpty
    case ("vector-ref" | "vector-set!", vs :: _) => vs.exists {
      case VecVal(_, Some(n)) => !index.exists(i => 0 <= i && i < n)
      case VecVal(_, None) => true
      case _ => false }
    case _ => false
  val (values, illegal, written) = result
  if illegal then unknownPrimitive(op, vss)
  (values, illegal || mayFail, written)

// Merge spread argument values and summarize lengths >= 4 with four arguments.
// Supported primitives have length-independent abstract semantics beyond arity 3.
def applyPrimitive(x: String, args: List[AExpr], vss: List[Set[AbsVal]], σᵥ: BStore, vectorBound: Int)
    : (Set[AbsVal], Boolean, BStore) = vss match
  case fs :: rest if rest.nonEmpty =>
    val (leading, l) = (rest.init, rest.last)
    val depths = List.iterate(l, 5)(_.flatMap { case PairVal(site) => fetch(σᵥ, cdrAddr(site)); case _ => Set() })
    val counts = (0 until 4).filter(depths(_)(NilVal())) ++
      Option.when(depths(4).exists(v => isPair(v) || v == NilVal()))(4)
    val elems = elementsOf(l, σᵥ)
    val calls = fs.toList.flatMap {
      case Prim(op) if !Set("list", "vector", "apply", "read")(op) => counts.map { n =>
        val argVals = leading ++ List.fill(n)(elems)
        if lists(op) || vectors(op) then heapPrimitive(op, x, args.slice(1, rest.size), argVals, σᵥ, vectorBound)
        else
          val results = combinations(argVals).map(vs => evalPrimOp(op, vs.map(Set(_))))
          (results.flatten, results.exists(_.isEmpty), Map(): BStore)
      }
      // unsupported: the path is dropped with a warning, the analysis being incomplete there, but not failed
      case f @ (Prim(_) | Clo(_, _)) =>
        val name = f match { case Prim(op) => op; case _ => "closure" }
        println(s"Warning: unsupported (apply $name ...): this path is not analyzed")
        Nil
      case _ => Nil
    }
    // certainly illegal: every path of l ends in a non-list within four elements, or f is no procedure
    val illegal = counts.isEmpty || fs.exists { case Prim(_) | Clo(_, _) => false; case _ => true }
    if illegal then unknownPrimitive("apply", vss)
    val failed = illegal || maybeImproper(l, σᵥ) || calls.exists(_._2)
    (calls.flatMap(_._1).toSet, failed, calls.map(_._3).foldLeft(Map(): BStore)(_ ⊔ _))
  case _ =>
    unknownPrimitive("apply", vss)
    (Set(), true, Map())

// (read) and (read port) return any datum of the program's fixed input, or EOF: read positions, file names and whether
// a port is open are ignored. The lists and vectors read at x are one pair and one vector at x, holding every element.
def readInput(x: String, vss: List[Set[AbsVal]], input: Option[List[S.Expr]]): (Set[AbsVal], Boolean, BStore) =
  // a datum is a quoted literal: (list d ...), (cons d d) for a dotted list, (vector d ...) or an atom
  def kind(d: S.Expr): AbsVal = d match
    case S.IntLit(_) | S.FloatLit(_) | S.ComplexLit(_, _) => Num()
    case S.StrLit(_) => StrVal()
    case S.CharLit(_) => CharVal()
    case S.BoolLit(_) => Bool()
    case S.SSym(_) => SymVal()
    case S.App(S.Var("list"), Nil) => NilVal()
    case S.App(S.Var("vector"), _) => VecVal(x, None)
    case S.App(S.Var("list" | "cons"), _) => PairVal(x)
  def fields(d: S.Expr): BStore = d match
    case S.App(S.Var("list"), ds) if ds.nonEmpty =>
      val cdrs: Set[AbsVal] = if ds.size > 1 then Set(PairVal(x), NilVal()) else Set(NilVal())
      ds.map(fields).foldLeft(Map(carAddr(x) -> ds.map(kind).toSet, cdrAddr(x) -> cdrs))(_ ⊔ _)
    case S.App(S.Var("cons"), List(a, d)) =>
      Map(carAddr(x) -> Set(kind(a)), cdrAddr(x) -> Set(kind(d))) ⊔ fields(a) ⊔ fields(d)
    case S.App(S.Var("vector"), ds) => ds.map(fields).foldLeft(Map(elementsAddr(x) -> ds.map(kind).toSet))(_ ⊔ _)
    case _ => Map()
  vss match
    case Nil | List(_) =>
      val illegal = vss.headOption.exists(_.exists(_ != PortVal()))
      if illegal then unknownPrimitive("read", vss)
      (input, vss.headOption.forall(_(PortVal()))) match
        case (Some(data), true) =>
          (data.map(kind).toSet + EofVal(), illegal, data.map(fields).foldLeft(Map(): BStore)(_ ⊔ _))
        case (None, true) =>
          println("Warning: unsupported (read) without an input: this path is not analyzed")
          (Set(), illegal, Map())
        case _ => (Set(), illegal, Map())
    case _ =>
      unknownPrimitive("read", vss)
      (Set(), true, Map())
