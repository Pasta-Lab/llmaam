package llmaam.aam

import scala.collection.mutable.{ListBuffer, HashMap}
import scala.annotation.tailrec
import scala.concurrent.duration.*
import llmaam.frontend.anf.{Expr, AExpr, CExpr, Let}
import java.util.concurrent.TimeoutException

import CExpr.*

// ANF operands are atomic. Only a pending let result needs a continuation frame.
enum Kont:
  case KHalt()
  case KLet(x: String, ρ: Env, body: Expr, k: KAddr)

import Kont.*

def kontName(k: Kont): String = k match
  case KHalt() => "Halt"
  case KLet(x, _, _, _) => s"KLet($x)"

type Lambda = AExpr.Lam | AExpr.RestLam

def arityMatches(lam: Lambda, n: Int): Boolean = lam match
  case AExpr.Lam(ps, _) => n == ps.size
  case AExpr.RestLam(ps, _, _) => n >= ps.size

// A finite, type-based abstract domain.
enum AbsVal:
  case Num()
  case Bool()
  case CharVal()
  case SymVal()
  case StrVal()
  case UnitVal()
  case NilVal()
  case PairVal(car: AbsVal, cdr: AbsVal) // at most pairBound pair nodes, see Lists.scala
  case TopList(kinds: Set[AbsVal])       // a larger pair structure, by the kinds of values in it
  case Prim(op: String)
  case Clo(lam: Lambda, ρ: Env)

  override def toString(): String = this match
    case Num() => "ℤ"
    case Bool() => "𝔹"
    case CharVal() => "Char"
    case SymVal() => "Symbol"
    case StrVal() => "String"
    case UnitVal() => "()"
    case NilVal() => "'()"
    case PairVal(a, d) => s"($a . $d)"
    case TopList(kinds) => s"List{${kinds.map(_.toString).toList.sorted.mkString(", ")}}"
    case Prim(op) => op
    case Clo(lam, ρ) => s"⟨$lam, $ρ⟩"

import AbsVal.*

val arithmetic = Set("+", "-", "*", "/", "%",
  "sub1", "abs", "min", "gcd", "modulo", "quotient", "remainder", "expt", "ceiling", "random",
  "sqrt", "log", "sin", "cos", "atan", "bitwise-and", "bitwise-not",
  "fl+", "fl-", "fl*", "fl/", "->fl", "flsqrt", "flsin", "flcos", "flatan",
  "make-rectangular", "make-polar", "real-part", "imag-part")
val relations = Set(">", "<", ">=", "<=", "==", "!=", "=", "fl<", "fl<=", "fl=", "fl>")
val logic = Set("&", "|", "and", "or", "!", "not")
val predicates = Set("zero?", "odd?", "even?", "negative?", "integer?", "number?",
  "string?", "char?", "symbol?", "boolean?", "procedure?")
val strings = Set("string-length", "string-ref", "string-append", "string<?", "symbol->string",
  "string->symbol", "number->string", "char->integer", "char-alphabetic?", "char-numeric?", "char=?")
val io = Set("error", "time", "newline", "write")
val cxrs = Set("caar", "cadr", "cdar", "cddr", "caadr", "caddr", "cdadr", "cdddr", "cadddr")
val lists = Set("cons", "car", "cdr", "null?", "pair?", "list?", "length", "append", "list->string") ++ cxrs
val primitives = arithmetic ++ relations ++ logic ++ predicates ++ strings ++ io ++ lists ++
  Set("display", "input", "list", "quote", "eq?", "eqv?", "equal?")

def evalPrimOp(op: String, vs: List[Set[AbsVal]], pairBound: Int): Set[AbsVal] = op match
  case "display" | "write" if vs.size == 1 => Set(UnitVal())
  case "newline" if vs.isEmpty => Set(UnitVal())
  case "input" if vs.isEmpty => Set(Num())
  // The program signals an error, so the call has no value.
  case "error" => Set()
  case "time" if vs.size == 1 => vs.head
  // pairs and lists, see Lists.scala
  case "list" => Set(mkList(vs.map(_.head), pairBound))
  case "cons" if vs.size == 2 => Set(cons(vs(0).head, vs(1).head, pairBound))
  case "car" if vs.size == 1 => orUnknown(op, vs, carOf(vs.head.head))
  case "cdr" if vs.size == 1 => orUnknown(op, vs, cdrOf(vs.head.head))
  case c if cxrs(c) && vs.size == 1 => orUnknown(op, vs, cxrOf(c, vs.head.head))
  case "null?" | "pair?" | "list?" if vs.size == 1 => Set(Bool())
  case "length" if vs.size == 1 && listEnd(vs.head.head) != Some(false) => Set(Num())
  case "append" => orUnknown(op, vs, appendAll(vs.map(_.head), pairBound).toSet)
  case "list->string" if vs.size == 1 && allChars(vs.head.head) != Some(false) => Set(StrVal())
  case "quote" if vs.size == 1 => vs.head // FIXME
  case "eq?" | "eqv?" | "equal?" if vs.size == 2 => Set(Bool())
  case "not" | "!" if vs.size == 1 => Set(Bool())
  case "zero?" | "odd?" | "even?" | "negative?" if vs == List(Set(Num())) => Set(Bool())
  case "integer?" | "number?" | "string?" | "char?" | "symbol?" | "boolean?" | "procedure?" if vs.size == 1 =>
    Set(Bool())
  case "and" | "or" | "&" | "|" if vs.forall(_ == Set(Bool())) => Set(Bool())
  case "+" | "*" | "gcd" | "bitwise-and" | "fl+" | "fl*" if vs.forall(_ == Set(Num())) => Set(Num())
  case "-" | "/" | "min" | "fl-" | "fl/" if vs.nonEmpty && vs.forall(_ == Set(Num())) => Set(Num())
  case "%" | "modulo" | "quotient" | "remainder" | "expt" | "make-rectangular" | "make-polar"
      if vs.size == 2 && vs.forall(_ == Set(Num())) => Set(Num())
  case "log" | "atan" if (vs.size == 1 || vs.size == 2) && vs.forall(_ == Set(Num())) => Set(Num())
  case "sub1" | "abs" | "ceiling" | "random" | "sqrt" | "sin" | "cos" | "bitwise-not" |
       "->fl" | "flsqrt" | "flsin" | "flcos" | "flatan" | "real-part" | "imag-part" if vs == List(Set(Num())) => Set(Num())
  case "fl<" | "fl<=" | "fl=" | "fl>" if vs.nonEmpty && vs.forall(_ == Set(Num())) => Set(Bool())
  case o if relations(o) && vs.size >= 2 && vs.forall(_ == Set(Num())) => Set(Bool())
  case "string-length" if vs == List(Set(StrVal())) => Set(Num())
  case "string-ref" if vs == List(Set(StrVal()), Set(Num())) => Set(CharVal())
  case "string-append" if vs.forall(_ == Set(StrVal())) => Set(StrVal())
  case "string<?" if vs.nonEmpty && vs.forall(_ == Set(StrVal())) => Set(Bool())
  case "symbol->string" if vs == List(Set(SymVal())) => Set(StrVal())
  case "string->symbol" if vs == List(Set(StrVal())) => Set(SymVal())
  case "number->string" if (vs.size == 1 || vs.size == 2) && vs.forall(_ == Set(Num())) => Set(StrVal())
  case "char->integer" if vs == List(Set(CharVal())) => Set(Num())
  case "char-alphabetic?" | "char-numeric?" if vs == List(Set(CharVal())) => Set(Bool())
  case "char=?" if vs.nonEmpty && vs.forall(_ == Set(CharVal())) => Set(Bool())
  case _ => unknownPrimitive(op, vs)

def unknownPrimitive(op: String, vs: List[Set[AbsVal]]): Set[AbsVal] =
  println(s"Warning: unknown primitive operation ($op ${vs.map(_.toString).mkString(", ")})")
  Set()

// An empty result means the call is certainly illegal.
def orUnknown(op: String, vs: List[Set[AbsVal]], result: Set[AbsVal]): Set[AbsVal] =
  if result.isEmpty then unknownPrimitive(op, vs) else result

// `list`, or `cons` with two arguments, with more argument combinations than this builds one TopList.
val combinationLimit = 64

def tooManyCombinations(op: String, vss: List[Set[AbsVal]]): Boolean =
  val count = vss.foldLeft(1L)((n, vs) => math.min(n * vs.size, combinationLimit + 1))
  (op == "list" || (op == "cons" && vss.size == 2)) && count > combinationLimit

// All ways to pick one value for each argument.
def combinations(vss: List[Set[AbsVal]]): Set[List[AbsVal]] = vss match
  case Nil => Set(Nil)
  case vs :: rest =>
    val suffixes = combinations(rest)
    for v <- vs; suffix <- suffixes yield v :: suffix

case class BAddr(x: String, instrumentation: List[Any] = List())
case class KAddr(instrumentation: List[Any] = List())

type Env = Map[String, BAddr]
type BStore = Map[BAddr, Set[AbsVal]]
type KStore = Map[KAddr, Set[Kont]]
type Time = List[Expr | CExpr]

enum State:
  case EState(e: Expr, ρ: Env, σᵥ: BStore, σₖ: KStore, k: Kont, t: Time)
  case VState(v: AbsVal, ρ: Env, σᵥ: BStore, σₖ: KStore, k: Kont, t: Time)
  case ErrState()

import State.*

abstract class Analyzer:
  type Label = String

  def tick(s: State): Time
  def allocBind(s: State, x: String, t: Time): BAddr
  // The target is the callee body or selected branch, with its environment/store.
  def allocKont(s: State, e1: Expr, ρ1: Env, σᵥ1: BStore, t: Time): KAddr

  val transitions: ListBuffer[(State, Label, Set[State])] = ListBuffer()

  def isAtomic(e: Expr): Boolean = e.isInstanceOf[AExpr]

  def isDone(s: State): Boolean = s match
    case VState(_, _, _, _, KHalt(), _) | ErrState() => true
    case _ => false

  def evalAtom(a: AExpr, ρ: Env, σᵥ: BStore): Set[AbsVal] = a match
    case AExpr.IntLit(_) | AExpr.FloatLit(_) | AExpr.ComplexLit(_, _) => Set(Num())
    case AExpr.BoolLit(_) => Set(Bool())
    case AExpr.CharLit(_) => Set(CharVal())
    case AExpr.StrLit(_) => Set(StrVal())
    case AExpr.Sym(_) => Set(SymVal())
    case AExpr.Void() => Set(UnitVal())
    case lam: AExpr.Lam => Set(Clo(lam, ρ))
    case lam: AExpr.RestLam => Set(Clo(lam, ρ))
    case AExpr.Var(x) => ρ.get(x) match
      case Some(addr) => σᵥ(addr)
      case None if primitives(x) => Set(Prim(x))
      case None =>
        println(s"Warning: unbound variable $x")
        Set()

  def step(s: State): (Label, Set[State]) = s match
    case VState(v, _, σᵥ, σₖ, KLet(x, ρ, body, kaddr), t) =>
      val addr = allocBind(s, x, t)
      val ρ1 = ρ + (x -> addr)
      val σᵥ1 = σᵥ ⊔ Map(addr -> Set(v))
      ("let-body", σₖ(kaddr).map { k =>
        EState(body, ρ1, σᵥ1, σₖ, k, t)
      })
    case VState(_, _, _, _, KHalt(), _) => ("halt", Set.empty)
    case ErrState() => ("error", Set.empty)
    case EState(a: AExpr, ρ, σᵥ, σₖ, k, _) =>
      val t1 = tick(s)
      val vs = evalAtom(a, ρ, σᵥ)
      if vs.isEmpty then ("var-unbound", Set(ErrState()))
      else ("atom-eval", vs.map(v => VState(v, ρ, σᵥ, σₖ, k, t1)))
    case EState(Let(x, Value(a), body), ρ, σᵥ, σₖ, k, _) =>
      val t1 = tick(s)
      val vs = evalAtom(a, ρ, σᵥ)
      if vs.isEmpty then ("var-unbound", Set(ErrState()))
      else ("let-value", vs.map { v =>
            val addr = allocBind(s, x, t1)
            val ρ1 = ρ + (x -> addr)
            val σᵥ1 = σᵥ ⊔ Map(addr -> Set(v))
            EState(body, ρ1, σᵥ1, σₖ, k, t1)
          })
    case EState(Let(x, App(fun, args), body), ρ, σᵥ, σₖ, k, _) =>
      val t1 = tick(s)
      val funVals = evalAtom(fun, ρ, σᵥ)
      val argVals = args.map(evalAtom(_, ρ, σᵥ))
      if (funVals.isEmpty || argVals.exists(_.isEmpty))
        return ("var-unbound", Set(ErrState()))
      val succs = funVals.flatMap:
        case Prim(op) =>
          // apply the primitive to each combination of argument values separately
          val results =
            if tooManyCombinations(op, argVals) then Set(Set(builderSummary(op, argVals)))
            else combinations(argVals).map(vs => evalPrimOp(op, vs.map(v => Set(v)), pairBound))
          val values = results.flatten
          val errors: Set[State] = if results.exists(_.isEmpty) then Set(ErrState()) else Set()
          if values.isEmpty then errors
          else
            val addr = allocBind(s, x, t1)
            val ρ1 = ρ + (x -> addr)
            errors ++ values.map { v =>
              val σᵥ1 = σᵥ ⊔ Map(addr -> Set(v))
              EState(body, ρ1, σᵥ1, σₖ, k, t1)
            }
        case Clo(lam, _) if !arityMatches(lam, args.size) => Set(ErrState())
        case Clo(lam, ρf) =>
          val (params, rest, target) = lam match
            case AExpr.Lam(ps, e) => (ps, None, e)
            case AExpr.RestLam(ps, r, e) => (ps, Some(r), e)
          val bindings = params.zip(argVals) ++ rest.toList.map(_ -> restList(argVals.drop(params.size)))
          val (ρ1, σᵥ1) = bindings.foldLeft((ρf, σᵥ)):
            case ((ρ1, σᵥ1), (x, vs)) =>
              val addr = allocBind(s, x, t1)
              val ρ2 = ρ1 + (x -> addr)
              val σᵥ2 = σᵥ1 ⊔ Map(addr -> vs)
              (ρ2, σᵥ2)
          val kaddr = allocKont(s, target, ρ1, σᵥ1, t1)
          val σₖ1 = σₖ ⊔ Map(kaddr -> Set(k))
          Set(EState(target, ρ1, σᵥ1, σₖ1, KLet(x, ρ, body, kaddr), t1))
        case _ => Set(ErrState())
      ("app", if succs.isEmpty then Set(ErrState()) else succs)
    case EState(Let(x, If(cnd, thn, els), body), ρ, σᵥ, σₖ, k, _) =>
      val t1 = tick(s)
      val cndVal = evalAtom(cnd, ρ, σᵥ)
      if (cndVal.isEmpty) return ("var-unbound", Set(ErrState()))
      val branches = cndVal.flatMap:
        case Bool() => Set(thn, els)
        case _ => Set(thn)
      ("if-branch", branches.map: br =>
        val kaddr = allocKont(s, br, ρ, σᵥ, t1)
        val σₖ1 = σₖ ⊔ Map(kaddr -> Set(k))
        EState(br, ρ, σᵥ, σₖ1, KLet(x, ρ, body, kaddr), t1)
      )
    case EState(Let(x, SetVar(y, ae), body), ρ, σᵥ, σₖ, k, _) =>
      val t1 = tick(s)
      val vs = evalAtom(ae, ρ, σᵥ)
      if (vs.isEmpty || !ρ.contains(y))
        return ("var-unbound", Set(ErrState()))
      val α = allocBind(s, x, t1) // x is bound to the void result of set!
      val ρ1 = ρ + (x -> α)
      val σᵥ1 = σᵥ ⊔ Map(ρ(y) -> vs) ⊔ Map(α -> Set(UnitVal()))
      ("set", Set(EState(body, ρ1, σᵥ1, σₖ, k, t1)))

  val deadline: Deadline = 120.minutes.fromNow

  // pair structures with more pair nodes than this become TopLists
  val pairBound: Int = 2

  def restList(extra: List[Set[AbsVal]]): Set[AbsVal] =
    if tooManyCombinations("list", extra) then Set(builderSummary("list", extra))
    else combinations(extra).map(mkList(_, pairBound))

  @tailrec final def drive(todo: List[State], seen: Set[State]): Set[State] = todo match
    case Nil => seen
    case s :: rest =>
      // println(s"Todo: ${todo.size}, Seen: ${seen.size}")
      if seen(s) then drive(rest, seen)
      else if isDone(s) then drive(rest, seen + s)
      else
        val (label, successors) = step(s)
        transitions.append((s, label, successors))
        if deadline.isOverdue then
          throw new TimeoutException(s" #States: ${seen.size}, #Edges: ${transitions.size}")
        else
          drive(successors.toList ++ rest, seen + s)

  def inject(e: Expr): State = EState(e, Map.empty, Map.empty, Map.empty, KHalt(), Nil)

  def run(e: Expr): Set[State] =
    transitions.clear()
    drive(List(inject(e)), Set.empty)

  def dumpGraph(filename: String, printNodeExpr: Boolean = true): Unit =
    import java.io.{File, PrintWriter}
    import java.nio.file.{Files, Paths, Path}
    import scala.sys.process._
    val path = Paths.get("result")
    if (!Files.exists(path)) Files.createDirectories(path)
    val file = new File("result/" + filename)
    val writer = new PrintWriter(file)
    var counter = 0
    val numbering = HashMap[State, Int]()
    def add(s: State): Unit =
      if !numbering.contains(s) then
        numbering(s) = counter
        counter += 1
    writer.println("digraph G {")
    writer.println("""  node [fontname = "Courier New"];""")
    writer.println("""  edge [fontname = "helvetica"];""")
    // print all transitions
    for ((s, lab, succs) <- transitions) {
      add(s)
      for (s2 <- succs) {
        add(s2)
        writer.println(s"""  ${numbering(s)} -> ${numbering(s2)} [label="${lab}"];""")
      }
    }
    // print node labels
    if (printNodeExpr) {
      for ((s, n) <- numbering)
        s match
          case EState(e, ρ, σᵥ, σₖ, k, t) =>
            writer.println(s"""  ${n} [label="${n}|EState(${e})"];""")
          case VState(v, ρ, σᵥ, σₖ, k, t) =>
            writer.println(s"""  ${n} [label="${n}|VState(${v}, ${kontName(k)})"];""")
          case ErrState() =>
            writer.println(s"""  ${n} [label="${n}|ErrState()"];""")
    }
    writer.println("}")
    writer.close()
    val command = s"dot -Tpdf result/${filename} -o result/${filename.replace(".dot", ".pdf")}"
    println("Executing command: " + command)
    command.!

trait PairBound(override val pairBound: Int):
  self: Analyzer =>

trait Timeout(override val deadline: Deadline):
  self: Analyzer =>