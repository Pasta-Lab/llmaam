package llmaam.aam

import munit.FunSuite
import llmaam.frontend.anf.{Expr, AExpr as A, CExpr as C, Let, toANF}
import llmaam.frontend.scm.SchemeParser
import State.*
import AbsVal.*
import Kont.*

// AI-generated tests

class TestMicroBenchmarks extends FunSuite:
  private def program(source: String): Expr =
    SchemeParser(source).getOrElse(fail(s"Could not parse $source")).toANF

  private def analyzer(): Analyzer = new Analyzer with ZeroCFA with P4FContAlloc

  private def answers(states: Set[State]): Set[AbsVal] = states.collect {
    case VState(value, _, _, _, KHalt(), _) => value
  }

  private def check(source: String, expected: Set[AbsVal]): Unit =
    val states = analyzer().run(program(source))
    assertEquals(answers(states), expected, source)
    assert(!states.contains(ErrState()), source)

  // A list answer is a pair in the store, so its elements are read from the halting state.
  private def checkList(source: String, expected: List[Set[AbsVal]]): Unit =
    def elements(v: AbsVal, σᵥ: BStore): List[Set[AbsVal]] = v match
      case PairVal(site) => σᵥ(carAddr(site)) :: σᵥ(cdrAddr(site)).toList.flatMap(elements(_, σᵥ))
      case _ => Nil
    val states = analyzer().run(program(source))
    val lists = states.toList.collect { case VState(v, _, σᵥ, _, KHalt(), _) => elements(v, σᵥ) }
    assertEquals(lists, List(expected), source)
    assert(!states.contains(ErrState()), source)

  private def checkError(source: String): Unit =
    val states = analyzer().run(program(source))
    assert(states.contains(ErrState()), source)
    assertEquals(answers(states), Set.empty[AbsVal], source)

  // An application that may be legal or not keeps its answers and also fails.
  private def checkMayFail(source: String, expected: Set[AbsVal]): Unit =
    val states = analyzer().run(program(source))
    assertEquals(answers(states), expected, source)
    assert(states.contains(ErrState()), source)

  test("terminal atoms are evaluated, including unbound variables"):
    check("1", Set(Num()))
    check("1.5", Set(Num()))
    check("#t", Set(Bool()))
    check("#\\a", Set(CharVal()))
    check("'symbol", Set(SymVal()))
    check("(void)", Set(UnitVal()))
    check("(begin)", Set(UnitVal()))
    check("+", Set(Prim("+")))
    checkError("unbound")

  test("applications preserve zero, multiple and rest parameters"):
    check("((lambda () 7))", Set(Num()))
    check("((lambda (x y) y) 1 #t)", Set(Bool()))
    check("((lambda (x y z) (+ x y z)) 1 2 3)", Set(Num()))
    check("((lambda args args))", Set(NilVal()))
    checkList("((lambda (x . rest) rest) 1 2 #t)", List(Set(Num()), Set(Bool())))
    check("((lambda (x . rest) x) 1 #t)", Set(Num()))
    checkError("((lambda (x) x))")
    checkError("((lambda () 1) 2)")
    checkError("((lambda (x y . rest) x) 1)")
    checkError("(1 2)")

  test("primitives are first-class and lexical bindings shadow their names"):
    check("(let ((f +)) (f 1 2 3))", Set(Num()))
    check("((lambda (f) (f 1 2)) +)", Set(Num()))
    check("(let ((+ (lambda (x y) #t))) (+ 1 2))", Set(Bool()))
    checkList("(list 1 #t)", List(Set(Num()), Set(Bool())))
    check("(list)", Set(NilVal()))
    check("(input)", Set(Num()))
    check("(+)", Set(Num()))
    check("(*)", Set(Num()))
    check("(- 1)", Set(Num()))
    check("(eqv? 'a 'b)", Set(Bool()))
    check("(not 1)", Set(Bool()))
    checkError("(+ 1 #t)")
    checkError("(-)")
    checkError("(let ((+ 1)) (+ 2 3))")
    checkError("(missing 1)")

  test("application explores all abstract operand combinations, including errors"):
    val machine = analyzer()
    val x = BAddr("x")
    val expr = Let("r", C.App(A.Var("+"), List(A.Var("x"), A.IntLit(1))), A.Var("r"))
    val initial = EState(expr, Map("x" -> x), Map(x -> Set(Num(), Bool())), Map.empty, KHalt(), Nil)
    val states = machine.drive(List(initial), Set.empty)
    assertEquals(answers(states), Set[AbsVal](Num()))
    assert(states.contains(ErrState()))

  test("conditionals evaluate branches under a let continuation and use Scheme truthiness"):
    check("(if (= 1 2) 1 #t)", Set(Num(), Bool()))
    check("(if 0 1 (missing))", Set(Num()))
    check("(if 'a 1 (missing))", Set(Num()))
    check("(if (list) 1 (missing))", Set(Num()))
    check("(if (lambda () 1) 2 (missing))", Set(Num()))
    check("(+ (if (= 1 2) 3 4) 5)", Set(Num()))
    checkError("(if unknown 1 2)")

  test("closures share store locations and assignments use weak updates"):
    check("(let ((x 1)) (set! x #t) x)", Set(Num(), Bool()))
    check("(let ((x 1)) (set! x 2))", Set(UnitVal()))
    check("""(let ((x 1))
      (let ((read (lambda () x))) (set! x #t) (read)))""", Set(Num(), Bool()))
    checkError("(set! missing 1)")
    checkError("(let ((x 1)) (set! x missing))")

  test("recursive definitions and letrec remain analyzable"):
    val sources = List(
      "(define (f) (g)) (define (g) 1) (f)",
      "(letrec ((f (lambda () (g))) (g (lambda () 1))) (f))",
      "(let loop ((n 2)) (if (= n 0) 1 (loop (- n 1))))"
    )
    sources.foreach { source =>
      val states = analyzer().run(program(source))
      assertEquals(answers(states), Set[AbsVal](Num()), source)
      // Weak updates may retain the Void placeholders alongside initialized closures.
    }

  test("returning from a call restores the caller environment"):
    check("(let ((x 1)) ((lambda (x) x) #t) x)", Set(Num()))
    check("(let ((x 1)) (let ((f (lambda () x))) (let ((x #t)) (f))))", Set(Num()))
    check("(let ((x 1)) (let ((x #t) (y x)) y))", Set(Num()))
    check("(((lambda (x) (lambda () x)) 1))", Set(Num()))

  test("continuation allocation receives the callee environment and parameter store"):
    val calls = scala.collection.mutable.ListBuffer.empty[(Expr, Env, BStore)]
    val machine = new Analyzer with ZeroCFA:
      def allocKont(s: State, target: Expr, env: Env, store: BStore, t: Time): KAddr =
        calls.append((target, env, store))
        KAddr(List(target, env))
    val target = A.Var("arg")
    val expr = Let("result", C.App(A.Lam(List("arg"), target), List(A.IntLit(1))), A.Var("result"))
    assertEquals(answers(machine.run(expr)), Set[AbsVal](Num()))
    assertEquals(calls.toList, List((target, Map("arg" -> BAddr("arg")), Map(BAddr("arg") -> Set[AbsVal](Num())))))

  test("k-CFA records nonprimitive applications and skips primitive calls"):
    val machine = new Analyzer with KCFA(1) with P4FContAlloc
    val app = C.App(A.Lam(List("x"), A.Var("x")), List(A.IntLit(1)))
    val expr = Let("result", app, A.Var("result"))
    assertEquals(machine.tick(machine.inject(expr)), List(app))
    val history: Time = List(app)
    val primitive = program("(+ 1 2)")
    assertEquals(machine.tick(machine.inject(primitive)), Nil)
    val primitiveState = EState(primitive, Map.empty, Map.empty, Map.empty, KHalt(), history)
    assertEquals(machine.tick(primitiveState), history)
    val value = VState(Num(), Map.empty, Map.empty, Map.empty, KHalt(), history)
    assertEquals(machine.tick(value), history)
    assertEquals(machine.tick(machine.inject(A.IntLit(1))), Nil)

  test("allocation strategies all run the ANF higher-order example"):
    val expr = program("(let* ((id (lambda (x) x)) (call (lambda (y) (id y)))) (call 1))")
    val machines = List(
      new Analyzer with ZeroCFA with SrcContAlloc,
      new Analyzer with KCFA(1) with TgtContAlloc,
      new Analyzer with KCFA(1) with SrcTgtContAlloc,
      new Analyzer with KCFA(1) with P4FContAlloc,
      new Analyzer with ZeroCFA with AACContAlloc
    )
    machines.foreach { machine =>
      val states = machine.run(expr)
      assertEquals(answers(states), Set[AbsVal](Num()))
      assert(!states.contains(ErrState()))
    }

  // Without define: a top-level define makes ErrState reachable by itself. After a weak update, a field may hold
  // both the old and the new value in one store.
  test("list primitives may fail on a list that may be improper or hold a non-character"):
    val maybeImproper = "(let ((p (cons 1 (list)))) (set-cdr! p 5) p)"
    checkMayFail(s"(length $maybeImproper)", Set(Num()))
    checkMayFail(s"(vector-length (list->vector $maybeImproper))", Set(Num()))
    checkMayFail(s"(car (append $maybeImproper (list 2)))", Set(Num()))
    check(s"(car (append (list 1) $maybeImproper))", Set(Num()))
    check("(cdr (append (list 1) 5))", Set(Num()))
    checkMayFail("(let ((p (list #\\a))) (set-car! p 5) (list->string p))", Set(StrVal()))
    checkMayFail("(let ((p (list #\\a))) (set-cdr! p #\\b) (list->string p))", Set(StrVal()))
    // a cyclic list is not an error, and the walk over it ends
    check("(let ((p (list 1 2))) (set-cdr! (cdr p) p) (length p))", Set(Num()))

  test("a vector length or index is certainly illegal, may be illegal, or is certainly in range"):
    checkMayFail("(vector-length (make-vector (input) 0))", Set(Num()))
    checkError("(make-vector -1 0)")
    checkError("(make-vector 2.0 0)")
    // a known length decides a literal index also above the vector bound, where all positions share one field
    check("(vector-ref (make-vector 20 #t) 19)", Set(Bool()))
    check("(vector-ref (vector 1 2 3 4 5 6 7 8 #t) 0)", Set(Num(), Bool()))
    checkError("(vector-ref (make-vector 20 #t) 20)")
    checkError("(vector-ref (list->vector (list 1 2)) -1)")
    checkError("(vector-ref (vector 1 2) 1.0)")
    checkMayFail("(vector-ref (list->vector (list 1 2)) 1)", Set(Num()))
    checkMayFail("(vector-ref (vector 1 #t) (input))", Set(Num(), Bool()))

  // ErrState is reachable anyway (letrec placeholders, unknown booleans from null?), so only answers are checked.
  test("list library procedures are defined around a program that uses them without defining them"):
    def answersOf(source: String): Set[AbsVal] = answers(analyzer().run(program(source)))
    assertEquals(answersOf("(car (reverse (list 1 #t)))"), Set[AbsVal](Num(), Bool()))
    assertEquals(answersOf("(car (map (lambda (x) (+ x 1)) (list 1)))"), Set[AbsVal](Num()))
    assertEquals(answersOf("(cdr (car (map cons (list 1) (list #t))))"), Set[AbsVal](Bool()))
    assertEquals(answersOf("(for-each (lambda (x) x) (list 1))"), Set[AbsVal](UnitVal()))
    assertEquals(answersOf("(for-each (lambda (x y) x) (list 1) (list 2))"), Set[AbsVal](UnitVal()))
    val twoLists = "(let ((acc (list))) (for-each (lambda (x y) (set! acc (cons y acc))) (list 1) (list #t)) (car acc))"
    assertEquals(answersOf(twoLists), Set[AbsVal](Bool()))
    // a search's recursive call also returns to the outer call (0CFA), so its answers are checked by containment
    assert(answersOf("(car (memq 'b (list 'a 'b)))")(SymVal()))
    assert(answersOf("(memq 'z (list 'a))")(Bool()))
    assert(Set[AbsVal](Num(), Bool()).subsetOf(answersOf("(car (member 1 (list #t 1)))")))
    assert(Set[AbsVal](Bool(), StrVal()).subsetOf(answersOf("(cdr (assv 2 (list (cons 1 #t) (cons 2 \"s\"))))")))
    // the program's own map shadows the library's, and the library's car is the primitive
    assertEquals(answersOf("(let ((map (lambda (f l) 5))) (map car (list)))"), Set[AbsVal](Num()))
    assert(answersOf("(let ((car (lambda (p) 0))) (cdr (assv 1 (list (cons 1 #t)))))")(Bool()))

  // An unsupported callee leaves its path unanalyzed (with a warning) instead of failing.
  test("apply spreads a list over primitive callees"):
    check("(apply + (list 1 2))", Set(Num()))
    check("(apply + 1 2 (list 3))", Set(Num()))
    check("(car (apply append (list (list 1) (list #t))))", Set(Num(), Bool()))
    // lists around the four-element bound
    check("(apply + (list 1 2 3))", Set(Num()))
    check("(apply + (list 1 2 3 4))", Set(Num()))
    check("(apply + (list 1 2 3 4 5))", Set(Num()))
    check("(apply + 1 (list 2 3 4 5))", Set(Num()))
    check("(car (apply append (list (list 1) (list 2) (list 3) (list #t))))", Set(Num(), Bool()))
    checkError("(apply cons (list 1 2 3 4))")
    assertEquals(answers(analyzer().run(program("(apply + (map (lambda (x) x) (list 1 2)))"))), Set[AbsVal](Num()))
    // a cyclic list is not an error
    check("(let ((l (list 1))) (set-cdr! l l) (apply + l))", Set(Num()))
    checkError("(apply + (cons 1 2))")
    checkError("(apply + 5)")
    checkError("(apply 5 (list 1))")
    val unsupported = analyzer().run(program("(apply (lambda (x) x) (list 1))"))
    assert(answers(unsupported).isEmpty && !unsupported.contains(ErrState()))

  // Every read returns any datum of the fixed input, or EOF; without an input, read is unsupported, not failing.
  test("read returns the kinds of the program's fixed input, or EOF"):
    def analyze(input: String, source: String): (Set[AbsVal], Boolean) =
      val states = (new Analyzer with ZeroCFA with P4FContAlloc with Input(Some(input))).run(program(source))
      (answers(states), states.contains(ErrState()))
    assertEquals(analyze("1 2", "(read)"), (Set[AbsVal](Num(), EofVal()), false))
    assertEquals(analyze("", "(read)"), (Set[AbsVal](EofVal()), false))
    assertEquals(analyze("; first\n#;(skipped) 1 ; last", "(read)"), (Set[AbsVal](Num(), EofVal()), false))
    val port = "(let ((p (open-input-file \"f\"))) (let ((d (read p))) (close-input-port p) d))"
    assertEquals(analyze("1", port), (Set[AbsVal](Num(), EofVal()), false))
    assertEquals(analyze("(1 #t) #(\"s\")", "(car (read))")._1, Set[AbsVal](Num(), Bool()))
    assertEquals(analyze("(1 #t) #(\"s\")", "(vector-ref (read) 0)")._1, Set[AbsVal](StrVal()))
    assertEquals(analyze("1", "(eof-object? (read))"), (Set[AbsVal](Bool()), false))
    assertEquals(analyze("1", "(read 5)"), (Set.empty[AbsVal], true))
    assertEquals(analyze("1", "(apply read (list))"), (Set.empty[AbsVal], false))
    val unsupported = analyzer().run(program("(read)"))
    assert(answers(unsupported).isEmpty && !unsupported.contains(ErrState()))
    // without an input, certain errors are still errors
    checkError("(read 5)")
    checkError("(read 1 2)")
