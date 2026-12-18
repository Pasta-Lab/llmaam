package llmaam.frontend.anf

import llmaam.frontend.scm as S
import llmaam.frontend.scm.SchemeParser

// List procedures written in Scheme and analyzed like the program; nested ifs, since cond's else would add (void).
val library: List[(String, S.Expr)] = SchemeParser("""
  (define (reverse l)
    (let loop ((l l) (acc '()))
      (if (null? l) acc (loop (cdr l) (cons (car l) acc)))))
  (define (memq x l) (if (null? l) #f (if (eq? x (car l)) l (memq x (cdr l)))))
  (define (member x l) (if (null? l) #f (if (equal? x (car l)) l (member x (cdr l)))))
  (define (assv x l) (if (null? l) #f (if (eqv? x (car (car l))) (car l) (assv x (cdr l)))))
  ; map and for-each take one or two lists, as the benchmarks do; more need apply
  (define (map f l . ls)
    (if (null? ls)
        (let loop ((l l)) (if (null? l) '() (cons (f (car l)) (loop (cdr l)))))
        (if (null? (cdr ls))
            (let loop ((l l) (m (car ls)))
              (if (null? l) '() (cons (f (car l) (car m)) (loop (cdr l) (cdr m)))))
            (error "map: more than two lists"))))
  (define (for-each f l . ls)
    (if (null? ls)
        (let loop ((l l)) (if (null? l) (void) (begin (f (car l)) (loop (cdr l)))))
        (if (null? (cdr ls))
            (let loop ((l l) (m (car ls)))
              (if (null? l) (void) (begin (f (car l) (car m)) (loop (cdr l) (cdr m)))))
            (error "for-each: more than two lists"))))
""").get match
  case S.Begin(definitions) => definitions.map { case S.Define(x, e) => x -> e }
