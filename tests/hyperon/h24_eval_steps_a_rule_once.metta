; `eval` of an application of a rule-defined function is ONE rewrite: the arguments are substituted
; unevaluated, the rewritten body is not reduced, no matching rule keeps `(eval …)`, every matching
; rule answers, and a function returning such an `eval` answers that step as it stands.
; Measured on metta-repl 0.2.10.

(= (k 1) one)
(= (k 2) (k 1))
(= (h) 1)
(= (h) 2)
(= (w $x) (k $x))
(= (g $x) (* $x 3))
(: num (-> Number Number))
(= (num $x) $x)
(= (wv $x) (eval (k $x)))

!(assertEqualToResult (eval (k 2)) ((k 1)))
!(assertEqualToResult (eval (w 2)) ((k 2)))
!(assertEqualToResult (eval (g (h))) ((* (h) 3)))
!(assertEqualToResult (eval (h)) (1 2))
!(assertEqualToResult (eval (num a)) (a))
!(assertEqualToResult (collapse (eval (k 3))) (((eval (k 3)))))
!(assertEqualToResult (let $y 2 (eval (k $y))) ((k 1)))
!(assertEqualToResult (wv 2) ((k 1)))
!(assertEqualToResult (wv (h)) ((k 1) one))
