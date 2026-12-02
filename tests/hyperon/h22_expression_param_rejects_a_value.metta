; An `Expression` parameter takes a term, never a grounded value: a number, string or Bool there is
; `(Error <call> (BadArgType <pos> Expression <type>))`, an ordinary result `collapse` keeps. A call
; in that slot is the term it holds. Measured on metta-repl 0.2.10.
; Not here: an untyped parameter forwarding a value, `(= (forward $n) (next $n))`, errs on `(next 3)`
; too, but only at run time, where JeTTa ends the program with that error instead of keeping it as
; data (TypeChecks.expressionArgument; ExpressionParamTest).

(: next (-> Expression Number))
(= (next $e) (+ $e 1))
(: second (-> Number Expression Number))
(= (second $a $e) $a)

!(assertEqualToResult (collapse (next 3)) (((Error (next 3) (BadArgType 1 Expression Number)))))
!(assertEqualToResult (collapse (next True)) (((Error (next True) (BadArgType 1 Expression Bool)))))
!(assertEqualToResult (collapse (second 3 4)) (((Error (second 3 4) (BadArgType 2 Expression Number)))))
!(assertEqualToResult (next (+ 1 2)) (4))
