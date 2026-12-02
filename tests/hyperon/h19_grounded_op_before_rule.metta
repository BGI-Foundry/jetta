; A grounded operator over computable operands answers before any `=` rule for the same term,
; also where the term is produced mid-reduction by a rule body. Measured on metta-repl 0.2.10.

(= (+ 1 1) 3)
(= (< 5 2) True)
!(assertEqualToResult (+ 1 1) (2))
!(assertEqualToResult (< 5 2) (False))

; `(adder 1)` applied through a variable head reduces by the rule to `(+ 1 1)`: 2, not 3.
(= ((adder $k) $x) (+ $k $x))
!(assertEqualToResult (let $f (adder 1) ($f 1)) (2))
!(assertEqualToResult (let $f (adder 2) ($f 1)) (3))
