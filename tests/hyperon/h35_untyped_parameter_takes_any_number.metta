; An untyped parameter takes whatever number its callers pass: the body says only "a number", so
; `(inc 1)` and `(inc 1.5)` are both exact, and a float reached through a match is not cut down to
; an integer. Measured on metta-repl 0.2.10.

(= (inc $x) (+ $x 1))
(= (p $a $b) (+ $a $b))
(= (sq $x) (* $x $x))
(= (half $x) (/ $x 2))
(= (twice $x) (+ $x $x))
(val 3.5)

!(assertEqualToResult (inc 1) (2))
!(assertEqualToResult (inc 1.5) (2.5))
!(assertEqualToResult (p 1.5 2) (3.5))
!(assertEqualToResult (match &self (val $x) (sq $x)) (12.25))
!(assertEqualToResult (half 7) (3))
!(assertEqualToResult (half 7.0) (3.5))
!(assertEqualToResult (twice 2.25) (4.5))
