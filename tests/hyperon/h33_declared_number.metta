; A parameter declared `Number` holds either kind of number, and arithmetic over it promotes as
; hyperon's Number does: integers stay integers (64-bit, `/` truncates), a float makes the result a
; float. An untyped symbol is accepted and the arithmetic stays inert. Measured on metta-repl 0.2.10.

(: inc (-> Number Number))
(= (inc $x) (+ $x 1))
(: add (-> Number Number Number))
(= (add $a $b) (+ $a $b))
(: half (-> Number Number))
(= (half $x) (/ $x 2))
(: sq (-> Number Number))
(= (sq $x) (* $x $x))
(: pos (-> Number Number))
(= (pos $x) (if (> $x 0) $x 0))
(: ratio (-> Number Number Number))
(= (ratio $a $b) (/ $a $b))

!(assertEqualToResult (inc 1) (2))
!(assertEqualToResult (inc 1.5) (2.5))
!(assertEqualToResult (add 0.4 1) (1.4))
!(assertEqualToResult (half 7) (3))
!(assertEqualToResult (half 7.0) (3.5))
!(assertEqualToResult (sq 100000) (10000000000))
!(assertEqualToResult (pos 2.5) (2.5))
!(assertEqualToResult (pos -3) (0))
!(assertEqualToResult (inc foo) ((+ foo 1)))
!(assertEqualToResult (collapse (ratio 1 0)) (((Error (/ 1 0) DivisionByZero))))
!(assertEqualToResult (> (ratio 1.0 0) 1000000000) (True))
