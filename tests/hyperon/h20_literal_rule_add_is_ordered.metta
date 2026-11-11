; A rule a top-level `add-atom` writes literally exists from that run on: a call before it is
; inert, one after it reduces, also through a function declared above, and `match` finds the rule
; exactly once. Compiled as a declaration when no earlier run reaches the head (`k`), reduced at
; run time otherwise (`h`). Measured on metta-repl 0.2.10.

(= (callh $y) (h $y))
!(assertEqualToResult (h 1) ((h 1)))
!(assertEqualToResult (callh 1) ((h 1)))
!(add-atom &self (= (h $x) (+ $x 1)))
!(assertEqualToResult (h 1) (2))
!(assertEqualToResult (callh 1) (2))
!(assertEqualToResult (match &self (= (h $x) $b) $b) ((+ $x 1)))

!(add-atom &self (= (k $x) (* $x 2)))
!(assertEqualToResult (k 3) (6))
!(assertEqualToResult (collapse (match &self (= (k $x) $b) $b)) (((* $x 2))))

