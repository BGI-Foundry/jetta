; A rule body a `match` answers is evaluated as the reference evaluates any term: arguments first,
; then the head — `(f2 (g 1))` reaches `(f2 2)`, and a `superpose` in the body enumerates.
; Measured on metta-repl 0.2.10.

(= (color) (superpose (red yellow green)))
!(assertEqualToResult (match &self (= (color) $x) $x) (red yellow green))

(= (g 1) 2)
(= (f2 2) two)
(= (mk) (f2 (g 1)))
!(assertEqualToResult (match &self (= (mk) $b) $b) (two))

; An argument a variable-head call is handed as data is evaluated too.
(= (= $x $x) T)
!(assertEqualToResult (let $h = ($h (= $y $y) T)) (T))
