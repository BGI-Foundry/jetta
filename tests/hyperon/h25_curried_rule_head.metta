; A rule whose left side applies an application, `(= ((adder $x) $y) …)`, answers a curried call
; wherever it stands: at top level, as an argument, inside an assertion. Measured on metta-repl 0.2.10.

(: adder (-> Number (-> Number Number)))
(= ((adder $x) $y) (+ $x $y))

!(assertEqualToResult ((adder 1) 2) (3))
!(assertEqual ((adder 1) 1) 2)
!(assertEqualToResult (+ 10 ((adder 1) 2)) (13))
!(assertEqualToResult ((adder 2) (superpose (1 2))) (3 4))
!(assertEqualToResult (adder 1) ((adder 1)))
