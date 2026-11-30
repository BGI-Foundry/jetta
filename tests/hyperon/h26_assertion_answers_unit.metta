; An assertion that holds answers the unit atom `()`, a value like any other. Measured on metta-repl 0.2.10.

!(assertEqualToResult (assertEqual 2 2) (()))
!(assertEqualToResult (let $x (assertEqual 2 2) ($x $x)) ((() ())))
!(assertEqualToResult (collapse (assertEqualToResult 2 (2))) ((())))
