; `%` over a float operand is a float remainder, with the dividend's sign. Measured on metta-repl 0.2.10.

!(assertEqualToResult (% 7.5 2) (1.5))
!(assertEqualToResult (% 7 2.5) (2.0))
!(assertEqualToResult (% -7.5 2) (-1.5))
!(assertEqualToResult (% -7 2) (-1))
!(assertEqualToResult (+ 1 (% 7.5 2)) (2.5))
