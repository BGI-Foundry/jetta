; An ordering comparison between an integer and a float compares their values, and NaN compares
; false under every ordering. Measured on metta-repl 0.2.10.

!(assertEqualToResult (> 1.5 1) (True))
!(assertEqualToResult (< 1 1.5) (True))
!(assertEqualToResult (>= 2 2.0) (True))
!(assertEqualToResult (<= (/ 1.0 2.0) 1) (True))
!(assertEqualToResult (> (/ 0.0 0.0) 1) (False))
!(assertEqualToResult (>= (/ 0.0 0.0) 1) (False))
!(assertEqualToResult (< (/ 0.0 0.0) 1) (False))
!(assertEqualToResult (<= (/ 0.0 0.0) 1) (False))
!(assertEqualToResult (> 1 (/ 0.0 0.0)) (False))
