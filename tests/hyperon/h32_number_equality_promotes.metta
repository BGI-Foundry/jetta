; An integer and a float are one Number when their values agree: `==`, `match`, `unify` and the
; assertions compare by value after promotion, and a set operation keeps one of them. Measured on
; metta-repl 0.2.10.

(foo 3)
(bar 2.0)

!(assertEqualToResult (== 3 3.0) (True))
!(assertEqualToResult (== (+ 1 1) 2.0) (True))
!(assertEqualToResult (== 0.0 -0.0) (True))
!(assertEqualToResult (== (a 3) (a 3.0)) (True))
!(assertEqualToResult (match &self (foo 3.0) ok) (ok))
!(assertEqualToResult (match &self (bar 2) ok) (ok))
!(assertEqualToResult (unify (a 3) (a 3.0) yes no) (yes))
!(assertEqual 3 3.0)
!(assertEqualToResult (+ 1 1) (2.0))
!(assertEqualToResult (unique-atom (1 1.0 2)) ((1 2)))
