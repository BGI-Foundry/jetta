; A clause destructuring its argument beside a clause with a literal for it, or with a function call
; written as the pattern: the pattern is data, matched against the evaluated argument, and the
; literal does not make the parameter a number. Measured on metta-repl 0.2.10.

(= (h $x) (S $x))
(= (f (S $x)) $x)
(= (f 0) zero)
(= (g $x) (+ $x 1))
(= (k (g $x)) $x)
(= (k 0) zero)
(: n (-> Number Number))
(= (n $x) (* $x 2))
(: k2 (-> Number Atom))
(= (k2 (n $x)) $x)

!(assertEqualToResult (f (S 3)) (3))
!(assertEqualToResult (f 0) (zero))
!(assertEqualToResult (f (h 4)) (4))
!(assertEqualToResult (k (g 3)) ((k 4)))
!(assertEqualToResult (k 0) (zero))
!(assertEqualToResult (k2 (n 3)) ((k2 6)))
