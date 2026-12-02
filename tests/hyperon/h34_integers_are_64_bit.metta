; hyperon's integers are 64-bit: a literal, untyped arithmetic and a fact all hold an i64, so a
; product past 2^31 is exact and one past 2^63 wraps. `/` over two integers truncates and `%`
; takes the dividend's sign. Measured on metta-repl 0.2.10.

(= (sq $x) (* $x $x))
(= (pow2 $n) (if (== $n 0) 1 (* 2 (pow2 (- $n 1)))))
(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))
(= (half $x) (/ $x 2))
(val 5000000000)

!(assertEqualToResult (* 100000 100000) (10000000000))
!(assertEqualToResult (sq 100000) (10000000000))
!(assertEqualToResult (pow2 40) (1099511627776))
!(assertEqualToResult (fib 20) (6765))
!(assertEqualToResult (+ 5000000000 1) (5000000001))
!(assertEqualToResult (match &self (val $x) (+ $x 1)) (5000000001))
!(assertEqualToResult (* 9223372036854775807 2) (-2))
!(assertEqualToResult (/ 7 2) (3))
!(assertEqualToResult (/ -7 2) (-3))
!(assertEqualToResult (% -7 2) (-1))
!(assertEqualToResult (half 7) (3))
!(assertEqualToResult (/ 7.0 2) (3.5))
!(assertEqualToResult (> (sq 100000) 2147483647) (True))
