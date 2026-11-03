; A term a `let` binds is reduced as the argument of a function VALUE applied through a variable:
; `($g $x)` with `$g` = `foo` is `(foo 3)`, so 3. Measured on metta-repl 0.2.10.

(= (foo $y) $y)

!(assertEqualToResult (let $x (cons-atom + (1 2)) (let $g foo ($g $x))) (3))
