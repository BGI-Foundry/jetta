; A term a `let` binds is reduced where a builtin takes a VALUE: `sqrt-math` gets 4, not `(+ 1 3)`.
; Measured on metta-repl 0.2.10.

!(assertEqualToResult (let $x (cons-atom + (1 3)) (sqrt-math $x)) (2.0))
