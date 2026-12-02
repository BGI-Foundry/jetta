; `collapse` is declared `(-> Atom Atom)` yet evaluates its argument: a term a `let` binds is
; reduced there, so `(collapse $x)` is `(3)`. Measured on metta-repl 0.2.10.

!(assertEqualToResult (let $x (cons-atom + (1 2)) (collapse $x)) ((3)))
