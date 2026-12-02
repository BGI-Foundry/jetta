; Where the callee takes the TERM, a term a `let` binds stays one: `cons-atom`'s `Atom` head and a
; user `Atom` parameter answered through `quote`. Measured on metta-repl 0.2.10.

(: k (-> Atom Atom))
(= (k $a) (quote $a))

!(assertEqualToResult (let $x (cons-atom + (1 2)) (cons-atom $x ())) (((+ 1 2))))
!(assertEqualToResult (let $x (cons-atom + (1 2)) (k $x)) ((quote (+ 1 2))))
