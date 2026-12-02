; A parameter declared `Atom` takes the term, and the body reduces it where it needs the value:
; `(h (+ 1 2))` with `(* $a 1)` is 3. Measured on metta-repl 0.2.10.

(: h (-> Atom Number))
(= (h $a) (* $a 1))

!(assertEqualToResult (let $x (cons-atom + (1 2)) (h $x)) (3))
