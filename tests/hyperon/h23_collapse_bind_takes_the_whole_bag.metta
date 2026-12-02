; minimal MeTTa's `collapse-bind` takes the WHOLE result bag of its argument, as `(atom bindings)`
; pairs, and `superpose-bind` gives it back; a held `Atom` argument reaches it unevaluated, so `eval`
; of it inside the barrier collects every result. `type-cast` is built on it, and a term built at
; run time reduces user functions (`metta`, `map-atom`). Measured on metta-repl 0.2.10 (it answers the
; collapse-bind bag in reverse order, so results are compared as bags).

(: a A)
(: a B)
(: b C)
(= (f) 1)
(= (f) 2)
(= (g $x) (+ $x 1))

(: sb (-> Atom Atom))
(= (sb $a) (function (chain (collapse-bind (eval $a)) $c (chain (superpose-bind $c) $e (return $e)))))
(: cbsize (-> Atom Atom))
(= (cbsize $a) (function (chain (collapse-bind (eval $a)) $c (chain (eval (size-atom $c)) $n (return $n)))))

!(assertEqualToResult (sb (f)) (1 2))
!(assertEqualToResult (cbsize (f)) (2))
!(assertEqualToResult (cbsize (superpose ())) (0))
!(assertEqualToResult (type-cast a B &self) (a))
!(assertEqualToResult (type-cast a A &self) (a))
!(assertEqualToResult (type-cast b C &self) (b))
!(assertEqualToResult (collapse (type-cast a C &self)) (((Error a BadType))))
!(assertEqualToResult (let $t (cons-atom f ()) (metta $t %Undefined% &self)) (1 2))
!(assertEqualToResult (let $t (cons-atom g (5)) (metta $t %Undefined% &self)) (6))
!(assertEqualToResult (map-atom (1 2) $x (g $x)) ((2 3)))
!(assertEqualToResult (map-atom (1 2) $x (eval (+ $x 1))) ((2 3)))
!(assertEqualToResult (foldl-atom (1 2 3) 0 $a $b (eval (+ $a $b))) (6))
