; A rule body may build a rule or a type declaration: `(= …)` and `(: …)` there are terms, and the
; body answers them as written; `add-atom` stores its argument unevaluated. Measured on metta-repl 0.2.10.

(= (mk $x) (= (q $x) done))
(= (ty $x) (: $x Number))

!(assertEqualToResult (mk 1) ((= (q 1) done)))
!(assertEqualToResult (ty a) ((: a Number)))
!(add-atom &self (mk 2))
!(assertEqualToResult (q 2) ((q 2)))
