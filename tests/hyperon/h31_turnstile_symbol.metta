; `|-` (PLN's inference turnstile) is an ordinary symbol and can head a rule. Measured on metta-repl 0.2.10.

(= (|- $a) (proved $a))
!(assertEqualToResult (|- x) ((proved x)))
!(assertEqualToResult (|| a) ((|| a)))
