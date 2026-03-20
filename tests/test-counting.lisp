(in-package "ACL2")
(include-book "../books/counting")

; Test count-strings
(assert-event (equal (count-strings 0) 1))
(assert-event (equal (count-strings 1) 2))
(assert-event (equal (count-strings 5) 32))
(assert-event (equal (count-strings 10) 1024))

; Test count-programs-shorter
(assert-event (equal (count-programs-shorter 0) 0))
(assert-event (equal (count-programs-shorter 1) 1))
(assert-event (equal (count-programs-shorter 5) 31))
(assert-event (equal (count-programs-shorter 10) 1023))

; Test formula: for any n, count-programs-shorter(n) = 2^n - 1
(assert-event (equal (count-programs-shorter 7)
                     (- (expt 2 7) 1)))

(assert-event (equal (count-programs-shorter 20)
                     (- (expt 2 20) 1)))
