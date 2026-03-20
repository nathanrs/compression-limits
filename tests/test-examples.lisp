(in-package "ACL2")
(include-book "../books/examples")

; Test ilog2
(assert-event (equal (ilog2 1) 0))
(assert-event (equal (ilog2 2) 1))
(assert-event (equal (ilog2 3) 1))
(assert-event (equal (ilog2 4) 2))
(assert-event (equal (ilog2 7) 2))
(assert-event (equal (ilog2 8) 3))
(assert-event (equal (ilog2 1000) 9))
(assert-event (equal (ilog2 1024) 10))

; Test repeat-bit
(assert-event (equal (len (repeat-bit 0 100)) 100))
(assert-event (equal (repeat-bit 1 3) '(1 1 1)))

; Test alternating
(assert-event (equal (len (alternating 100)) 100))
(assert-event (equal (alternating 4) '(0 1 0 1)))
(assert-event (equal (alternating 5) '(0 1 0 1 0)))

; Test compression: description length < string length
(assert-event (< (+ 4 (ilog2 100)) 100))
(assert-event (< (+ 4 (ilog2 1000)) 1000))
