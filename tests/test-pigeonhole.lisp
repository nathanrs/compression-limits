(in-package "ACL2")
(include-book "../books/pigeonhole")

; Test that pigeonhole can use counting
(assert-event
  (< (count-programs-shorter 20)
     (count-strings 20)))

; Test specific compression bounds
(assert-event
  (< (count-programs-shorter 10)
     (count-strings 20)))

; Test fraction: 2^(n-c) / 2^n = 1/2^c
(assert-event
  (equal (/ (expt 2 15) (expt 2 20))
         (/ 1 (expt 2 5))))

; Test that programs shorter than n-c < strings of length n
(assert-event
  (< (count-programs-shorter 15)
     (count-strings 20)))
