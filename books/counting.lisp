; ============================================================================
; counting.lisp
;
; Formalize counting functions for compression limits proof
;
; Main definitions:
; - count-strings: Count all n-bit binary strings (= 2^n)
; - count-programs-shorter: Count all binary strings length < n (= 2^n - 1)
;
; Main theorems:
; - count-programs-formula: Geometric sum equals 2^n - 1
; ============================================================================

(in-package "ACL2")

; ============================================================================
; Section 1: Basic Definitions
; ============================================================================

(defun count-strings (n)
  "Count all binary strings of length n"
  (declare (xargs :guard (natp n)))
  (expt 2 n))

(defun count-programs-shorter (n)
  "Count all binary strings of length < n
   Recursively sums: 2^0 + 2^1 + ... + 2^(n-1)"
  (declare (xargs :guard (natp n)))
  (if (zp n)
      0
    (+ (expt 2 (- n 1))
       (count-programs-shorter (- n 1)))))

; ============================================================================
; Section 2: Main Formula (Geometric Sum)
; ============================================================================

; Proved BEFORE loading arithmetic-3, whose normalizer rewrites
; 2*2^(n-1) back to 2^n and destroys the helper equality.

(local
 (defthm expt-2-double
   (implies (posp n)
            (equal (expt 2 n)
                   (* 2 (expt 2 (- n 1)))))
   :rule-classes nil
   :hints (("Goal" :expand ((expt 2 n))))))

(defthm count-programs-formula
  (equal (count-programs-shorter n)
         (if (zp n)
             0
           (- (expt 2 n) 1)))
  :hints (("Goal" :induct (count-programs-shorter n))
          ("Subgoal *1/2" :use (:instance expt-2-double))))

; ============================================================================
; Section 3: Load arithmetic-3 for remaining proofs
; ============================================================================

(include-book "arithmetic-3/top" :dir :system)

; ============================================================================
; Section 4: Type Properties
; ============================================================================

(defthm count-strings-positive
  (implies (natp n)
           (posp (count-strings n)))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable count-strings))))

(defthm count-programs-shorter-natp
  (implies (natp n)
           (natp (count-programs-shorter n)))
  :rule-classes :type-prescription)

; ============================================================================
; Section 5: Derived Properties
; ============================================================================

(defthm count-strings-monotonic
  (implies (and (natp n1)
                (natp n2)
                (< n1 n2))
           (< (count-strings n1)
              (count-strings n2)))
  :rule-classes :linear)

(defthm count-programs-shorter-monotonic
  (implies (and (natp n1)
                (natp n2)
                (< n1 n2))
           (< (count-programs-shorter n1)
              (count-programs-shorter n2)))
  :rule-classes :linear
  :hints (("Goal" :in-theory (enable count-programs-formula))))

(defthm count-programs-less-than-count-strings
  (implies (posp n)
           (< (count-programs-shorter n)
              (count-strings n)))
  :rule-classes :linear
  :hints (("Goal" :in-theory (enable count-strings))))

; ============================================================================
; Section 6: Concrete Examples (Sanity Checks)
; ============================================================================

(defthm count-strings-3-is-8
  (equal (count-strings 3) 8))

(defthm count-programs-shorter-3-is-7
  (equal (count-programs-shorter 3) 7))

(defthm count-strings-10-is-1024
  (equal (count-strings 10) 1024))

(defthm count-programs-shorter-10-is-1023
  (equal (count-programs-shorter 10) 1023))
