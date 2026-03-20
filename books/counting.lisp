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

; Include arithmetic support
(include-book "arithmetic-5/top" :dir :system)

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
; Section 2: Basic Properties
; ============================================================================

; ----------------------------------------------------------------------------
; Property 1: count-strings always returns a positive number
; ----------------------------------------------------------------------------

(defthm count-strings-positive
  (implies (natp n)
           (posp (count-strings n)))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable count-strings))))

; Why :rule-classes :type-prescription?
; - Tells ACL2 this is a type fact (used for type reasoning)
; - Helps with subsequent proofs that need to know result is positive

; ----------------------------------------------------------------------------
; Property 2: count-programs-shorter returns a natural number
; ----------------------------------------------------------------------------

(defthm count-programs-shorter-natp
  (implies (natp n)
           (natp (count-programs-shorter n)))
  :rule-classes :type-prescription)

; This should prove automatically via induction

; ----------------------------------------------------------------------------
; Property 3: count-strings is monotonic
; ----------------------------------------------------------------------------

(defthm count-strings-monotonic
  (implies (and (natp n1)
                (natp n2)
                (< n1 n2))
           (< (count-strings n1)
              (count-strings n2)))
  :rule-classes :linear)

; Why :rule-classes :linear?
; - Linear arithmetic facts help ACL2's linear arithmetic decision procedure
; - Automatically used in inequality reasoning

; ----------------------------------------------------------------------------
; Property 4: count-programs-shorter is also monotonic
; ----------------------------------------------------------------------------

(defthm count-programs-shorter-monotonic
  (implies (and (natp n1)
                (natp n2)
                (< n1 n2))
           (< (count-programs-shorter n1)
              (count-programs-shorter n2)))
  :rule-classes :linear)

; ----------------------------------------------------------------------------
; Property 5: Relationship between the two functions
; ----------------------------------------------------------------------------

(defthm count-programs-less-than-count-strings
  (implies (posp n)
           (< (count-programs-shorter n)
              (count-strings n)))
  :rule-classes :linear)

; ============================================================================
; Section 3: Main Formula (Geometric Sum)
; ============================================================================

; ----------------------------------------------------------------------------
; Theorem: Geometric sum closed form
;
; The sum 2^0 + 2^1 + 2^2 + ... + 2^(n-1) = 2^n - 1
;
; Proof strategy: Induction on n
; Base case (n=0): Sum = 0, 2^0 - 1 = 0 ✓
; Inductive case: Assume holds for n, prove for n+1
;   count-programs-shorter(n+1)
;   = 2^n + count-programs-shorter(n)        [by definition]
;   = 2^n + (2^n - 1)                        [by IH]
;   = 2*2^n - 1                              [algebra]
;   = 2^(n+1) - 1                            [exponent rule]
; ----------------------------------------------------------------------------

(defthm count-programs-formula
  (equal (count-programs-shorter n)
         (if (zp n)
             0
           (- (expt 2 n) 1)))
  :hints (("Goal" :induct (count-programs-shorter n))))

; NOTE: We guard the formula with (zp n) to handle non-natural inputs.
; When n is a non-natural (e.g., negative, non-integer), (zp n) is true
; and count-programs-shorter returns 0. Without this guard, the right-hand
; side would be (- (expt 2 n) 1) which may not equal 0 for non-naturals.

; ============================================================================
; Section 4: Concrete Examples (Sanity Checks)
; ============================================================================

(defthm count-strings-3-is-8
  (equal (count-strings 3) 8))

(defthm count-programs-shorter-3-is-7
  (equal (count-programs-shorter 3) 7))

(defthm count-strings-10-is-1024
  (equal (count-strings 10) 1024))

(defthm count-programs-shorter-10-is-1023
  (equal (count-programs-shorter 10) 1023))

; These should all prove instantly by evaluation
