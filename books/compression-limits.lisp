; ============================================================================
; compression-limits.lisp
;
; Top-level book combining all results
;
; This book exports the main theorems proved in this project:
; 1. Counting functions and geometric sum formula
; 2. Pigeonhole principle for compression
; 3. Concrete examples of compressible strings
; ============================================================================

(in-package "ACL2")

; Include all component books
(include-book "counting")
(include-book "pigeonhole")
(include-book "examples")

; ============================================================================
; Main Results Summary
; ============================================================================

; We prove the main results as separate theorems to avoid issues with
; combining conditional and unconditional statements in a single (and ...).

(defthm main-result-counting
  (implies (natp n)
           (and (equal (count-strings n) (expt 2 n))
                (equal (count-programs-shorter n)
                       (- (expt 2 n) 1))))
  :rule-classes nil
  :hints (("Goal" :use (:instance count-programs-formula)
                  :in-theory (enable count-strings))))

(defthm main-result-pigeonhole
  (implies (posp n)
           (< (count-programs-shorter n)
              (count-strings n)))
  :rule-classes nil
  :hints (("Goal" :use (:instance pigeonhole-theorem))))

(defthm main-result-compression-bounds
  (implies (and (natp n) (posp c) (< c n))
           (< (count-programs-shorter (- n c))
              (/ (count-strings n) (expt 2 c))))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible))))

(defthm main-result-examples
  (implies (and (integerp n) (> n 10)
                (or (equal b 0) (equal b 1)))
           (< (+ 4 (ilog2 n))
              (len (repeat-bit b n))))
  :rule-classes nil
  :hints (("Goal" :use (:instance repeat-compresses))))

; ============================================================================
; Exports
; ============================================================================

; Key functions exported:
; - count-strings
; - count-programs-shorter
; - repeat-bit
; - alternating / alternating-helper
; - ilog2

; Key theorems exported:
; - count-programs-formula
; - pigeonhole-theorem
; - fraction-compressible
; - repeat-compresses
; - alternating-compresses
