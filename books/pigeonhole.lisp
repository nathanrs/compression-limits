; ============================================================================
; pigeonhole.lisp
;
; Prove fundamental limits of compression using the pigeonhole principle
;
; Main theorems:
; - pigeonhole-theorem: 2^n - 1 < 2^n (at least one incompressible string)
; - compression-by-c-bits: Compression by c bits is exponentially rare
; - fraction-compressible: Exact fraction that compresses
; ============================================================================

(in-package "ACL2")

(include-book "counting")
(include-book "arithmetic-3/top" :dir :system)

; ============================================================================
; Section 1: Main Pigeonhole Theorem
; ============================================================================

; ----------------------------------------------------------------------------
; Theorem: The Pigeonhole Principle for Compression
;
; There are more n-bit strings than programs shorter than n.
; Therefore, at least one n-bit string has no shorter representation.
;
; Proof:
;   count-programs-shorter(n) = 2^n - 1     [from counting.lisp]
;   count-strings(n) = 2^n                  [from counting.lisp]
;   2^n - 1 < 2^n                           [arithmetic]
;   Q.E.D.
; ----------------------------------------------------------------------------

(defthm pigeonhole-theorem
  (implies (posp n)
           (< (count-programs-shorter n)
              (count-strings n)))
  :rule-classes :linear
  :hints (("Goal" :use (:instance count-programs-formula)
                  :in-theory (enable count-strings))))

; ----------------------------------------------------------------------------
; Explicit version (for clarity in documentation)
; ----------------------------------------------------------------------------

(defthm pigeonhole-explicit
  (implies (posp n)
           (< (- (expt 2 n) 1)
              (expt 2 n))))

; ----------------------------------------------------------------------------
; Corollary: At least one string is incompressible
; ----------------------------------------------------------------------------

(defthm incompressible-string-exists
  (implies (posp n)
           (< (count-programs-shorter n)
              (count-strings n)))
  :rule-classes nil
  :hints (("Goal" :use (:instance pigeonhole-theorem))))

; Interpretation: Since there are fewer programs than strings,
; by the pigeonhole principle, at least one string has no program.

; ============================================================================
; Section 2: Compression Bounds
; ============================================================================

; ----------------------------------------------------------------------------
; Theorem: Compression by c bits
;
; If we compress n-bit strings to (n-c)-bit programs,
; there are only 2^(n-c) - 1 such programs available.
; But there are 2^n strings to compress.
; So most strings cannot compress by c bits.
; ----------------------------------------------------------------------------

(defthm compression-by-c-bits
  (implies (and (natp n)
                (posp c)
                (< c n))
           (< (count-programs-shorter (- n c))
              (count-strings n)))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance count-programs-less-than-count-strings (n (- n c)))
                        (:instance count-strings-monotonic (n1 (- n c)) (n2 n)))
                  :in-theory (disable count-strings))))

; ----------------------------------------------------------------------------
; Theorem: Exact fraction that compresses
;
; Of all n-bit strings, what fraction can compress to (n-c) bits?
; At most 2^(n-c) out of 2^n = 1/2^c
;
; Helper: arithmetic-3 needs help with exponent quotients.
; We prove 2^n = 2^c * 2^(n-c) so the division simplifies.
; ----------------------------------------------------------------------------

; arithmetic-3 needs help with exponent quotients.
; We prove 2^(n-c) / 2^n = 1/2^c by telling ACL2 to expand expt.
; :rule-classes nil prevents looping (expt rewrites produce more expt calls).

(local
 (defthm expt-split
   (implies (and (integerp n) (integerp c)
                 (<= 0 c) (<= c n))
            (equal (expt 2 n)
                   (* (expt 2 c) (expt 2 (- n c)))))
   :rule-classes nil
   :hints (("Goal" :expand ((expt 2 n))))))

(defthm fraction-compressible-exact
  (implies (and (natp n)
                (posp c)
                (< c n))
           (equal (/ (expt 2 (- n c))
                     (expt 2 n))
                  (/ 1 (expt 2 c))))
  :hints (("Goal" :use (:instance expt-split))))

; ----------------------------------------------------------------------------
; Theorem: Upper bound on compressible fraction
;
; The actual number of programs shorter than n-c is 2^(n-c) - 1,
; so the fraction is slightly less than 1/2^c
; ----------------------------------------------------------------------------

(defthm fraction-compressible-upper-bound
  (implies (and (natp n)
                (posp c)
                (< c n))
           (< (/ (count-programs-shorter (- n c))
                 (count-strings n))
              (/ 1 (expt 2 c))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance count-programs-formula (n (- n c)))
                        (:instance fraction-compressible-exact))
                  :in-theory (enable count-strings))))

; ----------------------------------------------------------------------------
; Simpler statement for slides/report
; ----------------------------------------------------------------------------

(defthm fraction-compressible
  (implies (and (natp n)
                (posp c)
                (< c n))
           (< (count-programs-shorter (- n c))
              (/ (count-strings n) (expt 2 c))))
  :rule-classes :linear
  :hints (("Goal" :use (:instance fraction-compressible-upper-bound))))

; ============================================================================
; Section 3: Concrete Instances
; ============================================================================

(defthm at-most-half-compress-by-1-bit
  (implies (posp n)
           (< (count-programs-shorter (- n 1))
              (/ (count-strings n) 2)))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible (c 1)))))

(defthm at-most-quarter-compress-by-2-bits
  (implies (and (natp n) (> n 2))
           (< (count-programs-shorter (- n 2))
              (/ (count-strings n) 4)))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible (c 2)))))

(defthm at-most-tenth-percent-compress-by-10-bits
  (implies (and (natp n) (> n 10))
           (< (count-programs-shorter (- n 10))
              (/ (count-strings n) 1024)))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible (c 10)))))

(defthm compression-exponentially-rare
  (implies (and (natp n)
                (natp c)
                (< c n)
                (> c 0))
           (< (count-programs-shorter (- n c))
              (/ (count-strings n) (expt 2 c))))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible))))

; ============================================================================
; Section 4: Exports and Documentation
; ============================================================================

; Theorem: pigeonhole-theorem
; Statement: count-programs-shorter(n) < count-strings(n)
; Meaning: At least one n-bit string cannot compress

; Theorem: fraction-compressible
; Statement: count-programs-shorter(n-c) < count-strings(n) / 2^c
; Meaning: At most 1/2^c of strings compress by c bits

; Theorem: compression-exponentially-rare
; Statement: Fraction compressible decreases exponentially with c
; Meaning: Significant compression is very rare
