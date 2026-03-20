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
(include-book "arithmetic-5/top" :dir :system)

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

; Why :rule-classes :linear?
; - Makes this available for linear arithmetic reasoning
; - ACL2 will automatically use this in inequality proofs

; ----------------------------------------------------------------------------
; Explicit version (for clarity in documentation)
; ----------------------------------------------------------------------------

(defthm pigeonhole-explicit
  (implies (posp n)
           (< (- (expt 2 n) 1)
              (expt 2 n)))
  :hints (("Goal" :use (:instance pigeonhole-theorem)
                  :in-theory (enable count-strings count-programs-formula))))

; This just expands the definitions to show the actual numbers

; ----------------------------------------------------------------------------
; Corollary: At least one string is incompressible
; ----------------------------------------------------------------------------

; We can state this more formally:
; "There exists a string of length n with no shorter representation"

; In ACL2, existential statements are tricky (need defun-sk)
; We'll state it informally as a comment theorem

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
  :hints (("Goal" :use (:instance pigeonhole-theorem (n (- n c))))))

; This is just the pigeonhole theorem applied to shorter programs

; ----------------------------------------------------------------------------
; Theorem: Exact fraction that compresses
;
; Of all n-bit strings, what fraction can compress to (n-c) bits?
; At most 2^(n-c) out of 2^n = 1/2^c
; ----------------------------------------------------------------------------

(defthm fraction-compressible-exact
  (implies (and (natp n)
                (posp c)
                (< c n))
           (equal (/ (expt 2 (- n c))
                     (expt 2 n))
                  (/ 1 (expt 2 c))))
  :hints (("Goal" :in-theory (enable expt))))

; This is pure algebra: 2^(n-c) / 2^n = 1/2^c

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

; This combines the formula with the exact fraction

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

; This says: count-programs-shorter(n-c) < 2^n / 2^c

; ============================================================================
; Section 3: Concrete Instances
; ============================================================================

; These theorems give intuition for the general result

; ----------------------------------------------------------------------------
; Instance: Compression by 1 bit
; ----------------------------------------------------------------------------

(defthm at-most-half-compress-by-1-bit
  (implies (posp n)
           (< (count-programs-shorter (- n 1))
              (/ (count-strings n) 2)))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible (c 1)))))

; Interpretation: At most half of n-bit strings compress to (n-1) bits

; ----------------------------------------------------------------------------
; Instance: Compression by 2 bits
; ----------------------------------------------------------------------------

(defthm at-most-quarter-compress-by-2-bits
  (implies (and (natp n) (> n 2))
           (< (count-programs-shorter (- n 2))
              (/ (count-strings n) 4)))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible (c 2)))))

; Interpretation: At most 1/4 of n-bit strings compress to (n-2) bits

; ----------------------------------------------------------------------------
; Instance: Compression by 10 bits
; ----------------------------------------------------------------------------

(defthm at-most-tenth-percent-compress-by-10-bits
  (implies (and (natp n) (> n 10))
           (< (count-programs-shorter (- n 10))
              (/ (count-strings n) 1024)))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible (c 10)))))

; Interpretation: At most ~0.1% (1/1024) of n-bit strings compress by 10 bits

; ----------------------------------------------------------------------------
; General pattern: Compression becomes exponentially rare
; ----------------------------------------------------------------------------

(defthm compression-exponentially-rare
  (implies (and (natp n)
                (natp c)
                (< c n)
                (> c 0))
           (< (count-programs-shorter (- n c))
              (/ (count-strings n) (expt 2 c))))
  :rule-classes nil
  :hints (("Goal" :use (:instance fraction-compressible))))

; This is just restating the main theorem with clearer variable names

; ============================================================================
; Section 4: Exports and Documentation
; ============================================================================

; ----------------------------------------------------------------------------
; Summary of Main Results
; ----------------------------------------------------------------------------

; Theorem: pigeonhole-theorem
; Statement: count-programs-shorter(n) < count-strings(n)
; Meaning: At least one n-bit string cannot compress

; Theorem: fraction-compressible
; Statement: count-programs-shorter(n-c) < count-strings(n) / 2^c
; Meaning: At most 1/2^c of strings compress by c bits

; Theorem: compression-exponentially-rare
; Statement: Fraction compressible decreases exponentially with c
; Meaning: Significant compression is very rare

; ----------------------------------------------------------------------------
; Interpretation Guide
; ----------------------------------------------------------------------------

; Q: What does "at least one string cannot compress" mean?
; A: If you try to assign each n-bit string to a unique shorter program,
;    you'll run out of programs before you run out of strings.

; Q: Why is this independent of the compression algorithm?
; A: It's a counting argument. No matter how clever your algorithm,
;    you can't compress more strings than there are short programs.

; Q: Does this mean compression is useless?
; A: No! It means compression works on *structured* data (which has patterns)
;    but fails on *random* data (which doesn't). Most real data is structured.

; Q: How does this relate to Kolmogorov complexity?
; A: Kolmogorov complexity K(s) is the length of the shortest program for s.
;    We've proven that most strings have K(s) ≈ length(s).
;    Strings with patterns have K(s) << length(s).
