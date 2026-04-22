; ============================================================================
; neb825.lisp - Nathan Barry
;
; Formalizing Compression Limits in ACL2
;
; Proves that lossless data compression has fundamental limits using counting
; arguments and the pigeonhole principle. Shows most binary strings are
; incompressible, and compression by c bits is possible for at most 1/2^c of
; all strings. Concludes with concrete examples: repetitive and alternating
; strings compress to O(log n) bits.
;
; Organized as three sections with a strict dependency chain:
;   Section 1: Counting       - count-strings (2^n), count-programs-shorter
;                               (2^n - 1), geometric sum formula
;   Section 2: Pigeonhole     - 2^n - 1 < 2^n, fraction-compressible bound
;   Section 3: Examples       - ilog2, repeat-bit, alternating, compression
;                               theorems for structured strings
;
; Main theorems:
;   count-programs-formula         : 2^0 + ... + 2^(n-1) = 2^n - 1
;   pigeonhole-theorem             : count-programs-shorter(n) < count-strings(n)
;   fraction-compressible          : at most 1/2^c of strings compress by c bits
;   repeat-compresses              : repetitive strings compress to 4 + ilog2(n)
;   alternating-compresses         : alternating strings compress to 4 + ilog2(n)
;   structured-strings-compressible: structured strings compress, most do not
;
; Run with:
;   echo '(ld "neb825.lisp")' | acl2
; ============================================================================

(in-package "ACL2")

; ============================================================================
; SECTION 1: COUNTING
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

(include-book "arithmetic-3/top" :dir :system)

(defthm count-strings-positive
  (implies (natp n)
           (posp (count-strings n)))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable count-strings))))

(defthm count-programs-shorter-natp
  (implies (natp n)
           (natp (count-programs-shorter n)))
  :rule-classes :type-prescription)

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

; Sanity checks
(defthm count-strings-3-is-8
  (equal (count-strings 3) 8))

(defthm count-programs-shorter-3-is-7
  (equal (count-programs-shorter 3) 7))

(defthm count-strings-10-is-1024
  (equal (count-strings 10) 1024))

(defthm count-programs-shorter-10-is-1023
  (equal (count-programs-shorter 10) 1023))

; ============================================================================
; SECTION 2: PIGEONHOLE
; ============================================================================

; ----------------------------------------------------------------------------
; Theorem: The Pigeonhole Principle for Compression
;
; There are more n-bit strings than programs shorter than n.
; Therefore, at least one n-bit string has no shorter representation.
;
; Proof:
;   count-programs-shorter(n) = 2^n - 1     [from Section 1]
;   count-strings(n) = 2^n                  [from Section 1]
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

(defthm fraction-compressible
  (implies (and (natp n)
                (posp c)
                (< c n))
           (< (count-programs-shorter (- n c))
              (/ (count-strings n) (expt 2 c))))
  :rule-classes :linear
  :hints (("Goal" :use (:instance fraction-compressible-upper-bound))))

; Concrete instances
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
; SECTION 3: EXAMPLES
; ============================================================================

; ----------------------------------------------------------------------------
; Function: ilog2 - floor(log2(n)) for positive integers
;   ilog2(1) = 0, ilog2(2) = 1, ilog2(4) = 2, ilog2(1024) = 10
; ----------------------------------------------------------------------------

(defun ilog2 (n)
  "Compute floor(log2(n)) for positive n"
  (declare (xargs :guard (posp n)
                  :measure (nfix n)))
  (if (or (zp n) (equal n 1))
      0
    (+ 1 (ilog2 (floor n 2)))))

(defthm ilog2-1 (equal (ilog2 1) 0))
(defthm ilog2-2 (equal (ilog2 2) 1))
(defthm ilog2-3 (equal (ilog2 3) 1))
(defthm ilog2-4 (equal (ilog2 4) 2))
(defthm ilog2-7 (equal (ilog2 7) 2))
(defthm ilog2-8 (equal (ilog2 8) 3))
(defthm ilog2-1000 (equal (ilog2 1000) 9))
(defthm ilog2-1024 (equal (ilog2 1024) 10))

; Key property: ilog2 grows slower than n
(defthm ilog2-less-than-n
  (implies (and (integerp n) (> n 1))
           (< (ilog2 n) n))
  :rule-classes :linear
  :hints (("Goal" :induct (ilog2 n))))

(defthm ilog2-plus-4-less-than-n
  (implies (and (integerp n) (> n 10))
           (< (+ 4 (ilog2 n)) n))
  :rule-classes :linear
  :hints (("Goal" :use (:instance ilog2-less-than-n))))

; ----------------------------------------------------------------------------
; String generators: repeat-bit and alternating
; ----------------------------------------------------------------------------

(defun repeat-bit (b n)
  "Generate list of n copies of bit b"
  (declare (xargs :guard (and (or (equal b 0) (equal b 1))
                              (natp n))))
  (if (zp n)
      nil
    (cons b (repeat-bit b (- n 1)))))

(defthm repeat-bit-length
  (equal (len (repeat-bit b n))
         (nfix n)))

(defthm repeat-bit-consp
  (implies (posp n)
           (consp (repeat-bit b n)))
  :rule-classes :type-prescription
  :hints (("Goal" :expand ((repeat-bit b n)))))

(defun bit-stringp (s)
  "Check if s is a list of 0s and 1s"
  (if (atom s)
      (null s)
    (and (or (equal (car s) 0) (equal (car s) 1))
         (bit-stringp (cdr s)))))

(defthm repeat-bit-is-bit-string
  (implies (or (equal b 0) (equal b 1))
           (bit-stringp (repeat-bit b n))))

(defun alternating-helper (start-bit n)
  "Generate alternating bit pattern of length n starting with start-bit"
  (declare (xargs :guard (and (or (equal start-bit 0) (equal start-bit 1))
                              (natp n))))
  (if (zp n)
      nil
    (cons start-bit
          (alternating-helper (- 1 start-bit) (- n 1)))))

(defun alternating (n)
  "Generate alternating 0101... pattern of length n"
  (declare (xargs :guard (natp n)))
  (alternating-helper 0 n))

(defthm alternating-helper-length
  (equal (len (alternating-helper b n))
         (nfix n)))

(defthm alternating-length
  (equal (len (alternating n))
         (nfix n)))

(defthm alternating-helper-is-bit-string
  (implies (or (equal b 0) (equal b 1))
           (bit-stringp (alternating-helper b n))))

(defthm alternating-is-bit-string
  (bit-stringp (alternating n)))

(defthm alternating-consp
  (implies (posp n)
           (consp (alternating n)))
  :rule-classes :type-prescription)

; ----------------------------------------------------------------------------
; Theorem: Repetitive strings compress
;
; A repetitive string of length n needs only O(log n) bits to describe:
; - Opcode "REPEAT": 2 bits (assuming 4 operations)
; - Which bit: 1 bit
; - Count: ilog2(n) + 1 bits (to encode the number n in binary)
; Total: 4 + ilog2(n) bits
; ----------------------------------------------------------------------------

(defthm repeat-compresses
  (implies (and (integerp n) (> n 10))
           (< (+ 4 (ilog2 n))
              (len (repeat-bit b n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance ilog2-plus-4-less-than-n)
                        (:instance repeat-bit-length)))))

(defthm repeat-100-compresses
  (< (+ 4 (ilog2 100))
     (len (repeat-bit 0 100))))

(defthm repeat-1000-compresses
  (< (+ 4 (ilog2 1000))
     (len (repeat-bit 1 1000))))

(defthm alternating-compresses
  (implies (and (integerp n) (> n 10))
           (< (+ 4 (ilog2 n))
              (len (alternating n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance ilog2-plus-4-less-than-n)
                        (:instance alternating-length)))))

; ----------------------------------------------------------------------------
; Summary: Structured strings fall in the compressible fraction,
; but most strings do not (by pigeonhole).
; ----------------------------------------------------------------------------

(defthm structured-strings-compressible
  (implies (and (integerp n) (> n 10))
           (and
             (< (+ 4 (ilog2 n))
                (len (repeat-bit b n)))
             (< (+ 4 (ilog2 n))
                (len (alternating n)))
             (< (count-programs-shorter (- n 10))
                (count-strings n))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance repeat-compresses)
                        (:instance alternating-compresses)
                        (:instance compression-by-c-bits (c 10)))
                  :in-theory (disable count-strings))))
