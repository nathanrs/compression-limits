; ============================================================================
; examples.lisp
;
; Concrete examples of compressible and incompressible string classes
;
; Main definitions:
; - repeat-bit: Generate "bbb...b" (n times)
; - alternating: Generate "0101..." (n times)
; - ilog2: Compute floor of log base 2
;
; Main theorems:
; - repeat-compresses: Repetitive strings compress to O(log n)
; - alternating-compresses: Alternating strings compress to O(log n)
; ============================================================================

(in-package "ACL2")

(include-book "pigeonhole")
(include-book "arithmetic-5/top" :dir :system)

; ============================================================================
; Section 1: Helper Functions
; ============================================================================

; ----------------------------------------------------------------------------
; Function: ilog2
;
; Compute floor(log2(n)) for positive integers.
; Uses integer-length internally: ilog2(n) = integer-length(n) - 1
;
; Examples:
;   ilog2(1) = 0   (2^0 = 1)
;   ilog2(2) = 1   (2^1 = 2)
;   ilog2(3) = 1   (2^1 ≤ 3 < 2^2)
;   ilog2(4) = 2   (2^2 = 4)
;   ilog2(7) = 2   (2^2 ≤ 7 < 2^3)
;   ilog2(8) = 3   (2^3 = 8)
;   ilog2(1000) = 9 (2^9 = 512 ≤ 1000 < 1024 = 2^10)
;   ilog2(1024) = 10 (2^10 = 1024)
; ----------------------------------------------------------------------------

(defun ilog2 (n)
  "Compute floor(log2(n)) for positive n"
  (declare (xargs :guard (posp n)))
  (if (or (zp n) (equal n 1))
      0
    (+ 1 (ilog2 (floor n 2)))))

; Sanity checks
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
  :rule-classes :linear)

; ============================================================================
; Section 2: String Generators
; ============================================================================

; ----------------------------------------------------------------------------
; Function: repeat-bit
;
; Generate a string of n copies of bit b
; Examples:
;   repeat-bit(0, 5) = (0 0 0 0 0)
;   repeat-bit(1, 3) = (1 1 1)
; ----------------------------------------------------------------------------

(defun repeat-bit (b n)
  "Generate list of n copies of bit b"
  (declare (xargs :guard (and (or (equal b 0) (equal b 1))
                              (natp n))))
  (if (zp n)
      nil
    (cons b (repeat-bit b (- n 1)))))

; ----------------------------------------------------------------------------
; Properties of repeat-bit
; ----------------------------------------------------------------------------

(defthm repeat-bit-length
  (equal (len (repeat-bit b n))
         (nfix n)))

; nfix converts non-numbers to 0, handles edge cases

(defthm repeat-bit-consp
  (implies (posp n)
           (consp (repeat-bit b n)))
  :rule-classes :type-prescription)

; ----------------------------------------------------------------------------
; Bit string property
; ----------------------------------------------------------------------------

; First, define what a bit string is
(defun bit-stringp (s)
  "Check if s is a list of 0s and 1s"
  (if (atom s)
      (null s)
    (and (or (equal (car s) 0) (equal (car s) 1))
         (bit-stringp (cdr s)))))

(defthm repeat-bit-is-bit-string
  (implies (or (equal b 0) (equal b 1))
           (bit-stringp (repeat-bit b n))))

; ----------------------------------------------------------------------------
; Function: alternating-helper
;
; Generate alternating bit pattern starting with given bit.
;
; Examples:
;   alternating-helper(0, 5) = (0 1 0 1 0)
;   alternating-helper(1, 4) = (1 0 1 0)
; ----------------------------------------------------------------------------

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

; alternating(5) = (0 1 0 1 0)
; alternating(4) = (0 1 0 1)

; ----------------------------------------------------------------------------
; Properties of alternating
; ----------------------------------------------------------------------------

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

; ============================================================================
; Section 3: Compression Theorems
; ============================================================================

; ----------------------------------------------------------------------------
; Theorem: Repetitive strings compress
;
; A repetitive string of length n needs only O(log n) bits to describe:
; - Opcode "REPEAT": 2 bits (assuming 4 operations)
; - Which bit: 1 bit
; - Count: ilog2(n) + 1 bits (to encode the number n in binary)
; Total: 4 + ilog2(n) bits
;
; Since ilog2(n) + 4 << n for large n, repetitive strings compress well.
; ----------------------------------------------------------------------------

(defthm repeat-compresses
  (implies (> n 10)
           (< (+ 4 (ilog2 n))
              (len (repeat-bit b n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance ilog2-less-than-n)
                        (:instance repeat-bit-length)))))

; This proves: For n > 10, description is strictly less than string length

; Why n > 10?
; - ilog2(10) = 3, so description = 4 + 3 = 7 < 10 ✓
; - For smaller n, the overhead might exceed the string length

; ----------------------------------------------------------------------------
; More explicit version for specific values
; ----------------------------------------------------------------------------

(defthm repeat-100-compresses
  (< (+ 4 (ilog2 100))
     (len (repeat-bit 0 100))))

; ilog2(100) = 6, so description = 10 bits vs 100 bit string

(defthm repeat-1000-compresses
  (< (+ 4 (ilog2 1000))
     (len (repeat-bit 1 1000))))

; ilog2(1000) = 9, so description = 13 bits vs 1000 bit string

; ----------------------------------------------------------------------------
; Theorem: Alternating strings compress
;
; An alternating string needs:
; - Opcode "ALTERNATE": 2 bits
; - Starting bit: 1 bit
; - Count: ilog2(n) + 1 bits
; Total: 4 + ilog2(n) bits
;
; Same overhead as repetitive strings.
; ----------------------------------------------------------------------------

(defthm alternating-compresses
  (implies (> n 10)
           (< (+ 4 (ilog2 n))
              (len (alternating n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance ilog2-less-than-n)
                        (:instance alternating-length)))))

; ----------------------------------------------------------------------------
; Summary theorem: Structured strings fall in compressible fraction
; ----------------------------------------------------------------------------

(defthm structured-strings-compressible
  (implies (> n 10)
           (and
             ; Repetitive strings compress
             (< (+ 4 (ilog2 n))
                (len (repeat-bit b n)))
             ; Alternating strings compress
             (< (+ 4 (ilog2 n))
                (len (alternating n)))
             ; But most strings don't compress (from pigeonhole)
             (< (count-programs-shorter (- n 10))
                (count-strings n))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance repeat-compresses)
                        (:instance alternating-compresses)
                        (:instance pigeonhole-theorem)))))

; This connects examples back to the counting argument!

; ============================================================================
; Section 4: Interpretation and Insights
; ============================================================================

; ----------------------------------------------------------------------------
; What We've Proven
; ----------------------------------------------------------------------------

; 1. Repetitive strings (like "000...0") compress well
;    - String length: n bits
;    - Description length: ilog2(n) + 4 bits
;    - Compression ratio: n / (ilog2(n) + 4) (grows with n!)

; 2. Alternating strings (like "010101") compress well
;    - String length: n bits
;    - Description length: ilog2(n) + 4 bits
;    - Similar compression ratio

; 3. Most strings DON'T compress (from pigeonhole theorem)
;    - Only 1/2^c compress by c bits
;    - Random-looking strings need all n bits

; ----------------------------------------------------------------------------
; Concrete Compression Ratios
; ----------------------------------------------------------------------------

; For repetitive strings (description = ilog2(n) + 4):
;   n = 100:      100 / 10 = 10:1 compression
;   n = 1,000:    1000 / 13 ≈ 77:1 compression
;   n = 1,000,000: 1M / 23 ≈ 43,000:1 compression

; This is why compression works so well on structured data!

; ----------------------------------------------------------------------------
; Connection to Real-World Compression
; ----------------------------------------------------------------------------

; Real compression algorithms (gzip, bzip2, etc.) work by:
; 1. Finding patterns (like repetition, alternation, common sequences)
; 2. Replacing patterns with short codes
; 3. This is essentially what we formalized!

; Our theorems prove:
; - Pattern-based compression works (repetitive example)
; - But has limits (pigeonhole theorem)
; - Can't compress random data (counting argument)
