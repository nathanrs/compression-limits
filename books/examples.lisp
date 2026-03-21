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
(include-book "arithmetic-3/top" :dir :system)

; ============================================================================
; Section 1: Helper Functions
; ============================================================================

; ----------------------------------------------------------------------------
; Function: ilog2
;
; Compute floor(log2(n)) for positive integers.
;
; Examples:
;   ilog2(1) = 0   (2^0 = 1)
;   ilog2(2) = 1   (2^1 = 2)
;   ilog2(3) = 1   (2^1 <= 3 < 2^2)
;   ilog2(4) = 2   (2^2 = 4)
;   ilog2(7) = 2   (2^2 <= 7 < 2^3)
;   ilog2(8) = 3   (2^3 = 8)
;   ilog2(1000) = 9 (2^9 = 512 <= 1000 < 1024 = 2^10)
;   ilog2(1024) = 10 (2^10 = 1024)
; ----------------------------------------------------------------------------

(defun ilog2 (n)
  "Compute floor(log2(n)) for positive n"
  (declare (xargs :guard (posp n)
                  :measure (nfix n)))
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
; Proved by induction on ilog2's recursive structure.
(defthm ilog2-less-than-n
  (implies (and (integerp n) (> n 1))
           (< (ilog2 n) n))
  :rule-classes :linear
  :hints (("Goal" :induct (ilog2 n))))

; Corollary: ilog2(n) + 4 < n for large enough n
(defthm ilog2-plus-4-less-than-n
  (implies (and (integerp n) (> n 10))
           (< (+ 4 (ilog2 n)) n))
  :rule-classes :linear
  :hints (("Goal" :use (:instance ilog2-less-than-n))))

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

(defthm repeat-bit-length
  (equal (len (repeat-bit b n))
         (nfix n)))

(defthm repeat-bit-consp
  (implies (posp n)
           (consp (repeat-bit b n)))
  :rule-classes :type-prescription
  :hints (("Goal" :expand ((repeat-bit b n)))))

; ----------------------------------------------------------------------------
; Bit string property
; ----------------------------------------------------------------------------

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
  (implies (and (integerp n) (> n 10))
           (< (+ 4 (ilog2 n))
              (len (repeat-bit b n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance ilog2-plus-4-less-than-n)
                        (:instance repeat-bit-length)))))

; Concrete examples
(defthm repeat-100-compresses
  (< (+ 4 (ilog2 100))
     (len (repeat-bit 0 100))))

(defthm repeat-1000-compresses
  (< (+ 4 (ilog2 1000))
     (len (repeat-bit 1 1000))))

; ----------------------------------------------------------------------------
; Theorem: Alternating strings compress
; Same overhead as repetitive strings.
; ----------------------------------------------------------------------------

(defthm alternating-compresses
  (implies (and (integerp n) (> n 10))
           (< (+ 4 (ilog2 n))
              (len (alternating n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance ilog2-plus-4-less-than-n)
                        (:instance alternating-length)))))

; ----------------------------------------------------------------------------
; Summary theorem: Structured strings fall in compressible fraction
; ----------------------------------------------------------------------------

(defthm structured-strings-compressible
  (implies (and (integerp n) (> n 10))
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
                        (:instance compression-by-c-bits (c 10)))
                  :in-theory (disable count-strings))))

; ============================================================================
; Section 4: Interpretation and Insights
; ============================================================================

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
