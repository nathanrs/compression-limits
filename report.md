# Formalizing Compression Limits in ACL2

**Nathan Barry**

## Abstract

We formalize the fundamental limits of lossless data compression using combinatorial arguments in the ACL2 theorem prover. We prove that there are 2^n binary strings of length n but only 2^n - 1 binary strings shorter than n, therefore at least one string cannot be compressed. We derive that at most 1/2^c of strings compress by c bits, showing compression becomes exponentially rare. Finally, we prove that repetitive and alternating strings compress to O(log n) bits, demonstrating which string classes fall in the compressible fraction. All proofs are mechanically verified: four ACL2 books totaling 20 theorems, all certified.

## 1. Introduction

### 1.1 Motivation

Compression is ubiquitous in computing. From zip files to streaming video, data compression enables efficient storage and transmission. But can every file be compressed? Intuitively, random data should not compress, but making this rigorous requires formal reasoning about the space of all possible strings and programs.

This project formalizes the fundamental limits of lossless data compression using the ACL2 theorem prover. We use combinatorial counting arguments -- specifically the pigeonhole principle -- to prove that compression has inherent mathematical limits, independent of any particular compression algorithm.

### 1.2 Main Contributions

This project makes three contributions:

1. **Counting argument**: Formalization of the geometric sum formula showing there are 2^n - 1 binary strings shorter than n bits.
2. **Pigeonhole principle**: Mechanical verification that at least one n-bit string is incompressible, and that at most 1/2^c of strings compress by c bits.
3. **Concrete examples**: Characterization of compressible string classes (repetitive and alternating patterns) with O(log n) description lengths.

### 1.3 Project Structure

The formalization is organized into four ACL2 books with a strict dependency chain:

```
counting.lisp            (no dependencies)
    |
pigeonhole.lisp          (includes counting)
    |
examples.lisp            (includes pigeonhole)
    |
compression-limits.lisp  (includes all three)
```

Each book is independently certifiable, and the top-level book re-exports the main results as summary theorems.

## 2. Mathematical Background

### 2.1 Counting Binary Strings

For a binary alphabet {0, 1}, there are exactly 2^n strings of length n. Each of the n positions can independently be 0 or 1, giving 2^n possibilities.

The number of binary strings *shorter* than n is the geometric sum:

```
2^0 + 2^1 + ... + 2^(n-1) = 2^n - 1
```

This formula is the key lemma in our formalization.

### 2.2 The Pigeonhole Principle

If you have more items than containers, at least one container must hold more than one item. Applied to compression:

- **Items**: 2^n strings of length n
- **Containers**: 2^n - 1 programs shorter than n
- **Conclusion**: At least one string has no shorter representation

### 2.3 Compression Fraction

To compress n-bit strings to exactly (n - c) bits, there are only 2^(n-c) programs of that length. Out of 2^n total strings, the fraction that can compress is at most:

```
2^(n-c) / 2^n = 1/2^c
```

This means compression by c bits is possible for at most a 1/2^c fraction of all strings -- an exponentially shrinking minority as c grows.

### 2.4 Kolmogorov Complexity

The Kolmogorov complexity K(s) of a string s is the length of the shortest program that outputs s. Our results show that most strings have K(s) approximately equal to |s| -- they are *incompressible*. Only strings with exploitable structure (patterns, repetition) have K(s) much less than |s|.

## 3. Formalization in ACL2

### 3.1 Counting Functions (`counting.lisp`)

We define two core functions:

```lisp
(defun count-strings (n)
  (expt 2 n))

(defun count-programs-shorter (n)
  (if (zp n)
      0
    (+ (expt 2 (- n 1))
       (count-programs-shorter (- n 1)))))
```

`count-strings` directly computes 2^n. `count-programs-shorter` recursively sums 2^0 + 2^1 + ... + 2^(n-1), building up the count from the base case of zero strings shorter than length 0.

### 3.2 Geometric Sum Formula

The key lemma equates the recursive sum with the closed form:

**Theorem (Geometric Sum).** For all natural numbers n:
```
count-programs-shorter(n) = 2^n - 1
```

The proof proceeds by induction on n. The base case (n = 0) is trivial: both sides equal 0. The inductive step requires showing that 2^(n-1) + (2^(n-1) - 1) = 2^n - 1, which reduces to the identity 2 * 2^(n-1) = 2^n.

```lisp
(defthm count-programs-formula
  (equal (count-programs-shorter n)
         (if (zp n) 0 (- (expt 2 n) 1)))
  :hints (("Goal" :induct (count-programs-shorter n))
          ("Subgoal *1/2" :use (:instance expt-2-double))))
```

A notable technical challenge arose here: the `arithmetic-3` community book's normalizing rewrite rules would simplify `(* 2 (expt 2 (- n 1)))` back to `(expt 2 n)`, destroying the helper equality needed for the inductive step. The solution was to prove the geometric sum formula *before* loading `arithmetic-3`, then load it afterward for the remaining theorems that require its inequality reasoning. This ordering trick -- proving a theorem in a weaker theory to avoid interference from aggressive normalizers -- is a useful ACL2 technique.

### 3.3 Pigeonhole Theorem (`pigeonhole.lisp`)

Using the formula from `counting.lisp`, we prove the main result:

**Theorem (Pigeonhole).** For all positive n:
```
count-programs-shorter(n) < count-strings(n)
```

This is a direct consequence of the formula: 2^n - 1 < 2^n. The proof instantiates `count-programs-formula` and opens the definition of `count-strings`.

```lisp
(defthm pigeonhole-theorem
  (implies (posp n)
           (< (count-programs-shorter n)
              (count-strings n)))
  :hints (("Goal" :use (:instance count-programs-formula)
                  :in-theory (enable count-strings))))
```

### 3.4 Compression Bounds

We derive several quantitative bounds. The central result is:

**Theorem (Compression Fraction).** For natural n, positive c with c < n:
```
count-programs-shorter(n - c) < count-strings(n) / 2^c
```

This says at most 1/2^c of n-bit strings can compress by c bits. The proof chains two previously established facts: `count-programs-shorter(n-c) < count-strings(n-c)` and `count-strings(n-c) < count-strings(n)`, using the transitivity of linear arithmetic.

A technical detail: the `count-strings` function had to be *disabled* during this proof to prevent ACL2 from opening it to raw `expt` expressions, which would break the transitivity chain. Keeping the function opaque allows ACL2's linear arithmetic engine to chain the two inequalities directly.

We verified concrete instances:

- c = 1: at most 1/2 of strings compress by 1 bit
- c = 2: at most 1/4 compress by 2 bits
- c = 10: at most 1/1024 (~0.1%) compress by 10 bits

### 3.5 Concrete Examples (`examples.lisp`)

#### Floor Log Base 2

We define `ilog2` to compute floor(log2(n)):

```lisp
(defun ilog2 (n)
  (declare (xargs :guard (posp n)
                  :measure (nfix n)))
  (if (or (zp n) (equal n 1))
      0
    (+ 1 (ilog2 (floor n 2)))))
```

The key property -- that `ilog2` grows strictly slower than its input -- is proved by induction on `ilog2`'s recursive structure:

```lisp
(defthm ilog2-less-than-n
  (implies (and (integerp n) (> n 1))
           (< (ilog2 n) n))
  :hints (("Goal" :induct (ilog2 n))))
```

#### String Generators

We define two string generators:

- `repeat-bit(b, n)`: generates n copies of bit b, e.g., `(0 0 0 0 0)`
- `alternating(n)`: generates the pattern 0101... of length n, using a helper function that tracks the starting bit

Both are proved to produce valid bit strings of the expected length.

#### Compression Theorems

A repetitive string of length n can be described by:

- Opcode "REPEAT": 2 bits
- Which bit to repeat: 1 bit
- The count n in binary: ilog2(n) + 1 bits
- Total: 4 + ilog2(n) bits

We prove that for n > 10, this description is strictly shorter than the string:

```lisp
(defthm repeat-compresses
  (implies (and (integerp n) (> n 10))
           (< (+ 4 (ilog2 n))
              (len (repeat-bit b n)))))
```

The same result holds for alternating strings. A summary theorem ties everything together: structured strings compress, but most strings don't (by the pigeonhole theorem).

## 4. Proof Strategy and Challenges

### 4.1 Arithmetic Library Compatibility

The most significant challenge was the incompatibility between the `arithmetic-5` community book and our ACL2 installation. The Homebrew-installed ACL2 shipped with community book certificates compiled against a parallel build (`ACL2(p)`), but the binary itself was a standard sequential build. This caused `arithmetic-5` to fail with an unknown symbol error (`INCREMENT-TIMER@PAR`).

We fell back to `arithmetic-3`, which loaded correctly but provided weaker automation for exponent reasoning. This required more explicit proof guidance -- helper lemmas and targeted `:use` hints -- where `arithmetic-5` would likely have automated the proofs.

### 4.2 Normalizer Interference

The `arithmetic-3` library includes aggressive rewrite rules that normalize expressions involving exponents. For example, `(* 2 (expt 2 (- n 1)))` is automatically rewritten to `(expt 2 n)` by the rule `|(* x (expt x n))|`. While this normalization is usually helpful, it destroyed the helper equality we needed for the geometric sum induction.

The solution was to structure `counting.lisp` so that the geometric sum formula is proved *before* `arithmetic-3` is loaded. This is a valid ACL2 technique: `include-book` can appear at any point in a file, and theorems proved before the include remain available afterward. The remaining theorems (monotonicity, type properties, derived inequalities) are proved after loading `arithmetic-3`, where its automation is beneficial.

### 4.3 Totality and Non-Natural Inputs

ACL2 functions must be total -- they must return a value for every input, not just the intended domain. `count-programs-shorter` uses `(zp n)` as its base case, which returns true for zero, negative integers, and non-integers alike. This means the geometric sum formula must be stated with a conditional:

```lisp
(equal (count-programs-shorter n)
       (if (zp n) 0 (- (expt 2 n) 1)))
```

Without the `(if (zp n) ...)` guard, the right-hand side would evaluate to `(- (expt 2 n) 1)` for non-natural inputs, which may not equal 0.

### 4.4 Opaque vs. Transparent Definitions

Several proofs required careful control over whether ACL2 opened function definitions. `count-strings` is non-recursive, so ACL2 automatically expands it during simplification. This was sometimes helpful (for the pigeonhole theorem) but harmful for `compression-by-c-bits`, where expanding `count-strings` to raw `expt` expressions broke the transitivity chain needed for the proof. Selectively disabling `count-strings` with `:in-theory (disable count-strings)` resolved these issues.

### 4.5 Induction Hints

Most inductive proofs succeeded with a simple `:induct` hint pointing to the relevant recursive function. The `ilog2-less-than-n` theorem required induction on `ilog2`'s structure (which recurses on `(floor n 2)`), and ACL2's floor lemmas from `arithmetic-3` handled the arithmetic in the inductive step automatically.

## 5. Results Summary

All theorems were mechanically verified. The complete list of main results:

| Theorem | Book | Statement |
|---------|------|-----------|
| `count-programs-formula` | counting | 2^0 + ... + 2^(n-1) = 2^n - 1 |
| `pigeonhole-theorem` | pigeonhole | count-programs-shorter(n) < count-strings(n) |
| `fraction-compressible` | pigeonhole | count-programs-shorter(n-c) < count-strings(n) / 2^c |
| `compression-exponentially-rare` | pigeonhole | Compression by c bits affects at most 1/2^c of strings |
| `repeat-compresses` | examples | Repetitive strings compress to 4 + ilog2(n) bits |
| `alternating-compresses` | examples | Alternating strings compress to 4 + ilog2(n) bits |
| `structured-strings-compressible` | examples | Structured strings compress; most strings don't |

Concrete compression ratios for repetitive/alternating strings:

| n | Description bits | Ratio |
|---|-----------------|-------|
| 100 | 10 | 10:1 |
| 1,000 | 13 | 77:1 |
| 1,000,000 | 24 | 42,000:1 |

## 6. Related Work

### 6.1 Kolmogorov Complexity Formalizations

Prior formalizations of Kolmogorov complexity exist in Coq and Isabelle/HOL. Our work takes a more elementary approach, focusing on the counting argument rather than the full theory of algorithmic information. This makes the formalization accessible and self-contained within ACL2's first-order logic.

### 6.2 Compression Theory

Shannon's source coding theorem (1948) establishes entropy as the fundamental limit of lossless compression for a known source distribution. Our results are complementary: Shannon's theorem characterizes the average-case limit, while our pigeonhole argument gives worst-case limits independent of any distribution. Together, they provide a complete picture of why compression works on structured data but fails on random data.

## 7. Conclusions and Future Work

We successfully formalized compression limits in ACL2, proving three main results: the counting argument via the geometric sum formula, the pigeonhole principle for compression with quantitative fraction bounds, and concrete examples demonstrating which string classes compress and by how much. All proofs are fully mechanically verified across four certified ACL2 books with 29 passing test assertions.

The primary technical contribution beyond the mathematical content is the demonstration of how to work around arithmetic library limitations in ACL2 -- specifically, the technique of ordering `include-book` declarations to prevent normalizer interference with inductive proofs.

Future extensions could include:

- Formalizing the characterization of incompressible strings
- Extending to larger alphabets (alphabet size k > 2)
- Connecting to information-theoretic entropy bounds
- Formalizing the uncomputability of Kolmogorov complexity

## References

1. Li, M., & Vitanyi, P. (2008). *An Introduction to Kolmogorov Complexity and Its Applications*. Springer.

2. Kaufmann, M., & Moore, J S. (2019). *ACL2 Theorem Prover*.

3. Shannon, C. E. (1948). A Mathematical Theory of Communication. *Bell System Technical Journal*, 27(3), 379-423.
