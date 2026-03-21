# Formalizing Compression Limits in ACL2

**Nathan Barry**

## Abstract

We formalize the fundamental limits of lossless data compression using combinatorial arguments in the ACL2 theorem prover. We prove that there are 2^n binary strings of length n but only 2^n - 1 binary strings shorter than n, therefore at least one string cannot be compressed. We derive that at most 1/2^c of strings compress by c bits, showing compression becomes exponentially rare. Finally, we prove that repetitive and alternating strings compress to O(log n) bits, demonstrating which string classes fall in the compressible fraction. All proofs are mechanically verified across three ACL2 books, all certified.

## 1. Introduction

### 1.1 Motivation

Compression is ubiquitous in computing, but can every file be compressed? Intuitively, random data should not compress, but making this rigorous requires formal reasoning about the space of all possible strings and programs.

This project formalizes the fundamental limits of lossless data compression using the ACL2 theorem prover. We use combinatorial counting arguments, specifically the pigeonhole principle, to prove that compression has inherent mathematical limits, independent of any particular compression algorithm.

### 1.2 Main Contributions

This project makes three contributions:

1. **Counting argument**: Formalization of the geometric sum formula showing there are 2^n - 1 binary strings shorter than n bits.
2. **Pigeonhole principle**: Mechanical verification that at least one n-bit string is incompressible, and that at most 1/2^c of strings compress by c bits.
3. **Concrete examples**: Characterization of compressible string classes (repetitive and alternating patterns) with O(log n) description lengths.

### 1.3 Project Structure

The formalization is organized into three ACL2 books with a strict dependency chain:

```
counting.lisp            (no dependencies)
    |
pigeonhole.lisp          (includes counting)
    |
examples.lisp            (includes pigeonhole)
```

Each book is independently certifiable. Including `examples` transitively provides all definitions and theorems from the entire project.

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

The Kolmogorov complexity K(s) of a string s is the length of the shortest program that outputs s. Our results show that most strings have K(s) approximately equal to |s|: they are *incompressible*. Only strings with exploitable structure (patterns, repetition) have K(s) much less than |s|.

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

A notable technical challenge arose here: the `arithmetic-3` community book's normalizing rewrite rules would simplify `(* 2 (expt 2 (- n 1)))` back to `(expt 2 n)`, destroying the helper equality needed for the inductive step. The solution was to prove the geometric sum formula *before* loading `arithmetic-3`, then load it afterward for the remaining theorems that require its inequality reasoning.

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

## 4. Results Summary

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
