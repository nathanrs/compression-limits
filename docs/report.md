# Formalizing Compression Limits in ACL2

**Nathan Barry**

## Abstract

We formalize the fundamental limits of lossless data compression using
combinatorial arguments in the ACL2 theorem prover. We prove that there
are 2^n binary strings of length n but only 2^n - 1 binary strings
shorter than n, therefore at least one string cannot be compressed. We
derive that at most 1/2^c of strings compress by c bits, showing
compression becomes exponentially rare. Finally, we prove that repetitive
and alternating strings compress to O(log n) bits, demonstrating which
string classes fall in the compressible fraction. This work connects to
Kolmogorov complexity theory and validates intuitions about why compression
works on structured data but fails on random data.

## 1. Introduction

### 1.1 Motivation

Compression is ubiquitous in computing. From zip files to streaming video, data compression
enables efficient storage and transmission. But can every file be compressed? Intuitively,
random data should not compress, but making this rigorous requires formal reasoning about
the space of all possible strings and programs.

This project formalizes the fundamental limits of lossless data compression using the
ACL2 theorem prover. We use combinatorial counting arguments---specifically the pigeonhole
principle---to prove that compression has inherent mathematical limits, independent of any
particular compression algorithm.

### 1.2 Main Contributions

This project makes three contributions:

1. **Counting argument**: Formalization in ACL2 of the geometric sum formula
   showing there are 2^n - 1 binary strings shorter than n bits.
2. **Pigeonhole principle**: Mechanical verification that at least one n-bit
   string is incompressible, and that at most 1/2^c of strings compress by c bits.
3. **Concrete examples**: Characterization of compressible string classes
   (repetitive and alternating patterns) with O(log n) description lengths.

## 2. Mathematical Background

### 2.1 Counting Binary Strings

For a binary alphabet {0,1}, there are exactly 2^n strings of length n. Each
of the n positions can independently be 0 or 1, giving 2 x 2 x ... x 2 = 2^n
possibilities.

The number of binary strings *shorter* than n is:

```
sum(i=0 to n-1) 2^i = 2^0 + 2^1 + ... + 2^(n-1) = 2^n - 1
```

This geometric sum formula is a key lemma in our formalization.

### 2.2 The Pigeonhole Principle

If you have more items than containers, at least one container must hold more than one
item. Applied to compression:

- **Items**: 2^n strings of length n
- **Containers**: 2^n - 1 programs shorter than n
- **Conclusion**: At least one string has no shorter representation

### 2.3 Kolmogorov Complexity

The Kolmogorov complexity K(s) of a string s is the length of the shortest program
that outputs s. Our results show that most strings have K(s) ~ |s|---they are
*incompressible*. Only strings with exploitable structure (patterns, repetition)
have K(s) << |s|.

## 3. Formalization in ACL2

### 3.1 Counting Functions

We define two core functions in `counting.lisp`:

```lisp
(defun count-strings (n)
  (expt 2 n))

(defun count-programs-shorter (n)
  (if (zp n) 0
    (+ (expt 2 (- n 1))
       (count-programs-shorter (- n 1)))))
```

The function `count-strings` directly computes 2^n. The function
`count-programs-shorter` recursively sums 2^0 + 2^1 + ... + 2^(n-1).

### 3.2 Geometric Sum Formula

The key lemma equates the recursive sum with the closed form:

**Theorem (Geometric Sum).** For all natural numbers n:

```
count-programs-shorter(n) = 2^n - 1
```

This is proved by induction on n. The base case (n=0) gives 0 = 2^0 - 1 = 0.
The inductive step uses the fact that 2^n + (2^n - 1) = 2^(n+1) - 1.

```lisp
(defthm count-programs-formula
  (equal (count-programs-shorter n)
         (if (zp n) 0 (- (expt 2 n) 1)))
  :hints (("Goal" :induct (count-programs-shorter n))))
```

### 3.3 Pigeonhole Theorem

Using the formula, we prove the main result:

**Theorem (Pigeonhole).** For all positive n: `count-programs-shorter(n) < count-strings(n)`,
i.e., 2^n - 1 < 2^n.

This means at least one n-bit string has no shorter representation.

### 3.4 Compression Fraction Bound

We derive the quantitative bound:

**Theorem (Compression Fraction).** For natural n, positive c with c < n:

```
count-programs-shorter(n-c) < count-strings(n) / 2^c
```

This says at most 1/2^c of n-bit strings can compress by c bits. Concrete instances:

- c = 1: at most 1/2 compress to n-1 bits
- c = 2: at most 1/4 compress to n-2 bits
- c = 10: at most 1/1024 (~0.1%) compress by 10 bits

## 4. Concrete Examples

### 4.1 Repetitive Strings

We define `repeat-bit(b, n)` which generates a list of n copies of bit b.
A repetitive string of length n can be described by:

- Opcode "REPEAT": 2 bits
- Which bit to repeat: 1 bit
- The count n: floor(log2(n)) + 1 bits

Total description: 4 + floor(log2(n)) bits, which is O(log n).

### 4.2 Alternating Strings

We define `alternating(n)` which generates the pattern 0101... of length n.
The description length is identical: 4 + floor(log2(n)) bits.

### 4.3 Compression Ratios

For repetitive/alternating strings:

| n         | Description bits | Ratio    |
|-----------|-----------------|----------|
| 100       | 10              | 10:1     |
| 1,000     | 13              | 77:1     |
| 1,000,000 | 23              | 43,000:1 |

## 5. Proof Strategy

### 5.1 Induction on Natural Numbers

ACL2's primary proof technique is induction. For `count-programs-shorter`, ACL2
automatically selects induction on the recursive structure of the function. The arithmetic-5
library handles the algebraic manipulations in the inductive step.

### 5.2 Arithmetic Reasoning

The `arithmetic-5/top` community book provides powerful support for reasoning about
exponentiation, division, and inequalities. This was essential for proving the fraction
bounds and compression ratio results.

### 5.3 Challenges Encountered

The main challenges were:

1. Handling non-natural inputs: ACL2 functions must be total, so `count-programs-shorter`
   returns 0 for non-natural inputs via `(zp n)`. The formula theorem must account
   for this with a conditional.
2. Fraction arithmetic: Proving 2^(n-c)/2^n = 1/2^c required careful use of the
   arithmetic library.
3. Logarithm properties: Defining `ilog2` and proving it grows slower than n
   required explicit induction hints.

## 6. Related Work

### 6.1 Kolmogorov Complexity Formalizations

Prior formalizations of Kolmogorov complexity exist in Coq and Isabelle/HOL. Our work
takes a more elementary approach, focusing on the counting argument rather than the full
theory of algorithmic information.

### 6.2 Compression Theory

Shannon's source coding theorem (1948) establishes entropy as the fundamental limit of
lossless compression. Our results are complementary: Shannon's theorem characterizes
the average-case limit for a known source distribution, while our pigeonhole argument
gives worst-case limits independent of any distribution.

## 7. Conclusions and Future Work

We successfully formalized compression limits in ACL2, proving three main results:
the counting argument, the pigeonhole principle for compression, and concrete examples
of compressible string classes.

Future extensions could include:

- Formalizing the characterization of incompressible strings
- Extending to larger alphabets (alphabet size k > 2)
- Connecting to information-theoretic entropy bounds
- Formalizing the uncomputability of Kolmogorov complexity
