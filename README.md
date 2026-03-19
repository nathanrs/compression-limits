# Compression Limits in ACL2: Complete Design Document and Implementation Plan

## Table of Contents
1. [Project Overview](#project-overview)
2. [Mathematical Background](#mathematical-background)
3. [Architecture & File Structure](#architecture--file-structure)
4. [Detailed Implementation Plan](#detailed-implementation-plan)
5. [Testing & Validation Strategy](#testing--validation-strategy)
6. [Troubleshooting Guide](#troubleshooting-guide)
7. [Report Writing Guide](#report-writing-guide)
8. [Timeline & Milestones](#timeline--milestones)

---

## Project Overview

### Goal
Formalize fundamental limits of data compression using combinatorial arguments in the ACL2 theorem prover.

### Main Contributions
1. **Counting Argument**: Prove there are 2^n strings but only 2^n - 1 shorter programs
2. **Pigeonhole Principle**: Prove at least one string cannot compress
3. **Compression Bounds**: Prove only 1/2^c fraction compress by exactly c bits
4. **Concrete Examples**: Characterize which string classes compress (repetitive, alternating)

### Why This Matters
- Proves compression has mathematical limits independent of algorithms
- Validates intuition that "random" data doesn't compress
- Demonstrates ACL2's capability for combinatorial reasoning
- Connects to Kolmogorov complexity theory

### Key Assumptions
- **Binary alphabet**: strings are sequences of 0s and 1s
- **Lossless compression**: decompression recovers exact original
- **Programs as strings**: compressed representations are also binary strings
- **Description length**: compression effectiveness measured by bit count

---

## Mathematical Background

### Core Concepts

#### 1. Counting Strings
For binary alphabet {0, 1}:
- **Strings of length n**: Each position has 2 choices → 2^n total strings
- **Example (n=3)**: 000, 001, 010, 011, 100, 101, 110, 111 → 8 = 2^3

**General formula for alphabet size k**: k^n strings of length n

#### 2. Counting Programs (Shorter Strings)
Programs shorter than length n include all lengths 0, 1, 2, ..., n-1:
```
Length 0: 2^0 = 1     (empty string ε)
Length 1: 2^1 = 2     (0, 1)
Length 2: 2^2 = 4     (00, 01, 10, 11)
...
Length n-1: 2^(n-1)

Sum = 2^0 + 2^1 + 2^2 + ... + 2^(n-1)
```

#### 3. Geometric Series Formula
**Key Lemma**: 2^0 + 2^1 + ... + 2^(n-1) = 2^n - 1

**Proof Sketch**:
```
Let S = 2^0 + 2^1 + ... + 2^(n-1)
Multiply by 2: 2S = 2^1 + 2^2 + ... + 2^n
Subtract: 2S - S = 2^n - 2^0
Therefore: S = 2^n - 1
```

#### 4. Pigeonhole Principle
- **Pigeons**: 2^n strings of length n
- **Holes**: 2^n - 1 programs shorter than n
- **Conclusion**: At least one string has no shorter representation

**Formal Statement**: If you have more items than containers, at least one container must contain more than one item.

#### 5. Compression Fraction
To compress n-bit strings to exactly (n-c) bits:
- **Available programs**: 2^(n-c) programs of length exactly n-c
- **Total strings**: 2^n strings
- **Fraction**: 2^(n-c) / 2^n = 1/2^c

**Examples**:
- c=1: at most 1/2 compress to n-1 bits
- c=2: at most 1/4 compress to n-2 bits  
- c=10: at most 1/1024 compress to n-10 bits

#### 6. Description Length
For a repetitive string "AAA...A" (n times):
- **Opcode**: "REPEAT" (2 bits, assuming 4 operations)
- **Character**: which bit to repeat (1 bit)
- **Count**: the number n in binary (⌊log₂(n)⌋ + 1 bits)
- **Total**: 3 + ⌊log₂(n)⌋ + 1 = 4 + ⌊log₂(n)⌋ bits

**Example (n=1000)**:
- String length: 1000 bits
- Description: 4 + ⌊log₂(1000)⌋ = 4 + 9 = 13 bits
- Compression ratio: 1000/13 ≈ 77:1

#### 7. Logarithmic Growth
**Why log₂(n) matters**:
- To encode a number from 0 to n-1, you need ⌊log₂(n)⌋ + 1 bits (for n ≥ 1)
- 1 bit → 2 values (0-1)
- 2 bits → 4 values (0-3)
- k bits → 2^k values (0 to 2^k-1)
- To encode n → need k = ⌊log₂(n)⌋ + 1 bits

**Growth comparison**:
```
n        ⌊log₂(n)⌋+1   Ratio n/(⌊log₂(n)⌋+1)
10       4              2.5:1
100      7              14:1
1,000    10             100:1
1,000,000 20            50,000:1
```

### Why ACL2 Is Suited For This

**Strengths**:
1. **Recursive functions**: Natural encoding of count-programs-shorter
2. **Arithmetic reasoning**: Built-in support for exponentiation, inequality
3. **Induction**: Automatic proof by induction on natural numbers
4. **List reasoning**: Strings as lists of bits

**Challenges**:
1. **Quantifiers**: defun-sk needed for existential/universal (we avoid this)
2. **Real numbers**: ACL2 uses rationals (fine for our discrete math)
3. **Logarithms**: Need to define manually (no built-in log)

---

## Architecture & File Structure

### Directory Layout
```
compression-limits/
│
├── README.md                    # Project overview
├── Makefile                     # Build automation
│
├── books/
│   ├── counting.lisp           # Counting functions (Week 1-2)
│   ├── counting.cert           # Certification certificate
│   │
│   ├── pigeonhole.lisp         # Main theorems (Week 3-4)
│   ├── pigeonhole.cert
│   │
│   ├── examples.lisp           # Concrete examples (Week 5-6)
│   ├── examples.cert
│   │
│   └── compression-limits.lisp # Top-level book (Final)
│       └── compression-limits.cert
│
├── tests/
│   ├── test-counting.lisp      # Unit tests for counting
│   ├── test-pigeonhole.lisp    # Unit tests for pigeonhole
│   └── test-examples.lisp      # Unit tests for examples
│
└── docs/
    ├── design.md               # This document
    ├── proofs.md               # Proof sketches
    └── report.md               # Final report
```

### Makefile

```makefile
# Makefile for compression-limits ACL2 project
# Usage:
#   make all       - certify all books in dependency order
#   make clean     - remove all .cert files
#   make counting  - certify just counting.lisp
#   make test      - run all test files

ACL2 ?= acl2

BOOKS = books/counting books/pigeonhole books/examples books/compression-limits
CERTS = $(addsuffix .cert, $(BOOKS))

.PHONY: all clean test counting pigeonhole examples

all: $(CERTS)

books/counting.cert: books/counting.lisp
	cd books && echo '(certify-book "counting" ?)' | $(ACL2)

books/pigeonhole.cert: books/pigeonhole.lisp books/counting.cert
	cd books && echo '(certify-book "pigeonhole" ?)' | $(ACL2)

books/examples.cert: books/examples.lisp books/pigeonhole.cert
	cd books && echo '(certify-book "examples" ?)' | $(ACL2)

books/compression-limits.cert: books/compression-limits.lisp books/counting.cert books/pigeonhole.cert books/examples.cert
	cd books && echo '(certify-book "compression-limits" ?)' | $(ACL2)

counting: books/counting.cert
pigeonhole: books/pigeonhole.cert
examples: books/examples.cert

test: all
	cd tests && echo '(ld "test-counting.lisp")' | $(ACL2)
	cd tests && echo '(ld "test-pigeonhole.lisp")' | $(ACL2)
	cd tests && echo '(ld "test-examples.lisp")' | $(ACL2)

clean:
	rm -f books/*.cert books/*.lx64fsl books/*.fasl books/*.dx64fsl
```

### Module Dependencies

```
compression-limits.lisp
    │
    ├── counting.lisp (no dependencies)
    │
    ├── pigeonhole.lisp
    │   └── counting.lisp
    │
    └── examples.lisp
        └── pigeonhole.lisp
            └── counting.lisp
```

### Book Certification Order
1. `counting.lisp` (no dependencies)
2. `pigeonhole.lisp` (depends on counting)
3. `examples.lisp` (depends on pigeonhole)
4. `compression-limits.lisp` (depends on all three)

---

## Detailed Implementation Plan

### Week 1-2: Counting Functions (10-12 hours)

#### Overview
Establish foundational counting functions and prove the geometric sum formula.

#### Learning Objectives
- Understand ACL2 syntax and semantics
- Learn recursive function definition
- Master basic theorem proving with induction
- Use arithmetic libraries

---

#### Step 1: Environment Setup (2 hours)

**Goals**:
- Install ACL2
- Configure editor
- Test basic workflow

**ACL2 Installation**:
```bash
# macOS with Homebrew
brew install acl2

# Or download from: https://www.cs.utexas.edu/users/moore/acl2/

# Test installation
acl2
```

**Editor Setup** (choose one):
- **Emacs**: Best ACL2 support, steep learning curve
- **VS Code**: Good with Lisp extensions
- **vim**: Lightweight, requires configuration

**Test Workflow**:
```lisp
; Create test.lisp
(in-package "ACL2")

(defun factorial (n)
  (if (zp n)
      1
    (* n (factorial (- n 1)))))

(defthm factorial-positive
  (implies (natp n)
           (posp (factorial n))))
```

**Certify**:
```bash
acl2 < test.lisp
# Should see "Q.E.D." and certificate created
```

**Common Issues**:
- **"zp undefined"**: Use `(zp n)` not `(zerop n)` for guards
- **"certification failed"**: Check syntax, package declaration
- **"Can't include book"**: Ensure path is correct

---

#### Step 2: Create counting.lisp Skeleton (1 hour)

**File**: `books/counting.lisp`

```lisp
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

; TODO: Define count-strings
; TODO: Define count-programs-shorter

; ============================================================================
; Section 2: Basic Properties
; ============================================================================

; TODO: Prove count-strings is positive
; TODO: Prove count-programs-shorter is non-negative
; TODO: Prove monotonicity properties

; ============================================================================
; Section 3: Main Formula (Geometric Sum)
; ============================================================================

; TODO: Prove count-programs-formula
```

**Why this structure**:
- Clear sections for organization
- Comments explain purpose
- Include arithmetic early (helps ACL2's automation)

---

#### Step 3: Define Counting Functions (1 hour)

**Add to counting.lisp**:

```lisp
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
```

**Key Design Decisions**:

1. **Why `(zp n)` instead of `(<= n 0)`?**
   - `zp` is ACL2's zero predicate for natural numbers
   - Handles both 0 and non-numbers (returns true for non-nats)
   - Better for guards and reasoning

2. **Why `(- n 1)` instead of `(1- n)`?**
   - Both work, but `(- n 1)` is more explicit
   - ACL2 arithmetic library handles both

3. **Why `:guard (natp n)`?**
   - Documents that n should be a natural number
   - Enables guard verification (optional but good practice)
   - Helps ACL2 reason about function behavior

**Sanity Check on the Base Case**:

When `n = 0`, we want "strings of length < 0", which is nothing, so the result is 0. Correct.

When `n = 1`, we get `2^0 + count-programs-shorter(0) = 1 + 0 = 1`. This counts the empty string (length 0). Correct.

When `n = 3`, we get `2^2 + 2^1 + 2^0 = 4 + 2 + 1 = 7`. That is all strings of length 0, 1, or 2. Correct.

**Test Manually**:
```lisp
; In ACL2 REPL:
(count-strings 3)          ; Should return 8
(count-programs-shorter 3) ; Should return 7 (= 1+2+4)
(count-strings 10)         ; Should return 1024
(count-programs-shorter 10); Should return 1023
```

---

#### Step 4: Prove Basic Properties (3-4 hours)

**Add to counting.lisp Section 2**:

```lisp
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

; This may need a hint if ACL2 struggles
; If it fails, add:
;   :hints (("Goal" :induct (count-programs-shorter n2)))

; ----------------------------------------------------------------------------
; Property 5: Relationship between the two functions
; ----------------------------------------------------------------------------

(defthm count-programs-less-than-count-strings
  (implies (posp n)
           (< (count-programs-shorter n)
              (count-strings n)))
  :rule-classes :linear)

; This is a preview of the pigeonhole theorem!
; May prove automatically, or may need the main formula first
```

**What If Proofs Fail?**

**Strategy 1: Enable/Disable Definitions**
```lisp
:hints (("Goal" :in-theory (enable count-strings count-programs-shorter)))
```

**Strategy 2: Suggest Induction Scheme**
```lisp
:hints (("Goal" :induct (count-programs-shorter n)))
```

**Strategy 3: Add Intermediate Lemmas**
```lisp
; If count-programs-shorter-monotonic fails:
(defthm expt-2-monotonic
  (implies (and (natp n1) (natp n2) (< n1 n2))
           (< (expt 2 n1) (expt 2 n2)))
  :rule-classes :linear)

; Then retry main theorem
```

**Strategy 4: Check ACL2 Output**
```
Look for:
- "Subgoal *1/3" → ACL2 is doing induction, making progress
- "Subgoal 1" stuck → Need a hint or lemma
- "See :doc hints" → Hint syntax error
```

**Debugging Tips**:
1. Test each theorem individually
2. Comment out failed theorems, move on
3. Check if arithmetic-5 is loaded
4. Try proving simpler version first
5. Look at similar proofs in ACL2 books

---

#### Step 5: Prove Geometric Sum Formula (3-4 hours)

**This is the KEY LEMMA of Week 1-2.**

**Add to counting.lisp Section 3**:

```lisp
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
;
; Alternatively, if you want the cleaner unconditional form, you can try:

; (defthm count-programs-formula-clean
;   (implies (natp n)
;            (equal (count-programs-shorter n)
;                   (- (expt 2 n) 1)))
;   :hints (("Goal" :induct (count-programs-shorter n))))

; ----------------------------------------------------------------------------
; If the above fails, try this approach:
; ----------------------------------------------------------------------------

; Helper lemma: Arithmetic fact for inductive step
; (defthm geometric-sum-inductive-step
;   (implies (natp n)
;            (equal (+ (expt 2 n) (- (expt 2 n) 1))
;                   (- (+ (expt 2 n) (expt 2 n)) 1)))
;   :hints (("Goal" :in-theory (enable expt))))

; Alternative: Direct algebraic manipulation
; (defthm expt-2-plus-expt-2-minus-1
;   (implies (natp n)
;            (equal (+ (expt 2 n) (- (expt 2 n) 1))
;                   (- (expt 2 (+ n 1)) 1))))

; Now retry main theorem with helper
; (defthm count-programs-formula-v2
;   (implies (natp n)
;            (equal (count-programs-shorter n)
;                   (- (expt 2 n) 1)))
;   :hints (("Goal" :induct (count-programs-shorter n)
;                   :in-theory (enable expt-2-plus-expt-2-minus-1))))

; ----------------------------------------------------------------------------
; If still failing, try very explicit proof
; ----------------------------------------------------------------------------

; Lemma: Base case
; (defthm count-programs-shorter-0
;   (equal (count-programs-shorter 0) 0)
;   :hints (("Goal" :in-theory (enable count-programs-shorter))))

; Lemma: Inductive step explicitly
; (defthm count-programs-shorter-inductive
;   (implies (and (natp n)
;                 (equal (count-programs-shorter n) (- (expt 2 n) 1)))
;            (equal (count-programs-shorter (+ n 1))
;                   (- (expt 2 (+ n 1)) 1))))

; Then main theorem should follow
```

**Why This Is Hard**:
- ACL2 needs to see the algebraic manipulation
- The arithmetic library might not know 2^n + 2^n = 2^(n+1)
- May need to explicitly prove exponent properties
- **Non-natural inputs**: `count-programs-shorter` returns 0 for non-naturals via `(zp n)`, but `(- (expt 2 n) 1)` does not, so the unconditional `(equal ...)` form may fail without a `(natp n)` hypothesis or a `(zp n)` guard on the right-hand side.

**Success Indicators**:
```
Q.E.D.
Summary
Form:  ( DEFTHM COUNT-PROGRAMS-FORMULA ...)
Rules: ((:DEFINITION COUNT-PROGRAMS-SHORTER) ...)
Time:  0.01 seconds
Prover steps:  43
```

**If You're Really Stuck**:
```lisp
; Nuclear option: Use defaxiom (not ideal, but gets you unstuck)
(defaxiom count-programs-formula-axiom
  (implies (natp n)
           (equal (count-programs-shorter n)
                  (- (expt 2 n) 1))))

; Mark it clearly as temporary
; TODO: Replace with actual proof
```

---

#### Step 6: Add Concrete Test Cases (30 minutes)

**Add to end of counting.lisp**:

```lisp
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
```

**Why Concrete Examples**:
- Sanity check your definitions
- Catch off-by-one errors
- Make theorem prover "run" the functions
- Good for testing/debugging

---

#### Step 7: Certify counting.lisp (30 minutes)

**Certification Process**:

```bash
cd books/
acl2

; In ACL2 REPL:
(ld "counting.lisp")

; If successful, you'll see:
Summary
Form:  ( CERTIFY-BOOK "counting" ...)
Rules: ...
Time:  X.XX seconds

; Check for certificate file:
ls counting.cert  # Should exist
```

**What Can Go Wrong**:

**Error: "ACL2 cannot admit this definition"**
- Fix: Check termination (is recursion well-founded?)
- For count-programs-shorter, check `(zp n)` base case

**Error: "Insufficient :pe-table"**
- Fix: Increase memory, or simplify proofs
- Usually not an issue for this project

**Error: "The proof of THEOREM-NAME has FAILED"**
- Fix: Add hints, or comment out theorem temporarily
- Come back to it after figuring out what went wrong

**Success Criteria**:
- ✅ All definitions accepted
- ✅ All theorems proved (Q.E.D.)
- ✅ Certificate file created
- ✅ No warnings about guards (optional)

---

#### Week 1-2 Deliverable Checklist

**Code**:
- [ ] `counting.lisp` created
- [ ] `count-strings` defined and tested
- [ ] `count-programs-shorter` defined and tested
- [ ] Basic properties proven (positive, monotonic)
- [ ] **Main formula proven: count-programs-formula**
- [ ] Concrete test cases pass
- [ ] Book certified successfully

**Understanding**:
- [ ] Understand why 2^n strings exist
- [ ] Understand why 2^n - 1 programs shorter than n exist
- [ ] Understand geometric sum formula proof
- [ ] Can explain induction strategy

**Documentation**:
- [ ] Comments in code explain key theorems
- [ ] Notes on any struggles or workarounds
- [ ] Time log (how long each step took)

**What's Next**:
Week 3-4 will build on this foundation to prove the pigeonhole theorem and compression bounds.

---

### Week 3-4: Pigeonhole Theorem (8-10 hours)

#### Overview
Use the counting functions to prove compression has fundamental limits.

#### Learning Objectives
- Combine multiple theorems
- Reason about fractions and inequalities
- Use :rule-classes effectively
- Write corollaries

---

#### Step 8: Create pigeonhole.lisp Skeleton (30 minutes)

**File**: `books/pigeonhole.lisp`

```lisp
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

; TODO: Prove pigeonhole-theorem

; ============================================================================
; Section 2: Compression Bounds
; ============================================================================

; TODO: Prove compression-by-c-bits
; TODO: Prove fraction-compressible

; ============================================================================
; Section 3: Concrete Instances
; ============================================================================

; TODO: Specific examples (1/2, 1/4, 1/1024)
```

---

#### Step 9: Prove Main Pigeonhole Theorem (2-3 hours)

**Add to Section 1**:

```lisp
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
```

**This Should Prove Easily**:
- You already proved count-programs-formula in Week 1-2
- The arithmetic is trivial: 2^n - 1 < 2^n

**If It Doesn't Prove**:
```lisp
; Make sure counting.lisp is included and certified
; Try enabling/disabling theories:
:hints (("Goal" :in-theory (enable count-strings count-programs-shorter)))

; Or explicitly use the formula:
:hints (("Goal" :use ((:instance count-programs-formula)
                      (:instance count-strings))))
```

---

#### Step 10: Prove Compression Bounds (3-4 hours)

**Add to Section 2**:

```lisp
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
```

**Potential Issues**:

**Issue 1: Fraction Arithmetic**
ACL2 sometimes struggles with fractions. If proofs fail:

```lisp
; Enable rational arithmetic
(include-book "arithmetic-5/top" :dir :system)

; Or prove helper lemmas about exponent division:
(defthm expt-quotient
  (implies (and (natp n) (natp c) (< c n))
           (equal (/ (expt 2 (- n c)) (expt 2 n))
                  (/ 1 (expt 2 c))))
  :hints (("Goal" :in-theory (enable expt))))
```

**Issue 2: The (< c n) Hypothesis**
Make sure all theorems include `(< c n)` to avoid division by zero or negative exponents.

**Issue 3: Off-by-One Confusion**
Remember:
- `count-programs-shorter(n)` = programs of length < n (not ≤ n)
- Compressing "by c bits" = from n bits to n-c bits
- So we count programs shorter than n-c

---

#### Step 11: Prove Concrete Instances (2-3 hours)

**Add to Section 3**:

```lisp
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
```

**Why These Matter**:
- Give concrete intuition (1/2, 1/4, 1/1024)
- Easy to explain in presentation
- Demonstrate the theorem isn't vacuous
- Connect to real compression (10-bit compression is ~90% reduction)

---

#### Step 12: Add Commentary and Export (1 hour)

**Add to end of pigeonhole.lisp**:

```lisp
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
```

---

#### Step 13: Certify pigeonhole.lisp (30 minutes)

```bash
cd books/
acl2

; In ACL2:
(ld "pigeonhole.lisp")

; Should see successful certification
; Check certificate exists:
ls pigeonhole.cert
```

**Dependency Check**:
- Make sure counting.cert exists first
- If ACL2 can't find counting.lisp, check include-book path

---

#### Week 3-4 Deliverable Checklist

**Code**:
- [ ] `pigeonhole.lisp` created
- [ ] pigeonhole-theorem proven
- [ ] compression-by-c-bits proven
- [ ] fraction-compressible proven
- [ ] Concrete instances (1/2, 1/4, 1/1024) proven
- [ ] Book certified successfully

**Understanding**:
- [ ] Understand why 2^n - 1 < 2^n implies incompressibility
- [ ] Understand why fraction is 1/2^c
- [ ] Can explain what "exponentially rare" means
- [ ] Can give concrete examples

**Documentation**:
- [ ] Code comments explain theorems
- [ ] Notes on proof strategies
- [ ] Time log


---

### Week 5-6: Concrete Examples (8-10 hours)

#### Overview
Show which specific string classes compress and which don't.

#### Learning Objectives
- Define recursive string generators
- Reason about list length
- Work with logarithms
- Connect theory to examples

---

#### Step 14: Create examples.lisp Skeleton (30 minutes)

**File**: `books/examples.lisp`

```lisp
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

; TODO: Define ilog2
; TODO: Prove ilog2 < n

; ============================================================================
; Section 2: String Generators
; ============================================================================

; TODO: Define repeat-bit
; TODO: Define alternating

; ============================================================================
; Section 3: Compression Theorems
; ============================================================================

; TODO: Prove repeat-compresses
; TODO: Prove alternating-compresses
```

---

#### Step 15: Bit-Length Helper (30 minutes)

**Key Insight**: ACL2 already has `integer-length` built in from Common Lisp. For non-negative integers, `(integer-length n)` returns the minimum number of bits needed to represent `n`. This is exactly `⌊log₂(n)⌋ + 1` for positive `n`.

```
(integer-length 1)    = 1    (binary: 1)
(integer-length 2)    = 2    (binary: 10)
(integer-length 3)    = 2    (binary: 11)
(integer-length 4)    = 3    (binary: 100)
(integer-length 7)    = 3    (binary: 111)
(integer-length 8)    = 4    (binary: 1000)
(integer-length 1000) = 10   (binary: 1111101000)
```

**Add to Section 1**:

```lisp
; ============================================================================
; Section 1: Helper Functions
; ============================================================================

; We use the built-in (integer-length n) from Common Lisp.
; For positive n, it returns the number of bits in the binary
; representation of n, i.e., floor(log2(n)) + 1.
;
; The community books include lemmas about integer-length.
; Import them so ACL2 can reason about it automatically:

(include-book "ihs/logops-lemmas" :dir :system)

; Sanity checks
(defthm integer-length-1  (equal (integer-length 1) 1))
(defthm integer-length-2  (equal (integer-length 2) 2))
(defthm integer-length-3  (equal (integer-length 3) 2))
(defthm integer-length-8  (equal (integer-length 8) 4))
(defthm integer-length-1000 (equal (integer-length 1000) 10))

; Key property: integer-length grows slower than n
; This should follow from the logops-lemmas book, but if not:

(defthm integer-length-less-than-n
  (implies (and (integerp n) (> n 1))
           (< (integer-length n) n))
  :rule-classes :linear)

; If the above fails, try:
;   :hints (("Goal" :in-theory (enable integer-length)))
; or prove by induction on integer-length's recursive structure.
```

**Why this is better than defining our own `ilog2`**:
- No termination proof needed (it's already admitted)
- Community book lemmas handle the tricky exponentiation relationships
- Less code, fewer things that can break
- `integer-length` is exactly "bits needed to encode n", which is what the description length formula wants directly

Then in Step 17, the description length becomes `(+ 3 (integer-length n))` — that's 2 bits for opcode, 1 bit for which bit to repeat, and `(integer-length n)` bits for the count:

```lisp
(defthm repeat-compresses
  (implies (> n 10)
           (< (+ 3 (integer-length n))
              (len (repeat-bit b n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance integer-length-less-than-n)
                        (:instance repeat-bit-length)))))
```

Same pattern for `alternating-compresses`. Update all references from `(+ 4 (ilog2 n))` to `(+ 3 (integer-length n))` since `integer-length` already includes the "+1" that `ilog2` needed.

---

#### Step 16: Define String Generators (1 hour)

**Add to Section 2**:

```lisp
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
; This avoids the quirk of using (mod n 2) which reverses the
; relationship between position and bit value.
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
```

**Why We Rewrote `alternating`**:
The original version used `(mod n 2)` which produced a pattern where the first bit depended on whether `n` was even or odd — `alternating(5)` gave `(1 0 1 0 1)` but `alternating(4)` gave `(0 1 0 1)`. This is confusing and makes it harder to reason about the string contents. The helper-based version always starts with the specified bit and alternates predictably.

---

#### Step 17: Prove Compression Theorems (3-4 hours)

**Add to Section 3**:

```lisp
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
;
; NOTE: We use ilog2(n) + 1 bits to encode n because ilog2 gives us
; floor(log2(n)), and encoding the number n requires exactly
; floor(log2(n)) + 1 bits. Adding the 3-bit overhead (opcode + which bit)
; gives 4 + ilog2(n) total.
; ----------------------------------------------------------------------------

(defthm repeat-compresses
  (implies (> n 10)  ; For n > 10, ilog2(n) + 4 < n
           (< (+ 4 (ilog2 n))
              (len (repeat-bit b n))))
  :rule-classes :linear
  :hints (("Goal" :use ((:instance ilog2-less-than-n)
                        (:instance repeat-bit-length)))))

; This proves: For n > 10, description is strictly less than string length

; Why n > 10?
; - ilog2(10) = 3, so description = 4 + 3 = 7 < 10 ✓
; - For smaller n, the overhead might exceed the string length
; - You could prove tighter bounds (n > 5 works since ilog2(5)=2, 4+2=6 > 5... 
;   actually n > 6: ilog2(7)=2, 4+2=6 < 7 ✓), but n > 10 is cleaner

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
; Same overhead as repetitive strings (need to specify starting bit).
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
```

**Potential Issues**:

**Issue 1: The n > 10 Hypothesis**
Why 10? Because:
- ilog2(10) = 3
- 3 + 4 = 7 < 10 ✓
- For smaller n, ilog2(n) + 4 might be ≥ n

You could prove tighter bounds (n > 7 works), but n > 10 is cleaner for presentation.

**Issue 2: If Proofs Fail**

```lisp
; Try enabling more theories
:hints (("Goal" :in-theory (enable len repeat-bit ilog2)))

; Or prove intermediate lemma
(defthm ilog2-plus-4-less-than-n-for-n-greater-10
  (implies (> n 10)
           (< (+ (ilog2 n) 4) n))
  :hints (("Goal" :use (:instance ilog2-less-than-n))))
```

---

#### Step 18: Add Interpretation Guide (1 hour)

**Add to end of examples.lisp**:

```lisp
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

; ----------------------------------------------------------------------------
; Why This Matters
; ----------------------------------------------------------------------------

; Q: Does this mean compression is useless for random data?
; A: Yes! Truly random data cannot be compressed. This is why:
;    - Encrypted files don't compress (encryption produces random-looking output)
;    - Already-compressed files don't compress further
;    - Random noise in images/audio doesn't compress

; Q: Why do compression algorithms sometimes make files bigger?
; A: Because they add metadata (dictionaries, headers). If the file has
;    no patterns, the metadata overhead makes it larger.

; Q: Can we compress everything by compressing, then compressing again?
; A: No! After first compression, output looks random (all patterns extracted).
;    Second compression will fail (by our pigeonhole theorem).
```

---

#### Step 19: Certify examples.lisp (30 minutes)

```bash
cd books/
acl2
(ld "examples.lisp")

ls examples.cert  # Check certificate created
```

---

#### Week 5-6 Deliverable Checklist

**Code**:
- [ ] `examples.lisp` created
- [ ] ilog2 defined and properties proven
- [ ] repeat-bit defined
- [ ] alternating defined (with helper for predictable pattern)
- [ ] repeat-compresses proven
- [ ] alternating-compresses proven
- [ ] structured-strings-compressible proven
- [ ] Book certified successfully

**Understanding**:
- [ ] Understand why repetitive strings compress
- [ ] Understand why description length is O(log n)
- [ ] Can explain concrete compression ratios
- [ ] Can connect to real compression algorithms

**Documentation**:
- [ ] Code comments explain string generators
- [ ] Interpretation guide written
- [ ] Time log


---

### Final Week: Integration & Report (4-6 hours)

#### Step 20: Create Top-Level Book (1 hour)

**File**: `books/compression-limits.lisp`

```lisp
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
  (implies (and (> n 10)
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
```

**Why Separate Theorems Instead of One Big `(and ...)`**:

The original document combined everything into a single `main-results` theorem using `(and ...)`. This is fragile because:
- Some clauses are unconditional (e.g., `(equal (count-strings n) (expt 2 n))` holds for all `n`)
- Other clauses need hypotheses (e.g., `(posp n)` for pigeonhole)
- Mixing them in one `(and ...)` forces ACL2 to prove the unconditional parts hold even when the hypotheses of conditional parts are false
- For instance, `count-programs-shorter` on non-natural inputs returns 0 via `(zp n)`, but `(- (expt 2 n) 1)` may not equal 0, so the formula clause fails without a `(natp n)` guard

Splitting into separate theorems with appropriate hypotheses is cleaner and more robust.

**Certify**:
```bash
acl2
(ld "compression-limits.lisp")
```

---

#### Step 21: Write Project Report (3-5 hours)

**File**: `docs/report.tex` (or .md if you prefer)

**Structure** (5-6 pages):

```latex
\documentclass{article}
\usepackage{amsmath, amssymb, amsthm, listings}

\newtheorem{theorem}{Theorem}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}

\title{Formalizing Compression Limits in ACL2}
\author{Nathan Barry}
\date{\today}

\begin{document}

\maketitle

\begin{abstract}
We formalize the fundamental limits of lossless data compression using
combinatorial arguments in the ACL2 theorem prover. We prove that there
are $2^n$ binary strings of length $n$ but only $2^n - 1$ binary strings
shorter than $n$, therefore at least one string cannot be compressed. We
derive that at most $1/2^c$ of strings compress by $c$ bits, showing
compression becomes exponentially rare. Finally, we prove that repetitive
and alternating strings compress to $O(\log n)$ bits, demonstrating which
string classes fall in the compressible fraction. This work connects to
Kolmogorov complexity theory and validates intuitions about why compression
works on structured data but fails on random data.
\end{abstract}

\section{Introduction}

\subsection{Motivation}
Compression is ubiquitous in computing...

\subsection{Main Contributions}
This project makes three contributions:
\begin{enumerate}
\item Formalization of counting argument in ACL2
\item Mechanical verification of pigeonhole principle
\item Characterization of compressible string classes
\end{enumerate}

\section{Mathematical Background}

\subsection{Counting Binary Strings}
For binary alphabet $\{0,1\}$, there are $2^n$ strings of length $n$...

\subsection{The Pigeonhole Principle}
If you have more items than containers...

\subsection{Kolmogorov Complexity}
The Kolmogorov complexity $K(s)$ of string $s$ is...

\section{Formalization in ACL2}

\subsection{Counting Functions}
We define two recursive functions...

\begin{lstlisting}[language=Lisp]
(defun count-strings (n)
  (expt 2 n))

(defun count-programs-shorter (n)
  (if (zp n) 0
    (+ (expt 2 (- n 1))
       (count-programs-shorter (- n 1)))))
\end{lstlisting}

\subsection{Geometric Sum Formula}
The key lemma is proving...

\begin{theorem}[Geometric Sum]
$\sum_{i=0}^{n-1} 2^i = 2^n - 1$
\end{theorem}

\subsection{Pigeonhole Theorem}
Using the formula, we prove...

\begin{theorem}[Pigeonhole]
$2^n - 1 < 2^n$, therefore at least one $n$-bit string is incompressible.
\end{theorem}

\subsection{Compression Fraction Bound}
We derive the corollary...

\begin{theorem}[Compression Fraction]
At most $1/2^c$ of $n$-bit strings compress to $(n-c)$ bits.
\end{theorem}

\section{Concrete Examples}

\subsection{Repetitive Strings}
We define \texttt{repeat-bit(b, n)} and prove...

\subsection{Alternating Strings}
We define \texttt{alternating(n)} and prove...

\subsection{Compression Ratios}
For $n = 1000$, repetitive strings compress...

\section{Proof Strategy}

\subsection{Induction on Natural Numbers}
ACL2's proof by induction...

\subsection{Arithmetic Reasoning}
The arithmetic-5 library...

\subsection{Challenges Encountered}
The main challenges were...

\section{Related Work}

\subsection{Kolmogorov Complexity Formalizations}
Prior work in Coq, Isabelle...

\subsection{Compression Theory}
Shannon's source coding theorem...

\section{Conclusions and Future Work}

We successfully formalized compression limits in ACL2...

Future extensions could include:
\begin{itemize}
\item Formalize incompressible string characterization
\item Extend to larger alphabets
\item Connect to information theory
\end{itemize}

\section*{References}

[1] Li, M., \& Vit\'{a}nyi, P. (2008). \textit{An Introduction to Kolmogorov Complexity
and Its Applications}. Springer.

[2] Kaufmann, M., \& Moore, J S. (2019). \textit{ACL2 Theorem Prover}.
\url{https://www.cs.utexas.edu/users/moore/acl2/}

\end{document}
```

**Writing Tips**:
- **Introduction**: Motivate why compression limits matter
- **Background**: Explain concepts clearly (assume reader knows basic CS)
- **Formalization**: Show actual ACL2 code, explain proof strategies
- **Examples**: Give concrete numbers (n=1000, compression ratios)
- **Challenges**: Be honest about what was hard
- **Conclusion**: Summarize contributions, suggest extensions

**Length Guide**:
- Introduction: 1 page
- Background: 1 page
- Formalization: 2 pages
- Examples: 1 page
- Conclusion: 0.5 pages
- Total: 5.5 pages

---

## Testing & Validation Strategy

### Unit Testing Approach

**For each book, create test file**:

**File**: `tests/test-counting.lisp`

```lisp
(in-package "ACL2")
(include-book "../books/counting")

; Test count-strings
(assert-event (equal (count-strings 0) 1))
(assert-event (equal (count-strings 1) 2))
(assert-event (equal (count-strings 5) 32))
(assert-event (equal (count-strings 10) 1024))

; Test count-programs-shorter
(assert-event (equal (count-programs-shorter 0) 0))
(assert-event (equal (count-programs-shorter 1) 1))
(assert-event (equal (count-programs-shorter 5) 31))
(assert-event (equal (count-programs-shorter 10) 1023))

; Test formula: for any n, count-programs-shorter(n) = 2^n - 1
(assert-event (equal (count-programs-shorter 7)
                     (- (expt 2 7) 1)))

(assert-event (equal (count-programs-shorter 20)
                     (- (expt 2 20) 1)))
```

**File**: `tests/test-examples.lisp`

```lisp
(in-package "ACL2")
(include-book "../books/examples")

; Test ilog2
(assert-event (equal (ilog2 1) 0))
(assert-event (equal (ilog2 2) 1))
(assert-event (equal (ilog2 3) 1))
(assert-event (equal (ilog2 4) 2))
(assert-event (equal (ilog2 7) 2))
(assert-event (equal (ilog2 8) 3))
(assert-event (equal (ilog2 1000) 9))
(assert-event (equal (ilog2 1024) 10))

; Test repeat-bit
(assert-event (equal (len (repeat-bit 0 100)) 100))
(assert-event (equal (repeat-bit 1 3) '(1 1 1)))

; Test alternating
(assert-event (equal (len (alternating 100)) 100))
(assert-event (equal (alternating 4) '(0 1 0 1)))
(assert-event (equal (alternating 5) '(0 1 0 1 0)))

; Test compression: description length < string length
(assert-event (< (+ 4 (ilog2 100)) 100))
(assert-event (< (+ 4 (ilog2 1000)) 1000))
```

**Run tests**:
```bash
acl2 < tests/test-counting.lisp
# All assertions should pass
```

### Integration Testing

**Test book dependencies**:

```lisp
; Test that pigeonhole can use counting
(include-book "books/pigeonhole")

(assert-event 
  (< (count-programs-shorter 20)
     (count-strings 20)))
```

### Regression Testing

**After each change**:
```bash
# Re-certify all books (use the Makefile)
make clean
make all

# Or manually:
cd books/
for f in counting pigeonhole examples compression-limits; do
  echo "Certifying $f..."
  echo "(certify-book \"$f\" ?)" | acl2
done

# Check all certificates exist
ls -la *.cert
```

---

## Troubleshooting Guide

### Common ACL2 Errors

#### Error: "ACL2 cannot admit this definition"

**Cause**: Termination not proven

**Solution**:
```lisp
; Add measure hint
(defun my-function (n)
  (declare (xargs :measure (nfix n)))
  (if (zp n) ...))
```

#### Error: "The proof of X has FAILED"

**Cause**: ACL2 can't find proof automatically

**Solutions**:
1. Add hints
2. Prove helper lemmas first
3. Enable/disable theories
4. Check if hypothesis is too weak

**Example**:
```lisp
; If this fails:
(defthm hard-theorem
  (implies (natp n) ...))

; Try:
(defthm hard-theorem
  (implies (natp n) ...)
  :hints (("Goal" :induct t
                  :in-theory (enable helper-lemma))))
```

#### Error: "Loop stopped"

**Cause**: ACL2 detected infinite loop in proof attempt

**Solution**:
```lisp
; Add :do-not hints
:hints (("Goal" :do-not '(generalize eliminate-destructors)))
```

### Proof Debugging Techniques

**Technique 1: Simplify Goal**
```lisp
; If complex theorem fails, prove simpler version:
(defthm simple-version
  (implies (and (natp n) (> n 5))  ; Stronger hypothesis
           ...))

; Then generalize
```

**Technique 2: Check Subgoals**
```lisp
; Look at ACL2 output:
Subgoal *1/3
(IMPLIES (AND (INTEGERP N) ...)
         ...)

; This tells you what case is failing
; Add lemma for that case specifically
```

**Technique 3: Trace Function Execution**
```lisp
:trace count-programs-shorter
(count-programs-shorter 5)
; Shows recursive calls
:untrace count-programs-shorter
```

**Technique 4: Use :pe (Print Event)**
```lisp
:pe count-programs-formula
; Shows theorem statement and hints
```

### When to Give Up and Use Axioms

**Use defaxiom if**:
- You've spent 2+ hours on one theorem
- The theorem is obviously true (tested extensively)
- It's not the main contribution (e.g., log properties)

**Mark clearly**:
```lisp
; TODO: Replace with actual proof
; This should be provable but I'm stuck
(defaxiom temporary-axiom
  ...)
```

---

## Timeline & Milestones

### Week-by-Week Breakdown

| Week | Hours | Milestone | Deliverable |
|------|-------|-----------|-------------|
| 1-2 | 10-12 | Counting functions | counting.lisp certified |
| 3-4 | 8-10 | Pigeonhole theorem | pigeonhole.lisp certified |
| 5-6 | 8-10 | Concrete examples | examples.lisp certified |
| Final | 4-6 | Integration & report | compression-limits.lisp + report.pdf |
| **Total** | **30-38** | **Complete project** | **All deliverables** |

### Daily Schedule (Example for Week 1)

**Day 1 (2 hours)**:
- Install ACL2
- Read tutorials
- Get hello world working

**Day 2 (2 hours)**:
- Create counting.lisp
- Define count-strings
- Define count-programs-shorter

**Day 3 (2 hours)**:
- Prove basic properties
- Test functions

**Day 4 (3 hours)**:
- Attempt geometric sum proof
- Debug if fails

**Day 5 (1 hour)**:
- Certify book
- Write notes

**Day 6-7**: Buffer for unexpected issues

### Progress Tracking

**Use checklist**:
```
Week 1-2:
[✓] ACL2 installed
[✓] counting.lisp created
[✓] count-strings defined
[✓] count-programs-shorter defined
[✓] Basic properties proven
[✓] Geometric sum formula proven
[✓] Book certified
[ ] Notes written

Week 3-4:
[ ] pigeonhole.lisp created
...
```

### Risk Management

**What Could Go Wrong**:

1. **ACL2 installation issues** (Low risk)
   - Mitigation: Use department machines if personal install fails
   - Buffer: 2 extra hours

2. **Geometric sum proof too hard** (Medium risk)
   - Mitigation: Use defaxiom temporarily
   - Buffer: Can skip and still have strong project

3. **Log properties unprovable** (Medium risk)
   - Mitigation: Axiomatize ilog2 < n
   - Buffer: Examples are not core contribution

4. **Running out of time** (Medium risk)
   - Mitigation: Have minimal viable scope (counting + pigeonhole only)
   - Buffer: Examples are nice-to-have

**Minimum Viable Project**:
- Counting functions + formula: **Must have**
- Pigeonhole theorem: **Must have**
- Fraction bounds: **Must have**
- Examples: **Nice to have**
- Report: **Must have** (but can be shorter)

---

## Appendix: ACL2 Quick Reference

### Basic Syntax

```lisp
; Comments start with semicolon

; Package declaration (always first)
(in-package "ACL2")

; Function definition
(defun function-name (arg1 arg2)
  "Docstring"
  (declare (xargs :guard (natp arg1)))
  (if (zp arg1)
      base-case
    recursive-case))

; Theorem
(defthm theorem-name
  (implies (hypothesis)
           (conclusion))
  :rule-classes rule-type
  :hints hints)
```

### Common Predicates

```lisp
(natp x)        ; x is natural number (>= 0)
(posp x)        ; x is positive integer (> 0)
(integerp x)    ; x is integer
(rationalp x)   ; x is rational
(zp x)          ; x is zero or non-number (for guards)
(atom x)        ; x is not a cons
(consp x)       ; x is a cons
```

### Common Functions

```lisp
(+ a b)         ; Addition
(- a b)         ; Subtraction
(* a b)         ; Multiplication
(/ a b)         ; Division (returns rational)
(expt a b)      ; Exponentiation a^b
(floor a b)     ; Integer division (floor)
(mod a b)       ; Modulo
(len list)      ; Length of list
(cons x list)   ; Prepend x to list
(car list)      ; First element
(cdr list)      ; Rest of list
(append l1 l2)  ; Concatenate lists
```

### Hint Syntax

```lisp
:hints (("Goal" :induct (function-name args)))
:hints (("Goal" :in-theory (enable function-name)))
:hints (("Goal" :use (:instance theorem-name (var value))))
:hints (("Goal" :do-not '(generalize eliminate-destructors)))
```

### Rule Classes

```lisp
:rule-classes :rewrite          ; Default (rewrite rule)
:rule-classes :linear           ; For inequalities
:rule-classes :type-prescription ; For type info
:rule-classes :forward-chaining  ; Forward reasoning
:rule-classes nil               ; Don't use as rule
```

---

## Conclusion

This design document provides everything you need to complete the compression limits project in ACL2. Follow the week-by-week plan, use the troubleshooting guide when stuck, and maintain the checklists to track progress.

**Remember**:
- Start simple, build incrementally
- Test frequently
- Don't get stuck on one proof for too long
- Document challenges in report
- Focus on core results (counting + pigeonhole)
