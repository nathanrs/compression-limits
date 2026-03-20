# Compression Limits in ACL2

Formal proof that lossless data compression has fundamental limits, verified in the ACL2 theorem prover. Uses counting arguments and the pigeonhole principle to show that most binary strings are incompressible, and that compression by c bits is possible for at most 1/2^c of all strings.

## Prerequisites

- [ACL2](https://www.cs.utexas.edu/users/moore/acl2/) installed and available on your `PATH`

```bash
# macOS
brew install acl2

# Verify installation
acl2 <<< '(good-bye)'
```

## Building

Certify all books in dependency order:

```bash
make all
```

Or certify individually:

```bash
make counting    # books/counting.lisp (no dependencies)
make pigeonhole  # books/pigeonhole.lisp (depends on counting)
make examples    # books/examples.lisp (depends on pigeonhole)
```

If you have ACL2 installed somewhere non-standard:

```bash
make all ACL2=/path/to/acl2
```

## Running Tests

```bash
make test
```

This certifies all books first, then runs the test files in `tests/`.

## Verifying Proofs (QED)

Each book produces a `.cert` file on successful certification. To confirm everything proved:

```bash
make all
ls books/*.cert
```

You should see:

```
books/compression-limits.cert
books/counting.cert
books/examples.cert
books/pigeonhole.cert
```

If a `.cert` file exists, every `defthm` in that book was accepted by ACL2 (QED). You can also inspect the build output directly -- look for `"Q.E.D."` after each theorem and `Summary` lines confirming certification.

To re-verify from scratch:

```bash
make clean
make all
```

## Project Structure

```
books/
  counting.lisp            # 2^n strings, 2^n-1 shorter programs, geometric sum
  pigeonhole.lisp          # Pigeonhole theorem, compression fraction bounds
  examples.lisp            # Repetitive/alternating strings compress to O(log n)
  compression-limits.lisp  # Top-level book combining all results
tests/
  test-counting.lisp       # assert-event tests for counting functions
  test-pigeonhole.lisp     # assert-event tests for pigeonhole results
  test-examples.lisp       # assert-event tests for examples
docs/
  plan.md                  # Full design document and implementation plan
  report.md                # Project report
```
