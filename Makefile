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
	rm -f books/*.cert books/*.lx64fsl books/*.fasl books/*.dx64fsl books/*.dat books/*.acl2x books/*.port books/*.out books/*.time
