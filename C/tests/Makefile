CC ?= cc
CFLAGS ?= -O2

.PHONY: check clean
cholesky_status: cholesky_status.c ../src/densemat.c ../src/alloc.c
	$(CC) $(CFLAGS) -std=c11 -fno-fast-math -ffp-contract=off -I../include $^ -lm -o $@

check: cholesky_status
	python3 check_cholesky_status.py ./cholesky_status

clean:
	$(RM) cholesky_status
