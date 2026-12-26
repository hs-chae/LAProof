Cholesky return status
======================

The status describes the **computed diagonal**. It is 1 when every computed
diagonal is finite and positive, 0 when every diagonal is finite and at least
one is a signed zero, and -1 when any diagonal is nonfinite. An error takes
priority over a zero. All factorization loops still run; the upper-triangle
arithmetic and storage order are unchanged.

The previous accumulator multiplied the `frexp` mantissas. On an identity
matrix each mantissa is 0.5, so binary64 round-to-nearest-even makes that product
zero at dimension 1075. The upper-triangular factor is still exactly the identity,
but the return status is 0 and `densematn_cfactor_and_solve` exits with code 37.
The integer classification returns 1 for both dimensions 1074 and 1075, and both
solves produce an all-ones solution.

`accuracy_proofs/cholesky_status.v` defines the list classification independently
of a floating-point product. Its prefix, success, zero, and error lemmas apply to
arbitrary lists and lengths. `solve_model.v` connects it to matrix diagonals and
proves the successful-return implication and its converse for finite positive
computed diagonals under `cholesky_jik_spec`. Finite nonzero values need not be
positive in general: positivity additionally follows from the square-root
equation of the factorization. This does not assert that every exact SPD input
succeeds in floating-point arithmetic.

`C/verif_densemat_cholesky.v` proves the changed Clight bodies and loop prefix
invariants, including the wrapper and factor-and-solve path. The unused `frexp`
external specification is removed from the dense-matrix VSU imports.

With the normal project Rocq, VST, VCFloat and CompCert toolchain installed, run
`make` for the proof project and `make check-cholesky-status` for the native
tests. The latter includes fresh-process factor and solve checks, a small
nonidentity SPD matrix, signed zeros, nonfinite inputs, a negative square-root
input, and an error following a zero. The nonfinite tests are diagnostic cases;
they are not claims of exact-input SPD success.
