# Arbitrary-order summation

`sum_any` permits permutations, arbitrary binary parenthesization and empty
branches. Its error bound therefore uses the number of inputs, rather than
the syntactic height of a derivation.

For a finite result, `sum_any_accuracy_l1` bounds the absolute error by
`g(n)` times the sum of the absolute input values. `sum_any_accuracy` gives
the corollary `g(n) * (n * max(0, |x1|, ..., |xn|))`. Here
`g(n) = (1 + default_rel)^n - 1`. Neither statement requires nonnegative
inputs or a fixed evaluation order.

At a nonempty binary join both child lengths are smaller than the parent
length. Finiteness of the result implies finiteness of the children, and
the relative error model for floating-point addition supplies the final
rounding step. Empty children have real value zero and consume no step.
Permutations preserve length, sum and absolute sum.

The former signed-maximum bound fails on binary64 inputs `-1` and
`-2^-54`: their rounded sum is `-1`, with error `2^-54`, but the signed
maximum initialized at zero gives an upper bound of zero.

`test_sum_any.v` checks this counterexample independently of the removed
admission, applies both corrected bounds, exercises permutations, different
parenthesizations and repeated empty branches, and checks that an overflow
result does not satisfy the finiteness hypothesis. It also builds an
actual COO representation using the negative inputs. Both proof files
and these regression theorems are included in the normal `make` build.
