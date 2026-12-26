From Stdlib Require Import List ZArith.
From compcert Require Import lib.Floats lib.Integers.
From vcfloat Require Import FPStdLib FPStdCompCert.
From LAProof.accuracy_proofs Require Import preamble cholesky_status solve_model.
Import ListNotations FPStdLib matrix fintype.
Open Scope Z_scope.

Lemma arbitrarily_many_finite_nonzero_pivots {t:FPStdLib.type}
    (x:ftype t) (n:nat)
    (HF:@Binary.is_finite_strict (fprec t) (femax t) x = true) :
  CholeskyStatus.status (List.repeat x n) = 1.
Proof.
  apply CholeskyStatus.status_success.
  induction n; constructor; auto.
Qed.

Example identity_1074_status :
  CholeskyStatus.status (List.repeat (Zconst Tdouble 1) 1074) = 1.
Proof. apply arbitrarily_many_finite_nonzero_pivots. reflexivity. Qed.

Example identity_1075_status :
  CholeskyStatus.status (List.repeat (Zconst Tdouble 1) 1075) = 1.
Proof. apply arbitrarily_many_finite_nonzero_pivots. reflexivity. Qed.

(* A nonzero classification alone does not imply a positive sign.
   The functional Cholesky theorem additionally uses the square-root equation. *)
Example negative_finite_is_nonzero :
  CholeskyStatus.diagonal_class (Zconst Tdouble (-1)) = 1.
Proof. reflexivity. Qed.

Definition test_nan : ftype Tdouble := Float.of_bits (Int64.repr 0x7ff8000000000000).
Example error_after_zero :
  CholeskyStatus.status [Zconst Tdouble 0; test_nan] = -1.
Proof. vm_compute. reflexivity. Qed.

Example zero_after_error :
  CholeskyStatus.status [test_nan; Zconst Tdouble 0] = -1.
Proof. vm_compute. reflexivity. Qed.

Theorem use_computed_positive_diagonals [n]
    (A R: 'M[ftype Tdouble]_n)
    (HJ:cholesky_jik_spec A R)
    (HP:forall i, Binary.is_finite (R i i) = true /\ (0 < FT2R (R i i))%Re) :
  cholesky_return R = 1.
Proof. exact (cholesky_return_positive A R HJ HP). Qed.
