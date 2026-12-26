(** Integer status for lists of computed Cholesky diagonal values.
    Only finite square roots are supplied by the factorization, so a finite
    nonzero computed diagonal is positive. Classification here is independent
    of a floating-point product and of the matrix dimension. *)
From Stdlib Require Import List ZArith Lia.
From vcfloat Require Import FPStdLib.
Import ListNotations FPStdLib.
Open Scope Z_scope.

Module CholeskyStatus.

Definition diagonal_class {t:FPStdLib.type} (x:ftype t) : Z :=
  match x with
  | Binary.B754_zero _ _ _ => 0
  | Binary.B754_finite _ _ _ _ _ _ => 1
  | _ => -1
  end.

Definition status {t:FPStdLib.type} (xs:list(ftype t)) : Z :=
  List.fold_right (fun x acc => Z.min (diagonal_class x) acc) 1 xs.

Lemma diagonal_cases {t} (x:ftype t) :
  diagonal_class x = -1 \/ diagonal_class x = 0 \/ diagonal_class x = 1.
Proof. destruct x; cbn; auto. Qed.

Lemma status_cases {t} (xs:list(ftype t)) :
  status xs = -1 \/ status xs = 0 \/ status xs = 1.
Proof.
  induction xs as [|x xs IH].
  - right; right; reflexivity.
  - change (Z.min (diagonal_class x) (status xs) = -1 \/
      Z.min (diagonal_class x) (status xs) = 0 \/
      Z.min (diagonal_class x) (status xs) = 1).
    destruct (diagonal_cases x) as [A|[A|A]];
      destruct IH as [B|[B|B]]; rewrite A,B; cbn; auto.
Qed.

Lemma status_bounds {t} (xs:list(ftype t)) : -1 <= status xs <= 1.
Proof. destruct (status_cases xs) as [H|[H|H]]; rewrite H; lia. Qed.

Lemma status_snoc {t} (xs:list(ftype t)) x :
  status (xs ++ [x]) = Z.min (status xs) (diagonal_class x).
Proof.
  induction xs as [|a xs IH].
  - cbn [status]. apply Z.min_comm.
  - change (Z.min (diagonal_class a) (status (xs ++ [x])) =
      Z.min (Z.min (diagonal_class a) (status xs)) (diagonal_class x)).
    rewrite IH, Z.min_assoc. reflexivity.
Qed.

Lemma class_one {t} (x:ftype t) :
  diagonal_class x = 1 <-> @Binary.is_finite_strict (fprec t) (femax t) x = true.
Proof. destruct x; cbn; intuition discriminate. Qed.

Lemma class_finite {t} (x:ftype t) :
  0 <= diagonal_class x <-> @Binary.is_finite (fprec t) (femax t) x = true.
Proof. destruct x; cbn; split; intros; try reflexivity; try discriminate; lia. Qed.

Lemma class_error {t} (x:ftype t) :
  diagonal_class x = -1 <-> @Binary.is_finite (fprec t) (femax t) x = false.
Proof. destruct x; cbn; intuition discriminate. Qed.

Lemma status_success {t} (xs:list(ftype t)) :
  status xs = 1 <->
  List.Forall (fun x => @Binary.is_finite_strict (fprec t) (femax t) x = true) xs.
Proof.
  induction xs as [|x xs IH].
  - split; intro H; [constructor|reflexivity].
  - change (status (x::xs)) with (Z.min (diagonal_class x) (status xs)).
    rewrite List.Forall_cons_iff, <- class_one, <- IH.
    destruct (diagonal_cases x) as [A|[A|A]];
      destruct (status_cases xs) as [B|[B|B]]; rewrite A,B; cbn; intuition discriminate.
Qed.

Lemma status_finite {t} (xs:list(ftype t)) :
  0 <= status xs <->
  List.Forall (fun x => @Binary.is_finite (fprec t) (femax t) x = true) xs.
Proof.
  induction xs as [|x xs IH].
  - split.
    + intro H. exact (List.Forall_nil _).
    + intro H. change (0 <= 1). lia.
  - change (status (x::xs)) with (Z.min (diagonal_class x) (status xs)).
    rewrite List.Forall_cons_iff, <- class_finite, <- IH.
    destruct (diagonal_cases x) as [A|[A|A]];
      destruct (status_cases xs) as [B|[B|B]]; rewrite A,B; cbn; lia.
Qed.

Lemma class_zero {t} (x:ftype t) :
  diagonal_class x = 0 <->
  @Binary.is_finite (fprec t) (femax t) x = true /\
  @Binary.is_finite_strict (fprec t) (femax t) x = false.
Proof. destruct x; cbn; intuition discriminate. Qed.

Lemma status_error {t} (xs:list(ftype t)) :
  status xs = -1 <->
  List.Exists (fun x => @Binary.is_finite (fprec t) (femax t) x = false) xs.
Proof.
  induction xs as [|x xs IH].
  - split; intro H; [discriminate H|inversion H].
  - change (status (x::xs)) with (Z.min (diagonal_class x) (status xs)).
    rewrite List.Exists_cons, <- class_error, <- IH.
    destruct (diagonal_cases x) as [A|[A|A]];
      destruct (status_cases xs) as [B|[B|B]];
      rewrite A,B; cbn; intuition discriminate.
Qed.

Lemma status_zero {t} (xs:list(ftype t)) :
  status xs = 0 <->
  List.Forall (fun x => @Binary.is_finite (fprec t) (femax t) x = true) xs /\
  List.Exists (fun x => diagonal_class x = 0) xs.
Proof.
  induction xs as [|x xs IH].
  - split; intro H; [discriminate H|destruct H as [_ H]; inversion H].
  - change (status (x::xs)) with (Z.min (diagonal_class x) (status xs)).
    rewrite List.Forall_cons_iff, List.Exists_cons.
    pose proof (class_finite x) as HF.
    pose proof (status_finite xs) as HG.
    destruct (diagonal_cases x) as [A|[A|A]];
      destruct (status_cases xs) as [B|[B|B]];
      rewrite A,B in *; cbn in *; try (intuition lia).
    + split; intro H.
      * split.
        -- split; [apply (proj1 HF); lia|apply (proj1 HG); lia].
        -- left. reflexivity.
      * reflexivity.
    + split; intro H.
      * destruct ((proj1 IH) eq_refl) as [HXS HZERO].
        split.
        -- split; [apply (proj1 HF); lia|exact HXS].
        -- right. exact HZERO.
      * reflexivity.
Qed.

End CholeskyStatus.
