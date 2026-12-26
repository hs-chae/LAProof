Require Import VST.floyd.proofauto vcfloat.VCFloat vcfloat.FPStdCompCert.
From LAProof.C Require Import floatlib sparse_model.
Require LAProof.accuracy_proofs.float_acc_lems.
Import FPStdLib.
Open Scope R_scope.
Definition a : ftype Tdouble := Float.of_bits (Int64.repr 0xbff0000000000000).
Definition b : ftype Tdouble := Float.of_bits (Int64.repr 0xbc90000000000000).
Definition observed := BPLUS a b.
Definition signed_mag {t} (v:vector t) := fold_left Rmax (map FT2R v) R0.
Definition err {t} (v:vector t) (s:ftype t) :=
 Rabs (fold_left Rplus (map FT2R v) R0 - FT2R s).
Lemma inputs : FT2R a = -1 /\ FT2R b = - /18014398509481984.
Proof. change (IZR (-4503599627370496) * /4503599627370496 = -1 /\
   IZR (-4503599627370496) * /81129638414606681695789005144064 = - /18014398509481984).
 split;field. Qed.
Lemma rounded : observed = a /\ BPLUS b a = a /\ (@Binary.is_finite 53 1024 a=true) /\ (@Binary.is_finite 53 1024 b=true) /\ (@Binary.is_finite 53 1024 observed=true).
Proof.
 assert (inj:forall p q:float, Float.to_bits p=Float.to_bits q -> p=q).
 { intros p q H. rewrite <- (Float.of_to_bits p), <- (Float.of_to_bits q),H. reflexivity. }
 split. { apply inj. vm_compute. reflexivity. }
 split. { apply inj. vm_compute. reflexivity. }
 split;[vm_compute;reflexivity|]. split;vm_compute;reflexivity. Qed.
Lemma admissible : sum_any [a;b] observed.
Proof. exact (@Sum_Any_split _ [a] [b] a b (Sum_Any_1 a) (Sum_Any_1 b)). Qed.
Lemma mismatch : signed_mag [a;b] = 0 /\ err [a;b] observed = /18014398509481984.
Proof.
 destruct inputs as [ha hb]. unfold signed_mag,err.
 cbn [fold_left map]. rewrite (proj1 rounded),ha,hb.
 split;[unfold Rmax; repeat destruct Rle_dec;lra | rewrite Rabs_left;lra].
Qed.
(* The former signed-maximum bound fails even with a finite result. *)
Theorem signed_maximum_bound_is_false :
  ~ (forall (v:vector Tdouble) (s:ftype Tdouble),
      sum_any v s -> @Binary.is_finite 53 1024 s = true ->
      err v s <= @common.g Tdouble (length v) *
        (INR (length v) * signed_mag v)).
Proof.
  intro h. specialize (h [a;b] observed admissible (proj2 (proj2 (proj2 (proj2 rounded))))).
  destruct mismatch as [m e]. rewrite m,e,!Rmult_0_r in h; lra.
Qed.

Theorem corrected_negative_l1 :
  err [a;b] observed <= @common.g Tdouble 2 *
    fold_left Rplus (map Rabs (map FT2R [a;b])) R0.
Proof.
  apply sum_any_accuracy_l1; [exact admissible|].
  exact (proj2 (proj2 (proj2 (proj2 rounded)))).
Qed.

Theorem corrected_negative_maximum :
  err [a;b] observed <= @common.g Tdouble 2 *
    (INR 2 * fold_left Rmax (map Rabs (map FT2R [a;b])) R0).
Proof.
  apply sum_any_accuracy; [exact admissible|].
  exact (proj2 (proj2 (proj2 (proj2 rounded)))).
Qed.

Theorem empty_branches :
  sum_any [a] (BPLUS (Zconst Tdouble 0) a) /\
  sum_any [a] (BPLUS a (Zconst Tdouble 0)).
Proof.
  split.
  - exact (@Sum_Any_split _ [] [a] _ a Sum_Any_0 (Sum_Any_1 a)).
  - exact (@Sum_Any_split _ [a] [] a _ (Sum_Any_1 a) Sum_Any_0).
Qed.

Theorem permuted_negative : sum_any [b;a] observed.
Proof.
  eapply Sum_Any_perm; [apply perm_swap|exact admissible].
Qed.

Theorem repeated_empty_branches :
  sum_any [a] (BPLUS (Zconst Tdouble 0) (BPLUS (Zconst Tdouble 0) a)).
Proof.
  exact (@Sum_Any_split _ [] [a] _ _ Sum_Any_0 (proj1 empty_branches)).
Qed.

Definition left_tree := BPLUS observed b.
Definition right_tree := BPLUS a (BPLUS b b).
Theorem different_parentheses :
  sum_any [a;b;b] left_tree /\ sum_any [a;b;b] right_tree.
Proof.
  split.
  - exact (@Sum_Any_split _ [a;b] [b] _ _ admissible (Sum_Any_1 b)).
  - exact (@Sum_Any_split _ [a] [b;b] _ _ (Sum_Any_1 a)
      (@Sum_Any_split _ [b] [b] _ _ (Sum_Any_1 b) (Sum_Any_1 b))).
Qed.
Theorem different_parentheses_l1 :
  forall s, (s = left_tree \/ s = right_tree) ->
    err [a;b;b] s <= @common.g Tdouble 3 *
      fold_left Rplus (map Rabs (map FT2R [a;b;b])) R0.
Proof.
  intros s [-> | ->]; apply sum_any_accuracy_l1.
  - exact (proj1 different_parentheses).
  - vm_compute; reflexivity.
  - exact (proj2 different_parentheses).
  - vm_compute; reflexivity.
Qed.

Definition largest : ftype Tdouble := Float.of_bits (Int64.repr 0x7fefffffffffffff).
Theorem overflow_excluded : @Binary.is_finite 53 1024 (BPLUS largest largest) = false.
Proof. vm_compute. reflexivity. Qed.

Definition sample : coo_matrix Tdouble :=
 {| coo_rows:=1%Z;coo_cols:=1%Z; coo_entries:=[(0%Z,0%Z,a);(0%Z,0%Z,b)] |}.
Theorem caller : coo_matrix_wellformed sample /\ coo_to_matrix sample [[observed]].
Proof.
 split.
 - unfold coo_matrix_wellformed;cbn. split;[lia|]. apply List.Forall_cons;[cbn;lia|]. apply List.Forall_cons;[cbn;lia|apply List.Forall_nil].
 - unfold coo_to_matrix. split;[reflexivity|]. split.
   + unfold matrix_cols; apply List.Forall_cons; [reflexivity|apply List.Forall_nil].
   + cbn [sample coo_rows coo_cols].
     intros i hi j hj. change (0<=i<1)%Z in hi. change (0<=j<1)%Z in hj. assert (i=0)%Z by lia. assert (j=0)%Z by lia. subst.
     exact admissible.
Qed.
Print Assumptions sum_any_accuracy_l1.
Print Assumptions sum_any_accuracy.
Print Assumptions signed_maximum_bound_is_false.
Print Assumptions corrected_negative_l1.
Print Assumptions corrected_negative_maximum.
Print Assumptions caller.
