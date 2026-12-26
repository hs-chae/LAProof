(** Real-valued bounds used by arbitrary-order floating-point summation.
    Empty branches consume no rounding step. *)
From Stdlib Require Import Reals List Permutation Psatz.
Import ListNotations.
Open Scope R_scope.
Definition mass (v:list R) := fold_right Rplus 0 (map Rabs v).
Definition total (v:list R) := fold_right Rplus 0 v.
Lemma app_total x y : total (x++y) = total x + total y.
Proof. induction x; cbn [total fold_right app] in *; unfold total in *; simpl in *;lra. Qed.
Lemma app_mass x y : mass (x++y) = mass x + mass y.
Proof. unfold mass; rewrite map_app; apply app_total. Qed.
Lemma perm_total x y : Permutation x y -> total x = total y.
Proof. intro p. induction p;unfold total in *;simpl in *;lra. Qed.
Lemma perm_mass x y : Permutation x y -> mass x = mass y.
Proof. intros p. apply perm_total, Permutation_map;assumption. Qed.
Lemma total_left x a : fold_left Rplus x a = a + total x.
Proof. revert a. induction x; intros; unfold total in *; simpl;[ring|rewrite IHx;ring]. Qed.
Lemma total_le v : Rabs (total v) <= mass v.
Proof.
 induction v as [|x v ih];unfold total,mass in *;simpl.
 - rewrite Rabs_R0; lra.
 - eapply Rle_trans;[apply Rabs_triang|lra].
Qed.
Lemma mass_pos v : 0<=mass v.
Proof. pose proof (total_le v);pose proof (Rabs_pos (total v));lra. Qed.
Lemma upper v a : a <= fold_left Rmax v a.
Proof. revert a;induction v;intros; simpl;[lra|eapply Rle_trans;[apply Rmax_l|apply IHv]]. Qed.
Lemma peak_bound v a : mass v <= INR (length v) * fold_left Rmax (map Rabs v) a.
Proof.
 revert a; induction v as [|x v ih];intro a.
 - unfold mass; simpl; lra.
 - change (Rabs x + mass v <= INR (S (length v)) * fold_left Rmax (map Rabs v) (Rmax a (Rabs x))).
   rewrite S_INR,Rmult_plus_distr_r,Rmult_1_l.
   specialize (ih (Rmax a (Rabs x))). pose proof (upper (map Rabs v) (Rmax a (Rabs x))).
   pose proof (Rmax_r a (Rabs x)). lra.
Qed.

(* The induction over a summation tree spends a factor only at a non-empty join. *)
Definition growth d k := (1+d)^k - 1.
Lemma grow d k (h:0<=d) : 0<=growth d k.
Proof. induction k; unfold growth in *; simpl; nra. Qed.
Lemma monotone d k m (h:0<=d) (l:(k<=m)%nat) : growth d k <= growth d m.
Proof.
 induction l;[lra|]. pose proof (grow d m h). unfold growth in *;simpl;nra.
Qed.
Lemma join_one d s r a k n (hd:0<=d) (le:(S k<=n)%nat)
 (ha:0<=a) (hr:Rabs r <= a) (he:Rabs(r-s)<=growth d k*a) :
 Rabs (r-s)+d*Rabs s <= growth d n*a.
Proof.
 assert (b:Rabs s <= a+Rabs(r-s)).
 { replace (Rabs s) with (Rabs (r+ -(r-s))) by (f_equal;ring).
   eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;lra]. }
 eapply Rle_trans;[|apply Rmult_le_compat_r; [exact ha |exact (monotone _ _ _ hd le)]].
 replace (growth d (S k)) with ((1+d)*growth d k+d) by (unfold growth; simpl;ring).
 pose proof (Rmult_le_compat_l _ _ _ hd b).
 pose proof (Rmult_le_compat_l _ _ _ hd he). nra.
Qed.
Lemma join d x y a b z (hd:0<=d) (hx:x<>[]) (hy:y<>[])
 (p:Rabs(total x-a)<=growth d (length x)*mass x)
 (q:Rabs(total y-b)<=growth d (length y)*mass y)
 (r:exists e,Rabs e<=d /\ z=(a+b)*(1+e)):
 Rabs(total (x++y)-z)<=growth d (length (x++y))*mass (x++y).
Proof.
 destruct r as [e [he ->]]. rewrite app_total,app_mass,app_length.
 replace (total x+total y-(a+b)*(1+e)) with ((total x-a)+(total y-b)+ -(e*(a+b))) by ring.
 eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_Ropp,Rabs_mult.
 eapply Rle_trans;[apply Rplus_le_compat;[apply Rabs_triang|apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|exact he|apply Rabs_triang]]|].
 assert (lx:(0<length x)%nat) by (destruct x;[contradiction|simpl;lia]).
 assert (ly:(0<length y)%nat) by (destruct y;[contradiction|simpl;lia]).
 pose proof (join_one d a (total x) (mass x) (length x) (length x+length y) hd (ltac:(lia)) (mass_pos x) (total_le x) p).
 pose proof (join_one d b (total y) (mass y) (length y) (length x+length y) hd (ltac:(lia)) (mass_pos y) (total_le y) q).
 lra.
Qed.
