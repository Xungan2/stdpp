(** Lemmas for working with lists without using [nat]. *)
From stdpp Require Export list.
From stdpp Require Import options.

Local Open Scope Z_scope.

(** Lookup etc. instances for [Z].

These classes have a mode which says that the lookup type is uniquely identified
by the container type. Hence we have to give these instances fairly high cost,
to ensure that (for bwackwards compatibility) the [nat] instances are picked by
default. We assume type annotations (explicitly or via [Implicit Types]) when
[Z] is intended to be used. *)
Global Instance list_lookupZ {A} : Lookup Z A (list A) | 10 :=
  λ i l, n ← Z.to_onat i; l !! n.
Global Instance list_insertZ {A} : Insert Z A (list A) | 10 :=
  λ i x l, from_option (λ n, insert n x l) l (Z.to_onat i).

(* Various list operations using [Z]. *)
Definition lengthZ {A} (l : list A) : Z := Z.of_nat (length l).
Global Instance: Params (@lengthZ) 1 := {}.
Definition takeZ {A} (i : Z) (l : list A) := take (Z.to_nat i) l.
Global Instance: Params (@takeZ) 1 := {}.
Definition dropZ {A} (i : Z) (l : list A) := drop (Z.to_nat i) l.
Global Instance: Params (@dropZ) 1 := {}.

(** The function [replicate n x] generates a list with length [n] of elements
with value [x] For negative [n] the list is empty.. *)
Definition replicateZ {A} (n : Z) (x : A) : list A := replicate (Z.to_nat n) x.
Global Instance: Params (@replicateZ) 2 := {}.

(** Local helpers *)
(* FIXME can we somehow export this without overwriting other hooks the user
might have set up? *)
Local Ltac Zify.zify_pre_hook ::= unfold lengthZ in *.

(** * General theorems *)
Section general_properties.
Context {A : Type}.
Implicit Types x y z : A.
Implicit Types l : list A.
Implicit Types i j : Z.

Lemma lookupZ_eq l i :
  l !! i = (Z.to_onat i) ≫= (λ m, l !! m).
Proof. done. Qed.
Lemma insertZ_eq l i x :
  <[i:=x]> l = from_option (λ n, insert n x l) l (Z.to_onat i).
Proof. done. Qed.

Lemma lookupZ_of_nat l (n : nat) : l !! (Z.of_nat n) = l !! n.
Proof. rewrite lookupZ_eq, Z.to_onat_nonneg by lia. rewrite Nat2Z.id. done. Qed.
Lemma insertZ_of_nat l (n : nat) x : <[Z.of_nat n := x]> l = <[n := x]> l.
Proof. rewrite insertZ_eq, Z.to_onat_nonneg by lia. simpl. f_equal. lia. Qed.

Definition nil_lengthZ : lengthZ (@nil A) = 0 := eq_refl.
Lemma cons_lengthZ x l : lengthZ (x :: l) = Z.succ (lengthZ l).
Proof. unfold lengthZ. rewrite cons_length. lia. Qed.
Lemma lengthZ_nonneg l : 0 ≤ lengthZ l.
Proof. lia. Qed.
Lemma nil_or_lengthZ_pos l : l = [] ∨ lengthZ l > 0.
Proof. unfold lengthZ. destruct l; simpl; auto with lia. Qed.
Lemma nil_lengthZ_inv l : lengthZ l = 0 → l = [].
Proof. by destruct l. Qed.

Lemma list_eqZ l1 l2 : (∀ i, l1 !! i = l2 !! i) → l1 = l2.
Proof.
  intros Hl. apply list_eq. intros i.
  generalize (Hl (Z.of_nat i)). rewrite !lookupZ_eq, Z.to_onat_nonneg by lia. simpl.
  rewrite Nat2Z.id. auto.
Qed.

Lemma app_lengthZ l l' : lengthZ (l ++ l') = lengthZ l + lengthZ l'.
Proof. unfold lengthZ. rewrite app_length. lia. Qed.

Lemma lookupZ_cons_ne_0 l x i : i ≠ 0 → (x :: l) !! i = l !! (i - 1).
Proof.
  intros. rewrite !lookupZ_eq. Z.case_to_onat; simpl.
  - rewrite lookup_cons_ne_0 by lia. rewrite Z.to_onat_nonneg by lia. simpl.
    f_equal. lia.
  - rewrite Z.to_onat_neg by lia. done.
Qed.
Lemma lookupZ_cons_0 l x : (x :: l) !! 0 = Some x.
Proof. done. Qed.
Lemma lookupZ_nil i : @nil A !! i = None.
Proof.
  rewrite lookupZ_eq. Z.case_to_onat. 2:done.
  simpl. rewrite lookup_nil. done.
Qed.
(* lookupZ_tail would only hold with [i ≠ -1]: [tail l !! i = l !! (i + 1)]. *)
Lemma lookupZ_lt_Some l i x : l !! i = Some x → 0 ≤ i < lengthZ l.
Proof.
  rewrite lookupZ_eq. Z.case_to_onat. 2:done.
  simpl. intros ?%lookup_lt_Some. unfold lengthZ. lia.
Qed.
Lemma lookupZ_lt_is_Some_1 l i : is_Some (l !! i) → 0 ≤ i < lengthZ l.
Proof. intros [??]; eauto using lookupZ_lt_Some. Qed.
Lemma lookupZ_lt_is_Some_2 l i : 0 ≤ i < lengthZ l → is_Some (l !! i).
Proof.
  intros. rewrite lookupZ_eq, Z.to_onat_nonneg by lia. simpl.
  apply lookup_lt_is_Some_2. lia.
Qed.
Lemma lookupZ_lt_is_Some l i : is_Some (l !! i) ↔ 0 ≤ i < lengthZ l.
Proof. split; auto using lookupZ_lt_is_Some_1, lookupZ_lt_is_Some_2. Qed.
Lemma lookupZ_ge_None l i : l !! i = None ↔ i < 0 ∨ lengthZ l ≤ i.
Proof. rewrite eq_None_not_Some, lookupZ_lt_is_Some. lia. Qed.
Lemma lookupZ_ge_None_1 l i : l !! i = None → i < 0 ∨ lengthZ l ≤ i.
Proof. by rewrite lookupZ_ge_None. Qed.
Lemma lookupZ_ge_None_2 l i : i < 0 ∨ lengthZ l ≤ i → l !! i = None.
Proof. by rewrite lookupZ_ge_None. Qed.

Lemma list_eq_same_lengthZ l1 l2 n :
  lengthZ l2 = n → lengthZ l1 = n →
  (∀ i x y, 0 ≤ i < n → l1 !! i = Some x → l2 !! i = Some y → x = y) → l1 = l2.
Proof.
  intros Hl2 Hl1 Hl12. eapply (list_eq_same_length _ _ (Z.to_nat n)).
  - rewrite <-Hl2. unfold lengthZ; rewrite Nat2Z.id. lia.
  - rewrite <-Hl1. unfold lengthZ; rewrite Nat2Z.id. lia.
  - intros i x y **. eapply (Hl12 (Z.of_nat i)).
    + lia.
    + rewrite lookupZ_of_nat. done.
    + rewrite lookupZ_of_nat. done.
Qed.

Lemma lookupZ_app l1 l2 i :
  (l1 ++ l2) !! i =
    match l1 !! i with Some x => Some x | None => l2 !! (i - lengthZ l1) end.
Proof.
  rewrite !lookupZ_eq. Z.case_to_onat; simpl.
  - rewrite lookup_app. case_match. 1:done.
    assert (lengthZ l1 ≤ i).
    { rewrite lookup_ge_None in *. lia. }
    rewrite Z.to_onat_nonneg by lia. simpl. f_equal. lia.
  - rewrite Z.to_onat_neg by lia. done.
Qed.
Lemma lookupZ_app_l l1 l2 i : i < lengthZ l1 → (l1 ++ l2) !! i = l1 !! i.
Proof.
  destruct (decide (i < 0)).
  { do 2 rewrite lookupZ_ge_None_2 by naive_solver lia. done. }
  rewrite lookupZ_app. intros. edestruct lookupZ_lt_is_Some_2 as [? ->].
  { lia. }
  done.
Qed.
Lemma lookupZ_app_l_Some l1 l2 i x : l1 !! i = Some x → (l1 ++ l2) !! i = Some x.
Proof. rewrite lookupZ_app. by intros ->. Qed.
Lemma lookupZ_app_r l1 l2 i :
  lengthZ l1 ≤ i → (l1 ++ l2) !! i = l2 !! (i - lengthZ l1).
Proof. rewrite lookupZ_app. intros. rewrite lookupZ_ge_None_2 by lia. done. Qed.
Lemma lookupZ_app_Some l1 l2 i x :
  (l1 ++ l2) !! i = Some x ↔
    l1 !! i = Some x ∨ lengthZ l1 ≤ i ∧ l2 !! (i - lengthZ l1) = Some x.
Proof.
  rewrite lookupZ_app. destruct (l1 !! i) eqn:Hi.
  - apply lookupZ_lt_Some in Hi. naive_solver lia.
  - apply lookupZ_ge_None in Hi. destruct Hi.
    + rewrite lookupZ_ge_None_2 by naive_solver lia. naive_solver.
    + naive_solver lia.
Qed.

Lemma lookupZ_cons x l i :
  (x :: l) !! i = if decide (i = 0) then Some x else l !! (i - 1).
Proof.
  destruct (decide (i = 0)).
  - subst. rewrite lookupZ_cons_0. done.
  - rewrite lookupZ_cons_ne_0 by lia. done.
Qed.
Lemma lookupZ_cons_Some x l i y :
  (x :: l) !! i = Some y ↔
    (i = 0 ∧ x = y) ∨ (i ≠ 0 ∧ l !! (i - 1) = Some y).
Proof.
  rewrite lookupZ_cons. destruct (decide (i = 0)); naive_solver lia.
Qed.

Lemma list_lookupZ_singleton x i :
  [x] !! i = if decide (i = 0) then Some x else None.
Proof. rewrite lookupZ_cons, lookupZ_nil. done. Qed.
Lemma list_lookupZ_singleton_Some x i y :
  [x] !! i = Some y ↔ i = 0 ∧ x = y.
Proof. rewrite lookupZ_cons_Some, lookupZ_nil. naive_solver. Qed.

Lemma lookupZ_snoc_Some x l i y :
  (l ++ [x]) !! i = Some y ↔
    (i < lengthZ l ∧ l !! i = Some y) ∨ (i = lengthZ l ∧ x = y).
Proof.
  rewrite lookupZ_app_Some, list_lookupZ_singleton_Some.
  split. 2: naive_solver lia. intros [?|?].
  - left. split. 2:done. apply lookupZ_lt_is_Some_1. eauto.
  - right. naive_solver lia.
Qed.

Lemma list_lookupZ_middle l1 l2 x n :
  n = lengthZ l1 → (l1 ++ x :: l2) !! n = Some x.
Proof.
  intros. rewrite lookupZ_eq, Z.to_onat_nonneg by lia.
  simpl. apply list_lookup_middle. lia.
Qed.

Lemma insertZ_lengthZ l i x : lengthZ (<[i:=x]>l) = lengthZ l.
Proof.
  rewrite insertZ_eq. destruct (Z.to_onat i); simpl. 2:done.
  unfold lengthZ. rewrite insert_length. done.
Qed.

Lemma list_lookupZ_insertZ l i x : 0 ≤ i < lengthZ l → <[i:=x]>l !! i = Some x.
Proof.
  intros. rewrite lookupZ_eq, insertZ_eq, Z.to_onat_nonneg by lia. simpl.
  rewrite list_lookup_insert. 1:done. lia.
Qed.
Lemma list_lookupZ_insertZ_ne l i j x : i ≠ j → <[i:=x]>l !! j = l !! j.
Proof.
  intros. rewrite !lookupZ_eq, insertZ_eq.
  Z.case_to_onat; simpl. 2:done.
  Z.case_to_onat; simpl. 2:done.
  apply list_lookup_insert_ne. lia.
Qed.

Lemma list_lookupZ_insertZ_Some l i x j y :
  <[i:=x]>l !! j = Some y ↔
    i = j ∧ x = y ∧ 0 ≤ j < lengthZ l ∨ i ≠ j ∧ l !! j = Some y.
Proof.
  destruct (decide (i = j)) as [->|];
    [split|rewrite list_lookupZ_insertZ_ne by done; tauto].
  - intros Hy. assert (0 ≤ j < lengthZ l).
    { rewrite <-(insertZ_lengthZ l j x). eauto using lookupZ_lt_Some. }
    rewrite list_lookupZ_insertZ in Hy by done; naive_solver.
  - intros [(?&?&?)|[??]]; rewrite ?list_lookupZ_insertZ; naive_solver.
Qed.
Lemma list_insertZ_commute l i j x y :
  i ≠ j → <[i:=x]>(<[j:=y]>l) = <[j:=y]>(<[i:=x]>l).
Proof.
  intros. rewrite !insertZ_eq.
  Z.case_to_onat; simpl. 2:done.
  Z.case_to_onat; simpl. 2:done.
  apply list_insert_commute. lia.
Qed.
Lemma list_insertZ_id' l i x : (0 ≤ i < lengthZ l → l !! i = Some x) → <[i:=x]>l = l.
Proof.
  rewrite insertZ_eq, lookupZ_eq. Z.case_to_onat; simpl. 2:done.
  intros Hi. rewrite list_insert_id'. 1:done.
  intros. apply Hi. lia.
Qed.
Lemma list_insertZ_id l i x : l !! i = Some x → <[i:=x]>l = l.
Proof. intros ?. by apply list_insertZ_id'. Qed.
Lemma list_insertZ_ge l i x : lengthZ l ≤ i → <[i:=x]>l = l.
Proof.
  intro. rewrite insertZ_eq. Z.case_to_onat. 2:lia.
  simpl. apply list_insert_ge. lia.
Qed.
Lemma list_insertZ_lt l i x : i < 0 → <[i:=x]>l = l.
Proof. intros. rewrite insertZ_eq, Z.to_onat_neg by done. done. Qed.
Lemma list_insertZ_insertZ l i x y : <[i:=x]> (<[i:=y]> l) = <[i:=x]> l.
Proof. intros. rewrite !insertZ_eq. Z.case_to_onat. 2:done. simpl. apply list_insert_insert. Qed.

Lemma list_lookupZ_other l i x :
  lengthZ l ≠ 1 → l !! i = Some x → ∃ j y, j ≠ i ∧ l !! j = Some y.
Proof.
  intros. destruct i, l as [|x0 [|x1 l]]; simplify_eq/=.
  - by exists 1, x1.
  - by exists 0, x0.
Qed.

Lemma insertZ_app_l l1 l2 i x :
  i < lengthZ l1 → <[i:=x]>(l1 ++ l2) = <[i:=x]>l1 ++ l2.
Proof.
  intros. rewrite !insertZ_eq. Z.case_to_onat. 2: done.
  simpl. apply insert_app_l. lia.
Qed.
Lemma insertZ_app_r l1 l2 i x : 0 ≤ i → <[lengthZ l1+i:=x]>(l1 ++ l2) = l1 ++ <[i:=x]>l2.
Proof.
  intros. rewrite !insertZ_eq, !Z.to_onat_nonneg by lia. simpl.
  rewrite <-insert_app_r. f_equal. lia.
Qed.
Lemma insertZ_app_r_alt l1 l2 i x :
  lengthZ l1 ≤ i → <[i:=x]>(l1 ++ l2) = l1 ++ <[i - lengthZ l1:=x]>l2.
Proof.
  intros. assert (i = lengthZ l1 + (i - lengthZ l1)) as Hi by lia.
  rewrite Hi at 1. apply insertZ_app_r. lia.
Qed.

(** ** Properties of the [reverse] function *)
Lemma reverse_lengthZ l : lengthZ (reverse l) = lengthZ l.
Proof. unfold lengthZ. rewrite reverse_length. done. Qed.

Lemma reverse_lookupZ l i :
  i < lengthZ l →
  reverse l !! i = l !! (lengthZ l - 1 - i).
Proof.
  intros. rewrite !lookupZ_eq. Z.case_to_onat; simpl.
  - rewrite Z.to_onat_nonneg by lia. simpl.
    rewrite reverse_lookup by lia. f_equal. lia.
  - rewrite Z.to_onat_nonneg by lia. simpl.
    rewrite lookup_ge_None_2 by lia. done.
Qed.
Lemma reverse_lookupZ_Some l i x :
  reverse l !! i = Some x ↔ l !! (lengthZ l - 1 - i) = Some x ∧ i < lengthZ l.
Proof.
  split.
  - destruct (decide (i < lengthZ l)); [ by rewrite reverse_lookupZ|].
    rewrite lookupZ_ge_None_2; [done|]. rewrite reverse_lengthZ. lia.
  - intros [??]. by rewrite reverse_lookupZ.
Qed.

(** ** Properties of the [elem_of] predicate *)
Lemma elem_of_list_lookupZ_1 l x : x ∈ l → ∃ i, l !! i = Some x.
Proof.
  intros [n Hn]%elem_of_list_lookup_1. exists (Z.of_nat n).
  rewrite lookupZ_eq, Z.to_onat_nonneg by lia. simpl.
  rewrite <-Hn. f_equal. lia.
Qed.
Lemma elem_of_list_lookupZ_2 l i x : l !! i = Some x → x ∈ l.
Proof.
  rewrite lookupZ_eq. destruct (Z.to_onat i). 2:done. simpl. apply elem_of_list_lookup_2.
Qed.
Lemma elem_of_list_lookupZ l x : x ∈ l ↔ ∃ i, l !! i = Some x.
Proof. firstorder eauto using elem_of_list_lookupZ_1, elem_of_list_lookupZ_2. Qed.
(* FIXME this lemma name is odd since there is no elem_of in the
lemma statement. It is chosento be consistent with the [nat] lemma. *)
Lemma elem_of_list_split_lengthZ l i x :
  l !! i = Some x → ∃ l1 l2, l = l1 ++ x :: l2 ∧ i = lengthZ l1.
Proof.
  rewrite lookupZ_eq. Z.case_to_onat. 2:done. simpl.
  intros ?%elem_of_list_split_length.
  naive_solver lia.
Qed.
Lemma list_elem_of_insertZ l i x : 0 ≤ i < lengthZ l → x ∈ <[i:=x]>l.
Proof. intros. by eapply elem_of_list_lookupZ_2, list_lookupZ_insertZ. Qed.

(** ** Properties of the [NoDup] predicate *)
Lemma NoDup_lookupZ l i j x :
  NoDup l → l !! i = Some x → l !! j = Some x → i = j.
Proof.
  rewrite !lookupZ_eq. do 2 (Z.case_to_onat; simpl; [|done]).
  intros Hl Hi Hj. pose proof (NoDup_lookup _ _ _ _ Hl Hi Hj). lia.
Qed.
Lemma NoDup_altZ l :
  NoDup l ↔ ∀ i j x, l !! i = Some x → l !! j = Some x → i = j.
Proof.
  split; eauto using NoDup_lookupZ.
  intros H. apply NoDup_alt.
  intros i j x Hi Hj. generalize (H (Z.of_nat i) (Z.of_nat j) x).
  rewrite !lookupZ_eq, !Z.to_onat_nonneg by lia. simpl.
  rewrite !Nat2Z.id. intros H'. specialize (H' Hi Hj). lia.
Qed.

(** ** Properties of the [last] function *)
Lemma last_lookupZ l : last l = l !! (lengthZ l - 1).
Proof.
  rewrite last_lookup, lookupZ_eq. Z.case_to_onat; simpl.
  - f_equal. lia.
  - rewrite lookup_ge_None_2. 1:done. lia.
Qed.

(** ** Properties of the [head] function *)
Lemma head_lookupZ l : head l = l !! 0.
Proof. by destruct l. Qed.

(** ** Properties of the [takeZ] function *)
Lemma takeZ_dropZ i l : takeZ i l ++ dropZ i l = l.
Proof. apply take_drop. Qed.
Lemma takeZ_dropZ_middle l i x :
  l !! i = Some x → takeZ i l ++ x :: dropZ (Z.succ i) l = l.
Proof.
  rewrite lookupZ_eq. Z.case_to_onat; simpl. 2:done.
  intros Hx. rewrite <-(take_drop_middle _ _ _ Hx) at 3.
  unfold dropZ. repeat f_equal. lia.
Qed.
Lemma takeZ_0 l : takeZ 0 l = [].
Proof. reflexivity. Qed.
Lemma takeZ_nil n : takeZ n [] =@{list A} [].
Proof. unfold takeZ. by rewrite take_nil. Qed.
Lemma takeZ_succ_r l n x : l !! n = Some x → takeZ (Z.succ n) l = takeZ n l ++ [x].
Proof.
  rewrite lookupZ_eq. Z.case_to_onat; simpl. 2:done.
  intros Hx. unfold takeZ. rewrite <-take_S_r by done.
  f_equal. lia.
Qed.
Lemma takeZ_app l k : takeZ (lengthZ l) (l ++ k) = l.
Proof. unfold takeZ, lengthZ. rewrite Nat2Z.id, take_app. done. Qed.
Lemma takeZ_app_alt l k n : n = lengthZ l → takeZ n (l ++ k) = l.
Proof. intros ->. by apply takeZ_app. Qed.
Lemma takeZ_app3_alt l1 l2 l3 n : n = lengthZ l1 → takeZ n ((l1 ++ l2) ++ l3) = l1.
Proof. intros ->. by rewrite <-(assoc_L (++)), takeZ_app. Qed.
Lemma takeZ_app_le l k n : n ≤ lengthZ l → takeZ n (l ++ k) = takeZ n l.
Proof. unfold takeZ. intros. apply take_app_le. lia. Qed.
Lemma takeZ_add_app l k n m :
  lengthZ l = n → 0 ≤ m → takeZ (n + m) (l ++ k) = l ++ takeZ m k.
Proof.
  intros <- ?. unfold takeZ. erewrite <-take_add_app. 2:done.
  f_equal. lia.
Qed.
Lemma takeZ_app_ge l k n :
  lengthZ l ≤ n → takeZ n (l ++ k) = l ++ takeZ (n - lengthZ l) k.
Proof.
  unfold takeZ. intros. rewrite take_app_ge by lia.
  repeat f_equal. lia.
Qed.
Lemma takeZ_ge l n : lengthZ l ≤ n → takeZ n l = l.
Proof. unfold takeZ. intros. apply take_ge. lia. Qed.
Lemma takeZ_le l n : n ≤ 0 → takeZ n l = [].
Proof. unfold takeZ. intros. rewrite Z2Nat.nonpos by done. rewrite take_0. done. Qed.
Lemma takeZ_takeZ l n m : takeZ n (takeZ m l) = takeZ (Z.min n m) l.
Proof. unfold takeZ. rewrite take_take. f_equal. lia. Qed.
Lemma takeZ_idemp l n : takeZ n (takeZ n l) = takeZ n l.
Proof. rewrite takeZ_takeZ. f_equal. lia. Qed.
Lemma takeZ_lengthZ l n : lengthZ (takeZ n l) = Z.min (Z.max n 0) (lengthZ l).
Proof. unfold lengthZ, takeZ. rewrite take_length. lia. Qed.
Lemma takeZ_lengthZ_nonneg l n : 0 ≤ n → lengthZ (takeZ n l) = Z.min n (lengthZ l).
Proof. intros. rewrite takeZ_lengthZ. lia. Qed.
Lemma takeZ_lengthZ_le l n : 0 ≤ n ≤ lengthZ l → lengthZ (takeZ n l) = n.
Proof. rewrite takeZ_lengthZ. lia. Qed.
Lemma takeZ_lengthZ_ge l n : lengthZ l ≤ n → lengthZ (takeZ n l) = lengthZ l.
Proof. rewrite takeZ_lengthZ. lia. Qed.
Lemma takeZ_dropZ_commute l n m :
  0 ≤ n → 0 ≤ m → takeZ n (dropZ m l) = dropZ m (takeZ (m + n) l).
Proof.
  unfold takeZ, dropZ. rewrite take_drop_commute. intros. repeat f_equal. lia.
Qed.

Lemma lookupZ_takeZ l n i : i < n → takeZ n l !! i = l !! i.
Proof.
  intros. rewrite !lookupZ_eq. Z.case_to_onat; simpl. 2:done. unfold takeZ.
  rewrite lookup_take by lia. done.
Qed.
Lemma lookupZ_takeZ_ge l n i : n ≤ i → takeZ n l !! i = None.
Proof.
  intros. rewrite !lookupZ_eq. Z.case_to_onat; simpl. 2:done. unfold takeZ.
  rewrite lookup_take_ge by lia. done.
Qed.
Lemma lookupZ_takeZ_Some l n i a : takeZ n l !! i = Some a ↔ l !! i = Some a ∧ i < n.
Proof.
  split.
  - destruct (decide (i < n)).
    + rewrite lookupZ_takeZ; naive_solver.
    + rewrite lookupZ_takeZ_ge; [done|lia].
  - intros [??]. by rewrite lookupZ_takeZ.
Qed.

Lemma elem_of_takeZ x n l : x ∈ takeZ n l ↔ ∃ i, l !! i = Some x ∧ i < n.
Proof.
  rewrite elem_of_list_lookupZ. setoid_rewrite lookupZ_takeZ_Some. naive_solver.
Qed.

Lemma takeZ_insertZ l n i x : n ≤ i → takeZ n (<[i:=x]>l) = takeZ n l.
Proof.
  intros. rewrite insertZ_eq. Z.case_to_onat; simpl. 2:done.
  unfold takeZ. apply take_insert. lia.
Qed.
Lemma takeZ_insertZ_lt l n i x : i < n → takeZ n (<[i:=x]>l) = <[i:=x]>(takeZ n l).
Proof.
  intros. rewrite !insertZ_eq. Z.case_to_onat; simpl. 2:done.
  unfold takeZ. apply take_insert_lt. lia.
Qed.

(** ** Properties of the [dropZ] function *)
Lemma dropZ_0 l : dropZ 0 l = l.
Proof. done. Qed.
Lemma dropZ_nil n : dropZ n [] =@{list A} [].
Proof. unfold dropZ. rewrite drop_nil. done. Qed.
Lemma dropZ_succ l x n :
  l !! n = Some x → dropZ n l = x :: dropZ (Z.succ n) l.
Proof.
  rewrite lookupZ_eq. Z.case_to_onat; simpl. 2:done.
  intros. unfold dropZ. erewrite drop_S by done. repeat f_equal. lia.
Qed.
Lemma dropZ_lengthZ l n : lengthZ (dropZ n l) = Z.max 0 (lengthZ l - (Z.max 0 n)).
Proof. unfold lengthZ, dropZ. rewrite drop_length. lia. Qed.
Lemma dropZ_lengthZ_le l n : 0 ≤ n ≤ lengthZ l → lengthZ (dropZ n l) = lengthZ l - n.
Proof. intros. rewrite dropZ_lengthZ. lia. Qed.
Lemma dropZ_ge l n : lengthZ l ≤ n → dropZ n l = [].
Proof. unfold dropZ. intros. rewrite drop_ge by lia. done. Qed.
Lemma dropZ_le l n : n ≤ 0 → dropZ n l = l.
Proof. unfold dropZ. intros. rewrite Z2Nat.nonpos by done. rewrite drop_0. done. Qed.
Lemma dropZ_all l : dropZ (lengthZ l) l = [].
Proof. by apply dropZ_ge. Qed.
Lemma dropZ_dropZ l n1 n2 :
  0 ≤ n1 → 0 ≤ n2 → dropZ n1 (dropZ n2 l) = dropZ (n2 + n1) l.
Proof. intros. unfold dropZ. rewrite drop_drop. f_equal. lia. Qed.
Lemma dropZ_app_le l k n :
  n ≤ lengthZ l → dropZ n (l ++ k) = dropZ n l ++ k.
Proof. unfold dropZ. intros. rewrite drop_app_le by lia. done. Qed.
Lemma dropZ_app l k : dropZ (lengthZ l) (l ++ k) = k.
Proof. by rewrite dropZ_app_le, dropZ_all. Qed.
Lemma dropZ_app_alt l k n : n = lengthZ l → dropZ n (l ++ k) = k.
Proof. intros ->. by apply dropZ_app. Qed.
Lemma dropZ_app3_alt l1 l2 l3 n :
  n = lengthZ l1 → dropZ n ((l1 ++ l2) ++ l3) = l2 ++ l3.
Proof. intros ->. by rewrite <-(assoc_L (++)), dropZ_app. Qed.
Lemma dropZ_app_ge l k n :
  lengthZ l ≤ n → dropZ n (l ++ k) = dropZ (n - lengthZ l) k.
Proof.
  unfold dropZ. intros. rewrite drop_app_ge by lia. f_equal. lia.
Qed.
Lemma dropZ_add_app l k n m :
  lengthZ l = n → 0 ≤ m → dropZ (n + m) (l ++ k) = dropZ m k.
Proof.
  intros <- ?. rewrite <-dropZ_dropZ, dropZ_app; try done. lia.
Qed.
Lemma lookupZ_dropZ l n i :
  0 ≤ n → 0 ≤ i → dropZ n l !! i = l !! (n + i).
Proof.
  intros. unfold dropZ. rewrite !lookupZ_eq, !Z.to_onat_nonneg by lia. simpl.
  rewrite lookup_drop. f_equal. lia.
Qed.
Lemma dropZ_insertZ_le l n i x : 0 ≤ n ≤ i → dropZ n (<[i:=x]>l) = <[i-n:=x]>(dropZ n l).
Proof.
  intros. unfold dropZ. rewrite !insertZ_eq.
  rewrite !Z.to_onat_nonneg by lia. simpl. rewrite drop_insert_le by lia.
  repeat f_equal. lia.
Qed.
Lemma dropZ_insertZ_gt l n i x : i < n → dropZ n (<[i:=x]>l) = dropZ n l.
Proof.
  intros. rewrite insertZ_eq. Z.case_to_onat; simpl. 2:done.
  unfold dropZ. rewrite drop_insert_gt by lia. done.
Qed.
Lemma takeZ_takeZ_dropZ l n m :
  0 ≤ n → 0 ≤ m → takeZ n l ++ takeZ m (dropZ n l) = takeZ (n + m) l.
Proof.
  intros. unfold takeZ, dropZ. rewrite take_take_drop. f_equal. lia.
Qed.
Lemma dropZ_takeZ_dropZ l n m :
  n ≤ m → dropZ n (takeZ m l) ++ dropZ m l = dropZ n l.
Proof.
  intros. unfold dropZ, takeZ. rewrite drop_take_drop by lia. done.
Qed.
Lemma insertZ_takeZ_dropZ l i x :
  0 ≤ i < lengthZ l →
  <[i:=x]> l = takeZ i l ++ x :: dropZ (Z.succ i) l.
Proof.
  unfold takeZ, dropZ in *.
  intros Hi. rewrite insertZ_eq. rewrite Z.to_onat_nonneg by lia. simpl.
  rewrite insert_take_drop by lia. repeat f_equal. lia.
Qed.

(** ** Properties of the [replicateZ] function *)
Lemma replicateZ_lengthZ n x : 0 ≤ n → lengthZ (replicateZ n x) = n.
Proof. unfold lengthZ, replicateZ. rewrite replicate_length. lia. Qed.
Lemma lookupZ_replicateZ n x y i :
  replicateZ n x !! i = Some y ↔ y = x ∧ 0 ≤ i < n.
Proof.
  unfold replicateZ. rewrite lookupZ_eq. Z.case_to_onat; simpl.
  2:{ naive_solver lia. }
  rewrite lookup_replicate. naive_solver lia.
Qed.
Lemma elem_of_replicateZ n x y : y ∈ replicateZ n x ↔ y = x ∧ n > 0.
Proof.
  rewrite elem_of_list_lookupZ.
  setoid_rewrite lookupZ_replicateZ; naive_solver eauto with lia.
Qed.
Lemma lookupZ_replicateZ_1 n x y i :
  replicateZ n x !! i = Some y → y = x ∧ 0 ≤ i < n.
Proof. by rewrite lookupZ_replicateZ. Qed.
Lemma lookupZ_replicateZ_2 n x i : 0 ≤ i < n → replicateZ n x !! i = Some x.
Proof. by rewrite lookupZ_replicateZ. Qed.
Lemma lookupZ_replicateZ_None n x i : (i < 0 ∨ n ≤ i) ↔ replicateZ n x !! i = None.
Proof.
  unfold replicateZ. rewrite lookupZ_eq. Z.case_to_onat; simpl.
  2:{ naive_solver lia. }
  rewrite <-lookup_replicate_None. naive_solver lia.
Qed.
Lemma insertZ_replicateZ x n i : <[i:=x]>(replicateZ n x) = replicateZ n x.
Proof. rewrite insertZ_eq. Z.case_to_onat; simpl. 2:done. apply insert_replicate. Qed.
Lemma insertZ_replicateZ_lt x y n i :
  0 ≤ i < n →
  <[i:=y]>(replicateZ n x) = replicateZ i x ++ y :: replicateZ (n - i - 1) x.
Proof.
  intros. rewrite insertZ_eq, Z.to_onat_nonneg by lia. simpl.
  unfold replicateZ. rewrite insert_replicate_lt by lia.
  repeat f_equal; lia.
Qed.
Lemma elem_of_replicateZ_inv x n y : x ∈ replicateZ n y → x = y.
Proof. apply elem_of_replicate_inv. Qed.
Lemma replicateZ_succ n x : 0 ≤ n → replicateZ (Z.succ n) x = x :: replicateZ n x.
Proof. unfold replicateZ. rewrite <-replicate_S. intros. f_equal. lia. Qed.
Lemma replicateZ_succ_end n x : 0 ≤ n → replicateZ (Z.succ n) x = replicateZ n x ++ [x].
Proof. unfold replicateZ. rewrite <-replicate_S_end. intros. f_equal. lia. Qed.
Lemma replicateZ_add n m x :
  0 ≤ n →
  0 ≤ m →
  replicateZ (n + m) x = replicateZ n x ++ replicateZ m x.
Proof. intros. unfold replicateZ. rewrite <-replicate_add. f_equal. lia. Qed.
Lemma replicateZ_cons_app n x :
  x :: replicateZ n x = replicateZ n x ++ [x].
Proof. apply replicate_cons_app. Qed.
Lemma takeZ_replicateZ n m x : takeZ n (replicateZ m x) = replicateZ (Z.min n m) x.
Proof. unfold takeZ, replicateZ. rewrite take_replicate. f_equal. lia. Qed.
Lemma takeZ_replicateZ_add n m x : 0 ≤ m → takeZ n (replicateZ (n + m) x) = replicateZ n x.
Proof. rewrite takeZ_replicateZ. intros. f_equal. lia. Qed.
Lemma dropZ_replicateZ n m x : 0 ≤ n → dropZ n (replicateZ m x) = replicateZ (m - n) x.
Proof. unfold dropZ, replicateZ. rewrite drop_replicate. intros. f_equal. lia. Qed.
Lemma dropZ_replicateZ_add n m x : 0 ≤ n → dropZ n (replicateZ (n + m) x) = replicateZ m x.
Proof. intros. rewrite dropZ_replicateZ by done. f_equal. lia. Qed.
Lemma replicateZ_as_elem_of x n l :
  replicateZ n x = l ↔ lengthZ l = 0 `max` n ∧ ∀ y, y ∈ l → y = x.
Proof.
  unfold replicateZ. rewrite replicate_as_elem_of. naive_solver lia.
Qed.
Lemma reverse_replicateZ n x : reverse (replicateZ n x) = replicateZ n x.
Proof. apply reverse_replicate. Qed.
Lemma tail_replicateZ x n : tail (replicateZ n x) = replicateZ (Z.pred n) x.
Proof. unfold replicateZ. rewrite tail_replicate. f_equal. lia. Qed.
Lemma head_replicateZ_Some x n : 1 ≤ n → head (replicateZ n x) = Some x.
Proof. unfold replicateZ. intros. rewrite head_replicate_Some by lia. done. Qed.

(** ** Properties of the [Permutation] predicate *)
Global Instance lengthZ_Permutation_proper : Proper ((≡ₚ) ==> (=)) (@lengthZ A).
Proof. unfold lengthZ. intros ?? ->. done. Qed.

Lemma replicateZ_Permutation n x l : replicateZ n x ≡ₚ l → replicateZ n x = l.
Proof. apply replicate_Permutation. Qed.

Lemma Permutation_injZ l1 l2 :
  Permutation l1 l2 ↔
    lengthZ l1 = lengthZ l2 ∧
    ∃ f : Z → Z, Inj (=) (=) f ∧ ∀ i, l1 !! i = l2 !! f i.
Proof.
  rewrite Permutation_inj. split.
  - intros [Hlen (f & INJ & Hf)].
    split. 1: by lia.
    exists (λ x:Z, from_option (λ n, Z.of_nat (f n)) x (Z.to_onat x)). split.
    + intros x y. do 2 Z.case_to_onat; simpl; try lia.
      intros ?%Nat2Z.inj'%INJ. lia.
    + intros i. rewrite !lookupZ_eq. Z.case_to_onat; simpl.
      * rewrite Z.to_onat_nonneg by lia. simpl.
        rewrite Nat2Z.id. apply Hf.
      * rewrite Z.to_onat_neg by lia. simpl. done.
  - intros [Hlen (f & INJ & Hf)].
    split. 1: by lia.
    assert (∀ n:nat, (n < length l1)%nat → 0 ≤ f (Z.of_nat n) < lengthZ l1) as Hinbounds.
    { intros n Hn. rewrite Hlen. apply lookupZ_lt_is_Some.
      rewrite <-Hf. apply lookupZ_lt_is_Some. lia. }
    assert (∀ n:nat, ¬ (n < length l1)%nat → f (Z.of_nat n) < 0 ∨ lengthZ l1 ≤ f (Z.of_nat n)) as Hoob.
    { intros n Hn. rewrite Hlen. apply lookupZ_ge_None.
      rewrite <-Hf. apply lookupZ_ge_None. right. lia. }
    exists (λ n:nat, if decide (n < length l1) then Z.to_nat (f (Z.of_nat n)) else n)%nat. split.
    + intros i j. case_decide.
      * feed pose proof (Hinbounds i) as Hi. { done. }
        case_decide.
        2:{ intros. exfalso. lia. }
        feed pose proof (Hinbounds j) as Hj. { done. }
        intros ?%Z2Nat.inj%INJ; lia.
      * feed pose proof (Hoob i) as Hi. { done. }
        case_decide. 2:done.
        intros. exfalso. feed pose proof (Hinbounds j) as Hj. { done. }
        lia.
    + intros i. case_decide.
      2:{ rewrite (lookup_ge_None_2 l2 i) by lia. rewrite (lookup_ge_None_2 l1 i) by lia. done. }
      feed pose proof (Hinbounds i) as Hi. { done. }
      generalize (Hf (Z.of_nat i)). clear Hf.
      rewrite !lookupZ_eq, !Z.to_onat_nonneg by lia. simpl.
      rewrite Nat2Z.id. intros ->. done.
Qed.

(** ** Properties of the [filter] function *)
Section filter.
  Context (P : A → Prop) `{∀ x, Decision (P x)}.

  Lemma filter_lengthZ l : lengthZ (filter P l) ≤ lengthZ l.
  Proof. generalize (filter_length P l). lia. Qed.
  Lemma filter_length_lt l x : x ∈ l → ¬P x → lengthZ (filter P l) < lengthZ l.
  Proof. intros Hx HP. generalize (filter_length_lt P l _ Hx HP). lia. Qed.
End filter.

(** ** Properties of the [prefix] and [suffix] predicates *)
Lemma prefix_takeZ l n : takeZ n l `prefix_of` l.
Proof. unfold takeZ. apply prefix_take. Qed.
Lemma prefix_lookupZ l1 l2 i x :
  l1 !! i = Some x → l1 `prefix_of` l2 → l2 !! i = Some x.
Proof. rewrite !lookupZ_eq. Z.case_to_onat; simpl. 2:done. apply prefix_lookup. Qed.
Lemma prefix_lengthZ l1 l2 : l1 `prefix_of` l2 → lengthZ l1 ≤ lengthZ l2.
Proof. intros [? ->]. rewrite app_lengthZ. lia. Qed.

Lemma suffix_dropZ l n : dropZ n l `suffix_of` l.
Proof. unfold dropZ. apply suffix_drop. Qed.
Lemma suffix_lookupZ l1 l2 i x :
  l1 !! i = Some x → l1 `suffix_of` l2 → l2 !! (i + (lengthZ l2 - lengthZ l1)) = Some x.
Proof.
  intros Hi [k ->]. rewrite app_lengthZ.
  efeed pose proof lookupZ_lt_is_Some_1. 1:eauto.
  replace (lengthZ k + lengthZ l1 - lengthZ l1) with (lengthZ k) by lia.
  rewrite lookupZ_app_r by lia. rewrite <-Hi. f_equal. lia.
Qed.
Lemma suffix_lookupZ' l1 l2 i x :
  l1 !! (i - (lengthZ l2 - lengthZ l1)) = Some x → l1 `suffix_of` l2 → l2 !! i = Some x.
Proof.
  intros Hl1 Hsuff.
  rewrite <-(suffix_lookupZ _ _ _ _ Hl1 Hsuff).
  f_equal. lia.
Qed.
Lemma suffix_lengthZ l1 l2 : l1 `suffix_of` l2 → lengthZ l1 ≤ lengthZ l2.
Proof. intros [? ->]. rewrite app_lengthZ. lia. Qed.

(** ** Properties of the [sublist] predicate *)
Lemma sublist_lengthZ l1 l2 : l1 `sublist_of` l2 → lengthZ l1 ≤ lengthZ l2.
Proof. unfold lengthZ. intros ?%sublist_length. lia. Qed.
Lemma sublist_takeZ l i : takeZ i l `sublist_of` l.
Proof. unfold takeZ. apply sublist_take. Qed.
Lemma sublist_dropZ l i : dropZ i l `sublist_of` l.
Proof. unfold dropZ. apply sublist_drop. Qed.

(** ** Properties of the [Forall] and [Exists] predicate *)
Section Forall_Exists.
  Context (P : A → Prop).

  Lemma Forall_lookupZ l : Forall P l ↔ ∀ i x, l !! i = Some x → P x.
  Proof.
    rewrite Forall_forall. setoid_rewrite elem_of_list_lookupZ. naive_solver.
  Qed.
  Lemma Forall_lookupZ_1 l i x : Forall P l → l !! i = Some x → P x.
  Proof. rewrite Forall_lookupZ. eauto. Qed.
  Lemma Forall_lookupZ_2 l : (∀ i x, l !! i = Some x → P x) → Forall P l.
  Proof. by rewrite Forall_lookupZ. Qed.
  Lemma Forall_insertZ l i x : Forall P l → P x → Forall P (<[i:=x]>l).
  Proof.
    rewrite insertZ_eq. Z.case_to_onat; simpl. 2:by auto.
    apply Forall_insert.
  Qed.
  Lemma Forall_replicateZ n x : P x → Forall P (replicateZ n x).
  Proof. apply Forall_replicate. Qed.
  Lemma Forall_replicateZ_eq n (x : A) : Forall (x =.) (replicateZ n x).
  Proof using -(P). apply Forall_replicate_eq. Qed.
  Lemma Forall_takeZ n l : Forall P l → Forall P (takeZ n l).
  Proof. unfold takeZ. apply Forall_take. Qed.
  Lemma Forall_drop n l : Forall P l → Forall P (dropZ n l).
  Proof. unfold dropZ. apply Forall_drop. Qed.
End Forall_Exists.

Lemma replicateZ_as_Forall (x : A) n l :
  replicateZ n x = l ↔ lengthZ l = 0 `max` n ∧ Forall (x =.) l.
Proof. rewrite replicateZ_as_elem_of, Forall_forall. naive_solver. Qed.
Lemma replicateZ_as_Forall_2 (x : A) n l :
  0 ≤ n → lengthZ l = n → Forall (x =.) l → replicateZ n x = l.
Proof. intros. eapply replicateZ_as_Forall. naive_solver lia. Qed.

End general_properties.

(** ** Properties of the [Forall2] predicate *)
Lemma Forall2_same_lengthZ {A B} (l : list A) (k : list B) :
  Forall2 (λ _ _, True) l k ↔ lengthZ l = lengthZ k.
Proof. rewrite Forall2_same_length. unfold lengthZ. naive_solver lia. Qed.

Section Forall2.
  Context {A B} (P : A → B → Prop).
  Implicit Types x : A.
  Implicit Types y : B.
  Implicit Types l : list A.
  Implicit Types k : list B.
  Implicit Types i j : Z.

  Lemma Forall2_lengthZ l k : Forall2 P l k → lengthZ l = lengthZ k.
  Proof. intros ?%Forall2_length. unfold lengthZ. lia. Qed.
  Lemma Forall2_lengthZ_l l k n : Forall2 P l k → lengthZ l = n → lengthZ k = n.
  Proof. intros ? <-; symmetry. by apply Forall2_lengthZ. Qed.
  Lemma Forall2_lengthZ_r l k n : Forall2 P l k → lengthZ k = n → lengthZ l = n.
  Proof. intros ? <-. by apply Forall2_lengthZ. Qed.

  Lemma Forall2Z_true l k : (∀ x y, P x y) → lengthZ l = lengthZ k → Forall2 P l k.
  Proof. rewrite <-Forall2_same_lengthZ. induction 2; naive_solver. Qed.

  Lemma Forall_Forall2Z_l l k :
    lengthZ l = lengthZ k → Forall (λ x, ∀ y, P x y) l → Forall2 P l k.
  Proof. rewrite <-Forall2_same_lengthZ. induction 1; inversion 1; auto. Qed.
  Lemma Forall_Forall2Z_r l k :
    lengthZ l = lengthZ k → Forall (λ y, ∀ x, P x y) k → Forall2 P l k.
  Proof. rewrite <-Forall2_same_lengthZ. induction 1; inversion 1; auto. Qed.

  Lemma Forall2Z_app_l l1 l2 k :
    Forall2 P l1 (takeZ (lengthZ l1) k) → Forall2 P l2 (dropZ (lengthZ l1) k) →
    Forall2 P (l1 ++ l2) k.
  Proof. intros. rewrite <-(takeZ_dropZ (lengthZ l1) k). by apply Forall2_app. Qed.
  Lemma Forall2Z_app_r l k1 k2 :
    Forall2 P (takeZ (lengthZ k1) l) k1 → Forall2 P (dropZ (lengthZ k1) l) k2 →
    Forall2 P l (k1 ++ k2).
  Proof. intros. rewrite <-(takeZ_dropZ (lengthZ k1) l). by apply Forall2_app. Qed.
  Lemma Forall2Z_app_inv l1 l2 k1 k2 :
    lengthZ l1 = lengthZ k1 →
    Forall2 P (l1 ++ l2) (k1 ++ k2) → Forall2 P l1 k1 ∧ Forall2 P l2 k2.
  Proof.
    rewrite <-Forall2_same_lengthZ. induction 1; inversion 1; naive_solver.
  Qed.

  Lemma Forall2_takeZ l k n : Forall2 P l k → Forall2 P (takeZ n l) (takeZ n k).
  Proof. apply Forall2_take. Qed.
  Lemma Forall2_dropZ l k n : Forall2 P l k → Forall2 P (dropZ n l) (dropZ n k).
  Proof. apply Forall2_drop. Qed.

  Lemma Forall2_lookupZ l k :
    Forall2 P l k ↔ ∀ i, option_Forall2 P (l !! i) (k !! i).
  Proof.
    rewrite Forall2_lookup. split; intros Hl i.
    - generalize (Hl (Z.to_nat i)); clear Hl.
      rewrite !lookupZ_eq; Z.case_to_onat; simpl.
      2: by auto using None_Forall2.
      done.
    - generalize (Hl (Z.of_nat i)); clear Hl.
      rewrite !lookupZ_of_nat. done.
  Qed.
  Lemma Forall2_lookupZ_lr l k i x y :
    Forall2 P l k → l !! i = Some x → k !! i = Some y → P x y.
  Proof. rewrite Forall2_lookupZ; intros H; destruct (H i); naive_solver. Qed.
  Lemma Forall2_lookupZ_l l k i x :
    Forall2 P l k → l !! i = Some x → ∃ y, k !! i = Some y ∧ P x y.
  Proof. rewrite Forall2_lookupZ; intros H; destruct (H i); naive_solver. Qed.
  Lemma Forall2_lookup_r l k i y :
    Forall2 P l k → k !! i = Some y → ∃ x, l !! i = Some x ∧ P x y.
  Proof. rewrite Forall2_lookupZ; intros H; destruct (H i); naive_solver. Qed.
  Lemma Forall2_same_lengthZ_lookup_2 l k :
    lengthZ l = lengthZ k →
    (∀ i x y, l !! i = Some x → k !! i = Some y → P x y) → Forall2 P l k.
  Proof.
    intros Hlen Hi. eapply Forall2_same_length_lookup_2. 1:lia.
    intros i x y. generalize (Hi (Z.of_nat i) x y). clear Hi.
    rewrite !lookupZ_of_nat. done.
  Qed.
  Lemma Forall2_same_lengthZ_lookup l k :
    Forall2 P l k ↔
      lengthZ l = lengthZ k ∧
      (∀ i x y, l !! i = Some x → k !! i = Some y → P x y).
  Proof.
    naive_solver eauto using Forall2_lengthZ,
      Forall2_lookupZ_lr, Forall2_same_lengthZ_lookup_2.
  Qed.

  Lemma Forall2_insertZ l k x y i :
    Forall2 P l k → P x y → Forall2 P (<[i:=x]> l) (<[i:=y]> k).
  Proof. rewrite !insertZ_eq. Z.case_to_onat; simpl. 2:done. apply Forall2_insert. Qed.

  Lemma Forall2_replicateZ_l k n x :
    lengthZ k = n → Forall (P x) k → Forall2 P (replicateZ n x) k.
  Proof. intros <-. apply Forall2_replicate_l. lia. Qed.
  Lemma Forall2_replicateZ_r l n y :
    lengthZ l = n → Forall (flip P y) l → Forall2 P l (replicateZ n y).
  Proof. intros <-. apply Forall2_replicate_r. lia. Qed.
  Lemma Forall2_replicateZ n x y :
    P x y → Forall2 P (replicateZ n x) (replicateZ n y).
  Proof. apply Forall2_replicate. Qed.
End Forall2.

Section Forall2_proper.
  Context  {A} (R : relation A).
  Implicit Types i j : Z.

  Global Instance: Proper (Forall2 R ==> (=)) lengthZ.
  Proof. repeat intro. eauto using Forall2_lengthZ. Qed.
  Global Instance: ∀ n, Proper (Forall2 R ==> Forall2 R) (takeZ n).
  Proof. repeat intro. eauto using Forall2_takeZ. Qed.
  Global Instance: ∀ n, Proper (Forall2 R ==> Forall2 R) (dropZ n).
  Proof. repeat intro. eauto using Forall2_dropZ. Qed.

  Global Instance: ∀ i, Proper (Forall2 R ==> option_Forall2 R) (lookup i).
  Proof. repeat intro. by apply Forall2_lookupZ. Qed.
  Global Instance: ∀ i, Proper (R ==> Forall2 R ==> Forall2 R) (insert i).
  Proof. repeat intro. eauto using Forall2_insertZ. Qed.

  Global Instance: ∀ n, Proper (R ==> Forall2 R) (replicateZ n).
  Proof. repeat intro. eauto using Forall2_replicateZ. Qed.
End Forall2_proper.

(** Setoids *)
Section setoid.
  Context `{Equiv A}.
  Implicit Types l k : list A.
  Implicit Types i j : Z.

  Lemma list_equiv_lookupZ `{!Equivalence (≡@{A})} l k :
    l ≡ k ↔ ∀ i, l !! i ≡ k !! i.
  Proof.
    rewrite list_equiv_lookup.
    split; intros Hl i.
    1: generalize (Hl (Z.to_nat i)).
    2: generalize (Hl (Z.of_nat i)).
    all: rewrite !lookupZ_eq; Z.case_to_onat; simpl.
    - auto.
    - auto.
    - rewrite Nat2Z.id. auto.
    - lia.
  Qed.

  Global Instance lengthZ_proper : Proper ((≡@{list A}) ==> (=)) lengthZ.
  Proof. unfold lengthZ. intros ?? ->. done. Qed.
  Global Instance takeZ_proper n : Proper ((≡@{list A}) ==> (≡)) (takeZ n).
  Proof. solve_proper. Qed.
  Global Instance dropZ_proper n : Proper ((≡@{list A}) ==> (≡)) (dropZ n).
  Proof. solve_proper. Qed.
  Global Instance list_lookupZ_proper `{!Equivalence (≡@{A})} i :
    Proper ((≡@{list A}) ==> (≡)) (lookup i).
  Proof.
    intros ?? EQ. rewrite !lookupZ_eq. Z.case_to_onat; simpl; repeat f_equiv; done.
  Qed.
  Global Instance list_insertZ_proper i :
    Proper ((≡) ==> (≡) ==> (≡@{list A})) (insert i).
  Proof.
    intros ?? EQx ?? EQl. rewrite !insertZ_eq. Z.case_to_onat; simpl; repeat f_equiv; done.
  Qed.
  Global Instance replicateZ_proper n : Proper ((≡@{A}) ==> (≡)) (replicateZ n).
  Proof. solve_proper. Qed.
End setoid.

(** * Properties of the monadic operations *)
Section fmap.
  Context {A B : Type} (f : A → B).
  Implicit Types l : list A.
  Implicit Types i j : Z.

  Lemma fmap_lengthZ l : lengthZ (f <$> l) = lengthZ l.
  Proof. unfold lengthZ. rewrite fmap_length. done. Qed.

  Lemma fmap_replicateZ n x :  f <$> replicateZ n x = replicateZ n (f x).
  Proof. apply fmap_replicate. Qed.
  Lemma fmap_takeZ n l : f <$> takeZ n l = takeZ n (f <$> l).
  Proof. unfold takeZ. apply fmap_take. Qed.
  Lemma fmap_dropZ n l : f <$> dropZ n l = dropZ n (f <$> l).
  Proof. unfold dropZ. apply fmap_drop. Qed.

  Lemma list_lookupZ_fmap l i : (f <$> l) !! i = f <$> (l !! i).
  Proof.
    rewrite !lookupZ_eq. Z.case_to_onat; simpl. 2:done.
    apply list_lookup_fmap.
  Qed.
  Lemma list_lookupZ_fmap_Some l i x :
    (f <$> l) !! i =  Some x ↔ ∃ y, l !! i = Some y ∧ x = f y.
  Proof. by rewrite list_lookupZ_fmap, fmap_Some. Qed.
  Lemma list_lookupZ_fmap_inv l i x :
    (f <$> l) !! i = Some x → ∃ y, x = f y ∧ l !! i = Some y.
  Proof.
    intros Hi. rewrite list_lookupZ_fmap in Hi.
    destruct (l !! i) eqn:?; simplify_eq/=; eauto.
  Qed.
  Lemma list_fmap_insertZ l i x: f <$> <[i:=x]>l = <[i:=f x]>(f <$> l).
  Proof.
    rewrite !insertZ_eq. Z.case_to_onat; simpl. 2:done.
    apply list_fmap_insert.
  Qed.
End fmap.

Section ext.
  Context {A B : Type}.
  Implicit Types l : list A.
  Implicit Types i j : Z.

  Lemma list_fmap_extZ (f g : A → B) l :
    (∀ i x, l !! i = Some x → f x = g x) → f <$> l = g <$> l.
  Proof.
    intros Hfg. apply list_eqZ; intros i. rewrite !list_lookupZ_fmap.
    destruct (l !! i) eqn:?; f_equal/=; eauto.
  Qed.
  Lemma list_fmap_equiv_extZ `{!Equiv B, !Equivalence (≡@{B})} (f g : A → B) l :
    (∀ i x, l !! i = Some x → f x ≡ g x) → f <$> l ≡ g <$> l.
  Proof.
    intros Hl. apply list_equiv_lookupZ; intros i. rewrite !list_lookupZ_fmap.
    destruct (l !! i) eqn:?; simpl; constructor; eauto.
  Qed.
End ext.

Section mapM.
  Context {A B : Type} (f : A → option B).

  Lemma mapM_lengthZ l k : mapM f l = Some k → lengthZ l = lengthZ k.
  Proof. intros. unfold lengthZ. erewrite mapM_length by done. done. Qed.
End mapM.

(** ** Properties of the [zip_with] and [zip] functions *)
Section zip_with.
  Context {A B C : Type} (f : A → B → C).
  Implicit Types x : A.
  Implicit Types y : B.
  Implicit Types l : list A.
  Implicit Types k : list B.
  Implicit Types i j : Z.

  Lemma zip_with_appZ l1 l2 k1 k2 :
    lengthZ l1 = lengthZ k1 →
    zip_with f (l1 ++ l2) (k1 ++ k2) = zip_with f l1 k1 ++ zip_with f l2 k2.
  Proof. unfold lengthZ. intros ?%Nat2Z.inj'. apply zip_with_app. done. Qed.
  Lemma zip_with_appZ_l l1 l2 k :
    zip_with f (l1 ++ l2) k
    = zip_with f l1 (takeZ (lengthZ l1) k) ++ zip_with f l2 (dropZ (lengthZ l1) k).
  Proof.
    rewrite zip_with_app_l. unfold takeZ, dropZ, lengthZ. repeat f_equal; lia.
  Qed.
  Lemma zip_with_appZ_r l k1 k2 :
    zip_with f l (k1 ++ k2)
    = zip_with f (takeZ (lengthZ k1) l) k1 ++ zip_with f (dropZ (lengthZ k1) l) k2.
  Proof.
    rewrite zip_with_app_r. unfold takeZ, dropZ, lengthZ. repeat f_equal; lia.
  Qed.

  Lemma zip_with_lengthZ l k :
    lengthZ (zip_with f l k) = Z.min (lengthZ l) (lengthZ k).
  Proof. unfold lengthZ. rewrite zip_with_length. lia. Qed.
  Lemma zip_with_lengthZ_l l k :
    lengthZ l ≤ lengthZ k → lengthZ (zip_with f l k) = lengthZ l.
  Proof. rewrite zip_with_lengthZ; lia. Qed.
  Lemma zip_with_lengthZ_l_eq l k :
    lengthZ l = lengthZ k → lengthZ (zip_with f l k) = lengthZ l.
  Proof. rewrite zip_with_lengthZ; lia. Qed.
  Lemma zip_with_lengthZ_r l k :
    lengthZ k ≤ lengthZ l → lengthZ (zip_with f l k) = lengthZ k.
  Proof. rewrite zip_with_lengthZ; lia. Qed.
  Lemma zip_with_lengthZ_r_eq l k :
    lengthZ k = lengthZ l → lengthZ (zip_with f l k) = lengthZ k.
  Proof. rewrite zip_with_lengthZ; lia. Qed.
  Lemma lookupZ_zip_with l k i :
    zip_with f l k !! i = (x ← l !! i; y ← k !! i; Some (f x y)).
  Proof.
    rewrite !lookupZ_eq. Z.case_to_onat; simpl. 2:done.
    apply lookup_zip_with.
  Qed.
  Lemma lookupZ_zip_with_Some l k i z :
    zip_with f l k !! i = Some z
    ↔ ∃ x y, z = f x y ∧ l !! i = Some x ∧ k !! i = Some y.
  Proof. rewrite lookupZ_zip_with. destruct (l !! i), (k !! i); naive_solver. Qed.
  Lemma insertZ_zip_with l k i x y :
    <[i:=f x y]>(zip_with f l k) = zip_with f (<[i:=x]>l) (<[i:=y]>k).
  Proof.
    rewrite !insertZ_eq. Z.case_to_onat; simpl. 2:done.
    apply insert_zip_with.
  Qed.

  Lemma zip_with_replicateZ n x y :
    zip_with f (replicateZ n x) (replicateZ n y) = replicateZ n (f x y).
  Proof. apply zip_with_replicate. Qed.
  Lemma zip_with_replicateZ_l n x k :
    lengthZ k ≤ n → zip_with f (replicateZ n x) k = f x <$> k.
  Proof. intros. unfold replicateZ. rewrite zip_with_replicate_l by lia. done. Qed.
  Lemma zip_with_replicateZ_r n y l :
    lengthZ l ≤ n → zip_with f l (replicateZ n y) = flip f y <$> l.
  Proof. intros. unfold replicateZ. rewrite zip_with_replicate_r by lia. done. Qed.
  Lemma zip_with_replicateZ_r_eq n y l :
    lengthZ l = n → zip_with f l (replicateZ n y) = flip f y <$> l.
  Proof. intros; apply zip_with_replicateZ_r; lia. Qed.

  Lemma zip_with_takeZ n l k :
    takeZ n (zip_with f l k) = zip_with f (takeZ n l) (takeZ n k).
  Proof. apply zip_with_take. Qed.
  Lemma zip_with_dropZ n l k :
    dropZ n (zip_with f l k) = zip_with f (dropZ n l) (dropZ n k).
  Proof. apply zip_with_drop. Qed.
  Lemma zip_with_takeZ_l' n l k :
    lengthZ l `min` lengthZ k ≤ n → zip_with f (takeZ n l) k = zip_with f l k.
  Proof. intros. apply zip_with_take_l'. lia. Qed.
  Lemma zip_with_takeZ_l l k :
    zip_with f (takeZ (lengthZ k) l) k = zip_with f l k.
  Proof. apply zip_with_takeZ_l'; lia. Qed.
  Lemma zip_with_takeZ_r' n l k :
    lengthZ l `min` lengthZ k ≤ n → zip_with f l (takeZ n k) = zip_with f l k.
  Proof. intros. apply zip_with_take_r'. lia. Qed.
  Lemma zip_with_takeZ_r l k :
    zip_with f l (takeZ (lengthZ l) k) = zip_with f l k.
  Proof. apply zip_with_takeZ_r'; lia. Qed.
  Lemma zip_with_takeZ_both' n1 n2 l k :
    lengthZ l `min` lengthZ k ≤ n1 → lengthZ l `min` lengthZ k ≤ n2 →
    zip_with f (takeZ n1 l) (takeZ n2 k) = zip_with f l k.
  Proof.
    intros.
    rewrite zip_with_takeZ_l'; [apply zip_with_takeZ_r' | rewrite takeZ_lengthZ]; lia.
  Qed.
  Lemma zip_with_takeZ_both l k :
    zip_with f (takeZ (lengthZ k) l) (takeZ (lengthZ l) k) = zip_with f l k.
  Proof. apply zip_with_takeZ_both'; lia. Qed.

  Lemma elem_of_lookupZ_zip_with_1 l k (z : C) :
    z ∈ zip_with f l k → ∃ i x y, z = f x y ∧ l !! i = Some x ∧ k !! i = Some y.
  Proof.
    intros [i Hin]%elem_of_list_lookupZ. rewrite lookupZ_zip_with in Hin.
    simplify_option_eq; naive_solver.
  Qed.

  Lemma elem_of_lookupZ_zip_with_2 l k x y (z : C) i :
    l !! i = Some x → k !! i = Some y → f x y ∈ zip_with f l k.
  Proof.
    intros Hl Hk. rewrite elem_of_list_lookupZ.
    exists i. by rewrite lookupZ_zip_with, Hl, Hk.
  Qed.

  Lemma elem_of_lookupZ_zip_with l k (z : C) :
    z ∈ zip_with f l k ↔ ∃ i x y, z = f x y ∧ l !! i = Some x ∧ k !! i = Some y.
  Proof.
    naive_solver eauto using
                 elem_of_lookupZ_zip_with_1, elem_of_lookupZ_zip_with_2.
  Qed.
End zip_with.
