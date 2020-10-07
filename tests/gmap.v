From stdpp Require Import pmap gmap.

Transparent gmap_empty.
Arguments map_insert _ _ _ / _ _ _ _ : assert.

Theorem gmap_insert_comm :
  <[3:=false]> {[2:=true]} =@{gmap nat bool} <[2:=true]> {[3:=false]}.
Proof.
  simpl. Show.
  reflexivity.
Qed.

Arguments Plookup _ _ _ / : assert.

Theorem gmap_lookup_concrete :
  lookup (M:=gmap nat bool) 2 (<[3:=false]> {[2:=true]}) = Some true.
Proof. simpl. Show. reflexivity. Qed.

Fixpoint insert_l (m:gmap Z unit) (l: list Z) : gmap Z unit :=
  match l with
  | [] => m
  | p::l => <[p:=tt]> (insert_l m l)
  end.

Fixpoint n_positives (n:nat) (p:Z) : list Z :=
  match n with
  | 0 => []
  | S n => p :: n_positives n (1 + p)%Z
  end.

Fixpoint n_positives_rev (n:nat) (p:Z) : list Z :=
  match n with
  | 0 => []
  | S n => p :: n_positives_rev n (p - 1)%Z
  end.

Theorem gmap_lookup_insert_fwd_rev :
  insert_l ∅ (n_positives 500 1) = insert_l ∅ (n_positives_rev 500 500).
Proof.
  cbn [n_positives n_positives_rev Z.add Z.pos_sub Pos.add Pos.succ].
  Time reflexivity.
Qed.
