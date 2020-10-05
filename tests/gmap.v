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
