From stdpp Require Import base.

Succeed Example is_not_id : NotId (λ x:bool, not x) := _.
Fail Example is_id : NotId (λ x:bool, x) := _.
Fail Example is_evar : NotId _ := _.

Axiom compose_inj_unguarded :
  ∀ {A B C : Type} (R1 : relation A) (R2 : relation B) (R3 : relation C)
  (f : A → B) (g : B → C),
  Inj R1 R2 f → Inj R2 R3 g → Inj R1 R3 (g ∘ f).

(* The test below replicates what would happen if typeclass search used [modulo_eta], which allows it to unify [f ~= ?g ∘?h] by picking either [g := f] and [h := λ x, x] or [g := λ x, x] and [h := f] in queries such as [Inj _ _ _ f]. Together with [id_inj], these solutions end in loops. *)
Goal ∀ (f: bool -> bool), Inj (=) (=) f.
Proof.
  intros f.
  (* We test that we can apply the unguarded hint followed by [id_inj]. *)
  Succeed eapply (compose_inj_unguarded _ _ _ (fun x => x) f);
    [eapply id_inj|].
  (* The tactic below produces exactly one subgoal identical to the original
  one, i.e. they constitute a loop. *)
  Fail progress (
      (eapply (compose_inj_unguarded _ _ (fun x => x) f));
      [eapply id_inj|]
    ).
  (* Switch sides *)
  Succeed eapply (compose_inj_unguarded _ _ _ f (fun x => x));
          [|eapply id_inj].
  Fail progress (
      (eapply (compose_inj_unguarded _ _ _ f (fun x => x)));
      [|eapply id_inj]
    ).

  (* Repeat this with the guarded version. We can still apply [compose_inj] and even [id_inj] but we are left with additional [NotId] subgoals. *)
  Succeed eapply (compose_inj _ _ _ (fun x => x) f);
    [..|eapply id_inj|].
  (* .. and those [NotId] subgoals are not solvable and thus break the loop. *)
  Fail eapply (compose_inj _ _ _ (fun x => x) f);
    [apply _ ..|eapply id_in|].
  (* Switch sides *)
  Succeed eapply (compose_inj _ _ _ f (fun x => x)).
  Fail eapply (compose_inj _ _ _ f (fun x => x));
    [apply _ ..| |eapply id_inj].
Abort.
