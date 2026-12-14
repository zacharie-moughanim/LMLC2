From LMLCProofLogRel Require Import MiniMLIR LogRel CustomTactics.
From Stdlib Require Import Utf8 Nat.

Import Relation_Operators.
Import MiniMLIR LogRel.MiniMLLogRel.

Theorem typing_implies_logrel :
  ∀ Γ Φ M τ,
    (Γ ⊢ M : τ) → Γ ⊢ M ≃( Φ ) M ; τ.
Proof.
  intros Γ Φ M τ Htyp.
  induction Htyp as [
    x Γ τ eqenv |
    Γ α β body Htypbody IH |
    Γ α β f arg Htypf IHf Htyparg IHarg |
    Γ |
    Γ |
    Γ B M N τ HtypB IHB HtypM IHM HtypN IHN |
    Γ M N α β HtypM IHM HtypN IHN |
    Γ M α β HtypM IHM |
    Γ M α β HtypM IHM |
    Γ τ M α HtypM IHM |
    Γ τ M N α HtypM IHM HtypN IHN
  ].
  - unfold logRel.
    intros θ θ' Himpl.
    simpl.
    specialize (Himpl x τ eqenv).
    apply logrelvalue_logrel.
    assumption.
  - intros θ θ' Himpl.
    exists (mlλ body).[θ], (mlλ body).[θ'].
    repeat split. 1, 2: apply rt_refl.
    constructor_logrelv.
    intros v1 v2 Hrelv.
    asimpl.
    specialize (IH (v1 .: θ) (v2 .: θ')).
    apply IH.
    intros x τ eq.
    destruct x as [|x'].
    + simpl in *. injection eq; intro eq'; subst.
      (* repeat split; try assumption.
    + simpl. apply Himpl. simpl in eq. assumption.
  - intros θ θ' Himpl.
    eapply logRelValue_app; eauto.
  - intros θ θ' Himpl. asimpl.
    unfold closedLogRel.
    exists mltrue, mltrue. repeat split; auto; apply rt_refl.
  - intros θ θ' Himpl. asimpl.
    unfold closedLogRel.
    exists mlfalse, mlfalse. repeat split; auto; apply rt_refl.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit.
  - admit. *)
  Abort.
