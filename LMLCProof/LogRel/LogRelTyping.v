From LMLCProofLogRel Require Import MiniMLIR LogRel CustomTactics.
From Stdlib Require Import Utf8 Nat.

Import Relation_Operators.
Import MiniMLIR LogRel.MiniMLLogRel.

Lemma semantic_typing_var x Γ τ Φ :
  Γ x = Some τ → Γ ⊢ mlvar x ≃(Φ) mlvar x ; τ.
Proof.
  intros Henv.
  intros θ θ' H.
  specialize (H x τ Henv).
  asimpl.
  apply logrelvalue_logrel.
  assumption.
Qed.

Lemma semantic_typing_fun Γ α β (body body' : {bind term}) Φ :
  (∀ x, occurs_free_term (S x) body → ∃ τ, Γ x = Some τ) →
  (∀ x, occurs_free_term (S x) body' → ∃ τ, Γ x = Some τ) → (* TODO see if we can lift this restriction *)
  typingEnv_enter_abs Γ α ⊢ body ≃(Φ) body' ; β →
  Γ ⊢ mlλ body ≃(Φ) mlλ body' ; α →T β.
Proof.
  intros Hclosed Hclosed' Hsemtyp θ θ' Himpl.
  asimpl.
  apply logrelvalue_logrel.
  constructor_logrelv.
  2: {
    intros x Hocc.
    specialize (occurs_free_subst x (mlλ body) θ) as [H _].
    apply H in Hocc; clear H.
    destruct Hocc as (y & Hocc & Hocc').
    simpl in Hocc.
    specialize (Hclosed y Hocc) as (τ & eq).
    specialize (Himpl y τ eq).
    apply logrelclosed_closed_l in Himpl.
    eapply Himpl.
    apply Hocc'.
  }
  2: {
    intros x Hocc.
    specialize (occurs_free_subst x (mlλ body') θ') as [H _].
    apply H in Hocc; clear H.
    destruct Hocc as (y & Hocc & Hocc').
    simpl in Hocc.
    specialize (Hclosed' y Hocc) as (τ & eq).
    specialize (Himpl y τ eq).
    apply logrelclosed_closed_r in Himpl.
    eapply Himpl.
    apply Hocc'.
  }
  intros v1 v2 Hrelarg.
  asimpl.
  apply Hsemtyp.
  clear -Hrelarg Himpl.
  intros [|x] τ eq; simpl.
  - simpl in eq. injection eq; intros eq'; subst. assumption.
  - apply Himpl. auto.
Qed.

Lemma semantic_typing_app Γ α β (M M' N N' : term) Φ :
  (Γ ⊢ M ≃(Φ) M' ; α →T β) →
  (Γ ⊢ N ≃(Φ) N' ; α) →
  (Γ ⊢ ml(M) N ≃(Φ) ml(M') N' ; β).
Proof.
  intros HsemtypM HsemtypN.
  specialize (logRelValue_app Γ M M' N N' _ _ _ HsemtypM HsemtypN) as H.
  assumption.
Qed.

Lemma semantic_typing_true Γ Φ :
  (Γ ⊢ mltrue ≃(Φ) mltrue ; mltbool).
Proof.
  intros θ θ' Himpl.
  asimpl.
  eexists; eexists.
  repeat split.
  1, 2: apply rt_refl.
  constructor_logrelv.
Qed.

Lemma semantic_typing_false Γ Φ :
  (Γ ⊢ mlfalse ≃(Φ) mlfalse ; mltbool).
Proof.
  intros θ θ' Himpl.
  asimpl.
  eexists; eexists.
  repeat split.
  1, 2: apply rt_refl.
  constructor_logrelv.
Qed.

Lemma semantic_typing_if Γ α (B B' M M' N N' : term) Φ :
  (Γ ⊢ B ≃(Φ) B' ; mltbool) →
  (Γ ⊢ M ≃(Φ) M' ; α) →
  (Γ ⊢ N ≃(Φ) N' ; α) →
  (Γ ⊢ mlif B then M else N ≃(Φ) mlif B' then M' else N' ; α).
Proof.
  intros HB HM HN.
  intros θ θ' Himpl.
  asimpl.
  specialize (HB θ θ' Himpl) as (vB & vB' & HredsB & HredsB' & HB).
  specialize (HM θ θ' Himpl) as (vM & vM' & HredsM & HredsM' & HM).
  specialize (HN θ θ' Himpl) as (vN & vN' & HredsN & HredsN' & HN).
  destruct vB; destruct vB'; try (exfalso; assumption).
  - eapply logrel_closed_by_antireduction.
    {
      eapply rt_trans; [|eapply rt_trans;[|eapply rt_trans]].
      + eapply ctx_steps with (E := (ccmlif □ then M.[θ] else N.[θ])).
        * apply HredsB.
        * repeat constructor.
      + eapply ctx_steps with (E := (ctmlif mltrue then □ else N.[θ])).
        * try_apply.
        * repeat constructor.
      + eapply ctx_steps with (E := (cemlif mltrue then vM else □)).
        * try_apply.
        * repeat constructor. eapply logrel_value_is_value_l. try_apply.
      + simpl. apply rt_step.
        eapply StepCtx with (E := □).
        3, 4: reflexivity.
        1: constructor.
        constructor.
        1, 2: eapply logrel_value_is_value_l.
        1, 2: try_apply.
    }
    {
      eapply rt_trans; [|eapply rt_trans;[|eapply rt_trans]].
      + eapply ctx_steps with (E := (ccmlif □ then M'.[θ'] else N'.[θ'])).
        * try_apply.
        * repeat constructor.
      + eapply ctx_steps with (E := (ctmlif mltrue then □ else N'.[θ'])).
        * try_apply.
        * repeat constructor.
      + eapply ctx_steps with (E := (cemlif mltrue then vM' else □)).
        * try_apply.
        * repeat constructor. eapply logrel_value_is_value_r. try_apply.
      + simpl. apply rt_step.
        eapply StepCtx with (E := □).
        3, 4: reflexivity.
        1: constructor.
        constructor.
        1, 2: eapply logrel_value_is_value_r.
        1, 2: try_apply.
    }
    + simpl. apply logrelvalue_logrel. assumption.
  - eapply logrel_closed_by_antireduction.
    {
      eapply rt_trans; [|eapply rt_trans;[|eapply rt_trans]].
      + eapply ctx_steps with (E := (ccmlif □ then M.[θ] else N.[θ])).
        * apply HredsB.
        * repeat constructor.
      + eapply ctx_steps with (E := (ctmlif mlfalse then □ else N.[θ])).
        * try_apply.
        * repeat constructor.
      + eapply ctx_steps with (E := (cemlif mlfalse then vM else □)).
        * try_apply.
        * repeat constructor. eapply logrel_value_is_value_l. try_apply.
      + simpl. apply rt_step.
        eapply StepCtx with (E := □).
        3, 4: reflexivity.
        1: constructor.
        constructor.
        1, 2: eapply logrel_value_is_value_l.
        1, 2: try_apply.
    }
    {
      eapply rt_trans; [|eapply rt_trans;[|eapply rt_trans]].
      + eapply ctx_steps with (E := (ccmlif □ then M'.[θ'] else N'.[θ'])).
        * try_apply.
        * repeat constructor.
      + eapply ctx_steps with (E := (ctmlif mlfalse then □ else N'.[θ'])).
        * try_apply.
        * repeat constructor.
      + eapply ctx_steps with (E := (cemlif mlfalse then vM' else □)).
        * try_apply.
        * repeat constructor. eapply logrel_value_is_value_r. try_apply.
      + simpl. apply rt_step.
        eapply StepCtx with (E := □).
        3, 4: reflexivity.
        1: constructor.
        constructor.
        1, 2: eapply logrel_value_is_value_r.
        1, 2: try_apply.
    }
    + simpl. apply logrelvalue_logrel. assumption.
Qed.

Lemma semantic_typing_pair Γ α β (M M' N N' : term) Φ :
  (Γ ⊢ M ≃(Φ) M' ; α) →
  (Γ ⊢ N ≃(Φ) N' ; β) →
  (Γ ⊢ ⟨M,N⟩ ≃(Φ) ⟨M',N'⟩ ; α ×T β).
Proof.
  intros HM HN.
  intros θ θ' Himpl.
  specialize (HM θ θ' Himpl) as (vM & vM' & HredsM & HredsM' & HM).
  specialize (HN θ θ' Himpl) as (vN & vN' & HredsN & HredsN' & HN).
  exists ⟨vM, vN⟩.
  exists ⟨vM', vN'⟩.
  repeat split.
  - asimpl.
    eapply rt_trans.
    + eapply ctx_steps with (E := cl⟨□,(N.[θ])⟩).
      * try_apply.
      * repeat constructor.
    + eapply ctx_steps with (E := cr⟨vM,□⟩).
      * try_apply.
      * repeat constructor.
  - asimpl.
    eapply rt_trans.
    + eapply ctx_steps with (E := cl⟨□,(N'.[θ'])⟩).
      * try_apply.
      * repeat constructor.
    + eapply ctx_steps with (E := cr⟨vM',□⟩).
      * try_apply.
      * repeat constructor.
  - assumption.
  - assumption.
Qed.

Lemma semantic_typing_fst Γ α β (M M' : term) Φ :
  (Γ ⊢ M ≃(Φ) M' ; α ×T β) →
  (Γ ⊢ mlfst M ≃(Φ) mlfst M' ; α).
Proof.
  intros HM.
  intros θ θ' Himpl.
  specialize (HM θ θ' Himpl) as (vM & vM' & HredsM & HredsM' & HM).
  eapply logrel_closed_by_antireduction.
  {
    eapply ctx_steps with (E := cmlfst □).
    - try_apply.
    - repeat constructor.
  }
  {
    eapply ctx_steps with (E := cmlfst □).
    - try_apply.
    - repeat constructor.
  }
  asimpl.
  destruct vM; destruct vM'; try (exfalso; assumption).
  destruct HM as [HM1 HM2].
  eexists; eexists.
  repeat split.
  - apply rt_step. eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor; eapply logrel_value_is_value_l; try_apply.
  - apply rt_step. eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor; eapply logrel_value_is_value_r; try_apply.
  - auto.
Qed. 

Lemma semantic_typing_snd Γ α β (M M' : term) Φ :
  (Γ ⊢ M ≃(Φ) M' ; α ×T β) →
  (Γ ⊢ mlsnd M ≃(Φ) mlsnd M' ; β).
Proof.
  intros HM.
  intros θ θ' Himpl.
  specialize (HM θ θ' Himpl) as (vM & vM' & HredsM & HredsM' & HM).
  eapply logrel_closed_by_antireduction.
  {
    eapply ctx_steps with (E := cmlsnd □).
    - try_apply.
    - repeat constructor.
  }
  {
    eapply ctx_steps with (E := cmlsnd □).
    - try_apply.
    - repeat constructor.
  }
  asimpl.
  destruct vM; destruct vM'; try (exfalso; assumption).
  destruct HM as [HM1 HM2].
  eexists; eexists.
  repeat split.
  - apply rt_step. eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor; eapply logrel_value_is_value_l; try_apply.
  - apply rt_step. eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor; eapply logrel_value_is_value_r; try_apply.
  - auto.
Qed.

Lemma semantic_typing_typsubst :
  ∀ Φ Ψ v v' α σ,
    (∀ x w w',
      Ψ x w w' ∧ value w ∧ value w' ∧ closed_term w ∧ closed_term w' ↔
      w ≃v(Φ) w' ; (σ x)) →
    v ≃v(Φ) v' ; α.[σ] ↔
    v ≃v(Ψ) v' ; α.
Proof.
  intros Φ Ψ v v' α.
  induction α as [
    |
    α IHα β IHβ |
    α IHα β IHβ |
    X |
    α IHα
  ] in Φ, Ψ, v, v' |- *; intros σ Htypenv.
  - split.
    all: intros Hrel; asimpl in Hrel.
    all: destruct v; destruct v'; try (exfalso; assumption); auto.
  - split.
    all: intros Hrel; asimpl in Hrel.
    all: destruct v; destruct v'; try (exfalso; assumption).
    all: destruct Hrel as (Hclosed & Hclosed' & Hrel).
    + simpl. repeat split; auto.
      intros arg arg' Hrelarg.
      specialize (Hrel arg arg').
      fwd Hrel.
      {
        rewrite IHα.
        - try_apply.
        - tauto.
      }
      destruct Hrel as (u & u' & Hreds & Hreds' & Hrel).
      exists u, u'.
      repeat split; auto.
      rewrite <- IHβ.
      * try_apply.
      * tauto.
    + simpl. repeat split; auto.
      intros arg arg' Hrelarg.
      specialize (Hrel arg arg').
      fwd Hrel.
      {
        rewrite <- IHα.
        - try_apply.
        - tauto.
      }
      destruct Hrel as (u & u' & Hreds & Hreds' & Hrel).
      exists u, u'.
      repeat split; auto.
      rewrite IHβ.
      * try_apply.
      * tauto.
  - split.
    all: intros Hrel;
      destruct v; destruct v'; try (exfalso; assumption).
    + destruct Hrel as [Hrel1 Hrel2].
      rewrite (IHα Φ Ψ _ _ _ Htypenv) in Hrel1.
      rewrite (IHβ Φ Ψ _ _ _ Htypenv) in Hrel2.
      simpl. tauto.
    + destruct Hrel as [Hrel1 Hrel2].
      rewrite <- (IHα Φ Ψ _ _ _ Htypenv) in Hrel1.
      rewrite <- (IHβ Φ Ψ _ _ _ Htypenv) in Hrel2.
      simpl. tauto.
  - simpl. split; intros Hrel.
    + simpl.
      rewrite Htypenv.
      assumption.
    + rewrite <- Htypenv. tauto.
  - split.
    all: intros Hrel; asimpl in Hrel.
    all: destruct v; destruct v'; try (exfalso; assumption); auto.
    + simpl. destruct Hrel as [R Hrel].
      exists R.
      rewrite (IHα) in Hrel.
      * apply Hrel.
      * intros [|x] w w'.
        -- simpl. tauto.
        -- simpl.
          replace (up σ (S x)) with (zero_freed_type (σ x)).
          2: {
            asimpl.
            unfold zero_freed_type.
            reflexivity.
          }
          split.
          ++ intros H.
            apply logrel_of_value_logrelvalue.
            1, 2: tauto.
            rewrite logrel_update_logrel_zero_freed.
            apply logrelvalue_logrel.
            rewrite <- Htypenv.
            assumption.
          ++ intros H.
            assert (H' : w ≃v( Φ ⊌ R) w'; zero_freed_type (σ x)) by assumption.
            apply logrelvalue_logrel in H.
            rewrite logrel_update_logrel_zero_freed in H.
            rewrite Htypenv.
            apply logrel_of_value_logrelvalue.
            1: eapply logrel_value_is_value_l.
            2: eapply logrel_value_is_value_r.
            1, 2: try_apply.
            assumption.
    + simpl. destruct Hrel as [R Hrel].
      exists R.
      rewrite <- (IHα) in Hrel.
      * apply Hrel.
      * intros [|x] w w'.
        -- simpl. tauto.
        -- simpl.
          replace (up σ (S x)) with (zero_freed_type (σ x)).
          2: {
            asimpl.
            unfold zero_freed_type.
            reflexivity.
          }
          split.
          ++ intros H.
            apply logrel_of_value_logrelvalue.
            1, 2: tauto.
            rewrite logrel_update_logrel_zero_freed.
            apply logrelvalue_logrel.
            rewrite <- Htypenv.
            assumption.
          ++ intros H.
            assert (H' : w ≃v( Φ ⊌ R) w'; zero_freed_type (σ x)) by assumption.
            apply logrelvalue_logrel in H.
            rewrite logrel_update_logrel_zero_freed in H.
            rewrite Htypenv.
            apply logrel_of_value_logrelvalue.
            1: eapply logrel_value_is_value_l.
            2: eapply logrel_value_is_value_r.
            1, 2: try_apply.
            assumption.
Qed.


Lemma semantic_typing_pack Γ α (τ : type) (M M' : term) Φ :
  (Γ ⊢ M ≃(Φ) M' ; α.[τ/]) →
  (Γ ⊢ pack⟨τ, M⟩ ≃(Φ) pack⟨τ, M'⟩ ; ∑ α).
Proof.
  intros HM.
  intros θ θ' Himpl.
  specialize (HM θ θ' Himpl) as (vM & vM' & HredsM & HredsM' & HM).
  asimpl.
  eexists; eexists.
  repeat split.
  {
    eapply ctx_steps with (E := cpack⟨ τ, □ ⟩ ).
    - try_apply.
    - repeat constructor.
  }
  {
    eapply ctx_steps with (E := cpack⟨ τ, □ ⟩ ).
    - try_apply.
    - repeat constructor.
  }
  asimpl.
  exists (λ v v', v ≃v(Φ) v' ; τ).
  clear HredsM HredsM' M M' Himpl θ θ' Γ.
  rewrite <- (semantic_typing_typsubst).
  - try_apply.
  - intros [|X] w w'; asimpl.
    + split.
      * tauto.
      * intros H. repeat split; auto.
        1: eapply logrel_value_is_value_l.
        2: eapply logrel_value_is_value_r.
        3: eapply logrelclosed_closed_l.
        4: eapply logrelclosed_closed_r.
        all: try_apply.
    + simpl. tauto.
Qed.

Lemma semantic_typing_open Γ τ α (M M' : term) (N N' : {bind term in term}) Φ :
  Γ ⊢ M ≃(Φ) M' ; ∑ τ →
  (∀ R,
    typingEnv_enter_abs
      (λ x, match Γ x with | Some β => Some (zero_freed_type β) | None => None end)
      τ ⊢ N ≃(Φ ⊌ R) N' ; zero_freed_type α) →
  Γ ⊢ open M in N ≃(Φ) open M' in N' ; α.
Proof.
  intros HM HN θ θ' Himpl.
  specialize (HM θ θ' Himpl) as (vM & vM' & HredsM & HredsM' & HM).
  eapply logrel_closed_by_antireduction.
  asimpl.
  {
    eapply ctx_steps with (E := cpopen □ in _).
    - try_apply.
    - repeat constructor.
  }
  {
    eapply ctx_steps with (E := cpopen □ in _).
    - try_apply.
    - repeat constructor.
  }
  asimpl.
  destruct vM as [| | | | | | | | | ρ package|],
    vM' as [| | | | | | | | | ρ' package'|];
  try (exfalso; assumption).
  clear HredsM HredsM'.
  clear M M'.
  simpl in HM.
  eapply logrel_closed_by_antireduction.
  {
    eapply rt_step.
    eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor.
    2: reflexivity.
    destruct HM as [R Hrel].
    eapply logrel_value_is_value_l; try_apply.
  }
  {
    eapply rt_step.
    eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor.
    2: reflexivity.
    destruct HM as [R Hrel].
    eapply logrel_value_is_value_r; try_apply. 
  }
  asimpl.
  destruct HM as [R HM].
  specialize (HN R (package .: θ) (package' .: θ')).
  fwd HN.
  {
    intros [|x] β.
    - simpl. intros eq.
      injection eq; clear eq; intros eq; symmetry in eq; subst.
      assumption.
    - simpl. intros eq.
      destruct (Γ x) as [β'|] eqn:eqΓ.
      2: {
        discriminate eq.
      }
      injection eq; clear eq; intros eq; symmetry in eq; subst.
      specialize (Himpl x β' eqΓ).
      apply logrel_of_value_logrelvalue.
      1: eapply logrel_value_is_value_l.
      2: eapply logrel_value_is_value_r.
      1, 2: try_apply.
      eapply logrel_update_logrel_zero_freed.
      apply logrelvalue_logrel.
      assumption.
  }
  eapply logrel_update_logrel_zero_freed.
  try_apply.
Qed.
(*
(* NOTE: is a consequence of previous lemmas [probably with additional
  lemmas on substitution]*)
Lemma closed_semantic_typing_open τ α (M M' : term) (N N' : {bind term in term}) Φ :
  M ≃(Φ) M' ; ∑ τ →
  (∀ R, typingEnv_enter_abs (λ _, None) τ ⊢ N ≃(Φ ⊌ R) N' ; zero_freed_type α) →
  open M in N ≃(Φ) open M' in N' ; α.
Proof.
  intros HM HN.
  destruct HM as (vM & vM' & HredsM & HredsM' & HM).
  eapply logrel_closed_by_antireduction.
  {
    eapply ctx_steps with (E := cpopen □ in N).
    - try_apply.
    - repeat constructor.
  }
  {
    eapply ctx_steps with (E := cpopen □ in N').
    - try_apply.
    - repeat constructor.
  }
  asimpl.
  destruct vM as [| | | | | | | | | ρ package|],
    vM' as [| | | | | | | | | ρ' package'|];
  try (exfalso; assumption).
  clear HredsM HredsM'.
  clear M M'.
  simpl in HM.
  eapply logrel_closed_by_antireduction.
  {
    eapply rt_step.
    eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor.
    2: reflexivity.
    destruct HM as [R Hrel].
    eapply logrel_value_is_value_l; try_apply.
  }
  {
    eapply rt_step.
    eapply StepCtx with (E := □).
    3, 4: reflexivity.
    1: constructor.
    constructor.
    2: reflexivity.
    destruct HM as [R Hrel].
    eapply logrel_value_is_value_r; try_apply. 
  }
  asimpl.
  destruct HM as [R HM].
  specialize (HN R (scons package ids) (scons package' ids)).
  fwd HN.
  {
    intros [|x] β.
    - simpl. intros eq.
      injection eq; clear eq; intros eq; symmetry in eq; subst.
      assumption.
    - simpl. intros eq. discriminate eq.
  }
  specialize (
    logrel_update_logrel_zero_freed
      Φ R (N.[package/]) (N'.[package'/]) α
  ) as [H _].
  apply H.
  assumption.
Qed.
*)
Theorem logrel_fundamental :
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
  ] in Φ |- *.
  - apply semantic_typing_var. auto.
  - apply semantic_typing_fun; auto.
    1, 2: specialize (typing_closes_term _ _ _ Htypbody) as Hclosed.
    1, 2: intros x Hocc; specialize (Hclosed (S x) Hocc) as [τ eq]; simpl in eq.
    1, 2: eauto.
  - eapply semantic_typing_app; eauto.
  - apply semantic_typing_true.
  - apply semantic_typing_false.
  - apply semantic_typing_if; auto.
  - apply semantic_typing_pair; auto.
  - eapply semantic_typing_fst; eauto.
  - eapply semantic_typing_snd; eauto.
  - apply semantic_typing_pack. eauto.
  - eapply semantic_typing_open; eauto.
Qed.
