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
  ∀ Φ v v' α τ,
    v ≃v(Φ) v' ; α.[typsubst_toplevel τ] →
    v ≃v(Φ ⊌ (λ v v' : term, v ≃v( Φ) v'; τ)) v' ; α.
Proof.
  intros Φ v v' α.
  induction α as [
    |
    α IHα β IHβ |
    α IHα β IHβ |
    X |
    α IHα
  ] in Φ, v, v' |- *; intros τ Hrel.
  - asimpl in Hrel.
    destruct v; destruct v'; try (exfalso; assumption); auto.
  - asimpl in Hrel.
    destruct v; destruct v'; try (exfalso; assumption); auto.
    destruct Hrel as (Hclosed & Hclosed' & Hrel).
    simpl.
    repeat split.
    1, 2: auto.
    intros arg arg' Hrelarg.
  Abort.


Lemma semantic_typing_pack Γ α (τ : type) (M M' : term) Φ :
  (Γ ⊢ M ≃(Φ) M' ; α.[typsubst_toplevel τ]) →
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

Abort.

Print typing.
Lemma semantic_typing_open Γ τ α (M M' : term) (N N' : {bind term in term}) Φ :
  (Γ ⊢ M ≃(Φ) M' ; ∑ τ) →
  (∀ R, typingEnv_enter_abs Γ τ ⊢ N ≃(Φ ⊌ R) N' ; α) →
  (Γ ⊢ open M in N ≃(Φ) open M' in N' ; α).
Proof.
  intros HM HN.
  intros θ θ' Himpl.
  specialize (HM θ θ' Himpl) as (vM & vM' & HredsM & HredsM' & HM).
  asimpl.
  eapply logrel_closed_by_antireduction.
  {
    eapply ctx_steps with (E := cpopen □ in N.[up θ]).
    - try_apply.
    - repeat constructor.
  }
  {
    eapply ctx_steps with (E := cpopen □ in N'.[up θ']).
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
      specialize (Himpl x β eq). assumption.
  }
  assumption.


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
    repeat split.
    1, 2: apply rt_refl.
    1, 2: admit.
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
