From LMLCProofLogRel Require Import MiniMLIR MiniMLIRConfluence.
From Stdlib Require Import Utf8 Lia.
From LMLCProofLogRel Require Import CustomTactics.

Module MiniMLLogRel.
  Import Relation_Operators.
  Import MiniMLIR.

  (** LOGICAL RELATIONS DEFINITIONS *)

  (* Note: we use a fixpoint and not an inductive propositions.
    As far as I know, it can't be done without getting a
    "Non-strictly positive recursive occurrence" error on the
    function application case *)

  (* Note: Management of Φ a bit artificial, not reusing autosubst... *)
  Definition update_logrel
    (Φ : var → term → term → Prop) (R : term → term → Prop) : var → term → term → Prop :=
    fun n =>
      match n with
      | 0 => R
      | S n => Φ n
      end.

  Infix "⊌" := update_logrel (at level 21, left associativity).

  Reserved Notation "M '≃v(' Φ ')' N ';' τ" (at level 20, τ at next level).
  Fixpoint closedLogRelValue (Φ : var → term → term → Prop)
    (M : term) (N : term) (τ : type) {struct τ} : Prop :=
    match τ with
    | mltbool =>
      match M, N with
      | MLTrue, MLTrue => True
      | MLFalse, MLFalse => True
      | _, _ => False
      end
    | mltvar x => Φ x M N ∧ value M ∧ value N ∧ closed_term M ∧ closed_term N
    | α ×T β =>
      match M, N with
      | ⟨M1,M2⟩, ⟨N1,N2⟩ => M1 ≃v(Φ) N1 ; α ∧ M2 ≃v(Φ) N2 ; β
      | _, _ => False
      end
    | α →T β =>
      match M, N with
      | mlλ M', mlλ N' =>
        closed_term (mlλ M') ∧ closed_term (mlλ N') ∧
        ∀ (v v' : term),
          v ≃v(Φ) v' ; α →
          (∃ (u u' : term),
            (M'.[v/] ⇒* u) ∧ (N'.[v'/] ⇒* u') ∧
            u ≃v(Φ) u' ; β
        )
      | _, _ => False
      end
    | ∑ α =>
      match M, N with
      | pack⟨τ, M'⟩, pack⟨ρ, N'⟩ =>
        ∃ (R : term → term → Prop), M' ≃v(update_logrel Φ R) N' ; α
      | _, _ => False
      end
    end
  where "M '≃v(' Φ ')' N ';' τ" := (closedLogRelValue Φ M N τ).

  Definition closedLogRel
    (Φ : var → term → term → Prop) (M : term) (N : term) (τ : type) : Prop :=
    ∃ (u u' : term),
      (M ⇒* u) ∧ (N ⇒* u') ∧ u ≃v(Φ) u' ; τ.

  Notation "M '≃(' Φ ')' N ';' τ" := (closedLogRel Φ M N τ) (at level 20, τ at next level).

  Definition substitution_logRel_implements_environment
    Φ (Γ : var → option type) (θ θ' : var → term) :=
      ∀ x α, Γ x = Some α → (θ x) ≃v(Φ) (θ' x) ; α.

  Notation "'[' θ ',' θ' ']' '⊨(' Φ ')' Γ" :=
    (substitution_logRel_implements_environment Φ Γ θ θ') (at level 10).

  Definition logRel (Γ : var → option type) Φ M N τ :=
    ∀ θ θ',
      ([θ, θ'] ⊨(Φ) Γ) → M.[θ] ≃(Φ) N.[θ'] ; τ.

  Notation "Γ '⊢' M '≃(' Φ ')' N ';' τ" := (logRel Γ Φ M N τ) (at level 20, τ at next level).

  (** PROPERTIES OF LOGICAL RELATIONS *)

  Lemma logrelvalue_logrel :
    ∀ Φ M N τ, (M ≃v(Φ) N ; τ) → (M ≃(Φ) N ; τ).
  Proof.
    intros Φ M N τ H.
    eexists; eexists.
    repeat split.
    1, 2: apply rt_refl.
    assumption.
  Qed.

  Lemma logrelclosed_closed_l :
    ∀ Φ v v' τ,
      v ≃v(Φ) v' ; τ → closed_term v.
  Proof.
    intros Φ v v' τ.
    induction τ as [
      |
      α IHα β IHβ |
      α IHα β IHβ |
      X |
      α IHα
    ] in Φ, v, v' |- *; intros Hrel.
    - destruct v; destruct v'; try (exfalso; assumption);
      intros x contra; simpl in contra; assumption.
    - destruct v; destruct v'; try (exfalso; assumption).
      simpl in Hrel.
      tauto.
    - destruct v; destruct v'; try (exfalso; assumption).
      destruct Hrel as [Hrel1 Hrel2].
      specialize (IHα Φ _ _ Hrel1).
      specialize (IHβ Φ _ _ Hrel2).
      intros x Hocc.
      destruct Hocc as [Hocc | Hocc]; [eapply IHα|eapply IHβ]; apply Hocc.
    - simpl in Hrel. tauto.
    - destruct v; destruct v'; try (exfalso; assumption).
      destruct Hrel as [R Hrel].
      specialize (IHα (Φ ⊌ R) _ _ Hrel).
      intros x Hocc. simpl in Hocc.
      eapply IHα.
      apply Hocc.
  Qed.

  Lemma logrelclosed_closed_r :
    ∀ Φ v v' τ,
      v ≃v(Φ) v' ; τ → closed_term v'.
  Proof.
    intros Φ v v' τ.
    induction τ as [
      |
      α IHα β IHβ |
      α IHα β IHβ |
      X |
      α IHα
    ] in Φ, v, v' |- *; intros Hrel.
    - destruct v; destruct v'; try (exfalso; assumption);
      intros x contra; simpl in contra; assumption.
    - destruct v; destruct v'; try (exfalso; assumption).
      simpl in Hrel.
      tauto.
    - destruct v; destruct v'; try (exfalso; assumption).
      destruct Hrel as [Hrel1 Hrel2].
      specialize (IHα Φ _ _ Hrel1).
      specialize (IHβ Φ _ _ Hrel2).
      intros x Hocc.
      destruct Hocc as [Hocc | Hocc]; [eapply IHα|eapply IHβ]; apply Hocc.
    - simpl in Hrel. tauto.
    - destruct v; destruct v'; try (exfalso; assumption).
      destruct Hrel as [R Hrel].
      specialize (IHα (Φ ⊌ R) _ _ Hrel).
      intros x Hocc. simpl in Hocc.
      eapply IHα.
      apply Hocc.
  Qed.
  
  (* Logical relations closed by antireduction *)

  Lemma logrel_antireduce_l :
    ∀ Φ M1 M2 N τ,
      M1 ⇒* M2 → M2 ≃(Φ) N ; τ → M1 ≃(Φ) N ; τ.
  Proof.
    intros * Hreds (vM & vN & HredsM & HredsN & Hrel).
    exists vM, vN.
    repeat split; auto.
    eapply rt_trans.
    - apply Hreds.
    - auto.
  Qed.

  Lemma logrel_antireduce_r :
    ∀ Φ M N1 N2 τ,
      N1 ⇒* N2 → M ≃(Φ) N2 ; τ → M ≃(Φ) N1 ; τ.
  Proof.
    intros * Hreds (vM & vN & HredsM & HredsN & Hrel).
    exists vM, vN.
    repeat split; auto.
    eapply rt_trans.
    - apply Hreds.
    - auto.
  Qed.

  Lemma logrel_closed_by_antireduction Φ :
    ∀ M M' N N' τ,
     (M ⇒* M') → (N ⇒* N') → M' ≃(Φ) N' ; τ → M ≃(Φ) N ; τ.
  Proof.
    intros M M' N N' τ Hreds1 Hreds2 Hrel.
    eapply logrel_antireduce_l.
    { apply Hreds1. }
    eapply logrel_antireduce_r.
    { apply Hreds2. }
    assumption.
  Qed.

  (** Logical relations & values *)

  Lemma logrel_value_is_value_l :
    ∀ Φ (v v' : term) τ,
      v ≃v(Φ) v' ; τ → value v.
  Proof.
    intros Φ v v' τ Hrel.
    induction τ as [
      |
      α IHα β IHβ |
      α IHα β IHβ |
      X |
      α IHα
    ] in Φ, v, v', Hrel |- *.
    - destruct v; destruct v'; simpl in Hrel; try (exfalso; apply Hrel).
      all: constructor.
    - destruct v as [body | | | | | | | | | |];
      destruct v' as [body' | | | | | | | | | |];
      simpl in Hrel; try (exfalso; apply Hrel).
      constructor.
    - destruct v as [body | | | | | | v1 v2 | | | |];
      destruct v' as [body' | | | | | | v1' v2' | | | |];
      simpl in Hrel; try (exfalso; apply Hrel).
      destruct Hrel as (Hrel1 & Hrel2).
      constructor.
      + eapply IHα.
        apply Hrel1.
      + eapply IHβ.
        apply Hrel2.
    - simpl in Hrel. destruct Hrel as (HΦ & Hval1 & Hval2).
      assumption.
    - destruct v as [| | | | | | | | | τ M |];
      destruct v' as [| | | | | | | | | τ' M' |];
      simpl in Hrel; try (exfalso; apply Hrel).
      constructor.
      destruct Hrel as (R & Hrel).
      eapply IHα.
      apply Hrel.
    Qed.

  Lemma logrel_value_is_value_r :
    ∀ Φ (v v' : term) τ,
      v ≃v(Φ) v' ; τ → value v'.
  Proof.
    intros Φ v v' τ Hrel.
    induction τ as [
      |
      α IHα β IHβ |
      α IHα β IHβ |
      X |
      α IHα
    ] in Φ, v, v', Hrel |- *.
    - destruct v; destruct v'; simpl in Hrel; try (exfalso; apply Hrel).
      all: constructor.
    - destruct v as [body | | | | | | | | | |];
      destruct v' as [body' | | | | | | | | | |];
      simpl in Hrel; try (exfalso; apply Hrel).
      constructor.
    - destruct v as [body | | | | | | v1 v2 | | | |];
      destruct v' as [body' | | | | | | v1' v2' | | | |];
      simpl in Hrel; try (exfalso; apply Hrel).
      destruct Hrel as (Hrel1 & Hrel2).
      constructor.
      + eapply IHα.
        apply Hrel1.
      + eapply IHβ.
        apply Hrel2.
    - simpl in Hrel. destruct Hrel as (HΦ & Hval1 & Hval2 & _ & _).
      assumption.
    - destruct v as [| | | | | | | | | τ M |];
      destruct v' as [| | | | | | | | | τ' M' |];
      simpl in Hrel; try (exfalso; apply Hrel).
      constructor.
      destruct Hrel as (R & Hrel).
      eapply IHα.
      apply Hrel.
  Qed.

  Lemma logrel_of_value_logrelvalue :
    ∀ Φ (v v' : term) τ,
      value v → value v' →
      v ≃(Φ) v' ; τ → v ≃v(Φ) v' ; τ.
  Proof.
    intros Φ v v' τ Hval Hval' (u & u' & Hreds & Hreds' & Hrel).
    specialize (value_normal_form_reds v Hval u Hreds) as eq.
    specialize (value_normal_form_reds v' Hval' u' Hreds') as eq'; subst.
    assumption.
  Qed.

  Lemma logrel_reduce_l :
    ∀ Φ M1 M2 N τ,
      M1 ⇒* M2 → M1 ≃(Φ) N ; τ → M2 ≃(Φ) N ; τ.
  Proof.
    intros * Hreds (vM & vN & HredsM & HredsN & Hrel).
    exists vM, vN.
    repeat split; auto.
    specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval.
    specialize (bigstep_confluence M1 M2 vM Hreds HredsM) as (U & HredsU & HredsU').
    specialize (value_normal_form_reds _ Hval _ HredsU') as eq; subst.
    assumption.
  Qed.

  Lemma logrel_reduce_r :
    ∀ Φ M1 M2 N τ,
      M1 ⇒* M2 → N ≃(Φ) M1 ; τ → N ≃(Φ) M2 ; τ.
  Proof.
    intros * Hreds (vN & vM & HredsN & HredsM & Hrel).
    exists vN, vM.
    repeat split; auto.
    specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval.
    specialize (bigstep_confluence M1 M2 vM Hreds HredsM) as (U & HredsU & HredsU').
    specialize (value_normal_form_reds _ Hval _ HredsU') as eq; subst.
    assumption.
  Qed.

  Lemma logrel_reduce :
    ∀ Φ M1 M2 N1 N2 τ,
      M1 ⇒* M2 → N1 ⇒* N2 → M1 ≃(Φ) N1 ; τ → M2 ≃(Φ) N2 ; τ.
  Proof.
    intros Φ M1 M2 N1 N2 τ Hreds1 Hreds2 Hrel.
    eapply logrel_reduce_l.
    1: try_apply.
    eapply logrel_reduce_r.
    2: try_apply.
    assumption.
  Qed.

  (** LOGICAL RELATIONS PROOFS HELPERS.
    Instead of unfolding the definition, we suggest to always use
    these lemmas to prove logical relations. *)

  Lemma closesdLogRelValue_true :
    ∀ Φ, mltrue ≃v(Φ) mltrue ; mltbool.
  Proof.
    intros Φ.
    unfold closedLogRelValue.
    repeat split;
    constructor.
  Qed.

  Lemma closesdLogRelValue_false :
    ∀ Φ, mlfalse ≃v(Φ) mlfalse ; mltbool.
  Proof.
    intros Φ.
    unfold closedLogRelValue.
    repeat split;
    constructor.
  Qed.

  Lemma closedLogRelValue_fun (F1 F2 : term) (α β : type) Φ :
    (∀ (v1 v2 : term),
      v1 ≃v(Φ) v2 ; α → (F1.[v1/] ≃(Φ) F2.[v2/] ; β)) →
    closed_term (mlλ F1) → closed_term (mlλ F2) →
      (mlλ F1 ≃v(Φ) mlλ F2 ; (α →T β)).
  Proof.
    intros H Hclosed1 Hclosed2.
    simpl.
    repeat split. 1, 2: assumption.
    intros v v' Hequiv_vv'.
    specialize (H v v' Hequiv_vv') as (u1 & u2 & Hred1 & Hred2 & Hequiv_u).
    exists u1, u2.
    repeat split; auto.
  Qed.

  Lemma closedLogRelValue_body_of_fun Γ (F1 F2 : {bind term in term}) (α β : type) Φ :
    (∀ (v1 v2 : term), v1 ≃v(Φ) v2 ; α → (Γ ⊢ F1.[v1/] ≃(Φ) F2.[v2/] ; β)) →
      ((fun x => match x with 0 => Some α | S x' => Γ x' end) ⊢ F1 ≃(Φ) F2 ; β).
  Proof.
    intro H.
    simpl.
    intros θ θ' Himpl.
    specialize (H (θ 0) (θ' 0)).
    fwd H.
    {
      specialize (Himpl 0 α).
      fwd Himpl.
      - reflexivity.
      - assumption. 
    }
    specialize (H (λ x, θ (S x)) (λ x, θ' (S x))).
    fwd H.
      (* as (u1 & u2 & Hred1 & Hred2 & Hequiv_u). *)
    {
      intros x τ eq.
      eapply Himpl.
      assumption.
    }
    assert (eqF1 : F1.[θ] = F1.[(θ 0).[λ x : var, θ (S x)] .: λ x : var, θ (S x)]). {
      unfold ".:".
      replace ((θ 0).[λ x0 : var, θ (S x0)]) with (θ 0).
      2: {
        specialize (Himpl 0 α).
        fwd Himpl; [reflexivity|].
        specialize (logrelclosed_closed_l _ _ _ _ Himpl) as Hclosed.
        rewrite substitution_on_absent_variables_id; [reflexivity|].
        intros n eq Hocc.
        eapply Hclosed.
        apply Hocc.
      }
      apply extensionality_subst.
      intros [|x]; auto.
    }
    assert (eqF2 : F2.[θ'] = F2.[(θ' 0).[λ x : var, θ' (S x)] .: λ x : var, θ' (S x)]). {
      unfold ".:".
      replace ((θ' 0).[λ x0 : var, θ' (S x0)]) with (θ' 0).
      2: {
        specialize (Himpl 0 α).
        fwd Himpl; [reflexivity|].
        specialize (logrelclosed_closed_r _ _ _ _ Himpl) as Hclosed.
        rewrite substitution_on_absent_variables_id; [reflexivity|].
        intros n eq Hocc.
        eapply Hclosed.
        apply Hocc.
      }
      apply extensionality_subst.
      intros [|x]; auto.
    }
    rewrite eqF1, eqF2.
    asimpl in H.
    assumption.
  Qed.

  Lemma closedLogRelFun_iff Φ :
    ∀ (v v' : term) (α β : type),
    closed_term v → closed_term v' →
    v ≃v(Φ) v' ; (α →T β) ↔
    (∃ F1 F2, v = mlλ F1 ∧ v' = mlλ F2 ∧
      ∀ (v_arg1 v_arg2 : term),
        v_arg1 ≃v(Φ) v_arg2 ; α →
        (F1.[v_arg1/] ≃(Φ) F2.[v_arg2/] ; β)).
  Proof.
    intros v v' α β Hclosed Hclosed'.
    split.
    - intros H. simpl in H.
      destruct v; destruct v'; auto; try (exfalso; assumption).
      eexists. eexists.
      repeat split.
      intros v_arg1 v_arg2 Hequiv_arg.
      apply H.
      assumption.
    - intros (F1 & F2 & eq1 & eq2 & H); subst.
      apply closedLogRelValue_fun.
      2, 3: assumption.
      apply H.
  Qed.

  Lemma logRelValue_app
    Γ (F1 F2 A1 A2 : term) (α β : type) Φ :
    (Γ ⊢ F1 ≃(Φ) F2 ; α →T β) → (Γ ⊢ A1 ≃(Φ) A2 ; α) →
      (Γ ⊢ ml(F1) A1 ≃(Φ) ml(F2) A2 ; β).
  Proof.
    intros HrelF HrelA.
    intros θ θ' Himpl.
    specialize (HrelF θ θ' Himpl) as
      (vf & vf' & Hredsf & Hredsf' & Hrel).
    destruct vf as [body| | | | | | | | | | ];
    destruct vf' as [body'| | | | | | | | | | ]; try (exfalso; assumption).
    apply logrel_closed_by_antireduction with
      (M' := ml( mlλ body) (A1.[θ]))
      (N' := ml( mlλ body') (A2.[θ'])).
    1, 2: asimpl.
    1: replace (ml(F1.[θ]) (A1.[θ])) with ((cfml(□) (A1.[θ])) [F1.[θ]]) by auto.
    2: replace (ml(F2.[θ']) (A2.[θ'])) with ((cfml(□) (A2.[θ'])) [F2.[θ']]) by auto.
    1, 2: eapply ctx_steps with (E := cfml(□) (_)); auto; repeat constructor.
    specialize (HrelA θ θ' Himpl) as (vA & vA' & HredsA & HredsA' & HrelA).
    apply logrel_closed_by_antireduction with
      (M' := ml( mlλ body) vA)
      (N' := ml( mlλ body') vA').
    1: replace (ml(mlλ body) (A1.[θ])) with ((caml(mlλ body) □) [A1.[θ]]) by auto.
    2: replace (ml(mlλ body') (A2.[θ'])) with ((caml(mlλ body') □) [A2.[θ']]) by auto.
    1, 2: eapply ctx_steps with (E := caml(_) □); auto; repeat constructor.
    apply logrel_closed_by_antireduction with
      (M' := body.[vA/])
      (N' := body'.[vA'/]).
    1, 2: apply rt_step; eapply StepCtx with (E := □);
      [constructor| | reflexivity | reflexivity]; constructor; [|reflexivity].
    1: eapply logrel_value_is_value_l.
    2: eapply logrel_value_is_value_r.
    1, 2: apply HrelA.
    eapply Hrel.
    assumption.
  Qed.

  Lemma closedLogRelValue_pair (M1 M2 N1 N2 : term) (α β : type) Φ :
    (M1 ≃v(Φ) N1 ; α) → (M2 ≃v(Φ) N2 ; β) →
      (⟨M1, M2⟩ ≃v(Φ) ⟨N1, N2⟩ ; (α ×T β)).
  Proof.
    intros H1 H2.
    simpl.
    split; assumption.
  Qed.

  Lemma closedLogRelValue_Exists (M N : term) (α β τ : type) Φ :
    (∃ (R : term → term → Prop), M ≃v(update_logrel Φ R) N ; τ) →
      (pack⟨α, M⟩ ≃v(Φ) pack⟨β, N⟩ ; ∑ τ).
  Proof.
    intros [R H].
    simpl.
    exists R.
    assumption.
  Qed.

  Lemma closedLogRelValue_Open :
    ∀ Φ M M' N N' τ α,
      M ≃(Φ) M' ; ∑ α →
      (fun x => match x with | 0 => Some α | _ => None end) ⊢ N ≃(Φ) N' ; τ →
      open M in N ≃(Φ) open M' in N' ; τ.
  Proof.
    intros Φ M M' N N' τ α HrelM HrelN.
    destruct HrelM as (vM & vM' & HredsM & HredsM' & HrelM).
    eapply logrel_value_is_value_l in HrelM as HvalM.
    eapply logrel_value_is_value_r in HrelM as HvalM'.
    destruct vM; destruct vM'; simpl in HrelM; try (exfalso; assumption).
    eapply logrel_antireduce_l with (M2 := N.[vM/]);
    [|eapply logrel_antireduce_r with (N2 := N'.[vM'/])].
    - eapply rt_trans.
      + replace (open M in N) with ((cpopen □ in N)[M]) by auto.
        replace (open vM in N) with ((cpopen □ in N)[vM]) by auto.
        apply ctx_steps.
        * apply HredsM.
        * repeat constructor.
      + simpl.
        apply rt_step.
        eapply StepCtx with (E := □)(u' := N.[vM/]).
        3, 4: reflexivity.
        1: constructor.
        constructor; auto.
        inversion HvalM; auto.
    - eapply rt_trans.
      + replace (open M' in N') with ((cpopen □ in N')[M']) by auto.
        replace (open vM' in N') with ((cpopen □ in N')[vM']) by auto.
        apply ctx_steps.
        * apply HredsM'.
        * repeat constructor.
      + simpl.
        apply rt_step.
        eapply StepCtx with (E := □)(u' := N'.[vM'/]).
        3, 4: reflexivity.
        1: constructor.
        constructor; auto.
        inversion HvalM'; auto.
    - unfold scons.
      specialize (
        HrelN (λ x : var, match x with
        | 0 => vM
        | S y => ids y
        end)
        (λ x : var, match x with
        | 0 => vM'
        | S y => ids y
        end)
      ).
      fwd HrelN.
      {
        unfold substitution_logRel_implements_environment.
        intros x β eqβ.
        destruct x as [|x'].
        - injection eqβ; intro eq; subst. admit. (* not the right thing to prove *)
        - simpl. discriminate eqβ.
      }
      apply HrelN.
  Abort.
      
  Lemma closedLogRelBool_iff Φ :
    ∀ (v v' : term), v ≃v(Φ) v' ; mltbool ↔ v = v' ∧ (v = mltrue ∨ v = mlfalse).
  Proof.
    intros v v'.
    split.
    - intro H. simpl in H.
      destruct v; destruct v'; auto; try (exfalso; assumption).
    - intros [eq [eqt | eqf]]; subst; simpl; constructor.
  Qed.

  Lemma closedLogRelValue_pair_iff (α β : type) Φ :
    ∀ (v v' : term),
    (v ≃v(Φ) v' ; (α ×T β)) ↔
    (∃ M1 M2 N1 N2, v = ⟨M1,M2⟩ ∧ v' = ⟨N1,N2⟩ ∧
      (M1 ≃v(Φ) N1 ; α) ∧ (M2 ≃v(Φ) N2 ; β))
      .
  Proof.
    split.
    - intros H.
      destruct v; destruct v'; auto; try (exfalso; assumption).
      eexists. eexists. eexists. eexists.
      destruct H as [H1 H2].
      repeat split; auto.
    - intros (M1 & M2 & N1 & N2 & eq1 & eq2 & Hrel).
      subst.
      simpl.
      assumption.
  Qed.

  Lemma closedLogRelValue_Exists_iff (M N : term) (τ : type) Φ :
    (M ≃v(Φ) N ; ∑ τ) ↔
    (∃ α β M' N'(R : term → term → Prop),
      M = pack⟨α, M'⟩ ∧ N = pack⟨β, N'⟩ ∧
      M' ≃v(update_logrel Φ R) N' ; τ).
  Proof.
    split.
    - intros Hrel.
      destruct M; destruct N; auto; try (exfalso; assumption).
      destruct Hrel as [R Hrel].
      do 4 eexists. exists R.
      repeat split; auto.
    - intros (α & β & M' & N' & R & eq1 & eq2 & Hrel).
      subst. simpl. exists R; auto.
  Qed.
  
  (** Compatibility of logrel with update_logrel *)
  Ltac constructor_logrelv :=
    match goal with
    | |- (?A ≃v(?F) ?B ; ?T1 ×T ?T2) => apply closedLogRelValue_pair
    | |- (?A ≃v(?F) ?B ; ?T1 →T ?T2) => apply closedLogRelValue_fun
    | |- (?A ≃v(?F) ?B ; ∑ ?T2) => apply closedLogRelValue_Exists
    | |- (?A ≃v(?F) mlfalse ; mltbool) => apply closesdLogRelValue_false
    | |- (?A ≃v(?F) ?B ; mltbool) => try apply closesdLogRelValue_true; try apply closesdLogRelValue_false
    end.

  Definition permute_logrel
    (Φ : var → term → term → Prop) (f : nat → nat) : var → term → term → Prop
    :=
    fun n => Φ (f n).
  
  Lemma logrel_permute_relation :
    ∀ (Φ Ψ : var → term → term → Prop) (θ : var → type) M N τ,
      (∀ X, occurs_free X τ → ∃ n, θ X = (mltvar n) ∧ Φ X = Ψ n) →
      M ≃(Ψ) N ; (τ.[θ]) ↔
      M ≃(Φ) N ; τ.
  Proof.
    intros * HlinkRels.
    induction τ as [
      |
      α IHα β IHβ |
      α IHα β IHβ |
      X |
      α IHα
    ] in Φ, Ψ, M, N, θ, HlinkRels |- *.
    - split; intro Hrel.
      + simpl in *.
        destruct Hrel as (v & v' & Hred1 & Hred2 & Hrel).
        exists v, v'. repeat split; auto.
      + simpl in *.
        destruct Hrel as (v & v' & Hred1 & Hred2 & Hrel).
        exists v, v'. repeat split; auto.
    - split; intro Hrel.
      + destruct Hrel as (v & v' & Hred1 & Hred2 & Hrel).
        exists v, v'. repeat split; auto.
        asimpl in Hrel.
        destruct v as [body | | | | | | | | | |];
        destruct v' as [body' | | | | | | | | | |];
        simpl in Hrel; try (exfalso; apply Hrel).
        destruct Hrel as (Hclosed & Hclosed' & Hrel).
        constructor_logrelv. 2, 3: assumption.
        intros arg1 arg2 Hrelarg.
        specialize (Hrel arg1 arg2).
        fwd Hrel.
        {
          specialize (logrel_value_is_value_l _ _ _ _ Hrelarg) as Hvalarg1.
          specialize (logrel_value_is_value_r _ _ _ _ Hrelarg) as Hvalarg2.
          specialize (IHα Φ Ψ θ arg1 arg2).
          destruct IHα as [_ IHα].
          { intros X Hocc. eapply HlinkRels. left. assumption. }
          apply logrelvalue_logrel in Hrelarg.
          apply IHα in Hrelarg.
          apply logrel_of_value_logrelvalue; auto.
        }
        rewrite <- (IHβ).
        * apply Hrel.
        * intros X Hocc. apply HlinkRels. right; auto.
      + destruct Hrel as (v & v' & Hred1 & Hred2 & Hrel).
        exists v, v'. repeat split; auto.
        asimpl in Hrel.
        destruct v as [body | | | | | | | | | |];
        destruct v' as [body' | | | | | | | | | |];
        simpl in Hrel; try (exfalso; apply Hrel).
        simpl.
        destruct Hrel as (Hclosed & Hclosed' & Hrel).
        repeat split. 1, 2: assumption.
        intros arg1 arg2 Hrelarg.
        specialize (Hrel arg1 arg2).
        fwd Hrel.
        {
          specialize (logrel_value_is_value_l _ _ _ _ Hrelarg) as Hvalarg1.
          specialize (logrel_value_is_value_r _ _ _ _ Hrelarg) as Hvalarg2.
          specialize (IHα Φ Ψ θ arg1 arg2).
          destruct IHα as [IHα _].
          { intros X Hocc. eapply HlinkRels. left. assumption. }
          apply logrelvalue_logrel in Hrelarg.
          apply IHα in Hrelarg.
          apply logrel_of_value_logrelvalue; auto.
        }
        destruct Hrel as (u & u' & Hreds & Hreds' & Hrel).
        exists u, u'.
        repeat split; auto.
        specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval.
        specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval'.
        apply logrel_of_value_logrelvalue; auto.
        rewrite (IHβ).
        * apply logrelvalue_logrel. apply Hrel.
        * intros X Hocc. apply HlinkRels. right; auto.
    - simpl. split.
      + intro Hrel.
        destruct Hrel as (v & v' & Hred & Hred' & Hrel).
        destruct v as [body | | | | | | v1 v2 | | | |];
        destruct v' as [body' | | | | | | v1' v2' | | | |];
        simpl in Hrel; try (exfalso; apply Hrel).
        destruct Hrel as [Hrel Hrel'].
        exists ⟨ v1, v2⟩.
        exists ⟨ v1', v2'⟩.
        repeat split; auto.
        * specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval1.
          specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval1'.
          eapply logrelvalue_logrel in Hrel.
          erewrite IHα in  Hrel; [|auto].
          2: { intros X Hocc. apply HlinkRels. left. auto. }
          apply logrel_of_value_logrelvalue; auto.
        * specialize (logrel_value_is_value_l _ _ _ _ Hrel') as Hval2.
          specialize (logrel_value_is_value_r _ _ _ _ Hrel') as Hval2'.
          eapply logrelvalue_logrel in Hrel'.
          erewrite IHβ in Hrel'.
          2: { intros X Hocc. apply HlinkRels. right; auto. }
          apply logrel_of_value_logrelvalue; auto.
      + intro Hrel.
        destruct Hrel as (v & v' & Hred & Hred' & Hrel).
        destruct v as [body | | | | | | v1 v2 | | | |];
        destruct v' as [body' | | | | | | v1' v2' | | | |];
        simpl in Hrel; try (exfalso; apply Hrel).
        destruct Hrel as [Hrel Hrel'].
        exists ⟨ v1, v2⟩.
        exists ⟨ v1', v2'⟩.
        repeat split; auto.
        * specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval1.
          specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval1'.
          eapply logrelvalue_logrel in Hrel.
          erewrite <- IHα in  Hrel; [|auto].
          2: { intros X Hocc. apply HlinkRels. left. auto. }
          apply logrel_of_value_logrelvalue; auto.
        * specialize (logrel_value_is_value_l _ _ _ _ Hrel') as Hval2.
          specialize (logrel_value_is_value_r _ _ _ _ Hrel') as Hval2'.
          eapply logrelvalue_logrel in Hrel'.
          erewrite <- IHβ in Hrel'.
          2: { intros X Hocc. apply HlinkRels. right; auto. }
          apply logrel_of_value_logrelvalue; auto.
    - simpl. 
      split.
      + intros (v & v' & Hred1 & Hred2 & Hrel).
        exists v, v'.
        specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval.
        specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval'.
        specialize (logrelclosed_closed_l _ _ _ _ Hrel) as Hclosed.
        specialize (logrelclosed_closed_r _ _ _ _ Hrel) as Hclosed'.
        repeat split; auto.
        fwd (HlinkRels X).
        { simpl. reflexivity. }
        destruct HlinkRels as (n & eq1 & eq2).
        rewrite eq2.
        rewrite eq1 in Hrel.
        simpl in Hrel. tauto.
      + intros (v & v' & Hred1 & Hred2 & Hrel).
        exists v, v'.
        specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval.
        specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval'.
        specialize (logrelclosed_closed_l _ _ _ _ Hrel) as Hclosed.
        specialize (logrelclosed_closed_r _ _ _ _ Hrel) as Hclosed'.
        repeat split; auto.
        fwd (HlinkRels X).
        { reflexivity. }
        destruct HlinkRels as (n & eq1 & eq2).
        rewrite eq1.
        simpl in Hrel.
        rewrite eq2 in Hrel.
        simpl. tauto.
    - split.
      + intros (v & v' & Hreds & Hreds' & Hrel).
        exists v, v'.
        repeat split; auto.
        simpl in Hrel.
        destruct v as [| | | | | | | | | τ P |];
        destruct v' as [| | | | | | | | | τ' P' |];
        simpl in Hrel; try (exfalso; apply Hrel).
        destruct Hrel as [R Hrel].
        constructor_logrelv.
        specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval.
        specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval'.
        specialize (IHα (Φ ⊌ R) (Ψ ⊌ R) (up θ) P P').
        fwd IHα.
        {
          clear Hreds Hreds' Hrel Hval Hval' IHα τ τ' M N.
          intros X Hocc.
          destruct X as [|X'].
          - simpl. unfold up.
            simpl.
            exists 0.
            auto.
          - simpl.
            specialize (HlinkRels X').
            fwd HlinkRels.
            + simpl in *. assumption.
            + destruct HlinkRels as (n' & eq1 & eq2).
              exists (S n'). split.
              2: {
                rewrite eq2.
                simpl.
                reflexivity.
              }
              unfold up.
              unfold ">>>".
              unfold ".:".
              asimpl.
              rewrite eq1.
              simpl.
              auto.
        }
        exists R.
        apply logrel_of_value_logrelvalue; auto.
        rewrite <- IHα.
        apply logrelvalue_logrel in Hrel.
        assumption.
      + intros (v & v' & Hreds & Hreds' & Hrel).
        exists v, v'.
        repeat split; auto.
        simpl in Hrel.
        destruct v as [| | | | | | | | | τ P |];
        destruct v' as [| | | | | | | | | τ' P' |];
        simpl in Hrel; try (exfalso; apply Hrel).
        destruct Hrel as [R Hrel].
        simpl.
        specialize (logrel_value_is_value_l _ _ _ _ Hrel) as Hval.
        specialize (logrel_value_is_value_r _ _ _ _ Hrel) as Hval'.
        specialize (IHα (Φ ⊌ R) (Ψ ⊌ R) (up θ) P P').
        fwd IHα.
        {
          clear Hreds Hreds' Hrel Hval Hval' IHα τ τ' M N.
          intros X Hocc.
          destruct X as [|X'].
          - simpl. unfold up.
            simpl.
            exists 0.
            auto.
          - simpl.
            specialize (HlinkRels X').
            fwd HlinkRels.
            + simpl in *. assumption.
            + destruct HlinkRels as (n' & eq1 & eq2).
              exists (S n'). split.
              2: {
                rewrite eq2.
                simpl.
                reflexivity.
              }
              unfold up.
              unfold ">>>".
              unfold ".:".
              asimpl.
              rewrite eq1.
              simpl.
              auto.
        }
        exists R.
        apply logrel_of_value_logrelvalue; auto.
        rewrite IHα.
        apply logrelvalue_logrel in Hrel.
        assumption.
  Qed.

  Lemma logrel_update_logrel_zero_freed :
    ∀ Φ R M N τ,
      M ≃(Φ ⊌ R) N ; (zero_freed_type τ) ↔
      M ≃(Φ) N ; τ.
  Proof.
    intros *.
    specialize (logrel_permute_relation Φ (Φ ⊌ R) (ren (+1)) M N τ) as H.
    fwd H.
    - intros X Hocc. simpl. exists (S X).
      split; auto.
    - apply H.
  Qed.

End MiniMLLogRel.

Export MiniMLLogRel.