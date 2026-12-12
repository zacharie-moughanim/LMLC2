From LMLCProofLogRel Require Import MiniML.
From Stdlib Require Import Utf8 Lia.
From LMLCProofLogRel Require Import CustomTactics.

Module MiniMLLogRel.
  Import Relation_Operators.
  Import MiniML.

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
    | mltvar x => Φ x M N ∧ value M ∧ value N
    | α ×T β =>
      match M, N with
      | ⟨M1,M2⟩, ⟨N1,N2⟩ => M1 ≃v(Φ) N1 ; α ∧ M2 ≃v(Φ) N2 ; β
      | _, _ => False
      end
    | α →T β =>
      match M, N with
      | mlλ M', mlλ N' =>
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

  (** LOGICAL RELATIONS PROOFS HELPERS.
    Instead of unfolding the definition, we suggest to always use
    these lemmas to prove logical relations. *)

  Lemma closesdLogRelValue_true :
    ∀ Φ, mltrue ≃v(Φ) mltrue ; mltbool.
  Proof.
    intros Φ.
    unfold closedLogRelValue.
    constructor.
  Qed.

  Lemma closesdLogRelValue_false :
    ∀ Φ, mlfalse ≃v(Φ) mlfalse ; mltbool.
  Proof.
    intros Φ.
    unfold closedLogRelValue.
    constructor.
  Qed.

  Lemma closedLogRelValue_fun (F1 F2 : term) (α β : type) Φ :
    (∀ (v1 v2 : term), v1 ≃v(Φ) v2 ; α → (F1.[v1/] ≃(Φ) F2.[v2/] ; β)) →
      (mlλ F1 ≃v(Φ) mlλ F2 ; (α →T β)).
  Proof.
    intro H.
    simpl.
    intros v v' Hequiv_vv'.
    specialize (H v v' Hequiv_vv') as (u1 & u2 & Hred1 & Hred2 & Hequiv_u).
    exists u1, u2.  
    repeat split; auto.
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

  Lemma closedLogRelBool_iff Φ :
    ∀ (v v' : term), v ≃v(Φ) v' ; mltbool ↔ v = v' ∧ (v = mltrue ∨ v = mlfalse).
  Proof.
    intros v v'.
    split.
    - intro H. simpl in H.
      destruct v; destruct v'; auto; try (exfalso; assumption).
    - intros [eq [eqt | eqf]]; subst; simpl; constructor.
  Qed.

  Lemma closedLogRelFun_iff Φ :
    ∀ (v v' : term) (α β : type),
    v ≃v(Φ) v' ; (α →T β) ↔
    (∃ F1 F2, v = mlλ F1 ∧ v' = mlλ F2 ∧
      ∀ (v_arg1 v_arg2 : term),
        v_arg1 ≃v(Φ) v_arg2 ; α →
        (F1.[v_arg1/] ≃(Φ) F2.[v_arg2/] ; β)).
  Proof.
    intros v v'.
    split.
    - intro H. simpl in H.
      destruct v; destruct v'; auto; try (exfalso; assumption).
      eexists. eexists.
      repeat split.
      intros v_arg1 v_arg2 Hequiv_arg.
      apply H.
      assumption.
    - intros (F1 & F2 & eq1 & eq2 & H); subst.
      apply closedLogRelValue_fun.
      apply H.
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

  Lemma logrel_closed_by_antireduction_l Φ :
    ∀ M M' N τ, (M ⇒ M') → M' ≃(Φ) N ; τ → M ≃(Φ) N ; τ.
  Proof.
    intros M M' N τ Hred Hequiv.
    destruct Hequiv as (v1 & v2 & Hred1 & Hred2 & Hequiv_val).
    exists v1, v2.
    repeat split; [|auto|auto].
    eapply rt_trans.
    - apply rt_step. apply Hred.
    - assumption.
  Qed.

  Lemma logrel_closed_by_antireduction_r Φ :
    ∀ M N N' τ, (N ⇒ N') → M ≃(Φ) N' ; τ → M ≃(Φ) N ; τ.
  Proof.
    intros M N N' τ Hred Hequiv.
    destruct Hequiv as (v1 & v2 & Hred1 & Hred2 & Hequiv_val).
    exists v1, v2.
    repeat split; [auto| |auto].
    eapply rt_trans.
    - apply rt_step. apply Hred.
    - assumption.
  Qed.

  Lemma logrel_closed_by_antireduction Φ :
    ∀ M M' N N' τ,
     (M ⇒* M') → (N ⇒* N') → M' ≃(Φ) N' ; τ → M ≃(Φ) N ; τ.
  Proof.
    intros M M' N N' τ Hreds1.
    induction Hreds1
      as [M M' Hred1 | M | M M' M'' Hreds1 IH1 Hreds1' IH1']
      in N, N' |- *; intros Hreds2 Hequiv.
    - eapply logrel_closed_by_antireduction_l.
      + apply Hred1.
      + clear Hred1.
        induction Hreds2
        as [N N' Hred1 | N | N N' N'' Hreds2 IH2 Hreds2' IH2'].
        * eapply logrel_closed_by_antireduction_r; [apply Hred1|apply Hequiv].
        * assumption.
        * apply IH2. apply IH2'. assumption.
    - induction Hreds2
      as [N N' Hred1 | N | N N' N'' Hreds2 IH2 Hreds2' IH2'].
      * eapply logrel_closed_by_antireduction_r; [apply Hred1|apply Hequiv].
      * assumption.
      * apply IH2. apply IH2'. assumption.
    - eapply IH1; [apply rt_refl|].
      eapply IH1'.
      + apply Hreds2.
      + apply Hequiv.
  Qed.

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
      destruct Hrel as [Hrel1 Hrel2].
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
      destruct Hrel as [R Hrel].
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
      destruct Hrel as [Hrel1 Hrel2].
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
      destruct Hrel as [R Hrel].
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

  (** Compatibility of logrel with update_logrel *)
  Definition zero_freed_term (M : term) : term := M.[ren (+1)].
  Definition zero_freed_type (τ : type) : type := τ.[ren (+1)].

  Ltac constructor_logrelv :=
    match goal with
    | |- (?A ≃v(?F) ?B ; ?T1 ×T ?T2) => apply closedLogRelValue_pair
    | |- (?A ≃v(?F) ?B ; ?T1 →T ?T2) => apply closedLogRelValue_fun
    | |- (?A ≃v(?F) ?B ; ∑ ?T2) => apply closedLogRelValue_Exists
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
        constructor_logrelv.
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