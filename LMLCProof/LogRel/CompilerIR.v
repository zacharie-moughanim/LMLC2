From LMLCProofLogRel Require Import MiniMLIR MiniMLIRConfluence LogRel LogRelTyping ScottEncodings CustomTactics.
From Stdlib Require Import Utf8 Nat Lia.
Import MiniMLIR.
Import MiniMLScott.
From Stdlib Require Import Relations.Relation_Definitions.
Import Relation_Operators.

(* a natural such that any greater or equal natural does not occurs as
  a free variable in [_M] *)
Fixpoint var_max (_M : term) : var.
Admitted.

(** Replaces builtin features with consecutive naturals from [i]
  in the following order:
  - pairing is 0;
  - fst projection is 1;
  - snd projection is 2;
  - mltrue is 3;
  - mlfalse is 4;
  - if then else is 5.
  e.g.
  [extract_builtin_bool 0 (mlλ (⟨mltrue, mlvar 0⟩) mlfalse)] is
  [(mlλ (mlvar 1) (mlvar 4) (mlvar 0)) (mlvar 4)]
*)
Fixpoint extract_builtin_bool (i if_cnt : nat) (_M : term) : nat * term :=
  match _M with
  | mlλ M =>
    let (if_cnt', M') := (extract_builtin_bool (S i) if_cnt M) in
    (if_cnt', mlλ M)
  | ml(M) N =>
    let (if_cnt', M') := extract_builtin_bool i if_cnt M in
    let (if_cnt'', N') := extract_builtin_bool i if_cnt' N in
    (if_cnt'', ml(M') N')
  | mlvar x => (if_cnt, mlvar x)
  | ⟨M, N⟩ =>
    let (if_cnt', M') := extract_builtin_bool i if_cnt M in
    let (if_cnt'', N') := extract_builtin_bool i if_cnt' N in
    (if_cnt'', ⟨M',N'⟩)
  | mlfst M =>
    let (if_cnt', M') := extract_builtin_bool i if_cnt M in
    (if_cnt', mlfst M')
  | mlsnd M =>
    let (if_cnt', M') := extract_builtin_bool i if_cnt M in
    (if_cnt', mlsnd M')
  | mltrue =>
    (if_cnt, mlvar (0 + i))
  | mlfalse =>
    (if_cnt, mlvar (1 + i))
  | mlif B then M else N =>
    let (if_cnt'  , B') := extract_builtin_bool i (1 + if_cnt) B in
    let (if_cnt'' , M') := extract_builtin_bool i if_cnt'  M in
    let (if_cnt''', N') := extract_builtin_bool i if_cnt'' N in
    (if_cnt''', ml(mlvar (if_cnt + 2 + i)) B' M' N')
  | pack⟨τ, M⟩ =>
    let (if_cnt', M') := extract_builtin_bool i if_cnt M in
    (if_cnt', pack⟨τ, M'⟩)
  | open M in N =>
    let (if_cnt', M') := extract_builtin_bool i if_cnt M in
    let (if_cnt'', N') := extract_builtin_bool i if_cnt' N in
    (if_cnt'', open M' in N')
  end.

  Print type.

Ltac boolnat_to_nat :=
  match goal with
  | |- ?x =? ?y = true => rewrite PeanoNat.Nat.eqb_eq 
  | |- ?x =? ?y = false => rewrite PeanoNat.Nat.eqb_neq 
  | |- ?x <? ?y = true => rewrite PeanoNat.Nat.ltb_lt 
  | |- ?x <? ?y = false => rewrite PeanoNat.Nat.ltb_nlt 
  | |- ?x <=? ?y = true => rewrite PeanoNat.Nat.leb_le 
  | |- ?x <=? ?y = false => rewrite PeanoNat.Nat.leb_nle 
  end.

Fixpoint replace_builtin_bool (i : var) (τ : type) : type :=
  match τ with
  | mltvar x => mltvar x
  | α →T β => (replace_builtin_bool i α) →T (replace_builtin_bool i β)
  | α ×T β => (replace_builtin_bool i α) ×T (replace_builtin_bool i β)
  | mltbool => mltvar i
  | ∑ α => ∑ (replace_builtin_bool (S i) α)
  end.

Lemma extract_typing :
  ∀ Γ M τ i if_cnt, Γ ⊢ M : τ → ∃ Γ',
    (∀ x, x ≥ i → ¬ (occurs_free_term x M)) →
    ∀ x, (
      (x < i → Γ' x = (match (Γ x) with
        | None => None
        | Some τ => Some (replace_builtin_bool 0 τ)
        end
      )) ∧
      Γ' (i) = Some (mltvar 0) ∧
      Γ' (1 + i) = Some (mltvar 0) ∧
      (* precise x < fst (extract_builtin_bool i if_cnt M) ? *)
      (x ≥ 2 + if_cnt + i → (∃ α, Γ' x = None ∨ Γ' x = Some (mltvar 0 →T α →T α)))
    ) ∧
    Γ' ⊢ snd (extract_builtin_bool i if_cnt M) : (replace_builtin_bool 0 τ).
Proof.
  intros Γ M τ i if_cnt Htyp.
  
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
  ] in i, if_cnt |- *.
  - simpl.
    exists (λ x,
      if x <? i then
        match (Γ x) with
        | None => None
        | Some τ => Some (replace_builtin_bool 0 τ)
        end
      else
        if ((x =? i) || (x =? (S i)))%bool then
          Some (mltvar 0)
        else
          None
    ).
    intros Hfree y.
    split.
    2: {
      assert (Hxlti : (x <? i) = true). {
        rewrite PeanoNat.Nat.ltb_lt.
        specialize (Hfree x).
        lia.
      }
      constructor; rewrite eqenv.
      rewrite Hxlti; reflexivity.
    }
    repeat split.
    + intros Hlt. rewrite <- PeanoNat.Nat.ltb_lt in Hlt.
      rewrite Hlt. reflexivity.
    + assert (ineqii : i <? i = false).
      { boolnat_to_nat; lia. }
      assert (eqii : i =? i = true).
      { boolnat_to_nat; lia. }
      rewrite ineqii; rewrite eqii.
      simpl.
      reflexivity.
    + assert (ineqii : S i <? i = false).
      { boolnat_to_nat; lia. }
      assert (eqii : S i =? i = false).
      { boolnat_to_nat; lia. }
      assert (eqSiSi : S i =? S i = true).
      { boolnat_to_nat; lia. }
      rewrite ineqii.
      rewrite eqii.
      rewrite eqSiSi.
      simpl.
      reflexivity.
    + eexists. left. assert (ineq : y <? i = false) by (boolnat_to_nat; lia).
      rewrite ineq.
      assert (ineq' : y =? i = false) by (boolnat_to_nat; lia).
      assert (ineq'' : y =? S i = false) by (boolnat_to_nat; lia).
      rewrite ineq', ineq''. reflexivity.
  - admit.
  - admit.
  - exists (λ x,
      if x <? i then
        match (Γ x) with
        | None => None
        | Some τ => Some (replace_builtin_bool 0 τ)
        end
      else
        if ((x =? i) || (x =? (S i)))%bool then
          Some (mltvar 0)
        else
          None
    ).
    intros Hocc y.
    repeat split.
    + intros Hlt. rewrite <- PeanoNat.Nat.ltb_lt in Hlt.
      rewrite Hlt. reflexivity.
    + assert (ineqii : i <? i = false).
      { boolnat_to_nat; lia. }
      assert (eqii : i =? i = true).
      { boolnat_to_nat; lia. }
      rewrite ineqii; rewrite eqii.
      simpl.
      reflexivity.
    + assert (ineqii : S i <? i = false).
      { boolnat_to_nat; lia. }
      assert (eqii : S i =? i = false).
      { boolnat_to_nat; lia. }
      assert (eqSiSi : S i =? S i = true).
      { boolnat_to_nat; lia. }
      cbn [ "+" ].
      rewrite ineqii.
      rewrite eqii.
      rewrite eqSiSi.
      simpl.
      reflexivity.
    + eexists. left.
      assert (ineq : y <? i = false) by (boolnat_to_nat; lia).
      rewrite ineq.
      assert (ineq' : y =? i = false) by (boolnat_to_nat; lia).
      assert (ineq'' : y =? S i = false) by (boolnat_to_nat; lia).
      rewrite ineq', ineq''. reflexivity.
    + simpl. constructor.
      assert (ineq : i <? i = false) by (boolnat_to_nat; lia).
      rewrite ineq.
      assert (eqii : i =? i = true) by (boolnat_to_nat; lia).
      rewrite eqii. simpl. reflexivity.
  - exists (λ x,
      if x <? i then
        match (Γ x) with
        | None => None
        | Some τ => Some (replace_builtin_bool 0 τ)
        end
      else
        if ((x =? i) || (x =? (S i)))%bool then
          Some (mltvar 0)
        else
          None
    ).
    intros Hocc y.
    repeat split.
    + intros Hlt. rewrite <- PeanoNat.Nat.ltb_lt in Hlt.
      rewrite Hlt. reflexivity.
    + assert (ineqii : i <? i = false).
      { boolnat_to_nat; lia. }
      assert (eqii : i =? i = true).
      { boolnat_to_nat; lia. }
      rewrite ineqii; rewrite eqii.
      simpl.
      reflexivity.
    + assert (ineqii : S i <? i = false).
      { boolnat_to_nat; lia. }
      assert (eqii : S i =? i = false).
      { boolnat_to_nat; lia. }
      assert (eqSiSi : S i =? S i = true).
      { boolnat_to_nat; lia. }
      cbn [ "+" ].
      rewrite ineqii.
      rewrite eqii.
      rewrite eqSiSi.
      simpl.
      reflexivity.
    + eexists. left.
      assert (ineq : y <? i = false) by (boolnat_to_nat; lia).
      rewrite ineq.
      assert (ineq' : y =? i = false) by (boolnat_to_nat; lia).
      assert (ineq'' : y =? S i = false) by (boolnat_to_nat; lia).
      rewrite ineq', ineq''. reflexivity.
    + constructor.
      assert (ineq : S i <? i = false) by (boolnat_to_nat; lia).
      cbn ["+"].
      rewrite ineq.
      assert (eqSii : S i =? i = false) by (boolnat_to_nat; lia).
      assert (eqii : S i =? S i = true) by (boolnat_to_nat; lia).
      rewrite eqii, eqSii. simpl. reflexivity.
  - admit.
  - admit.
  - specialize (IHM i if_cnt) as (Γ' & IHM).
    exists Γ'.
    intros Hocc.
    specialize (IHM Hocc).
    intros x.
    specialize (IHM x) as ((IHΓ' & IHΓ'' & IHΓ''' & IHΓ'''') & H).
    repeat split; auto.
    simpl.
    remember (extract_builtin_bool i if_cnt M) as reccall eqn:eqrec.
    destruct reccall as [if_cnt' M'].
    simpl.
    eapply MLTypingFst.
    apply H.
  - specialize (IHM i if_cnt) as (Γ' & IHM).
    exists Γ'.
    intros Hocc.
    specialize (IHM Hocc).
    intros x.
    specialize (IHM x) as ((IHΓ' & IHΓ'' & IHΓ''' & IHΓ'''') & H).
    repeat split; auto.
    simpl.
    remember (extract_builtin_bool i if_cnt M) as reccall eqn:eqrec.
    destruct reccall as [if_cnt' M'].
    simpl.
    eapply MLTypingSnd.
    apply H.
  - specialize (IHM i if_cnt) as (Γ' & IHM).
    exists Γ'.
    intros Hocc.
    specialize (IHM Hocc).
    intros x.
    specialize (IHM x) as ((IHΓ' & IHΓ'' & IHΓ''' & IHΓ'''') & H).
    repeat split; auto.
    simpl.
    remember (extract_builtin_bool i if_cnt M) as reccall eqn:eqrec.
    destruct reccall as [if_cnt' M'].
    simpl.
    constructor.
    simpl.
    (* prove replace_builtin_bool and substitution commute nicely *)
    (* apply H. *)
Abort.

  

Definition internal_compile (M : term) : term. Admitted.

Lemma internal_compilation :
  ∀ Γ M τ Φ, Γ ⊢ M : τ → Γ ⊢ M ≃(Φ) internal_compile M ; τ.
Abort.

Goal ∀ Φ,
  (mlλ (mlλ (mlλ (mlvar 2)))) ≃(Φ ⊌ ScottBoolInv)
  (mlλ (mlλ (mlλ (ml(mlvar 0) (mlvar 2) (mlvar 2) (mlvar 1)))))
  ; mltvar 0 →T mltvar 0 →T (mltvar 0 →T mltvar 0 →T mltvar 0) →T mltvar 0.
Proof.
Abort.
