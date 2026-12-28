From Stdlib Require Import Utf8 Nat Lia.
Require Export Autosubst.Autosubst.
From Stdlib Require Import Relations.Relation_Definitions.
Import Relation_Operators.
From LMLCProofLogRel Require Import CustomTactics.

Module MiniMLIR.
  Inductive type : Type :=
    | MLTBool : type
    | MLTArrow : type → type → type
    | MLTProd : type → type → type
    | MLTVar : var → type
    | MLTExists : {bind type in type} → type.

  Inductive term : Type :=
    | MLFun : {bind term in term} → term
    | MLApp : term → term → term
    | MLVar : var → term
    | MLTrue : term | MLFalse : term
    | MLIf : term → term → term → term
    | MLPair : term → term → term
    | MLFst : term → term
    | MLSnd : term → term
    | MLPack : type → term → term 
    | MLOpen : term → {bind term in term} → term.
  
  Infix "→T" := MLTArrow (at level 19, right associativity).
  Infix "×T" := MLTProd (at level 18, right associativity).
  Notation "'∑' τ" := (MLTExists τ) (at level 10).
  Notation "'mltvar' x" := (MLTVar x) (at level 10).
  Notation "'mltbool'" := MLTBool (at level 0).

  Notation "'mlλ' M" := (MLFun M) (at level 19).
  Notation "'mlif' M 'then' N 'else' P" := (MLIf M N P) (at level 10).
  Notation "'⟨' M1 ',' .. ',' Mn_1 ',' Mn '⟩'" := (MLPair M1 .. (MLPair Mn_1 Mn) .. ).
  Notation "'pack⟨' τ ',' M '⟩'" := (MLPack τ M).
  Notation "'open' M 'in' N" := (MLOpen M N) (at level 10).
  Notation "'mlfst' M" := (MLFst M) (at level 2).
  Notation "'mlsnd' M" := (MLSnd M) (at level 2).
  Notation "'mlvar' x" := (MLVar x) (at level 10).
  Notation "'mltrue'" := MLTrue (at level 0).
  Notation "'mlfalse'" := MLFalse (at level 0).

  Notation "'ml(' M ')' N1 .. Nn" :=
    (MLApp (.. (MLApp M N1) ..) Nn) (at level 1, N1 at next level).

  (** If M is a n-uple, [tuple_get i n M] is a term extracting its [i]-th component *)
  Fixpoint tuple_get (i : nat) (n : nat) (M : term) : term :=
    match i, n with
    | 0, n => mlfst M
    | S i, 0 => M (* error case *)
    | S i', S n' => tuple_get i' n' (mlsnd M)
    end.

  Notation "M '.{' i '/' n '}'" := (tuple_get i n M) (at level 1).

  (* Substitution lemmas for Autosubst *)
  Global Instance Ids_type : Ids type. derive. Defined.
  Global Instance Rename_type : Rename type. derive. Defined.
  Global Instance Subst_type : Subst type. derive. Defined.

  Global Instance SubstLemmas_type : SubstLemmas type. derive. Qed.

  Global Instance HSubst_term : HSubst type term. derive. Defined.
  Global Instance HSubst_type : HSubst type type. derive. Defined.

  Global Instance Ids_term : Ids term. derive. Defined.
  Global Instance Rename_term : Rename term. derive. Defined.
  Global Instance Subst_term : Subst term. derive. Defined.

  Global Instance HSubstLemmas_term : HSubstLemmas type term. derive. Qed.

  Global Instance SubstHSubstComp_type_term : SubstHSubstComp type term. derive. Qed.
    
  Global Instance SubstLemmas_term : SubstLemmas term. derive. Qed.

  Lemma extensionality_subst :
    ∀ θ θ', (∀ x, θ x = θ' x) → (∀ M, M.[θ] = M.[θ']).
  Proof.
    intros θ θ' Hext_eq M.
    induction M as [
      body IHbody |
      M IHM N IHN |
      y |
      |
      |
      C IHC M IHM N IHN |
      M IHM N IHN |
      M IHM |
      M IHM |
      τ M IHM |
      M IHM N IHN
    ] in θ, θ', Hext_eq |- *; asimpl; firstorder; try (f_equal; auto).
    - eapply IHbody.
      intros [|x]; auto; asimpl.
      rewrite (Hext_eq x). reflexivity.
    - eapply IHN.
      intros [|x]; auto; asimpl.
      rewrite (Hext_eq x). reflexivity.
  Qed.

  Definition zero_freed_term (M : term) : term := M.[ren (+1)].
  Definition zero_freed_type (τ : type) : type := τ.[ren (+1)].

  (*
  
    Note:
    .[] is used both to substitute:
    - _terms_ in _terms_ on the one hand; and
    - _types_ in _types_ on the other.
    .|[] is used only to substitue
      _types_ in _terms_

  *)
  
  Section Test.

    Goal (mlvar 0).[mltrue/] = mltrue.
    Proof.
      asimpl. reflexivity.
    Qed.

    Goal (mltvar 0).[mltbool/] = mltbool.
    Proof.
      asimpl. reflexivity.
    Qed.

    Goal (pack⟨mltvar 0, mltrue⟩).|[mltbool/] = pack⟨mltbool, mltrue⟩.
    Proof.
      asimpl. reflexivity.
    Qed.
    
    Definition truc := ((MLPack (MLTVar 0) MLTrue)).|[MLTBool/].
    Goal (truc = MLPack MLTBool MLTrue).
    Proof.
      unfold truc. simpl. reflexivity.
    Qed.

    Goal (mlλ (mlvar 1)).[fun x => match x with 1 => mlvar 0 | _ => mlvar x end] =
      (mlλ (mlvar 1)).
    Proof.
      asimpl.
      auto.
    Qed.

    Goal (∑ (mltvar 1)).[fun x => match x with 1 => mltvar 0 | _ => mltvar x end] =
      (∑ (mltvar 1)).
    Proof.
      asimpl.
      auto.
    Qed.

  End Test.

  (* λ thenBody, elseBody. thenBody

    λ b, thenBody, elseBody. (b) thenBody elseBody

  *)

  (** TYPING *)

  Definition typingEnv := var → option type.

  Definition typingEnv_enter_abs (Γ : typingEnv) (τ : type) : typingEnv :=
    fun v => match v with
    | 0 => Some τ
    | S v' => Γ v'
    end.

  Definition zero_freed_typenv (Γ : typingEnv) : typingEnv :=
    fun x =>
      match Γ x with
      | None => None
      | Some τ => Some (zero_freed_type τ)
      end.
  
  Notation "∅" := (λ _, None).

  Reserved Notation "Γ '⊢' M ':' τ" (at level 20, M at next level, τ at next 
  level).

  Inductive typing : typingEnv → term → type → Prop :=
    | MLTypingVar (x : var) (Γ : typingEnv) (τ : type) :
      (Γ x = Some τ) → (Γ ⊢ (MLVar x) : τ)
    | MLTypingFun (Γ : typingEnv) (α β : type) (body : {bind term}) :
      (typingEnv_enter_abs Γ α) ⊢ body : β → Γ ⊢ MLFun body : (α →T β)
    | MLTypingApp (Γ : typingEnv) (α β : type) (f : term) (arg : term) :
      Γ ⊢ f : (α →T β) → Γ ⊢ arg : α →
          Γ ⊢ MLApp f arg : β
    | MLTypingTrue (Γ : typingEnv) : (Γ ⊢ MLTrue : mltbool)
    | MLTypingFalse (Γ : typingEnv) : (Γ ⊢ MLFalse : mltbool)
    | MLTypingIf (Γ : typingEnv) (B M N : term) (τ : type) :
      (Γ ⊢ B : mltbool) → (Γ ⊢ M : τ) → (Γ ⊢ N : τ) →
          (Γ ⊢ (mlif B then M else N) : τ)
    | MLTypingPair (Γ : typingEnv) (M N : term) (α β : type) :
      (Γ ⊢ M : α) → (Γ ⊢ N : β) →
        (Γ ⊢ ⟨M,N⟩ : α ×T β)
    | MLTypingFst (Γ : typingEnv) (M : term) (α β : type) :
      (Γ ⊢ M : α ×T β) →
      (Γ ⊢ mlfst M : α)
    | MLTypingSnd (Γ : typingEnv) (M : term) (α β : type) :
      (Γ ⊢ M : α ×T β) →
      (Γ ⊢ mlsnd M : β)
    | MLTypingPack (Γ : typingEnv) (τ : type) (M : term) (α : {bind type in type}) :
      (Γ ⊢ M : α.[τ/]) →
      (Γ ⊢ pack⟨τ,M⟩ : ∑ α)
    | MLTypingOpen (Γ : typingEnv) (τ : type)
      (M : term) (N : {bind term in term}) (α : {bind type in type}) :
      (Γ ⊢ M : ∑ α) → ((typingEnv_enter_abs (zero_freed_typenv Γ) α) ⊢ N : zero_freed_type τ) →
      (Γ ⊢ open M in N : τ)
  where "Γ '⊢' M ':' τ" := (typing Γ M τ).

  (** OPERATIONAL SEMANTICS *)

  Inductive value : term → Prop :=
    | ValueTrue : value mltrue
    | ValueFalse : value mlfalse
    | ValueFun (body : {bind term}) : value (mlλ body)
    | ValuePack (τ : type) (v : term) : value v → value (pack⟨τ,v⟩)
    | ValuePair (v1 v2 : term) : value v1 → value v2 → value ⟨v1, v2⟩
  .

  (* Contexts & evaluation contexts *)

  Inductive context : Type :=
    | CHole : context
    (* abstraction *)
    | CFun (Cbody : {bind term in context})
    (* application *)
    | CAppF (Cf : context) (arg : term) : context
    | CAppArg (f : term) (Carg : context) : context
    (* conditional *)
    | CIfCond (CCond : context) (thenBody elseBody : term) : context
    | CIfThen (cond : term) (CThen : context) (elseBody : term) : context
    | CIfElse (cond : term) (thenBody : term) (CElse : context) : context
    (* pairing & projections *)
    | CPairL (Cleft : context) (right : term) : context
    | CPairR (left : term) (Cright : context) : context
    | CFst (C : context) : context
    | CSnd (C : context) : context
    (* packing & opening *)
    | CPack (τ : type) (C : context) : context
    | COpenPackage (Cpack : context) (body : {bind term in term}) : context
    | COpenBody (package : term) (Cbody : {bind term in context}) : context
  .

  Notation "'ccmlif' C 'then' N 'else' P" := (CIfCond C N P) (at level 10).
  Notation "'ctmlif' B 'then' C 'else' P" := (CIfThen B C P) (at level 10).
  Notation "'cemlif' B 'then' M 'else' C" := (CIfElse B M C) (at level 10).
  Notation "'cfml(' C ')' M " := (CAppF C M) (at level 1).
  Notation "'caml(' M ')' C" := (CAppArg M C) (at level 1).
  Notation "□" := CHole.
  Notation "'cl⟨' C ',' N '⟩'" := (CPairL C N).
  Notation "'cr⟨' M ',' C '⟩'" := (CPairR M C).
  Notation "'cpack⟨' τ ',' C '⟩'" := (CPack τ C).
  Notation "'cpopen' C 'in' N" := (COpenPackage C N) (at level 10).
  Notation "'cbopen' M 'in' C" := (COpenBody M C) (at level 10).
  Notation "'cmlfst' C" := (CFst C) (at level 1).
  Notation "'cmlsnd' C" := (CSnd C) (at level 1).
  Notation "'cmlλ' M" := (CFun M) (at level 10).

  Global Instance Ids_context : Ids context.  exact (λ _, CHole). Defined.
  Global Instance Rename_context : Rename context. derive. Defined.
  Global Instance Subst_context : Subst context. derive. Defined.

  Global Instance HSubst_context : HSubst term context. derive. Defined.
  Global Instance HSubstLemmas_context : HSubstLemmas term context. derive. Qed.
(*


  Global Instance Ids_type : Ids type. derive. Defined.
  Global Instance Rename_type : Rename type. derive. Defined.
  Global Instance Subst_type : Subst type. derive. Defined.

  Global Instance SubstLemmas_type : SubstLemmas type. derive. Qed.

  Global Instance HSubst_term : HSubst type term. derive. Defined.

  Global Instance Ids_term : Ids term. derive. Defined.
  Global Instance Rename_term : Rename term. derive. Defined.
  Global Instance Subst_term : Subst term. derive. Defined.

  Global Instance HSubstLemmas_term : HSubstLemmas type term. derive. Qed.

  Global Instance SubstHSubstComp_type_term : SubstHSubstComp type term. derive. Qed.
    
  Global Instance SubstLemmas_term : SubstLemmas term. derive. Qed.

*)

  Inductive evalContext : context → Prop :=
    | EHole : evalContext □
    (* Application *)
    | EAppF (Cf : context) (arg : term) :
      evalContext Cf →
      evalContext (CAppF Cf arg)
    | EAppArg (f : term) (Carg : context) :
      value f →
      evalContext Carg →
      evalContext (CAppArg f Carg)
    (* Conditional *)
    | EIfCond (CCond : context) (thenBody elseBody : term) :
      evalContext CCond →
      evalContext (CIfCond CCond thenBody elseBody)
    | EIfThen (cond : term) (CThen : context) (elseBody : term) :
      value cond →
      evalContext CThen →
      evalContext (CIfThen cond CThen elseBody)
    | EIfElse (cond : term) (thenBody : term) (CElse : context) :
      value cond →
      value thenBody →
      evalContext CElse →
      evalContext (CIfElse cond thenBody CElse)
    (* pairing & projections *)
    | EPairL (Cleft : context) (right : term) :
      evalContext Cleft → evalContext cl⟨Cleft,right⟩
    | EPairR (left : term) (Cright : context) :
      evalContext Cright → evalContext cr⟨left,Cright⟩
    | EFst (C : context) : evalContext C → evalContext (cmlfst C)
    | ESnd (C : context) : evalContext C → evalContext (cmlsnd C)
    (* Packaging & opening *)
    | EPack (τ : type) (Cimpl : context) :
      evalContext Cimpl → evalContext (CPack τ Cimpl)
    | EOpenPackage (Cpack : context) (body : {bind term in term}) :
      evalContext Cpack → evalContext (COpenPackage Cpack body)
  .

  Reserved Notation "C '[' u ']'" (at level 1).
  Fixpoint plug (C : context) (u : term) : term :=
    match C with
    | □ => u
    | CFun C => mlλ C[u]
    | CAppF Cf arg => ml(Cf[u]) arg
    | CAppArg f Carg => ml(f) (Carg[u])
    (* conditional *)
    | CIfCond CCond thenBody elseBody => mlif (CCond[u]) then thenBody else elseBody
    | CIfThen cond CThen elseBody => mlif cond then (CThen[u]) else elseBody
    | CIfElse cond thenBody CElse => mlif cond then thenBody else (CElse[u])
    (* pairing & projections *)
    | CPairL C M => ⟨C[u],M⟩
    | CPairR M C => ⟨M, C[u]⟩
    | CFst C => mlfst (C[u])
    | CSnd C => mlsnd (C[u])
    (* packing & opening *)
    | CPack τ C => pack⟨τ, C[u]⟩ 
    | COpenPackage C M => open C[u] in M
    | COpenBody M C => open M in C[u]
    end
  where "C '[' u ']'" := (plug C u).

  (* Reduction *)

  Reserved Notation "M '⇒top' N" (at level 90).
  Inductive redTop : term → term → Prop :=
    | StepBetaRedex (M v N : term) :
      value v →
      N = M.[v/] →
      ml(MLFun M) v ⇒top N
    | StepIfThen (thenBody elseBody : term) :
      value thenBody → value elseBody →
      (mlif MLTrue then thenBody else elseBody) ⇒top thenBody
    | StepIfElse (thenBody elseBody : term) :
      value thenBody → value elseBody →
      (mlif MLFalse then thenBody else elseBody) ⇒top elseBody
    | StepFst (v w : term) :
      value v → value w → mlfst ⟨v, w⟩ ⇒top v
    | StepSnd (v w : term) :
      value v → value w → mlsnd ⟨v, w⟩ ⇒top w
    | StepOpen (τ : type) (v : term) (N : {bind term}) (P : term) :
      value v → P = N.[v/] → open pack⟨τ,v⟩ in N ⇒top P
  where "M '⇒top' N" := (redTop M N).

  Reserved Notation "t '⇒' u" (at level 90).
  Inductive step : term → term → Prop :=
    | StepCtx (E : context) (t u t' u' : term) :
      evalContext E →
      t' ⇒top u' →
      t = E[t'] →
      u = E[u'] →
      t ⇒ u
  where "t '⇒' u" := (step t u).

  Definition reduction : term → term → Prop :=
    clos_refl_trans term step.

  Notation "M '⇒*' N" := (reduction  M N) (at level 90).

  Reserved Notation "C '⋄' C'" (at level 90).
  Fixpoint ctx_plug (D C' : context) : context :=
    match D with
    | □ => C'
    | CFun C => cmlλ (C ⋄ C')
    | CAppF Cf arg => cfml(Cf ⋄ C') arg
    | CAppArg f Carg => caml(f) (Carg ⋄ C')
    | CIfCond CCond thenBody elseBody =>
      ccmlif (CCond ⋄ C') then thenBody else elseBody
    | CIfThen cond CThen elseBody =>
      ctmlif cond then (CThen ⋄ C') else elseBody
    | CIfElse cond thenBody CElse =>
      cemlif cond then thenBody else (CElse ⋄ C')
    (* pairing & projections *)
    | CPairL C M => cl⟨C ⋄ C',M⟩
    | CPairR M C => cr⟨M, C ⋄ C'⟩
    | CFst C => cmlfst (C ⋄ C')
    | CSnd C => cmlsnd (C ⋄ C')
    (* packing & opening *)
    | CPack τ C => cpack⟨τ, C ⋄ C'⟩ 
    | COpenPackage C M => cpopen C ⋄ C' in M
    | COpenBody M C => cbopen M in (C ⋄ C')
    end
  where "C '⋄' C'" := (ctx_plug C C').

  Lemma ctx_plug_plug_commute : ∀ (C C' : context) (M : term),
    (C ⋄ C')[M] = C[C'[M]].
  Proof.
    intros C C'.
    induction C in C' |- *; intros M; try (simpl; try_rewrite; reflexivity).
    simpl. reflexivity.
  Qed.

  Lemma eval_ctx_plug_remains_eval_ctx :
    ∀ (E E' : context), evalContext E → evalContext E' → evalContext (E ⋄ E').
  Proof.
    intros E E' Heval Heval'.
    induction Heval in E', Heval' |- *; try (simpl; constructor; auto).
    simpl. assumption.
  Qed.

  Lemma ctx_step :
    ∀ E M M', M ⇒ M' → evalContext E → E[M] ⇒ E[M'].
  Proof.
    intros E M M' Hred Hevalctx.
    inversion Hred; subst.
    rewrite <- ctx_plug_plug_commute.
    rewrite <- ctx_plug_plug_commute.
    econstructor.
    3, 4: reflexivity.
    2: assumption.
    apply eval_ctx_plug_remains_eval_ctx; assumption.
  Qed.

  Lemma ctx_steps :
    ∀ E M M', M ⇒* M' → evalContext E → E[M] ⇒* E[M'].
  Proof.
    intros E M M' Hreds.
    induction Hreds as [M M'| M|M M' M'' Hreds1 IH1 Hreds2 IH2]; intro Hevalctx.
    - apply rt_step. apply ctx_step; assumption.
    - apply rt_refl.
    - eapply rt_trans.
      + apply IH1; assumption.
      + apply IH2; assumption.
  Qed. 

  Lemma ctx_steps_if_cond :
    ∀ B B' M N,
      B ⇒* B' → mlif B then M else N ⇒* mlif B' then M else N.
  Proof.
    intros B B' M N Hreds.
    replace (mlif B then M else N) with ((ccmlif □ then M else N)[B]) by auto.
    replace (mlif B' then M else N) with ((ccmlif □ then M else N)[B']) by auto.
    apply ctx_steps; auto.
    repeat constructor.
  Qed.

  Lemma toplevelred_red :
    ∀ M M', M ⇒top M' → M ⇒ M'.
  Proof.
    intros M M' Hreds.
    eapply StepCtx with (E := □).
    3, 4: reflexivity.
    - constructor.
    - assumption.
  Qed.

  (** HELPERS LEMMA ABOUT CONTEXTS *)
  Lemma pair_reduces_component_reduces :
    ∀ M N P,
    ⟨ M, N ⟩ ⇒ P → (∃ (M' : term), (M ⇒ M') ∧ P = ⟨M', N⟩) ∨ (∃ N', (N ⇒ N') ∧ P = ⟨M, N'⟩).
  Proof.
    intros M N P Hred.
    inversion Hred.
    inversion H; subst; simpl in *; subst.
    - inversion H0.
    - discriminate.
    - discriminate.
    - discriminate.
    - discriminate.
    - discriminate.
    - injection H1 as eq1 eq2; subst.
      left.
      exists Cleft[u']. (* TODO unnamed stuff here *)
      split; auto.
      econstructor.
      + try_apply.
      + try_apply.
      + reflexivity.
      + reflexivity.
    - injection H1 as eq1 eq2; subst.
      right.
      exists Cright[u'].
      split; auto.
      econstructor.
      + try_apply.
      + try_apply.
      + reflexivity.
      + reflexivity.
    - discriminate.
    - discriminate.
    - discriminate.
    - discriminate.
  Qed.

  (** Value are normal forms *)
  Lemma value_toplevel_normal_form :
    ∀ (M : term), value M -> (∀ N, ¬(M ⇒top N)).
  Proof.
    intros M Hval N Hred.
    inversion Hred; subst; inversion Hval.
  Qed.
    
  Lemma value_normal_form :
    ∀ (M : term), value M -> (∀ N, ¬(M ⇒ N)).
  Proof.
    intros M Hval N Hred.
    inversion Hred; subst.
    induction H.
    - simpl in *. eapply value_toplevel_normal_form. (* TODO unnamed stuff *)
      + apply Hval.
      + try_apply.
    - inversion Hval.
    - inversion Hval.
    - inversion Hval.
    - inversion Hval.
    - inversion Hval.
    - simpl in Hred.
      apply IHevalContext.
      + inversion Hval.
        auto.
      + eapply StepCtx; try try_apply; reflexivity.
    - simpl in Hred.
      apply IHevalContext.
      + inversion Hval.
        auto.
      + eapply StepCtx; try try_apply; reflexivity.
    - inversion Hval.
    - inversion Hval.
    - apply IHevalContext.
      + inversion Hval; auto.
      + eapply StepCtx; try try_apply; reflexivity.
    - inversion Hval.
  Qed.

  Lemma value_normal_form_reds :
    ∀ (M : term), value M -> (∀ N, M ⇒* N → M = N).
  Proof.
    intros M Hval N Hred.
    induction Hred.
    - exfalso.
      eapply value_normal_form; try_apply.
    - reflexivity.
    - try_apply_in_hyp; subst.
      try_apply_in_hyp; subst.
      reflexivity.
  Qed.

  (* Helpers functions *)

  Fixpoint occurs_free (X : var) (τ : type) : Prop :=
    match τ with
    | mltbool => False
    | mltvar Y => X = Y
    | ∑ τ' => occurs_free (S X) τ'
    | α →T β => occurs_free X α ∨ occurs_free X β
    | α ×T β => occurs_free X α ∨ occurs_free X β
    end.

  Fixpoint occurs_free_term (x : var) (T : term) : Prop :=
    match T with
    | mlλ M => occurs_free_term (S x) M
    | ml(M) N => occurs_free_term x M ∨ occurs_free_term x N
    | mltrue | mlfalse => False
    | mlvar y => x = y
    | mlif C then M else N =>
      occurs_free_term x C ∨ occurs_free_term x M ∨ occurs_free_term x N
    | ⟨M, N⟩ => occurs_free_term x M ∨ occurs_free_term x N
    | mlfst M | mlsnd M => occurs_free_term x M
    | pack⟨τ, M⟩ => occurs_free_term x M
    | open M in N => occurs_free_term x M ∨ occurs_free_term (S x) N
    end.

  Definition closed_term (M : term) :=
    ∀ (x : var), ¬ (occurs_free_term x M).

  Lemma term_eq_var_LEM : ∀ (M : term) x, M = mlvar x ∨ M ≠ mlvar x.
  Proof.
    intros M x.
    destruct M; try (right; intro eq; discriminate).
    destruct (v =? x) eqn:eq.
    + apply PeanoNat.Nat.eqb_eq in eq.
      rewrite eq.
      left. reflexivity.
    + apply PeanoNat.Nat.eqb_neq in eq.
      right.
      intro eq'.
      injection eq'.
      intro eq_contra; auto.
  Qed.

  Lemma substitution_on_absent_variables_id :
    ∀ (M : term) σ, (∀ n, σ n ≠ ids n → ¬ occurs_free_term n M) → M.[σ] = M.
  Proof.
    intros M.
    induction M as [
      body IHbody |
      M IHM N IHN |
      y |
      |
      |
      C IHC M IHM N IHN |
      M IHM N IHN |
      M IHM |
      M IHM |
      τ M IHM |
      M IHM N IHN
    ]; intros σ Hnonocc.
    - asimpl. f_equal. apply IHbody.
      intros n eq.
      unfold up in eq.
      unfold ">>>" in eq.
      unfold ".:" in eq.
      destruct n as [|n'].
      + exfalso. apply eq; reflexivity.
      + specialize (Hnonocc n'). simpl in Hnonocc.
        apply Hnonocc.
        intros eq'.
        rewrite eq' in eq.
        simpl in eq.
        apply eq. reflexivity.
    - simpl.
      rewrite IHM.
      1: rewrite IHN.
      1: reflexivity.
      + firstorder.
      + firstorder.
    - simpl.
      specialize (Hnonocc y).
      specialize (term_eq_var_LEM (σ y) y) as [eq | neq].
      + assumption.
      + apply Hnonocc in neq. simpl in neq.
        exfalso; apply neq; reflexivity.
    - reflexivity.
    - reflexivity.
    - simpl.
      rewrite IHC.
      1: rewrite IHM.
      1: rewrite IHN; [reflexivity|].
      + intros n neq Hocc.
        apply (Hnonocc n); firstorder.
      + intros n neq Hocc.
        apply (Hnonocc n); firstorder.
      + intros n neq Hocc.
        apply (Hnonocc n); firstorder.
    - simpl.
      rewrite IHM.
      1: rewrite IHN.
      1: reflexivity.
      + firstorder.
      + firstorder.
    - simpl; rewrite IHM; [reflexivity|firstorder].
    - simpl; rewrite IHM; [reflexivity|firstorder].
    - simpl; rewrite IHM; [reflexivity|firstorder].
    - simpl.
      rewrite IHM.
      1: rewrite IHN.
      1: reflexivity.
      + intros n eq Hocc.
        unfold up in eq.
        unfold ">>>" in eq.
        unfold ".:" in eq.
        destruct n as [|n'].
        * exfalso. apply eq; reflexivity.
        * specialize (Hnonocc n'). simpl in Hnonocc.
          apply Hnonocc.
          intros eq'.
          rewrite eq' in eq.
          simpl in eq.
          apply eq. reflexivity.
          right; assumption.
      + firstorder.
  Qed.

  Lemma substitution_on_closed_term :
    ∀ M σ, closed_term M → M.[σ] = M.
  Proof.
    intros M σ Hclosed.
    apply substitution_on_absent_variables_id.
    intros n _.
    apply Hclosed.
  Qed.

  Lemma occurs_free_term_subst :
    ∀ M σ x y,
      occurs_free_term x M → (σ x = ids y) → occurs_free_term y M.[σ].
  Proof.
    intros M.
    induction M as [
      body IHbody |
      M IHM N IHN |
      z |
      |
      |
      C IHC M IHM N IHN |
      M IHM N IHN |
      M IHM |
      M IHM |
      τ M IHM |
      M IHM N IHN
    ]; intros σ x y Hocc eq.
    - simpl. simpl in Hocc.
      eapply IHbody; eauto.
      asimpl.
      rewrite eq.
      reflexivity.
    - simpl. simpl in Hocc.
      destruct Hocc as [Hocc | Hocc]; [left | right]; eauto.
    - simpl.
      simpl in Hocc; subst.
      rewrite eq.
      simpl. reflexivity.
    - tauto.
    - tauto.
    - simpl. simpl in Hocc.
      destruct Hocc as [Hocc | [Hocc | Hocc]];
        [left | right; left | right; right]; eauto.
    - simpl. simpl in Hocc.
      destruct Hocc as [Hocc | Hocc]; [left | right]; eauto.
    - simpl; eauto.
    - simpl; eauto.
    - simpl. eauto.
    - simpl.
      destruct Hocc as [Hocc | Hocc]; [left | right].
      + eauto.
      + eapply IHN.
        * apply Hocc.
        * asimpl. rewrite eq. reflexivity.
  Qed.

  Lemma closed_term_if B M N :
    closed_term B → closed_term M → closed_term N →
    closed_term (mlif B then M else N).
  Proof.
    intros.
    intros x Hocc.
    firstorder.
  Qed.

  Lemma closed_term_app M N :
    closed_term M → closed_term N →
    closed_term (ml(M) N).
  Proof.
    intros.
    intros x Hocc.
    firstorder.
  Qed.

  Lemma closed_term_pack τ M :
    closed_term M →
    closed_term pack⟨τ, M⟩.
  Proof.
    intros.
    intros x Hocc.
    firstorder.
  Qed.

  Lemma closed_term_true :
    closed_term mltrue.
  Proof.
    firstorder.
  Qed.

  Lemma closed_term_false :
    closed_term mlfalse.
  Proof.
    firstorder.
  Qed.

  Lemma closed_term_pair M N :
    closed_term M → closed_term N →
    closed_term ⟨M, N⟩.
  Proof.
    intros.
    intros x Hocc.
    firstorder.
  Qed.

  Lemma closed_term_fst M :
    closed_term M →
    closed_term (mlfst M).
  Proof.
    intros.
    intros x Hocc.
    firstorder.
  Qed.

  Lemma closed_term_snd M :
    closed_term M →
    closed_term (mlsnd M).
  Proof.
    intros.
    intros x Hocc.
    firstorder.
  Qed.
  
  Lemma occurs_free_term_subst_injection :
    ∀ M n σ (σinv : var → var),
      (∀ x, ∃ y, σ x = ids y ∧ σinv y = x) →
      occurs_free_term n M.[σ] → occurs_free_term (σinv n) M.
  Proof.
    intros M.
    induction M as [
      body IHbody |
      M IHM N IHN |
      z |
      |
      |
      C IHC M IHM N IHN |
      M IHM N IHN |
      M IHM |
      M IHM |
      τ M IHM |
      M IHM N IHN
    ]; intros n σ σinv Hinv Hocc.
    - simpl. simpl in Hocc.
      specialize (IHbody (S n) (up σ)
        (λ n, match n with | 0 => 0 | S n' => S (σinv n') end)
      ).
      fwd IHbody.
      + intros [|x]; asimpl.
        * exists 0. tauto.
        * destruct (Hinv x) as (y & eq1 & eq2).
          rewrite eq1.
          simpl.
          exists (S y). rewrite eq2.
          tauto.
      + asimpl in IHbody.
        apply IHbody.
        assumption.
    - simpl. simpl in Hocc.
      destruct Hocc as [Hocc | Hocc]; [left | right]; eauto.
    - simpl.
      simpl in Hocc; subst.
      destruct (Hinv z) as (y & eq1 & eq2).
      rewrite eq1 in Hocc.
      simpl in Hocc; subst.
      reflexivity.
    - tauto.
    - tauto.
    - simpl. simpl in Hocc.
      destruct Hocc as [Hocc | [Hocc | Hocc]];
        [left | right; left | right; right]; eauto.
    - simpl. simpl in Hocc.
      destruct Hocc as [Hocc | Hocc]; [left | right]; eauto.
    - simpl; eauto.
    - simpl; eauto.
    - simpl. eauto.
    - simpl.
      destruct Hocc as [Hocc | Hocc]; [left | right].
      + eauto.
      + specialize (IHN (S n) (up σ)
          (λ n, match n with | 0 => 0 | S n' => S (σinv n') end)
        ).
        fwd IHN.
        * intros [|x]; asimpl.
          -- exists 0. tauto.
          -- destruct (Hinv x) as (y & eq1 & eq2).
            rewrite eq1.
            simpl.
            exists (S y). rewrite eq2.
            tauto.
        * asimpl in IHN.
          apply IHN.
          assumption.
  Qed.

  Lemma occurs_free_subst x M σ :
    occurs_free_term x M.[σ] ↔
    (
      (∃ y, occurs_free_term y M ∧ occurs_free_term x (σ y))
    ).
  Proof.
    induction M as [
      body IHbody |
      M IHM N IHN |
      z |
      |
      |
      C IHC M IHM N IHN |
      M IHM N IHN |
      M IHM |
      M IHM |
      τ M IHM |
      M IHM N IHN
    ] in x, σ |- *.
    2, 3, 4, 5, 6, 7: asimpl; firstorder.
    3, 4, 5: asimpl; firstorder.
    - split; intros Hocc.
      + simpl in Hocc.
        specialize (IHbody (S x) (up σ)) as [IHbody _].
        apply IHbody in Hocc.
        asimpl.
        destruct Hocc as (y & Hocc & Hocc').
        destruct y as [|y'].
        -- simpl in Hocc'. discriminate.
        -- exists y'. split; auto.
          asimpl in Hocc'.
          specialize (
            occurs_free_term_subst_injection
              (σ y') (S x) (ren (+1)) (λ x, x - 1)
          ) as H.
          fwd H.
          {
            clear.
            intros x.
            asimpl.
            exists (S x).
            split; auto; lia.
          }
          apply H in Hocc'.
          replace x with (S x - 1) by lia.
          assumption.
      + asimpl. specialize (IHbody (S x) (up σ)) as [_ IHbody].
        apply IHbody.
        destruct Hocc as (y & Hocc).
        asimpl in Hocc. exists (S y).
        split.
        -- tauto.
        -- destruct Hocc as [_ Hocc].
          asimpl.
          eapply occurs_free_term_subst.
          1: apply Hocc.
          asimpl. reflexivity.
    - asimpl; firstorder; congruence.
    - asimpl. split.
      + intros [Hocc | Hocc].
        * firstorder.
        * simpl in Hocc.
          specialize (IHN (S x) (up σ)) as [IHN _].
          apply IHN in Hocc.
          asimpl.
          destruct Hocc as (y & Hocc & Hocc').
          destruct y as [|y'].
          -- simpl in Hocc'. discriminate.
          -- exists y'. split; auto.
            asimpl in Hocc'.
            specialize (
              occurs_free_term_subst_injection
                (σ y') (S x) (ren (+1)) (λ x, x - 1)
            ) as H.
            fwd H.
            {
              clear.
              intros x.
              asimpl.
              exists (S x).
              split; auto; lia.
            }
            apply H in Hocc'.
            replace x with (S x - 1) by lia.
            assumption.
      + intros (y & [Hocc | Hocc] & Hocc').
        * firstorder.
        * asimpl. specialize (IHN (S x) (up σ)) as [_ IHN].
          right.
          apply IHN.
          asimpl in Hocc. exists (S y).
          split.
          -- tauto.
          -- asimpl.
            eapply occurs_free_term_subst.
            1: apply Hocc'.
            asimpl. reflexivity.
  Qed.

  Lemma typing_closes_term :
    ∀ Γ M τ,
      Γ ⊢ M : τ →
      ∀ x : nat, occurs_free_term x M → ∃ τ : type, Γ x = Some τ.
  Proof.
    intros Γ M τ Htyp.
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
    3, 4, 5, 6, 7: asimpl; firstorder.
    3, 4, 5: asimpl; firstorder.
    - intros y Hocc.
      exists τ.
      congruence.
    - intros x Hocc.
      simpl in Hocc.
      specialize (IH (S x) Hocc) as [τ H].
      exists τ.
      simpl in H.
      assumption.
    - simpl. intros x [Hocc | Hocc].
      + specialize (IHM _ Hocc). tauto.
      + simpl in Hocc.
        specialize (IHN (S x) Hocc) as [τ' H].
        simpl in H.
        destruct (Γ x) as [?|] eqn:eq.
        * eexists. reflexivity.
        * unfold zero_freed_typenv in H.
          rewrite eq in H.
          discriminate.
  Qed.
  
  (* Lemma compositionality_of_typing :
    ∀ Γ C M τ, Γ ⊢ C[M] : τ →
      ∃ Γ' τ', Γ' ⊢ M : τ' ∧ ∀ N, Γ' ⊢ N : τ → Γ ⊢ C[N] : τ.
  Proof.
  intros Γ C M τ Htyp.
    induction C as [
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
  ] in Γ, C, τ |- *. *)
  
  Lemma typing_rename :
    ∀ (Γ Δ : typingEnv) M τ (xi : var → var) σ,
      (∀ x, σ x = mlvar (xi x)) →
      (∀ x, Δ (xi x) = (Γ x)) →
      Γ ⊢ M : τ →
        Δ ⊢ M.[σ] : τ.
  Proof.
    intros Γ Δ M τ xi σ Hxi Henv Htyp.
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
    ] in Δ, σ, Henv, xi, Hxi |- *.
    - simpl.
      rewrite Hxi.
      constructor. rewrite Henv.
      assumption.
    - simpl.
      constructor.
      eapply (IH (typingEnv_enter_abs Δ α)) with (xi := λ x, match x with 0 => 0 | S x' => S (xi x') end).
      + intros [|x]; unfold up; simpl.
        * simpl. cbv delta. simpl. reflexivity.
        * rewrite Hxi. simpl. reflexivity.
      + intros [|x].
        * simpl. reflexivity.
        * simpl. auto.
    - simpl. eapply MLTypingApp; eauto.
    - simpl. econstructor.
    - simpl. econstructor.
    - simpl. econstructor; eauto.
    - simpl. econstructor; eauto.
    - simpl. econstructor; eauto.
    - simpl. econstructor; eauto.
    - simpl. econstructor; eauto.
    - simpl. econstructor; eauto.
      eapply (IHN (typingEnv_enter_abs (zero_freed_typenv Δ) α)) with
        (xi := λ x, match x with 0 => 0 | S x' => S (xi x') end).
      + intros [|x]; unfold up; simpl.
        * simpl. cbv delta. simpl. reflexivity.
        * rewrite Hxi. simpl. reflexivity.
      + intros [|x].
        * simpl. reflexivity.
        * simpl.
          cbv [zero_freed_typenv].
          rewrite Henv.
          reflexivity.
  Qed.



  Lemma substitution_typing 
  :
    ∀ Γ M τ σ,
      Γ ⊢ M : τ →
      (∀ x α, Γ x = Some α → Γ ⊢ σ x : α) →
      Γ ⊢ M.[σ] : τ.
  Proof.
    intros Γ M τ σ Htyp.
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
    ] in σ |- *; intros Hsubst.
    - simpl.
      specialize (Hsubst x τ eqenv).
      assumption.
    - simpl.
      specialize (IH (up σ)).
      constructor.
      eapply IH.
      intros x γ eq.
      cbv [typingEnv_enter_abs] in eq.
      destruct x as [|x'].
      + injection eq; intros eq'; subst.
        cbv [up ".:" ">>>"].
        constructor.
        simpl.
        reflexivity.
      + cbv [up ".:" ">>>"].
        rewrite rename_subst.
        eapply (typing_rename).
        3: apply (Hsubst x'); assumption.
        * intros x. tauto.
        * intros x. tauto.
    - simpl.
      econstructor.
      + apply (IHf σ).
        intros x γ eq.
        apply Hsubst; assumption.
      + apply (IHarg σ).
        intros x γ eq.
        apply Hsubst; assumption.
    - simpl. constructor.
    - simpl; constructor.
    - simpl.
      econstructor.
      + apply (IHB σ).
        intros x γ eq.
        apply Hsubst; assumption.
      + apply (IHM σ).
        intros x γ eq.
        apply Hsubst; assumption.
      + apply (IHN σ).
        intros x γ eq.
        apply Hsubst; assumption.
    - simpl. econstructor.
      + apply (IHM σ).
        intros x γ eq.
        apply Hsubst; assumption.
      + apply (IHN σ).
        intros x γ eq.
        apply Hsubst; assumption.
    - simpl. econstructor.
      apply (IHM σ).
      intros x γ eq.
      apply Hsubst; assumption.
    - simpl. econstructor.
      apply (IHM σ).
      intros x γ eq.
      apply Hsubst; assumption.
    - simpl. econstructor.
      apply (IHM σ).
      intros x γ eq.
      apply Hsubst; assumption.
    - simpl. econstructor.
      + apply (IHM σ).
        intros x γ eq.
        apply Hsubst; assumption.
      + apply (IHN (up σ)).
        intros x γ eq.
        destruct x as [|x'].
        * simpl in eq.
          injection eq; intros eq'; subst.
          cbv [up ".:" ">>>"].
          constructor.
          simpl. reflexivity.
        * cbv [up ".:" ">>>"].
          simpl in eq.
          rewrite rename_subst.
          cbv [zero_freed_typenv] in eq.
          destruct (Γ x') as [γ'|] eqn:eqlookup.
          2: discriminate.
          injection eq; intros eq'; subst.
          eapply (typing_rename).
          (* won't work, have to fetch the typing environment
            within the location where the variable is; can't generalize
            at the toplevel because of existentials... *)
          admit.
Admitted.


End MiniMLIR.