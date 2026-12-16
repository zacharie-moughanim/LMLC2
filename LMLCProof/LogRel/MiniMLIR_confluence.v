From LMLCProofLogRel Require Import MiniMLIR CustomTactics.
From Stdlib Require Import Utf8 Lia.
Import MiniMLIR.

Ltac invert_evalContext :=
  match goal with
  | h : evalContext ?B |- ?A => inversion h
  end.

Ltac try_inject :=
  match goal with
  | h : ?C = ?B |- ?A => injection h
  end.

Ltac boolvalue_adhoc :=
  match goal with
  | h : mltrue = ?B |- ?A => apply ValueTrue
  | h : mlfalse = ?B |- ?A => apply ValueFalse
  end.

Lemma toplevel_context_deterministic :
  ∀ M M1 E R1 R2, M ⇒top M1 → M = E[R1] → evalContext E → R1 ⇒ R2 → E = □.
Proof.
  intros M M1 E R1 R2 Hredstop eq Heval Hreds.
  (* Print redTop. *)
  inversion Hredstop.
  - inversion Heval; auto; subst; try discriminate.
    + invert_evalContext; subst; try discriminate.
      asimpl in *. try_inject; intros eq eq'; subst.
      exfalso. eapply value_normal_form.
      2: apply Hreds.
      constructor.
    + try_inject; intros eq eq'; subst; exfalso.
      eapply value_normal_form.
      2: apply ctx_step.
      2: apply Hreds.
      1: apply H.
      assumption.
  - inversion Heval; auto; subst; try discriminate;
    asimpl in *; try_inject; intros eq''' eq'' eq; subst.
    + exfalso. eapply value_normal_form.
      1: boolvalue_adhoc.
      rewrite eq.
      apply ctx_step; auto; try_apply.
    + exfalso. eapply value_normal_form.
      2: eapply ctx_step.
      2: try_apply.
      1: try_apply.
      assumption.
    + exfalso. eapply value_normal_form.
      2: eapply ctx_step.
      2: try_apply.
      1: try_apply.
      assumption.
  - inversion Heval; auto; subst; try discriminate;
    asimpl in *; try_inject; intros eq''' eq'' eq; subst.
    + exfalso. eapply value_normal_form.
      1: boolvalue_adhoc.
      rewrite eq.
      apply ctx_step; auto; try_apply.
    + exfalso. eapply value_normal_form.
      2: eapply ctx_step.
      2: try_apply.
      1: try_apply.
      assumption.
    + exfalso. eapply value_normal_form.
      2: eapply ctx_step.
      2: try_apply.
      1: try_apply.
      assumption.
  - inversion Heval; auto; subst; try discriminate;
    asimpl in *; try_inject; intros eq.
    exfalso. eapply value_normal_form.
    2: eapply ctx_step.
    2: try_apply.
    2: try_apply.
    rewrite <- eq.
    constructor; assumption.
  - inversion Heval; auto; subst; try discriminate;
    asimpl in *; try_inject; intros eq.
    exfalso. eapply value_normal_form.
    2: eapply ctx_step.
    2: try_apply.
    2: try_apply.
    rewrite <- eq.
    constructor; assumption.
  - inversion Heval; auto; subst; try discriminate;
    asimpl in *; try_inject; intros eq' eq; subst.
    exfalso. eapply value_normal_form.
    2: eapply ctx_step.
    2: try_apply.
    2: try_apply.
    rewrite <- eq.
    constructor; assumption.
Qed.

Lemma toplevel_deterministic :
  ∀ M M1 M2, M ⇒top M1 → M ⇒top M2 → M1 = M2.
Proof.
  intros M M1 M2 Hreds1 Hreds2.
  inversion Hreds1;
  inversion Hreds2; subst.
  all: try (try_inject; repeat (intros eq; subst)).
  all: auto.
  all: discriminate.
Qed.

Lemma confluence :
  ∀ M M1 M2, M ⇒ M1 → M ⇒ M2 → (M1 = M2 ∨ ∃ U, (M1 ⇒ U) ∧ (M2 ⇒ U)).
Proof.
  intros M M1 M2 Hreds1 Hreds2.
  inversion Hreds1 as [
    E1 x2 x3 R1 R1' Heval1 Htoplevelreds1 x8 x9 x10 x11
  ]; subst.
  inversion Hreds2 as [
    E2 x2 x3 R2 R2' Heval2 Htoplevelreds2 eq x9 x10 x11
  ]; subst.
  clear Hreds1 Hreds2.
  induction Heval1 as [
    |
    Ef arg Hf IH |
    f Earg Hvalf Harg IH |
    Econd Then Else Hcond IH |
    Cond Ethen Else Hval Hthen IH |
    Cond Then Eelse Hval Hvalt Helse IH |
    Eleft R Hleft IH |
    L Eright Hright IH |
    E H IH |
    E H IH |
    τ E H IH |
    E B H IH
  ] in(* R1, R2', R1',*) E2, Heval2, (*Htoplevelreds1, Htoplevelreds2,*) eq |- *.
  - left. simpl in *.
    specialize (toplevelred_red _ _ Htoplevelreds2) as Hreds2.
    specialize (
      toplevel_context_deterministic _ _ _ _ _
        Htoplevelreds1 eq Heval2 Hreds2) as eq'; subst.
    simpl in *.
    eapply toplevel_deterministic; try_apply.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *. specialize (
        IH _ Heval' ltac:(congruence)
      ) as [H1 | (U & Hreds & Hreds')].
      * left.
        injection eq; congruence.
      * right. exists (ml(U) arg). injection eq; intros eq' eq''; subst.
        split.
        1: apply (ctx_step (cfml(□) _) _ _ Hreds).
        2: apply (ctx_step (cfml(□) _) _ _ Hreds').
        all: repeat constructor.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eq' eq''; subst.
      specialize (value_normal_form _ Hval' Ef[R1']) as H'.
      exfalso.
      try_apply.
      econstructor.
      3, 4: reflexivity. all: auto.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eq' eq''; subst.
      specialize (value_normal_form _ Hvalf Ef'[R2']) as H'.
      exfalso.
      try_apply.
      econstructor.
      3, 4: reflexivity. all: auto.
    + asimpl in *; subst; asimpl in *.
      specialize (
        IH _ Heval' ltac:(congruence)
      ) as [H2 | (U & Hreds & Hreds')].
      * left.
        injection eq; congruence.
      * right. exists (ml(f) U). injection eq; intros eq' eq''; subst.
        split.
        1: apply (ctx_step (caml(_) □) _ _ Hreds).
        2: apply (ctx_step (caml(_) □) _ _ Hreds').
        all: repeat constructor; auto.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      specialize (IH _ Heval' ltac:(congruence)).
      destruct IH as [eqreds | (U & Hreds & Hreds')]; [left|right].
      * congruence.
      * injection eq; intros eqc eqt eqe; subst.
        eexists. split.
        1: apply (ctx_step (ccmlif □ then _ else _) _ _ Hreds).
        2: apply (ctx_step (ccmlif □ then _ else _) _ _ Hreds').
        all: repeat constructor.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eqc eqt eqe; subst.
      specialize (value_normal_form _ Hval' Econd[R1']) as contra.
      exfalso. apply contra.
      eapply StepCtx.
      3, 4: reflexivity.
      all: auto.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eqc eqt eqe; subst.
      specialize (value_normal_form _ Hval' Econd[R1']) as contra.
      exfalso. apply contra.
      eapply StepCtx.
      3, 4: reflexivity.
      all: auto.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eqc eqt eqe; subst.
      specialize (value_normal_form _ Hval Ec'[R2']) as contra.
      exfalso. apply contra.
      eapply StepCtx.
      3, 4: reflexivity.
      all: auto.
    + asimpl in *; subst; asimpl in *.
      specialize (IH _ Heval' ltac:(congruence)).
      destruct IH as [eqreds | (U & Hreds & Hreds')]; [left|right].
      * congruence.
      * injection eq; intros eqc eqt eqe; subst.
        eexists. split.
        1: apply (ctx_step (ctmlif _ then □ else _) _ _ Hreds).
        2: apply (ctx_step (ctmlif _ then □ else _) _ _ Hreds').
        all: repeat constructor; auto.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eqc eqt eqe; subst.
      specialize (value_normal_form _ Hvalt' ) as contra.
      exfalso. eapply contra.
      eapply StepCtx.
      3, 4: reflexivity.
      all: auto; try_apply.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eqc eqt eqe; subst.
      specialize (value_normal_form _ Hval Ec'[R2']) as contra.
      exfalso. apply contra.
      eapply StepCtx.
      3, 4: reflexivity.
      all: auto.
    + asimpl in *; subst; asimpl in *.
      injection eq; intros eqc eqt eqe; subst.
      specialize (value_normal_form _ Hvalt ) as contra.
      exfalso. eapply contra.
      eapply StepCtx.
      3, 4: reflexivity.
      all: auto; try_apply.
    + asimpl in *; subst; asimpl in *.
      specialize (IH _ Heval' ltac:(congruence)).
      destruct IH as [eqreds | (U & Hreds & Hreds')]; [left|right].
      * congruence.
      * injection eq; intros eqc eqt eqe; subst.
        eexists. split.
        1: apply (ctx_step (cemlif _ then _ else □) _ _ Hreds).
        2: apply (ctx_step (cemlif _ then _ else □) _ _ Hreds').
        all: repeat constructor; auto.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      specialize (IH E1' Heval' ltac:(congruence)) as [
        eqreds | (U & Hreds & Hreds')
      ]; [left; congruence|right].
      injection eq; intros eq' eq''; subst.
      eexists.
      split.
      1, 2: eapply (ctx_step cl⟨□, _⟩); [try_apply|repeat constructor].
    + asimpl in *; subst; asimpl in *.
      right.
      injection eq; intros eq' eq''; subst.
      exists ⟨Eleft[R1'], E2'[R2']⟩.
      split.
      2: {
        eapply (StepCtx (cl⟨Eleft, _⟩)).
        3, 4: reflexivity.
        - simpl. constructor. auto.
        - try_apply.
      }
      1: eapply (StepCtx (cr⟨_, E2'⟩)).
      3, 4: reflexivity.
      * simpl. constructor. auto.
      * try_apply.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      right.
      injection eq; intros eq' eq''; subst.
      eexists.
      split.
      2: {
        eapply (StepCtx (cr⟨_, Eright⟩)).
        3, 4: reflexivity.
        - simpl. constructor. auto.
        - try_apply.
      }
      1: eapply (StepCtx (cl⟨E1', _⟩)).
      3, 4: reflexivity.
      * simpl. constructor. auto.
      * try_apply.
    + asimpl in *; subst; asimpl in *.
      specialize (IH E2' Heval' ltac:(congruence)) as [
        eqreds | (U & Hreds & Hreds')
      ]; [left; congruence|right].
      injection eq; intros eq' eq''; subst.
      eexists.
      split.
      1, 2: eapply (ctx_step cr⟨_, □⟩); [try_apply|repeat constructor].
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      specialize (IH _ Heval' ltac:(congruence)) as
      [eqreds|(U & Hreds & Hreds')]; [left; congruence|right].
      eexists; split.
      all: eapply (ctx_step (cmlfst □)); [try_apply|].
      all: repeat constructor.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      specialize (IH _ Heval' ltac:(congruence)) as
      [eqreds|(U & Hreds & Hreds')]; [left; congruence|right].
      eexists; split.
      all: eapply (ctx_step (cmlsnd □)); [try_apply|].
      all: repeat constructor.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      specialize (IH _ Heval' ltac:(congruence)) as
      [eqreds|(U & Hreds & Hreds')]; [left; congruence|right].
      injection eq; intros eq' eq''; subst.
      eexists; split.
      all: eapply (ctx_step (cpack⟨τ',□⟩)); [try_apply|].
      all: repeat constructor.
  - inversion Heval2 as [
      eq' |
      Ef' arg' Heval' eq' |
      F' Earg' Hval' Heval' eq' |
      Ec' Then' Else' Heval' eq' |
      Cond' Et' Else' Hval' Heval' eq' |
      Cond' Then' Ee' Hval' Hvalt' Heval' eq' |
      E1' N2' Heval' eq' |
      N1' E2' Heval' eq' |
      E' Heval' eq' |
      E' Heval' eq' |
      τ' E' Heval' eq' |
      E' N' Heval' eq'
    ]; try (asimpl in *; subst; asimpl in *; discriminate).
    + left. subst.
      symmetry in eq.
      specialize (toplevelred_red _ _ Htoplevelreds1) as Hreds1.
      specialize (toplevel_context_deterministic
        _ _ _ _ _ Htoplevelreds2 eq ltac:(constructor; auto) Hreds1
      ); intros eq'; rewrite eq' in *. simpl in *.
      eapply toplevel_deterministic.
      1: try_apply.
      subst; assumption.
    + asimpl in *; subst; asimpl in *.
      specialize (IH _ Heval' ltac:(congruence)) as
      [eqreds|(U & Hreds & Hreds')]; [left; congruence|right].
      injection eq; intros eq' eq''; subst.
      eexists; split.
      all: eapply (ctx_step (cpopen □ in _)); [try_apply|].
      all: repeat constructor.
Qed.