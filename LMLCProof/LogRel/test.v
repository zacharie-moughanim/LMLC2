Require Import Autosubst.Autosubst.
Inductive term :=
| Var (x : var)
| App (s t : term)
| Lam (s : {bind term}).

(** Now we can automatically derive the substitution operations and lemmas.
    This is done by generating instances for the following typeclasses:

    - [Ids term] provides the generic identity substitution [ids] for term.
      It is always equivalent to the variable constructor of term, i.e.
      to the unique constructor having a single argument of type [var].
      In this example, [ids] is convertible to [Var].
    - [Rename term] provides the renaming operation on term.
    - [Subst term] provides the substitution operation on term and needs a
      [Rename] instance in the presence of binders.
    - [SubstLemmas term] contains proofs for the basic lemmas.

    Each instance is inferred automatically by using the [derive] tactic. *)

Global Instance Ids_term : Ids term. derive. Defined.
Global Instance Rename_term : Rename term. derive. Defined.
Global Instance Subst_term : Subst term. derive. Defined.
Global Instance SubstLemmas_term : SubstLemmas term. derive. Qed.

Inductive step : term -> term -> Prop :=
| Step_beta (s1 s2 t : term) :
    s1.[t/] = s2 -> step (App (Lam s1) t) s2
| Step_appL (s1 s2 t : term) :
    step s1 s2 -> step (App s1 t) (App s2 t)
| Step_appR (s t1 t2 : term) :
    step t1 t2 -> step (App s t1) (App s t2)
| Step_lam  (s1 s2 : term) :
    step s1 s2 -> step (Lam s1) (Lam s2).

Definition t1 M N := App (App (Lam (Lam (Var 1))) M) N.
Definition t2 M N := App ((Lam (Var 1)).[fun x => match x with | 0 => M | S x => Var x end]) N.

Definition t3 (M : term) (N : term) := M.

Goal forall M N, step (t1 M N)  (t2 M N) /\ step (t2 M N) (t3 M N).
Proof.
  intros M N.
  split; cbv [t1 t2 t3].
  - asimpl. constructor. constructor. autosubst.
  - asimpl. constructor. autosubst.