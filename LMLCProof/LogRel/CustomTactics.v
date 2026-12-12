Ltac fwd h :=
  match type of h with
  | ?P -> _ =>
    let h' := fresh in
    assert (h' : P) ; [| specialize (h h') ; clear h' ]
  end.

Ltac try_rewrite :=
  match goal with
  | h : ?B |- ?A => rewrite h
  end.


Ltac try_apply :=
  match goal with
  | h : ?B |- ?A => apply h
  end.
  
Ltac try_apply_in_hyp :=
  match goal with
  | h1 : ?A -> ?B, h2 : ?A |- ?C => apply h1 in h2 as ?
  end.
