namespace Peanlib.PartrecBounds
open Peanlib.ScopeListSum
open Nat.Partrec.Code
abbrev Cert := type_of% Replay.exportedNegative
abbrev PairG (a b p:Nat) := NPair (NLt a b→p=b*b+a) (NLe b a→p=a*a+a+b)
theorem pairG (a b:Nat) : PairG a b (Nat.pair a b) := by
  intro reject
  apply reject
  · intro h
    exact if_pos ((nLtIff _ _).mp h)
  · intro h
    exact if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp h))

theorem pairBoundPA (c:Cert) (a b:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.pair a b) ∧ encodeCode b<encodeCode (.pair a b) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro law rest
  apply law _ _ _ (pairG (encodeCode a) (encodeCode b))
  intro h1 h2
  exact bad ⟨(nLtIff _ _).mp h1,(nLtIff _ _).mp h2⟩

theorem compBoundPA (c:Cert) (a b:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.comp a b) ∧ encodeCode b<encodeCode (.comp a b) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro _ rest
  apply rest
  intro law rem
  apply law _ _ _ (pairG (encodeCode a) (encodeCode b))
  intro h1 h2
  exact bad ⟨(nLtIff _ _).mp h1,(nLtIff _ _).mp h2⟩

theorem precBoundPA (c:Cert) (a b:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.prec a b) ∧ encodeCode b<encodeCode (.prec a b) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro _ rest
  apply rest
  intro _ rem
  apply rem
  intro law last
  apply law _ _ _ (pairG (encodeCode a) (encodeCode b))
  intro h1 h2
  exact bad ⟨(nLtIff _ _).mp h1,(nLtIff _ _).mp h2⟩

theorem rfindBoundPA (c:Cert) (a:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.rfind' a) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro _ rest
  apply rest
  intro _ rem
  apply rem
  intro _ law
  exact bad ((nLtIff _ _).mp (law (encodeCode a)))
end Peanlib.PartrecBounds
