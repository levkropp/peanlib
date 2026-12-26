namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PartrecDecode

theorem traceRead (dc:Peanlib.PartrecDecode.Cert) {K c n x:Nat} (h:TraceG K c n x) :
    evalCF K (decodeCF dc c) n=some x := by
  apply Decidable.byContradiction
  intro deny
  apply h
  intro a0 ha0
  apply ha0
  intro b0 hb0
  apply hb0
  intro a1 ha1
  apply ha1
  intro b1 hb1
  apply hb1
  intro a2 ha2
  apply ha2
  intro b2 hb2
  apply hb2
  intro a3 ha3
  apply ha3
  intro b3 hb3
  apply hb3
  intro L hL
  apply hL
  intro root law
  let T:Tables:=⟨a0,b0,a1,b1,a2,b2,a3,b3⟩
  have reach (i:Nat) (hi:i≤L) (row:Row) (node:NodeG T i row) : SeenEval dc K row := by
    induction i using Nat.strongRecOn generalizing row with
    | ind i ih=>
      apply Decidable.byContradiction
      intro bad
      have rowLaw:=law i row.spent row.code row.input row.out ((nLeIff _ _).mpr hi) node
      apply rowLaw
      intro guard rules
      have childRead (r:Row) (ch:ChildG T i r) : SeenEval dc K r := by
        apply Decidable.byContradiction
        intro no
        apply ch
        intro j hj
        apply hj
        intro lt child
        have hjlt := (nLtIff _ _).mp lt
        exact no (ih j hjlt (Nat.le_trans (Nat.le_of_lt hjlt) hi) r child)
      exact rulesElim T i row rules childRead (fun rule=>bad (ruleEval dc K ((nLtIff _ _).mp guard) rule))
  have eq:=reach L (Nat.le_refl _) ⟨0,c,n,x⟩ root
  change evalCF (K-0) (decodeCF dc c) n=some x at eq
  exact deny ((congrArg (fun f=>evalCF f (decodeCF dc c) n) (Nat.sub_zero K)) ▸ eq)
end Peanlib.PartrecEval
