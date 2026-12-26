namespace Peanlib.ScopeListSum
abbrev RawDyckCardinality : Prop := ∀ n:Nat,rawDyckCard n=catalan n

theorem codedTarget : CatCardLaw := by
  intro a b c d N u v az bz ag bg au bv
  apply Decidable.byContradiction; intro bad
  apply Replay.exportedNegative
  intro app law
  exact bad (law a b c d N u v az bz ag bg au bv)

theorem rawToCoded (raw:RawDyckCardinality) : CatCardLaw := by
  intro a b c d N u v az bz ag bg au bv
  have cu:=cellUnique au (catGraphRead a b N az ag N ((nLeIff _ _).mpr (Nat.le_refl _)))
  have cv:=cellUnique bv (catGraphRead c d N bz bg N ((nLeIff _ _).mpr (Nat.le_refl _)))
  exact cu.trans ((rawDyckCountCF N).symm.trans ((raw N).trans ((dyckCatNativeEq N).trans cv.symm)))

theorem codedToRaw (coded:CatCardLaw) : RawDyckCardinality := by
  intro N
  apply Decidable.byContradiction; intro bad
  apply Replay.exportedNegative
  intro app law
  apply catGraphWitness app N
  intro a b az ag ac
  apply catGraphWitness app N
  intro c d bz bg bc
  have u:Cell a b N (rawDyckCard N) := Eq.mpr (congrArg (Cell a b N) (rawDyckCountCF N)) (ac N ((nLeIff _ _).mpr (Nat.le_refl _)))
  have v:Cell c d N (catalan N) := Eq.mpr (congrArg (Cell c d N) (dyckCatNativeEq N)) (bc N ((nLeIff _ _).mpr (Nat.le_refl _)))
  exact bad (coded a b c d N _ _ az bz ag bg u v)

theorem closedSemanticEquivalence : RawDyckCardinality ↔ CatCardLaw := ⟨rawToCoded,codedToRaw⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.codedTarget
#print axioms Peanlib.ScopeListSum.closedSemanticEquivalence
