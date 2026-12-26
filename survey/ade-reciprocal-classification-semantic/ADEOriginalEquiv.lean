import ADEMultisetBridge
namespace Peanlib.ADEClassSemantic
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem rawAdmIff (p q r:PNat) : ADEInequality.Admissible {p,q,r} ↔ Adm p.val q.val r.val := by
  constructor
  · intro h
    unfold ADEInequality.Admissible at h
    rcases h with ⟨a,b,h⟩|⟨c,h⟩|h|h|h
    · change tripleM 1 a b=tripleM p q r at h
      exact ⟨1,a.val,b.val,(tripleBridge p q r 1 a b).mp h.symm,Or.inl rfl⟩
    · change tripleM 2 2 c=tripleM p q r at h
      exact ⟨2,2,c.val,(tripleBridge p q r 2 2 c).mp h.symm,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · change tripleM 2 3 3=tripleM p q r at h
      exact ⟨2,3,3,(tripleBridge p q r 2 3 3).mp h.symm,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))⟩
    · change tripleM 2 3 4=tripleM p q r at h
      exact ⟨2,3,4,(tripleBridge p q r 2 3 4).mp h.symm,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))⟩
    · change tripleM 2 3 5=tripleM p q r at h
      exact ⟨2,3,5,(tripleBridge p q r 2 3 5).mp h.symm,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))⟩
  · intro h
    obtain ⟨a,b,c,hperm,hpat⟩:=h
    obtain ⟨ha,hb,hc⟩:=permPositive p q r a b c hperm
    let A:PNat:=⟨a,ha⟩; let B:PNat:=⟨b,hb⟩; let C:PNat:=⟨c,hc⟩
    have e:tripleM p q r=tripleM A B C:=(tripleBridge p q r A B C).mpr hperm
    unfold ADEInequality.Admissible
    rcases hpat with h|⟨h1,h2⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · have eA:A=1:=Subtype.ext h
      rw [eA] at e
      exact Or.inl ⟨B,C,e.symm⟩
    · have eA:A=2:=Subtype.ext h1
      have eB:B=2:=Subtype.ext h2
      rw [eA,eB] at e
      exact Or.inr (Or.inl ⟨C,e.symm⟩)
    · have eA:A=2:=Subtype.ext h1
      have eB:B=3:=Subtype.ext h2
      have eC:C=3:=Subtype.ext h3
      rw [eA,eB,eC] at e
      exact Or.inr (Or.inr (Or.inl e.symm))
    · have eA:A=2:=Subtype.ext h1
      have eB:B=3:=Subtype.ext h2
      have eC:C=4:=Subtype.ext h3
      rw [eA,eB,eC] at e
      exact Or.inr (Or.inr (Or.inr (Or.inl e.symm)))
    · have eA:A=2:=Subtype.ext h1
      have eB:B=3:=Subtype.ext h2
      have eC:C=5:=Subtype.ext h3
      rw [eA,eB,eC] at e
      exact Or.inr (Or.inr (Or.inr (Or.inr e.symm)))
theorem rawToCoded : Raw→ Coded := by
  intro h
  apply codeIff.mpr
  intro p q r hp hq hr
  let P:PNat:=⟨p,hp⟩; let Q:PNat:=⟨q,hq⟩; let R:PNat:=⟨r,hr⟩
  exact (rawSumIff P Q R).symm.trans ((h P Q R).trans (rawAdmIff P Q R))
theorem codedToRaw : Coded→ Raw := by
  intro h p q r
  have I:=(codeIff.mp h) p.val q.val r.val p.2 q.2 r.2
  exact (rawSumIff p q r).trans (I.trans (rawAdmIff p q r).symm)
theorem closedSemanticEquivalence : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.ADEClassSemantic
#print axioms Peanlib.ADEClassSemantic.rawToCoded
#print axioms Peanlib.ADEClassSemantic.codedToRaw
#print axioms Peanlib.ADEClassSemantic.closedSemanticEquivalence
#print axioms Peanlib.ADEClassSemantic.codedTarget
