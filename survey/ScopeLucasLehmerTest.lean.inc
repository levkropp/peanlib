namespace Peanlib.ScopeListSum

def cleanLLResidue (p:Nat) : ZMod (llQ p) := cleanLLZMod p (p-2)
def cleanLLTest (p:Nat) : Prop := cleanLLResidue p=llZZero (llQ p)

theorem llZCastZeroIff (small:LLSmallRem) (q r:Nat) (h:r<q) : llZCast q r=llZZero q ↔ r=0 := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ q=>
    constructor
    · intro e
      have h2:=congrArg Fin.val e
      change r%(q+1)=0 at h2
      exact (llSmallRemValue small r _ h).symm.trans h2
    · intro e; cases e; rfl

theorem llResidueZeroValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p:Nat) (hp:1<p) :
    cleanLLResidue p=llZZero (llQ p) ↔ cleanLLSigned p (p-2)=0 := by
  have pnz:p≠0:=fun e=>Nat.not_lt_zero _ (e ▸ hp)
  have eq:=llZModEqSignedValue app uniq pos ge2 bound negBound small shift red ge3 p (p-2)
  obtain ⟨r,rep,hr⟩:=llSignedRep app pos bound negBound p (p-2) pnz
  unfold cleanLLResidue
  rw [eq,rep,llZIntOfNat]
  constructor
  · intro e; exact congrArg Int.ofNat ((llZCastZeroIff small _ _ hr).mp e)
  · intro e; exact (llZCastZeroIff small _ _ hr).mpr (Int.ofNat.inj e)

theorem llTestTrueValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p:Nat) (hp:Nat.blt 1 p=true) (h:cleanLLTail (llQ p) (p-2)=0) : cleanLLTest p := by
  have h2:1<p := Nat.le_of_ble_eq_true hp
  have tn:=llTailEqValue app uniq (llQ p) (p-2)
  have nn:cleanLLNat (llQ p) (p-2)=0 := tn.symm.trans h
  have sn:=llSignedNatEqValue app uniq pos ge2 bound negBound small shift p (p-2) h2
  exact (llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p h2).mpr (sn.symm.trans (congrArg Int.ofNat nn))

theorem llTestFalseValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p:Nat) (hp:Nat.blt 1 p=true) (h:Nat.ble 1 (cleanLLTail (llQ p) (p-2))=true) : ¬cleanLLTest p := by
  intro test
  have h2:1<p := Nat.le_of_ble_eq_true hp
  have h1:1≤cleanLLTail (llQ p) (p-2) := Nat.le_of_ble_eq_true h
  have sn:=llSignedNatEqValue app uniq pos ge2 bound negBound small shift p (p-2) h2
  have sz:cleanLLSigned p (p-2)=0 := (llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p h2).mp test
  have nz:cleanLLNat (llQ p) (p-2)=0 := Int.ofNat.inj (sn.trans sz)
  have tz:= (llTailEqValue app uniq (llQ p) (p-2)).trans nz
  exact Nat.not_succ_le_zero 0 (Eq.mp (congrArg (Nat.le 1) tz) h1)
end Peanlib.ScopeListSum
