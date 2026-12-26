import FiniteExact
namespace Peanlib.ScopeListSum

theorem scalarRawMem (z x : Int) : x∈Int.divisors z ↔ x∈signedDivisors z := Iff.rfl
theorem scalarEmptyBridge (z : Int) : Int.divisors z=∅ ↔ ∀ x : Int,x∈signedDivisors z→False := by
  constructor
  · intro h x m
    have m' := (scalarRawMem z x).mpr m
    rw [h] at m'
    exact Finset.notMem_empty x m'
  · intro h
    apply Finset.ext
    intro x
    exact ⟨fun m=>False.elim (h x ((scalarRawMem z x).mp m)),fun m=>False.elim (Finset.notMem_empty x m)⟩

def RawZero : Prop := Int.divisors 0=∅
def CodedZero : Prop := ∀ x : Int,x∈signedDivisors 0→False
theorem rawToZero : RawZero→CodedZero := (scalarEmptyBridge 0).mp
theorem codedToZero : CodedZero→RawZero := (scalarEmptyBridge 0).mpr
theorem wholeZero : RawZero↔CodedZero := ⟨rawToZero,codedToZero⟩
theorem codedZero : CodedZero := fun _ h => digits_exact_nezero h rfl

def RawEmpty : Prop := ∀ {z : Int}, Int.divisors z=∅ ↔ z=0
def CodedEmpty : Prop := ∀ {z : Int}, (∀ x : Int,x∈signedDivisors z→False) ↔ z=0
theorem rawToEmpty : RawEmpty→CodedEmpty := fun h => (scalarEmptyBridge _).symm.trans h
theorem codedToEmpty : CodedEmpty→RawEmpty := fun h => (scalarEmptyBridge _).trans h
theorem wholeEmpty : RawEmpty↔CodedEmpty := ⟨rawToEmpty,codedToEmpty⟩
theorem codedEmpty : CodedEmpty := by
  intro z
  constructor
  · intro h
    apply Decidable.byContradiction
    intro e
    exact h 1 (digits_exact_one.mpr e)
  · intro e x h
    exact digits_exact_nezero h e

def RawOne : Prop := Int.divisors 1 = ({1,-1}:Finset Int)
def CodedOne : Prop := ∀ x : Int, (x∣(1:Int) ∧ (1:Int)≠0) ↔ x=1∨x=(-1)
theorem literalOneMem (x : Int) : x∈({1,-1}:Finset Int)↔x=1∨x=(-1) := by simp only [Finset.mem_insert,Finset.mem_singleton]
theorem rawToOne : RawOne→CodedOne := by
  intro h x
  refine (digits_exact_mem.symm).trans ((scalarRawMem 1 x).symm.trans ?_)
  rw [h]
  exact literalOneMem x
theorem codedToOne : CodedOne→RawOne := by
  intro h
  apply Finset.ext
  intro x
  exact (scalarRawMem 1 x).trans (digits_exact_mem.trans ((h x).trans (literalOneMem x).symm))
theorem wholeOne : RawOne↔CodedOne := ⟨rawToOne,codedToOne⟩
theorem codedOne : CodedOne := by
  intro x
  refine digits_exact_mem.symm.trans ?_
  change x∈[1,-1] ↔ x=1∨x=(-1)
  constructor
  · intro h
    exact (genericConsCases h).elim Or.inl (fun m=>(genericConsCases m).elim Or.inr (fun h=>nomatch h))
  · intro h
    exact h.elim (fun e=>e.symm ▸ List.Mem.head _) (fun e=>e.symm ▸ List.Mem.tail _ (List.Mem.head _))

def RawNeg : Prop := ∀ {z : Int}, Int.divisors (-z)=Int.divisors z
def CodedNeg : Prop := ∀ {z : Int} (x : Int), (x∣-z ∧ -z≠0)↔(x∣z ∧ z≠0)
theorem rawToNeg : RawNeg→CodedNeg := by
  intro h z x
  refine digits_exact_mem.symm.trans ((scalarRawMem (-z) x).symm.trans ?_)
  rw [h]
  exact (scalarRawMem z x).trans digits_exact_mem
theorem codedToNeg : CodedNeg→RawNeg := by
  intro h z
  apply Finset.ext
  intro x
  exact (scalarRawMem (-z) x).trans (digits_exact_mem.trans ((h x).trans (digits_exact_mem.symm.trans (scalarRawMem z x).symm)))
theorem wholeNeg : RawNeg↔CodedNeg := ⟨rawToNeg,codedToNeg⟩
theorem signedAbsNeg (z : Int) : (-z).natAbs=z.natAbs := by
  cases z with
  | ofNat n=>exact signedAbsNegCast n
  | negSucc n=>rfl
theorem codedNeg : CodedNeg := by
  intro z x
  refine digits_exact_mem.symm.trans ?_
  have e : signedDivisors (-z)=signedDivisors z := by
    unfold signedDivisors
    rw [signedAbsNeg]
  rw [e]
  exact digits_exact_mem
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.wholeZero
#print axioms Peanlib.ScopeListSum.codedZero
#print axioms Peanlib.ScopeListSum.wholeEmpty
#print axioms Peanlib.ScopeListSum.codedEmpty
#print axioms Peanlib.ScopeListSum.wholeOne
#print axioms Peanlib.ScopeListSum.codedOne
#print axioms Peanlib.ScopeListSum.wholeNeg
#print axioms Peanlib.ScopeListSum.codedNeg
