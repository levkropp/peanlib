import ScalarAux
namespace Peanlib.ScopeListSum

theorem rawScalarMem (z x : Int) : x∈Int.divisors z ↔ x∈Peanlib.ScopeScalarDiv.signedDivisors z := Iff.rfl
theorem actualScalarMem (z x : Int) : x∈Int.divisors z ↔ x∣z∧z≠0 := (rawScalarMem z x).trans Peanlib.ScopeScalarDiv.digits_exact_mem

theorem imageMem (f : Int×Int→Int) (z x : Int) : x∈(Int.divisorsAntidiag z).image f ↔ ∃ p : Int×Int, p∈signedPairList z ∧ f p=x := by
  constructor
  · intro h
    obtain ⟨p,m,e⟩ := Finset.mem_image.mp h
    exact ⟨p,(signedPairRawBridge z p).mp m,e⟩
  · intro ⟨p,m,e⟩
    exact Finset.mem_image.mpr ⟨p,(signedPairRawBridge z p).mpr m,e⟩

def RawFst : Prop := ∀ {z : Int}, z.divisorsAntidiag.image Prod.fst=z.divisors
def CodedFst : Prop := ∀ {z : Int} (x : Int), (∃ p : Int×Int,p∈signedPairList z∧p.1=x) ↔ x∣z∧z≠0
theorem rawToFst : RawFst→CodedFst := by
  intro h z x
  refine (imageMem Prod.fst z x).symm.trans ?_
  rw [h]
  exact actualScalarMem z x
theorem codedToFst : CodedFst→RawFst := by
  intro h z
  apply Finset.ext
  intro x
  exact (imageMem Prod.fst z x).trans ((h x).trans (actualScalarMem z x).symm)
theorem wholeFst : RawFst↔CodedFst := ⟨rawToFst,codedToFst⟩
theorem codedFst : CodedFst := by
  intro z x
  constructor
  · intro ⟨p,m,e⟩
    have k := signedPairForward z p m
    exact ⟨⟨p.2,k.1.symm.trans (congrArg (·*p.2) e)⟩,k.2⟩
  · intro ⟨⟨y,e⟩,hz⟩
    exact ⟨(x,y),signedPairBackward z (x,y) ⟨e.symm,hz⟩,rfl⟩

def RawSnd : Prop := ∀ {z : Int}, z.divisorsAntidiag.image Prod.snd=z.divisors
def CodedSnd : Prop := ∀ {z : Int} (x : Int), (∃ p : Int×Int,p∈signedPairList z∧p.2=x) ↔ x∣z∧z≠0
theorem rawToSnd : RawSnd→CodedSnd := by
  intro h z x
  refine (imageMem Prod.snd z x).symm.trans ?_
  rw [h]
  exact actualScalarMem z x
theorem codedToSnd : CodedSnd→RawSnd := by
  intro h z
  apply Finset.ext
  intro x
  exact (imageMem Prod.snd z x).trans ((h x).trans (actualScalarMem z x).symm)
theorem wholeSnd : RawSnd↔CodedSnd := ⟨rawToSnd,codedToSnd⟩
theorem codedSnd : CodedSnd := by
  intro z x
  constructor
  · intro ⟨p,m,e⟩
    have k := signedPairForward z p m
    exact ⟨⟨p.1,k.1.symm.trans ((signedPairMulComm p.1 p.2).trans (congrArg (·*p.1) e))⟩,k.2⟩
  · intro ⟨⟨y,e⟩,hz⟩
    exact ⟨(y,x),signedPairBackward z (y,x) ⟨(signedPairMulComm y x).trans e.symm,hz⟩,rfl⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.wholeFst
#print axioms Peanlib.ScopeListSum.codedFst
#print axioms Peanlib.ScopeListSum.wholeSnd
#print axioms Peanlib.ScopeListSum.codedSnd
