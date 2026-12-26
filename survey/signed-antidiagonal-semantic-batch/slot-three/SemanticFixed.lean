import FiniteProduct
namespace Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem signedPairRawExt (n : Int) (s : Finset (Int×Int)) (l : List (Int×Int))
  (hs : ∀ xy, xy∈s ↔ finiteDisj xy l) :
  Int.divisorsAntidiag n=s ↔ ∀ xy, (xy.1*xy.2=n ∧ n≠0) ↔ finiteDisj xy l := by
  constructor
  · intro h xy
    refine ((codedPairTarget (xy:=xy) (z:=n)).symm).trans ?_
    exact (signedPairRawBridge n xy).symm.trans (h ▸ hs xy)
  · intro h
    apply Finset.ext
    intro xy
    exact (signedPairRawBridge n xy).trans ((codedPairTarget (xy:=xy) (z:=n)).trans ((h xy).trans (hs xy).symm))

def RawZero : Prop := Int.divisorsAntidiag 0=∅
def CodedZero : Prop := ∀ xy : Int×Int, xy∈signedPairList 0 → False
theorem rawToZero : RawZero → CodedZero := by
  intro h xy hm
  have h' := (signedPairRawBridge 0 xy).mpr hm
  rw [h] at h'
  exact Finset.notMem_empty xy h'
theorem codedToZero : CodedZero → RawZero := by
  intro h
  apply Finset.ext
  intro xy
  exact ⟨fun hm=>False.elim (h xy ((signedPairRawBridge 0 xy).mp hm)),fun hm=>False.elim (Finset.notMem_empty xy hm)⟩
theorem wholeZero : RawZero ↔ CodedZero := ⟨rawToZero,codedToZero⟩
theorem codedZero : CodedZero := fun xy h => (signedPairForward 0 xy h).2 rfl

def rawSetOne : Finset (Int×Int) := {(1, 1), (-1, -1)}
def codedListOne : List (Int×Int) := [(1, 1), (-1, -1)]
def RawOne : Prop := Int.divisorsAntidiag 1=rawSetOne
def CodedOne : Prop := ∀ xy : Int×Int, (xy.1*xy.2=1 ∧ (1:Int)≠0) ↔ finiteDisj xy codedListOne
theorem memSetOne (xy : Int×Int) : xy∈rawSetOne ↔ finiteDisj xy codedListOne := by
  simp only [rawSetOne,codedListOne,finiteDisj,Finset.mem_insert,Finset.mem_singleton]
theorem rawToOne : RawOne → CodedOne := (signedPairRawExt 1 rawSetOne codedListOne memSetOne).mp
theorem codedToOne : CodedOne → RawOne := (signedPairRawExt 1 rawSetOne codedListOne memSetOne).mpr
theorem wholeOne : RawOne ↔ CodedOne := ⟨rawToOne,codedToOne⟩
theorem codedOne : CodedOne := by
  intro xy
  exact ((codedPairTarget (xy:=xy) (z:=1)).symm).trans (disjMem _ _).symm

def rawSetTwo : Finset (Int×Int) := {(1, 2), (2, 1), (-1, -2), (-2, -1)}
def codedListTwo : List (Int×Int) := [(1, 2), (2, 1), (-1, -2), (-2, -1)]
def RawTwo : Prop := Int.divisorsAntidiag 2=rawSetTwo
def CodedTwo : Prop := ∀ xy : Int×Int, (xy.1*xy.2=2 ∧ (2:Int)≠0) ↔ finiteDisj xy codedListTwo
theorem memSetTwo (xy : Int×Int) : xy∈rawSetTwo ↔ finiteDisj xy codedListTwo := by
  simp only [rawSetTwo,codedListTwo,finiteDisj,Finset.mem_insert,Finset.mem_singleton]
theorem rawToTwo : RawTwo → CodedTwo := (signedPairRawExt 2 rawSetTwo codedListTwo memSetTwo).mp
theorem codedToTwo : CodedTwo → RawTwo := (signedPairRawExt 2 rawSetTwo codedListTwo memSetTwo).mpr
theorem wholeTwo : RawTwo ↔ CodedTwo := ⟨rawToTwo,codedToTwo⟩
theorem codedTwo : CodedTwo := by
  intro xy
  exact ((codedPairTarget (xy:=xy) (z:=2)).symm).trans (disjMem _ _).symm

def rawSetThree : Finset (Int×Int) := {(1, 3), (3, 1), (-1, -3), (-3, -1)}
def codedListThree : List (Int×Int) := [(1, 3), (3, 1), (-1, -3), (-3, -1)]
def RawThree : Prop := Int.divisorsAntidiag 3=rawSetThree
def CodedThree : Prop := ∀ xy : Int×Int, (xy.1*xy.2=3 ∧ (3:Int)≠0) ↔ finiteDisj xy codedListThree
theorem memSetThree (xy : Int×Int) : xy∈rawSetThree ↔ finiteDisj xy codedListThree := by
  simp only [rawSetThree,codedListThree,finiteDisj,Finset.mem_insert,Finset.mem_singleton]
theorem rawToThree : RawThree → CodedThree := (signedPairRawExt 3 rawSetThree codedListThree memSetThree).mp
theorem codedToThree : CodedThree → RawThree := (signedPairRawExt 3 rawSetThree codedListThree memSetThree).mpr
theorem wholeThree : RawThree ↔ CodedThree := ⟨rawToThree,codedToThree⟩
theorem codedThree : CodedThree := by
  intro xy
  exact ((codedPairTarget (xy:=xy) (z:=3)).symm).trans (disjMem _ _).symm

def rawSetFour : Finset (Int×Int) := {(1, 4), (2, 2), (4, 1), (-1, -4), (-2, -2), (-4, -1)}
def codedListFour : List (Int×Int) := [(1, 4), (2, 2), (4, 1), (-1, -4), (-2, -2), (-4, -1)]
def RawFour : Prop := Int.divisorsAntidiag 4=rawSetFour
def CodedFour : Prop := ∀ xy : Int×Int, (xy.1*xy.2=4 ∧ (4:Int)≠0) ↔ finiteDisj xy codedListFour
theorem memSetFour (xy : Int×Int) : xy∈rawSetFour ↔ finiteDisj xy codedListFour := by
  simp only [rawSetFour,codedListFour,finiteDisj,Finset.mem_insert,Finset.mem_singleton]
theorem rawToFour : RawFour → CodedFour := (signedPairRawExt 4 rawSetFour codedListFour memSetFour).mp
theorem codedToFour : CodedFour → RawFour := (signedPairRawExt 4 rawSetFour codedListFour memSetFour).mpr
theorem wholeFour : RawFour ↔ CodedFour := ⟨rawToFour,codedToFour⟩
theorem codedFour : CodedFour := by
  intro xy
  exact ((codedPairTarget (xy:=xy) (z:=4)).symm).trans (disjMem _ _).symm

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.codedZero
#print axioms Peanlib.ScopeListSum.wholeZero
#print axioms Peanlib.ScopeListSum.codedOne
#print axioms Peanlib.ScopeListSum.wholeOne
#print axioms Peanlib.ScopeListSum.codedTwo
#print axioms Peanlib.ScopeListSum.wholeTwo
#print axioms Peanlib.ScopeListSum.codedThree
#print axioms Peanlib.ScopeListSum.wholeThree
#print axioms Peanlib.ScopeListSum.codedFour
#print axioms Peanlib.ScopeListSum.wholeFour
