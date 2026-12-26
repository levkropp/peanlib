import SemanticWhole
namespace Peanlib.ScopeListSum

theorem signedPairMulComm (a b : Int) : a*b=b*a := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (Nat.mul_comm a b)
    | negSucc b => exact congrArg (fun n=> -Int.ofNat n) (Nat.mul_comm _ _)
  | negSucc a =>
    cases b with
    | ofNat b => exact congrArg (fun n=> -Int.ofNat n) (Nat.mul_comm _ _)
    | negSucc b => exact congrArg Int.ofNat (Nat.mul_comm _ _)
theorem signedPairNegMul (a b : Int) : (-a)*(-b)=a*b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact mulNN a b
    | negSucc b => exact mulNP a (b+1)
  | negSucc a =>
    cases b with
    | ofNat b => exact mulPN (a+1) b
    | negSucc b => rfl

def RawProdMk : Prop := ∀ {x y z : Int}, z≠0 → ((x,y)∈Int.divisorsAntidiag z ↔ x*y=z)
def CodedProdMk : Prop := ∀ {x y z : Int}, z≠0 → ((x,y)∈signedPairList z ↔ x*y=z)
theorem rawToProdMk : RawProdMk → CodedProdMk := by
  intro h x y z hz
  exact (signedPairRawBridge z (x,y)).symm.trans (h hz)
theorem codedToProdMk : CodedProdMk → RawProdMk := by
  intro h x y z hz
  exact (signedPairRawBridge z (x,y)).trans (h hz)
theorem wholeProdMk : RawProdMk ↔ CodedProdMk := ⟨rawToProdMk,codedToProdMk⟩
theorem codedProdMk : CodedProdMk := by
  intro x y z hz
  exact ⟨fun h=>(signedPairForward z (x,y) h).1,fun e=>signedPairBackward z (x,y) ⟨e,hz⟩⟩

def RawSwap : Prop := ∀ {xy : Int×Int} {z : Int}, xy.swap∈Int.divisorsAntidiag z ↔ xy∈Int.divisorsAntidiag z
def CodedSwap : Prop := ∀ {xy : Int×Int} {z : Int}, xy.swap∈signedPairList z ↔ xy∈signedPairList z
theorem rawToSwap : RawSwap → CodedSwap := by
  intro h xy z
  exact (signedPairRawBridge z xy.swap).symm.trans (h.trans (signedPairRawBridge z xy))
theorem codedToSwap : CodedSwap → RawSwap := by
  intro h xy z
  exact (signedPairRawBridge z xy.swap).trans (h.trans (signedPairRawBridge z xy).symm)
theorem wholeSwap : RawSwap ↔ CodedSwap := ⟨rawToSwap,codedToSwap⟩
theorem codedSwap : CodedSwap := by
  intro xy z
  constructor
  · intro h
    have e := signedPairForward z xy.swap h
    exact signedPairBackward z xy ⟨(signedPairMulComm xy.1 xy.2).trans e.1,e.2⟩
  · intro h
    have e := signedPairForward z xy h
    exact signedPairBackward z xy.swap ⟨(signedPairMulComm xy.2 xy.1).trans e.1,e.2⟩

def RawNeg : Prop := ∀ {xy : Int×Int} {z : Int}, -xy∈Int.divisorsAntidiag z ↔ xy∈Int.divisorsAntidiag z
def CodedNeg : Prop := ∀ {xy : Int×Int} {z : Int}, -xy∈signedPairList z ↔ xy∈signedPairList z
theorem rawToNeg : RawNeg → CodedNeg := by
  intro h xy z
  exact (signedPairRawBridge z (-xy)).symm.trans (h.trans (signedPairRawBridge z xy))
theorem codedToNeg : CodedNeg → RawNeg := by
  intro h xy z
  exact (signedPairRawBridge z (-xy)).trans (h.trans (signedPairRawBridge z xy).symm)
theorem wholeNeg : RawNeg ↔ CodedNeg := ⟨rawToNeg,codedToNeg⟩
theorem codedNeg : CodedNeg := by
  intro xy z
  constructor
  · intro h
    have e := signedPairForward z (-xy) h
    exact signedPairBackward z xy ⟨(signedPairNegMul xy.1 xy.2).symm.trans e.1,e.2⟩
  · intro h
    have e := signedPairForward z xy h
    exact signedPairBackward z (-xy) ⟨(signedPairNegMul xy.1 xy.2).trans e.1,e.2⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.codedProdMk
#print axioms Peanlib.ScopeListSum.codedSwap
#print axioms Peanlib.ScopeListSum.codedNeg
#print axioms Peanlib.ScopeListSum.wholeProdMk
#print axioms Peanlib.ScopeListSum.wholeSwap
#print axioms Peanlib.ScopeListSum.wholeNeg
