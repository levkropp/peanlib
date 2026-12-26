import SemanticAliases
namespace Peanlib.ScopeListSum

theorem mapMemInvolution {α : Type} (f : α↪α) (hf : ∀ a, f (f a)=a) (s : Finset α) (x : α) : x∈s.map f ↔ f x∈s := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := Finset.mem_map.mp h
    exact Eq.mpr (congrArg (fun z=>z∈s) ((congrArg f e).symm.trans (hf a))) ha
  · intro h
    exact Finset.mem_map.mpr ⟨f x,h,hf x⟩

def pairSwapEmb : (Int×Int)↪(Int×Int) := (Equiv.prodComm Int Int).toEmbedding
def pairNegEmb : (Int×Int)↪(Int×Int) := (Equiv.neg (Int×Int)).toEmbedding
def pairNegSndEmb : (Int×Int)↪(Int×Int) := Function.Embedding.prodMap (.refl Int) (Equiv.neg Int).toEmbedding

theorem pairSwapInv (x : Int×Int) : pairSwapEmb (pairSwapEmb x)=x := by cases x; rfl
theorem pairNegInv (x : Int×Int) : pairNegEmb (pairNegEmb x)=x := by
  cases x with | mk a b => exact congrArg₂ Prod.mk (Int.neg_neg a) (Int.neg_neg b)
theorem pairNegSndInv (x : Int×Int) : pairNegSndEmb (pairNegSndEmb x)=x := by
  cases x with | mk a b => exact congrArg (Prod.mk a) (Int.neg_neg b)

def RawMapSwap : Prop := ∀ {z : Int}, z.divisorsAntidiag.map pairSwapEmb=z.divisorsAntidiag
def CodedMapSwap : Prop := ∀ {z : Int} (xy : Int×Int), xy.swap∈signedPairList z ↔ xy∈signedPairList z
theorem rawToMapSwap : RawMapSwap→CodedMapSwap := by
  intro h z xy
  have m := mapMemInvolution pairSwapEmb pairSwapInv (Int.divisorsAntidiag z) xy
  change xy∈(Int.divisorsAntidiag z).map pairSwapEmb ↔ xy.swap∈Int.divisorsAntidiag z at m
  rw [h] at m
  exact (signedPairRawBridge z xy.swap).symm.trans (m.symm.trans (signedPairRawBridge z xy))
theorem codedToMapSwap : CodedMapSwap→RawMapSwap := by
  intro h z
  apply Finset.ext
  intro xy
  exact (mapMemInvolution pairSwapEmb pairSwapInv (Int.divisorsAntidiag z) xy).trans ((signedPairRawBridge z xy.swap).trans ((h xy).trans (signedPairRawBridge z xy).symm))
theorem wholeMapSwap : RawMapSwap↔CodedMapSwap := ⟨rawToMapSwap,codedToMapSwap⟩
theorem codedMapSwap : CodedMapSwap := fun {_} _=>codedSwap

def RawMapNeg : Prop := ∀ {z : Int}, z.divisorsAntidiag.map pairNegEmb=z.divisorsAntidiag
def CodedMapNeg : Prop := ∀ {z : Int} (xy : Int×Int), -xy∈signedPairList z ↔ xy∈signedPairList z
theorem rawToMapNeg : RawMapNeg→CodedMapNeg := by
  intro h z xy
  have m := mapMemInvolution pairNegEmb pairNegInv (Int.divisorsAntidiag z) xy
  change xy∈(Int.divisorsAntidiag z).map pairNegEmb ↔ -xy∈Int.divisorsAntidiag z at m
  rw [h] at m
  exact (signedPairRawBridge z (-xy)).symm.trans (m.symm.trans (signedPairRawBridge z xy))
theorem codedToMapNeg : CodedMapNeg→RawMapNeg := by
  intro h z
  apply Finset.ext
  intro xy
  exact (mapMemInvolution pairNegEmb pairNegInv (Int.divisorsAntidiag z) xy).trans ((signedPairRawBridge z (-xy)).trans ((h xy).trans (signedPairRawBridge z xy).symm))
theorem wholeMapNeg : RawMapNeg↔CodedMapNeg := ⟨rawToMapNeg,codedToMapNeg⟩
theorem codedMapNeg : CodedMapNeg := fun {_} _=>codedNeg

theorem mulNegSnd (a b : Int) : a*(-b)=-(a*b) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact mulPN a b
    | negSucc b => exact (Int.neg_neg _).symm
  | negSucc a =>
    cases b with
    | ofNat b => exact (mulNN (a+1) b).trans (Int.neg_neg _).symm
    | negSucc b => exact mulNP (a+1) (b+1)

def RawNegSnd : Prop := ∀ {z : Int}, (-z).divisorsAntidiag=z.divisorsAntidiag.map pairNegSndEmb
def CodedNegSnd : Prop := ∀ {z : Int} (xy : Int×Int), xy∈signedPairList (-z) ↔ (xy.1,-xy.2)∈signedPairList z
theorem rawToNegSnd : RawNegSnd→CodedNegSnd := by
  intro h z xy
  have m := mapMemInvolution pairNegSndEmb pairNegSndInv (Int.divisorsAntidiag z) xy
  change xy∈(Int.divisorsAntidiag z).map pairNegSndEmb ↔ (xy.1,-xy.2)∈Int.divisorsAntidiag z at m
  rw [←h] at m
  exact (signedPairRawBridge (-z) xy).symm.trans (m.trans (signedPairRawBridge z (xy.1,-xy.2)))
theorem codedToNegSnd : CodedNegSnd→RawNegSnd := by
  intro h z
  apply Finset.ext
  intro xy
  exact (signedPairRawBridge (-z) xy).trans ((h xy).trans ((signedPairRawBridge z (xy.1,-xy.2)).symm.trans (mapMemInvolution pairNegSndEmb pairNegSndInv (Int.divisorsAntidiag z) xy).symm))
theorem wholeNegSnd : RawNegSnd↔CodedNegSnd := ⟨rawToNegSnd,codedToNegSnd⟩
theorem codedNegSnd : CodedNegSnd := by
  intro z xy
  constructor
  · intro h
    have e := signedPairForward (-z) xy h
    exact signedPairBackward z (xy.1,-xy.2) ⟨(mulNegSnd _ _).trans ((congrArg Int.neg e.1).trans (Int.neg_neg _)),fun hz=>e.2 (congrArg Int.neg hz)⟩
  · intro h
    have e := signedPairForward z (xy.1,-xy.2) h
    have he : -(xy.1*xy.2)=z := (mulNegSnd _ _).symm.trans e.1
    exact signedPairBackward (-z) xy ⟨(Int.neg_neg _).symm.trans (congrArg Int.neg he),fun hz=>e.2 ((Int.neg_neg z).symm.trans (congrArg Int.neg hz))⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.wholeMapSwap
#print axioms Peanlib.ScopeListSum.codedMapSwap
#print axioms Peanlib.ScopeListSum.wholeMapNeg
#print axioms Peanlib.ScopeListSum.codedMapNeg
#print axioms Peanlib.ScopeListSum.wholeNegSnd
#print axioms Peanlib.ScopeListSum.codedNegSnd
