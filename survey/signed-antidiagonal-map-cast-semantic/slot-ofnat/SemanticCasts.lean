import SemanticMaps
namespace Peanlib.ScopeListSum
local notation "natCast" => Nat.castEmbedding (R := ℤ)
local notation "negNatCast" => Function.Embedding.trans Nat.castEmbedding (Equiv.toEmbedding (Equiv.neg ℤ))

def posSet (n : Nat) : Finset (Int×Int) :=
  (n.divisorsAntidiagonal.map <| .prodMap natCast natCast).disjUnion
    (n.divisorsAntidiagonal.map <| .prodMap negNatCast negNatCast) (by simp +contextual [Finset.disjoint_left, eq_comm])
def negSet (n : Nat) : Finset (Int×Int) :=
  (n.divisorsAntidiagonal.map <| .prodMap natCast negNatCast).disjUnion
    (n.divisorsAntidiagonal.map <| .prodMap negNatCast natCast) (by simp +contextual [Finset.disjoint_left, eq_comm])
def posList (n : Nat) : List (Int×Int) := (divisorPairList n).map (fun p => (Int.ofNat p.1,Int.ofNat p.2)) ++ (divisorPairList n).map (fun p => (-Int.ofNat p.1,-Int.ofNat p.2))
def negList (n : Nat) : List (Int×Int) := (divisorPairList n).map (fun p => (Int.ofNat p.1,-Int.ofNat p.2)) ++ (divisorPairList n).map (fun p => (-Int.ofNat p.1,Int.ofNat p.2))
theorem posSetMem (n : Nat) (xy : Int×Int) : xy∈posSet n↔xy∈posList n := Iff.rfl
theorem negSetMem (n : Nat) (xy : Int×Int) : xy∈negSet n↔xy∈negList n := Iff.rfl
theorem signedNegList (n : Nat) : signedPairList (-Int.ofNat n)=negList n := by cases n <;> rfl

def RawNatCast : Prop := ∀ n : Nat, Int.divisorsAntidiag (Int.ofNat n)=posSet n
def CodedNatCast : Prop := ∀ (n : Nat) (xy : Int×Int), xy∈posList n ↔ (xy.1*xy.2=Int.ofNat n ∧ n≠0)
theorem rawToNatCast : RawNatCast→CodedNatCast := by
  intro h n xy
  have hm : xy∈Int.divisorsAntidiag (Int.ofNat n) ↔ xy∈posList n := (h n).symm ▸ posSetMem n xy
  refine hm.symm.trans ((signedPairRawBridge (Int.ofNat n) xy).trans ?_)
  refine (codedPairTarget (xy:=xy) (z:=Int.ofNat n)).trans ?_
  exact ⟨fun h=>⟨h.1,fun e=>h.2 (congrArg Int.ofNat e)⟩,fun h=>⟨h.1,fun e=>h.2 (Int.ofNat.inj e)⟩⟩
theorem codedToNatCast : CodedNatCast→RawNatCast := by
  intro h n
  apply Finset.ext
  intro xy
  refine (signedPairRawBridge (Int.ofNat n) xy).trans ((codedPairTarget (xy:=xy) (z:=Int.ofNat n)).trans ?_)
  refine ((show (xy.1*xy.2=Int.ofNat n ∧ Int.ofNat n≠0) ↔ (xy.1*xy.2=Int.ofNat n ∧ n≠0) from ⟨fun h=>⟨h.1,fun e=>h.2 (congrArg Int.ofNat e)⟩,fun h=>⟨h.1,fun e=>h.2 (Int.ofNat.inj e)⟩⟩).trans ((h n xy).symm.trans (posSetMem n xy).symm))
theorem wholeNatCast : RawNatCast↔CodedNatCast := ⟨rawToNatCast,codedToNatCast⟩
theorem codedNatCast : CodedNatCast := by
  intro n xy
  exact (codedPairTarget (xy:=xy) (z:=Int.ofNat n)).trans ⟨fun h=>⟨h.1,fun e=>h.2 (congrArg Int.ofNat e)⟩,fun h=>⟨h.1,fun e=>h.2 (Int.ofNat.inj e)⟩⟩

def RawNegNatCast : Prop := ∀ n : Nat, Int.divisorsAntidiag (-Int.ofNat n)=negSet n
def CodedNegNatCast : Prop := ∀ (n : Nat) (xy : Int×Int), xy∈negList n ↔ (xy.1*xy.2=(-Int.ofNat n) ∧ n≠0)
theorem negNonzero (n : Nat) : (-Int.ofNat n : Int)≠0 ↔ n≠0 := by
  constructor
  · intro h e; exact h (congrArg (fun t=>-Int.ofNat t) e)
  · intro h e; exact h ((absNegCast n).symm.trans (congrArg Int.natAbs e))
theorem rawToNegNatCast : RawNegNatCast→CodedNegNatCast := by
  intro h n xy
  have hm : xy∈Int.divisorsAntidiag (-Int.ofNat n) ↔ xy∈negList n := (h n).symm ▸ negSetMem n xy
  refine hm.symm.trans ((signedPairRawBridge (-Int.ofNat n) xy).trans ?_)
  exact (codedPairTarget (xy:=xy) (z:=(-Int.ofNat n))).trans ⟨fun h=>⟨h.1,(negNonzero n).mp h.2⟩,fun h=>⟨h.1,(negNonzero n).mpr h.2⟩⟩
theorem codedToNegNatCast : CodedNegNatCast→RawNegNatCast := by
  intro h n
  apply Finset.ext
  intro xy
  refine (signedPairRawBridge (-Int.ofNat n) xy).trans ((codedPairTarget (xy:=xy) (z:=(-Int.ofNat n))).trans ?_)
  exact ((show (xy.1*xy.2=(-Int.ofNat n) ∧ (-Int.ofNat n:Int)≠0) ↔ (xy.1*xy.2=(-Int.ofNat n) ∧ n≠0) from ⟨fun h=>⟨h.1,(negNonzero n).mp h.2⟩,fun h=>⟨h.1,(negNonzero n).mpr h.2⟩⟩).trans ((h n xy).symm.trans (negSetMem n xy).symm))
theorem wholeNegNatCast : RawNegNatCast↔CodedNegNatCast := ⟨rawToNegNatCast,codedToNegNatCast⟩
theorem codedNegNatCast : CodedNegNatCast := by
  intro n xy
  rw [← signedNegList]
  exact (codedPairTarget (xy:=xy) (z:=(-Int.ofNat n))).trans ⟨fun h=>⟨h.1,(negNonzero n).mp h.2⟩,fun h=>⟨h.1,(negNonzero n).mpr h.2⟩⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.wholeNatCast
#print axioms Peanlib.ScopeListSum.codedNatCast
#print axioms Peanlib.ScopeListSum.wholeNegNatCast
#print axioms Peanlib.ScopeListSum.codedNegNatCast
