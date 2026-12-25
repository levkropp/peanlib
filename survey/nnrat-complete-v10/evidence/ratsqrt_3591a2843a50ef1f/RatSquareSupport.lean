import NNRatProductSupport
namespace Peanlib.RatSquareSupport
open Peanlib.RatCoreBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge

abbrev SquareCoprimeCert := ∀ a b : Nat, coprimeR (a*a) (b*b) → coprimeR a b

theorem productFields (pc : ProductCert) (a b : Rat) (h12 : Nat.Coprime a.num.natAbs b.den) (h21 : Nat.Coprime b.num.natAbs a.den) :
    (rmul pc a b).num=Int.mul a.num b.num ∧ (rmul pc a b).den=a.den*b.den := by
  have e := productGcd pc a b
  have hc : Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den)=1 :=
    e.symm.trans (congrArg₂ Nat.mul h12 h21)
  have h := (productNorm pc a b).trans (normSignedCoprime _ _ (productDenNe a b) hc)
  exact ⟨congrArg Rat.num h,congrArg Rat.den h⟩

theorem squareIff (pc : ProductCert) (sc : SquareCoprimeCert) (q : Rat) :
    (∃ r : Rat, q=rmul pc r r) ↔ (∃ n : Int, q.num=Int.mul n n) ∧ (∃ d : Nat, q.den=d*d) := by
  constructor
  · intro h
    obtain ⟨r,e⟩ := h
    have f := productFields pc r r r.reduced r.reduced
    exact ⟨⟨r.num,(congrArg Rat.num e).trans f.1⟩,⟨r.den,(congrArg Rat.den e).trans f.2⟩⟩
  · intro h
    obtain ⟨⟨n,en⟩,⟨d,ed⟩⟩ := h
    have hd : d≠0 := fun e => q.den_nz (ed.trans (congrArg (fun k : Nat => k*k) e))
    have eabs : q.num.natAbs=n.natAbs*n.natAbs := (congrArg Int.natAbs en).trans (absMul n n)
    have co := reducedRealize _ _ q.reduced
    rw [eabs,ed] at co
    have hred : Nat.Coprime n.natAbs d := coprimeFromGraph (sc _ _ co)
    let r : Rat := ⟨n,d,hd,hred⟩
    have f := productFields pc r r r.reduced r.reduced
    exact ⟨r,ratFields (en.trans f.1.symm) (ed.trans f.2.symm)⟩

theorem squareIntCast (pc : ProductCert) (sc : SquareCoprimeCert) (z : Int) :
    (∃ r : Rat, rint z=rmul pc r r) ↔ ∃ n : Int, z=Int.mul n n := by
  have e := squareIff pc sc (rint z)
  exact ⟨fun h => (e.mp h).1,fun h => e.mpr ⟨h,⟨1,rfl⟩⟩⟩

theorem squareNatCast (pc : ProductCert) (sc : SquareCoprimeCert) (n : Nat) :
    (∃ r : Rat, rnat n=rmul pc r r) ↔ ∃ k : Nat, n=k*k := by
  have e := squareIntCast pc sc (Int.ofNat n)
  constructor
  · intro h
    obtain ⟨z,he⟩ := e.mp h
    exact ⟨z.natAbs,(congrArg Int.natAbs he).trans (absMul z z)⟩
  · intro h
    obtain ⟨k,he⟩ := h
    exact e.mpr ⟨Int.ofNat k,congrArg Int.ofNat he⟩
end Peanlib.RatSquareSupport
#print axioms Peanlib.RatSquareSupport.productFields
#print axioms Peanlib.RatSquareSupport.squareIff
#print axioms Peanlib.RatSquareSupport.squareIntCast
#print axioms Peanlib.RatSquareSupport.squareNatCast
