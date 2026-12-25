import RatSqrtGraph
import RatSquareSupport
import NNRatSignedAbsSupport
import NNRatDivisionExtras
namespace Peanlib.RatSqrtSupport
open Peanlib.RatSqrtCompare Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge
open Peanlib.RatNormalizeBridge Peanlib.RatProductBridge Peanlib.RatSquareSupport Peanlib.NNRatDivisionExtras Peanlib.NNRatSignedAbsSupport

abbrev RootSquareCert := ∀ a : Nat, a*a≤a*a ∧ a*a<(a+1)*(a+1)
abbrev RootNonnegCert := ∀ n d : Nat, 0*d+0*1≤0*d+n*1

theorem natSqrtSquare (cert : RootSquareCert) (a : Nat) : Nat.sqrt (a*a)=a :=
  rootOnly (rootCorrect _) (cert a)

theorem intSqrtSquare (cert : RootSquareCert) (a : Int) :
    Int.ofNat (Nat.sqrt (Int.mul a a).toNat)=Int.ofNat a.natAbs := by
  cases a <;> exact congrArg Int.ofNat (natSqrtSquare cert _)

def rsqrt (q : Rat) : Rat := normSigned (Int.ofNat (Nat.sqrt q.num.toNat)) (Nat.sqrt q.den)

theorem sqrtSquare (pc : ProductCert) (ac : AbsCert) (sc : RootSquareCert) (q : Rat) :
    rsqrt (rmul pc q q)=rabs q := by
  have f := productFields pc q q q.reduced q.reduced
  have hn : Int.ofNat (Nat.sqrt (rmul pc q q).num.toNat)=Int.ofNat q.num.natAbs :=
    (congrArg (fun z : Int => Int.ofNat (Nat.sqrt z.toNat)) f.1).trans (intSqrtSquare sc q.num)
  have hd : Nat.sqrt (rmul pc q q).den=q.den :=
    (congrArg Nat.sqrt f.2).trans (natSqrtSquare sc q.den)
  have h := normSignedCoprime (Int.ofNat q.num.natAbs) q.den q.den_nz q.reduced
  exact (congrArg₂ normSigned hn hd).trans (h.trans (ratFields (absFields ac q).1.symm (absFields ac q).2.symm))

theorem absSq (pc : ProductCert) (ac : AbsCert) (q : Rat) : rmul pc (rabs q) (rabs q)=rmul pc q q := by
  have h1 := productFields pc (rabs q) (rabs q) (rabs q).reduced (rabs q).reduced
  have h2 := productFields pc q q q.reduced q.reduced
  have h := absFields ac q
  have hn : Int.mul (Int.ofNat q.num.natAbs) (Int.ofNat q.num.natAbs)=Int.mul q.num q.num := by cases q.num <;> rfl
  exact ratFields (h1.1.trans ((congrArg₂ Int.mul h.1 h.1).trans (hn.trans h2.1.symm)))
    (h1.2.trans ((congrArg₂ Nat.mul h.2 h.2).trans h2.2.symm))

theorem existsSquare (pc : ProductCert) (ac : AbsCert) (sc : RootSquareCert) (q : Rat) :
    (∃ r : Rat, rmul pc r r=q) ↔ rmul pc (rsqrt q) (rsqrt q)=q := by
  constructor
  · intro h
    obtain ⟨r,e⟩ := h
    rw [←e,sqrtSquare pc ac sc]
    exact absSq pc ac r
  · intro h; exact ⟨rsqrt q,h⟩

theorem sqrtNonneg (cert : RootNonnegCert) (q : Rat) : rle rzero (rsqrt q) := by
  have h : rle rzero (rsqrt q) := by
    unfold rsqrt
    rw [normSignedNat]
    exact normNonneg _ _
  let x : NNQ := ⟨rsqrt q,h⟩
  exact (nnLeRaw nnzero x).mpr (cert (nnnum x) (nnden x))

theorem sqrtIntCast (cert : RootSquareCert) (z : Int) : rsqrt (rint z)=rint (Int.ofNat (Nat.sqrt z.toNat)) := by
  unfold rsqrt
  change normSigned (Int.ofNat (Nat.sqrt z.toNat)) (Nat.sqrt 1)=rint (Int.ofNat (Nat.sqrt z.toNat))
  rw [show Nat.sqrt 1=1 from natSqrtSquare cert 1]
  exact normSignedCoprime _ _ (fun e => Nat.noConfusion e) (gcdOne _)
end Peanlib.RatSqrtSupport
#print axioms Peanlib.RatSqrtSupport.natSqrtSquare
#print axioms Peanlib.RatSqrtSupport.intSqrtSquare
#print axioms Peanlib.RatSqrtSupport.rsqrt
#print axioms Peanlib.RatSqrtSupport.sqrtSquare
#print axioms Peanlib.RatSqrtSupport.absSq
#print axioms Peanlib.RatSqrtSupport.existsSquare
#print axioms Peanlib.RatSqrtSupport.sqrtNonneg
#print axioms Peanlib.RatSqrtSupport.sqrtIntCast
