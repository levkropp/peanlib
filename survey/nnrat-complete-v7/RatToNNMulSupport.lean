import NNRatDivisionSupport
import NNRatSubSupport
namespace Peanlib.RatToNNMulSupport
open Peanlib.RatCoreBridge Peanlib.RatOrderBridge Peanlib.RatSignedNormalizeBridge
open Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.NNRatLiftSupport Peanlib.NNRatSubSupport

abbrev ZeroScaleCert := ∀ g p : Nat, 0<g → g*p=0 → p=0

theorem rawMulNonpos (p q : Rat) (hp : rle rzero p) (hq : rle q rzero) : ipos (Int.mul p.num q.num)=0 := by
  let pp : NNQ := ⟨p,hp⟩
  have he : p.num=Int.ofNat (nnnum pp) := (nnNumInt pp).symm
  cases eq : q.num with
  | ofNat n =>
    have k := (ratNonposSign q).mp hq
    rw [eq] at k
    change n≤0 at k
    have nz := Nat.le_antisymm k (Nat.zero_le n)
    rw [he,eq,nz,Int.mul_zero]
    rfl
  | negSucc n =>
    rw [he,eq]
    change ipos (Int.negOfNat (nnnum pp*(n+1)))=0
    cases nnnum pp*(n+1) <;> rfl

theorem prodNonpos (pc : ProductCert) (zc : ZeroScaleCert) (p q : Rat) (hp : rle rzero p) (hq : rle q rzero) :
    rle (rmul pc p q) rzero := by
  let z := Int.mul p.num q.num
  let d := p.den*q.den
  have h := productNorm pc p q
  have hc := normSignedCoords z d (productDenNe p q)
  have hz : ipos z=0 := rawMulNonpos p q hp hq
  have h0 : ipos (normSigned z d).num=0 := zc _ _ hc.1 (hc.2.1.trans hz)
  have hh : ipos (rmul pc p q).num=0 := (congrArg (fun a : Rat => ipos a.num) h).trans h0
  apply (ratNonposSign _).mpr
  rw [hh]
  exact Nat.zero_le _

theorem toZero (q : Rat) (h : rle q rzero) : nnTo q=nnzero := by
  apply Subtype.ext
  change rmax q rzero=rzero
  unfold rmax
  rw [if_pos h]

theorem mulZero (pc : ProductCert) (p : NNQ) : nnmul pc p nnzero=nnzero := by
  apply Subtype.ext
  change rmul pc p.val rzero=rzero
  have e := productNorm pc p.val rzero
  change rmul pc p.val rzero=normSigned (Int.mul p.val.num 0) (p.val.den*1) at e
  rw [show Int.mul p.val.num 0=0 from Int.mul_zero _,Nat.mul_one] at e
  exact e.trans (normZeroNum _ p.val.den_nz)

theorem liftMul (pc : ProductCert) (lc : LiftCert) (zc : ZeroScaleCert) (p q : Rat) (hp : rle rzero p) :
    nnTo (rmul pc p q)=nnmul pc (nnTo p) (nnTo q) := by
  by_cases hq : rle q rzero
  · have h := prodNonpos pc zc p q hp hq
    rw [toZero _ h,toZero _ hq,mulZero]
  · have hq' : rle rzero q := (ratNonnegSign q).mpr (Nat.le_of_lt (Nat.lt_of_not_ge (fun e => hq ((ratNonposSign q).mpr e))))
    let pp : NNQ := ⟨p,hp⟩
    let qq : NNQ := ⟨q,hq'⟩
    have ep := liftRealize lc pp
    have eq := liftRealize lc qq
    have es := liftRealize lc (nnmul pc pp qq)
    change nnTo (nnmul pc pp qq).val=nnmul pc (nnTo pp.val) (nnTo qq.val)
    rw [ep,eq]
    exact es
end Peanlib.RatToNNMulSupport
#print axioms Peanlib.RatToNNMulSupport.rawMulNonpos
#print axioms Peanlib.RatToNNMulSupport.prodNonpos
#print axioms Peanlib.RatToNNMulSupport.toZero
#print axioms Peanlib.RatToNNMulSupport.mulZero
#print axioms Peanlib.RatToNNMulSupport.liftMul
