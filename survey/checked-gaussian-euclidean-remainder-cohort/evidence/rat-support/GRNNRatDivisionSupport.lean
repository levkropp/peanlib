import GRNNRatInverseSupport
import GRNNRatProductSupport
import GRNNRatSignedNormalizeSupport
import GRNNRatNormalizeSupport
import GRNNRatOrderSupport
import GRGraphSupport
import Lean.Util.CollectAxioms
set_option linter.deprecated false
set_option linter.auxLemma false
namespace GaussianRat.RatDivisionBridge
open GaussianRat.Compare GaussianRat.RatCoreBridge GaussianRat.RatOrderBridge
open GaussianRat.RatNormalizeBridge GaussianRat.RatSignedNormalizeBridge GaussianRat.RatProductBridge

def rdiv (cert : ProductCert) (a b : Rat) : Rat := rmul cert a (rinv b)

theorem ratZeroByNum {q : Rat} (e : q.num=0) : q=rzero := by
  have x : q.num.natAbs=0 := congrArg Int.natAbs e
  have c := reducedRealize _ _ q.reduced
  have h := Eq.mp (congrArg (fun n => coprimeR n q.den) x) c
  exact ratFields e (h q.den ⟨0,Nat.mul_zero _⟩ ⟨1,Nat.mul_one _⟩)

theorem normZeroNum (d : Nat) (hd : d≠0) : normSigned 0 d=rzero := by
  have h := normAbsScale 0 d hd
  have e : (normSigned 0 d).num.natAbs=0 := by
    apply Nat.eq_zero_of_not_pos
    intro p
    exact Nat.not_lt_zero _ (h.2.1 ▸ Nat.mul_pos h.1 p)
  exact ratZeroByNum (natAbsZero e)

theorem rdivZero (cert : ProductCert) (a : Rat) : rdiv cert a rzero=rzero := by
  have h := productNorm cert a (rinv rzero)
  change rmul cert a rzero=normSigned (Int.mul a.num 0) (a.den*1) at h
  change rmul cert a rzero=rzero
  rw [show Int.mul a.num 0=0 from Int.mul_zero a.num,Nat.mul_one] at h
  exact h.trans (normZeroNum a.den a.den_nz)

theorem invPos (q : Rat) (h : 0<q.num) :
  (rinv q).num=Int.ofNat q.den ∧ (rinv q).den=q.num.natAbs := by
  unfold rinv
  rw [dif_neg (fun e => negNotPos e h),dif_pos h]
  exact ⟨rfl,rfl⟩
theorem invNeg (q : Rat) (h : q.num<0) :
  (rinv q).num=Int.neg (Int.ofNat q.den) ∧ (rinv q).den=q.num.natAbs := by
  unfold rinv
  rw [dif_pos h]
  exact ⟨rfl,rfl⟩

theorem signedDivNegOfNat (z : Int) (d : Nat) (hd : d≠0) :
    divSigned z (Int.neg (Int.ofNat d))=normSigned (Int.neg z) d := by
  cases d with
  | zero => exact False.elim (hd rfl)
  | succ d => rfl

theorem rdivFormula (cert : ProductCert) (a b : Rat) :
    rdiv cert a b=divSigned (Int.mul a.num (Int.ofNat b.den)) (Int.mul (Int.ofNat a.den) b.num) := by
  cases eb : b.num with
  | ofNat n =>
    cases n with
    | zero =>
      have eq := ratZeroByNum eb
      subst b
      exact (rdivZero cert a).trans ((congrArg (divSigned (Int.mul a.num 1)) (Int.mul_zero (Int.ofNat a.den))).trans (divZero _)).symm
    | succ n =>
      have hp : 0<b.num := Eq.mpr (congrArg (fun z : Int => 0<z) eb) (intNatPos n)
      have e := invPos b hp
      have h := productNorm cert a (rinv b)
      change rdiv cert a b=normSigned (Int.mul a.num (rinv b).num) (a.den*(rinv b).den) at h
      rw [e.1,e.2,eb] at h
      exact h
  | negSucc n =>
    have hp : b.num<0 := Eq.mpr (congrArg (fun z : Int => z<0) eb) (intNegative n)
    have e := invNeg b hp
    have h := productNorm cert a (rinv b)
    change rdiv cert a b=normSigned (Int.mul a.num (rinv b).num) (a.den*(rinv b).den) at h
    rw [e.1,e.2,eb,intMulNeg] at h
    change rdiv cert a b=divSigned (Int.mul a.num (Int.ofNat b.den)) (Int.neg (Int.ofNat (a.den*(n+1))))
    have hd : a.den*(n+1)≠0 := fun e => Nat.not_lt_zero _ (e ▸ Nat.mul_pos (denPos a) (Nat.succ_pos n))
    exact h.trans (signedDivNegOfNat _ _ hd).symm

theorem rdivInt (cert : ProductCert) (a b : Int) :
    rdiv cert (rint a) (rint b)=divSigned a b := by
  exact (rdivFormula cert (rint a) (rint b)).trans
    (congrArg₂ divSigned (intMulOne a) (Int.one_mul b))

theorem intDvdToAbs {a b : Int} (h : idvd a b) : dvdR a.natAbs b.natAbs := by
  obtain ⟨c,e⟩ := h
  exact ⟨c.natAbs, (GaussianRat.RatSignedNormalizeBridge.absMul a c).symm.trans (congrArg Int.natAbs e.symm)⟩

theorem divDenOneIff (a b : Int) (hb : b≠0) :
    (divSigned a b).den=1 ↔ idvd b a := by
  constructor
  · intro e
    obtain ⟨c,h1,h2⟩ := divScale a b hb
    have h3 : b=c := h2.trans ((congrArg (Int.mul c) (congrArg Int.ofNat e)).trans (intMulOne c))
    exact ⟨(divSigned a b).num,h1.trans (congrArg (fun z => Int.mul z (divSigned a b).num) h3.symm)⟩
  · intro h
    let p:=a.natAbs
    let d:=b.natAbs
    let g:=Nat.gcd p d
    have hd : 0<d := natAbsPos hb
    have gEq : g=d :=
      dvdEqual (gcdGreatest p d).2.1 ((gcdGreatest p d).2.2 d ((dvdIff _ _).mp (intDvdToAbs h)) (dvdSelf d))
    have s := divAbsScale a b hb
    change 0<g ∧ g*(divSigned a b).num.natAbs=p ∧ g*(divSigned a b).den=d at s
    exact mulCancel s.1 (s.2.2.trans (gEq.symm.trans (Nat.mul_one _).symm))

theorem divReduced (cert : ProductCert) (a b : Int) (hb : 0<b) (h : Nat.Coprime a.natAbs b.natAbs) :
    (rdiv cert (rint a) (rint b)).num=a ∧
    Int.ofNat (rdiv cert (rint a) (rint b)).den=b := by
  have eq := rdivInt cert a b
  cases b with
  | negSucc n => exact False.elim (intNegNotPositive n hb)
  | ofNat n =>
    have hn : n≠0 := fun e => intZeroNotLt (Eq.mp (congrArg (fun z : Int => 0<z) (congrArg Int.ofNat e)) hb)
    have e := normSignedCoprime a n hn h
    exact ⟨congrArg Rat.num (eq.trans e),congrArg (fun z => Int.ofNat z.den) (eq.trans e)⟩

end GaussianRat.RatDivisionBridge
#print axioms GaussianRat.RatDivisionBridge.rdiv
#print axioms GaussianRat.RatDivisionBridge.rdivFormula


namespace GaussianRat.GRNNRatDivisionSupport
open GaussianRat.RatCoreBridge GaussianRat.RatProductBridge GaussianRat.GRNNRatInverseSupport
def nndiv (cert : ProductCert) (a b : NNQ) : NNQ := nnmul cert a (nninv b)
end GaussianRat.GRNNRatDivisionSupport
#print axioms GaussianRat.GRNNRatDivisionSupport.nndiv

