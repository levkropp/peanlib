import GRRatIntQuotSupport
namespace GaussianRat.GRRatSignedFractionSupport
open GaussianRat.RatCoreBridge GaussianRat.RatProductBridge GaussianRat.RatSignedNormalizeBridge GaussianRat.RatDivisionBridge GaussianRat.SignedDiv

abbrev CrossEqCert := ∀ n d m e g h a b c f : Nat,
  0<g → 0<h → g*a=n → g*b=d → h*c=m → h*f=e →
  coprimeR a b → coprimeR c f → 0<b → 0<f → (n*e=m*d ↔ a=c ∧ b=f)

theorem ratEqCross (cert : CrossEqCert) (a b : Rat)
    (h : Int.mul a.num (Int.ofNat b.den)=Int.mul b.num (Int.ofNat a.den)) : a=b := by
  have h0 : a.num.natAbs*b.den=b.num.natAbs*a.den :=
    (absMul a.num (Int.ofNat b.den)).symm.trans ((congrArg Int.natAbs h).trans (absMul b.num (Int.ofNat a.den)))
  have e := (cert a.num.natAbs a.den b.num.natAbs b.den 1 1 a.num.natAbs a.den b.num.natAbs b.den
    (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.one_mul _) (Nat.one_mul _) (Nat.one_mul _) (Nat.one_mul _)
    (reducedRealize _ _ a.reduced) (reducedRealize _ _ b.reduced) (denPos a) (denPos b)).mp h0
  have he : Int.mul a.num (Int.ofNat a.den)=Int.mul b.num (Int.ofNat a.den) :=
    (congrArg (fun n : Nat => Int.mul a.num (Int.ofNat n)) e.2).trans h
  exact ratFields (intCancelPos _ _ _ (denPos a) he) e.2

theorem intMulNe {a b : Int} (ha : a≠0) (hb : b≠0) : Int.mul a b≠0 := by
  intro e
  have h : a.natAbs*b.natAbs=0 := (absMul a b).symm.trans (congrArg Int.natAbs e)
  exact Nat.not_lt_zero 0 (Eq.mp (congrArg (fun n : Nat => 0<n) h) (Nat.mul_pos (natAbsPos ha) (natAbsPos hb)))

theorem scaleNZ {b k : Int} {d : Nat} (hb : b≠0) (e : b=Int.mul k (Int.ofNat d)) : k≠0 := by
  intro ek
  exact hb (e.trans ((congrArg (fun w : Int => Int.mul w (Int.ofNat d)) ek).trans (intZeroMul _)))

theorem divEqCross (cert : CrossEqCert) {a b c d : Int} (hb : b≠0) (hd : d≠0)
    (e : Int.mul a d=Int.mul c b) : divSigned a b=divSigned c d := by
  let x := divSigned a b
  let y := divSigned c d
  obtain ⟨g,ga,gb⟩ := divScale a b hb
  obtain ⟨h,hc,hd'⟩ := divScale c d hd
  have gh := intMulNe (scaleNZ hb gb) (scaleNZ hd hd')
  apply ratEqCross cert x y
  apply intMulCancelLeft gh
  calc
    Int.mul (Int.mul g h) (Int.mul x.num (Int.ofNat y.den)) =
      Int.mul (Int.mul g x.num) (Int.mul h (Int.ofNat y.den)) := intMulInterchange _ _ _ _
    _ = Int.mul a d := congrArg₂ Int.mul ga.symm hd'.symm
    _ = Int.mul c b := e
    _ = Int.mul (Int.mul h y.num) (Int.mul g (Int.ofNat x.den)) := congrArg₂ Int.mul hc gb
    _ = Int.mul (Int.mul h g) (Int.mul y.num (Int.ofNat x.den)) := (intMulInterchange _ _ _ _).symm
    _ = Int.mul (Int.mul g h) (Int.mul y.num (Int.ofNat x.den)) := congrArg (fun z : Int => Int.mul z (Int.mul y.num (Int.ofNat x.den))) (intMulComm h g)

theorem scaledCross (u v s t k l : Int) :
    Int.mul (Int.mul u v) (Int.mul (Int.mul k s) (Int.mul l t)) =
      Int.mul (Int.mul (Int.mul k u) (Int.mul l v)) (Int.mul s t) := by
  calc
    _ = Int.mul (Int.mul u v) (Int.mul (Int.mul k l) (Int.mul s t)) :=
      congrArg (Int.mul (Int.mul u v)) (intMulInterchange k s l t)
    _ = Int.mul (Int.mul (Int.mul u v) (Int.mul k l)) (Int.mul s t) := (intMulAssoc _ _ _).symm
    _ = Int.mul (Int.mul (Int.mul k l) (Int.mul u v)) (Int.mul s t) :=
      congrArg (fun z : Int => Int.mul z (Int.mul s t)) (intMulComm _ _)
    _ = _ := congrArg (fun z : Int => Int.mul z (Int.mul s t)) (intMulInterchange _ _ _ _)

theorem zeroNum (d : Int) : divSigned 0 d=rzero := by
  cases d with
  | ofNat n =>
    by_cases hn : n=0
    · exact (congrArg (normSigned 0) hn).trans (normZeroDen 0)
    · exact normZeroNum n hn
  | negSucc n => exact normZeroNum (n+1) (fun e => Nat.noConfusion e)

theorem intMulZeroRaw (a : Int) : Int.mul a 0=0 := Int.mul_zero a

theorem mulZeroLeft (pc : ProductCert) (q : Rat) : rmul pc rzero q=rzero := by
  have h := productNorm pc rzero q
  change rmul pc rzero q=normSigned (Int.mul 0 q.num) (1*q.den) at h
  rw [intZeroMul,Nat.one_mul] at h
  exact h.trans (normZeroNum _ q.den_nz)

theorem mulZeroRight (pc : ProductCert) (q : Rat) : rmul pc q rzero=rzero := by
  have h := productNorm pc q rzero
  change rmul pc q rzero=normSigned (Int.mul q.num 0) (q.den*1) at h
  rw [intMulZeroRaw,Nat.mul_one] at h
  exact h.trans (normZeroNum _ q.den_nz)

theorem divZeroLeft (pc : ProductCert) (q : Rat) : rdiv pc rzero q=rzero := mulZeroLeft pc (rinv q)

theorem ofNatNe {n : Nat} (h : n≠0) : Int.ofNat n≠0 := fun e => h (Int.ofNat.inj e)

theorem mulRaw (pc : ProductCert) (cert : CrossEqCert) (a b c d : Int) :
    rmul pc (divSigned a b) (divSigned c d)=divSigned (Int.mul a c) (Int.mul b d) := by
  by_cases hb : b=0
  · rw [hb,GaussianRat.RatSignedNormalizeBridge.divZero,intZeroMul,GaussianRat.RatSignedNormalizeBridge.divZero]
    exact mulZeroLeft pc _
  · by_cases hd : d=0
    · rw [hd,GaussianRat.RatSignedNormalizeBridge.divZero,intMulZeroRaw,GaussianRat.RatSignedNormalizeBridge.divZero]
      exact mulZeroRight pc _
    · let x := divSigned a b
      let y := divSigned c d
      obtain ⟨g,ga,gb⟩ := divScale a b hb
      obtain ⟨h,hc,hd'⟩ := divScale c d hd
      have e : Int.mul (Int.mul x.num y.num) (Int.mul b d) =
          Int.mul (Int.mul a c) (Int.mul (Int.ofNat x.den) (Int.ofNat y.den)) := by
        exact (congrArg (Int.mul (Int.mul x.num y.num)) (congrArg₂ Int.mul gb hd')).trans ((scaledCross x.num y.num (Int.ofNat x.den) (Int.ofNat y.den) g h).trans (congrArg (fun z : Int => Int.mul z (Int.mul (Int.ofNat x.den) (Int.ofNat y.den))) (congrArg₂ Int.mul ga.symm hc.symm)))
      apply (productNorm pc x y).trans
      exact divEqCross cert (intMulNe (ofNatNe x.den_nz) (ofNatNe y.den_nz)) (intMulNe hb hd) e

theorem divRaw (pc : ProductCert) (cert : CrossEqCert) (a b c d : Int) :
    rdiv pc (divSigned a b) (divSigned c d)=divSigned (Int.mul a d) (Int.mul b c) := by
  by_cases hb : b=0
  · rw [hb,GaussianRat.RatSignedNormalizeBridge.divZero,intZeroMul,GaussianRat.RatSignedNormalizeBridge.divZero]
    exact divZeroLeft pc _
  · by_cases hd : d=0
    · rw [hd,GaussianRat.RatSignedNormalizeBridge.divZero,intMulZeroRaw,zeroNum]
      exact rdivZero pc _
    · by_cases hc : c=0
      · rw [hc,zeroNum,intMulZeroRaw,GaussianRat.RatSignedNormalizeBridge.divZero]
        exact rdivZero pc _
      · let x := divSigned a b
        let y := divSigned c d
        obtain ⟨g,ga,gb⟩ := divScale a b hb
        obtain ⟨h,hc',hd'⟩ := divScale c d hd
        have yn : y.num≠0 := fun e => hc (hc'.trans ((congrArg (Int.mul h) e).trans (Int.mul_zero _)))
        have e : Int.mul (Int.mul x.num (Int.ofNat y.den)) (Int.mul b c) =
            Int.mul (Int.mul a d) (Int.mul (Int.ofNat x.den) y.num) := by
          exact (congrArg (Int.mul (Int.mul x.num (Int.ofNat y.den))) (congrArg₂ Int.mul gb hc')).trans ((scaledCross x.num (Int.ofNat y.den) (Int.ofNat x.den) y.num g h).trans (congrArg (fun z : Int => Int.mul z (Int.mul (Int.ofNat x.den) y.num)) (congrArg₂ Int.mul ga.symm hd'.symm)))
        exact (rdivFormula pc x y).trans (divEqCross cert (intMulNe (ofNatNe x.den_nz) yn) (intMulNe hb hc) e)

theorem cancelMul (pc : ProductCert) (cert : CrossEqCert) {x : Int} (hx : x≠0) (n d : Int) :
    rmul pc (divSigned n x) (divSigned x d)=divSigned n d := by
  apply (mulRaw pc cert n x x d).trans
  by_cases hd : d=0
  · rw [hd,intMulZeroRaw,GaussianRat.RatSignedNormalizeBridge.divZero,GaussianRat.RatSignedNormalizeBridge.divZero]
  · exact divEqCross cert (intMulNe hx hd) hd (intMulAssoc n x d)

theorem cancelDivLeft (pc : ProductCert) (cert : CrossEqCert) {x : Int} (hx : x≠0) (n d : Int) :
    rdiv pc (divSigned n x) (divSigned d x)=divSigned n d := by
  apply (divRaw pc cert n x d x).trans
  by_cases hd : d=0
  · rw [hd,intMulZeroRaw,GaussianRat.RatSignedNormalizeBridge.divZero,GaussianRat.RatSignedNormalizeBridge.divZero]
  · exact divEqCross cert (intMulNe hx hd) hd (intMulAssoc n x d)

theorem cancelDivRight (pc : ProductCert) (cert : CrossEqCert) {x : Int} (hx : x≠0) (n d : Int) :
    rdiv pc (divSigned x n) (divSigned x d)=divSigned d n := by
  apply (divRaw pc cert x n x d).trans
  by_cases hn : n=0
  · rw [hn,intZeroMul,GaussianRat.RatSignedNormalizeBridge.divZero,GaussianRat.RatSignedNormalizeBridge.divZero]
  · exact divEqCross cert (intMulNe hn hx) hn ((congrArg (fun z : Int => Int.mul z n) (intMulComm x d)).trans (intMulAssoc d x n |>.trans (congrArg (Int.mul d) (intMulComm x n))))
end GaussianRat.GRRatSignedFractionSupport
#print axioms GaussianRat.GRRatSignedFractionSupport.ratEqCross
#print axioms GaussianRat.GRRatSignedFractionSupport.divEqCross
#print axioms GaussianRat.GRRatSignedFractionSupport.mulRaw
#print axioms GaussianRat.GRRatSignedFractionSupport.divRaw
#print axioms GaussianRat.GRRatSignedFractionSupport.cancelMul
#print axioms GaussianRat.GRRatSignedFractionSupport.cancelDivLeft
#print axioms GaussianRat.GRRatSignedFractionSupport.cancelDivRight
