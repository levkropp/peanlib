import NAAddRepSupport
import NAAddAux
namespace NormAddPA.RatValuation
open NormAddPA.Compare
open NormAddKernel.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
abbrev addCert : AddCert := NormAddPA.Checked.RatAddCert.arithmetic
theorem valMul (p : Nat) (hp : primeNat p) (a b : Nat) (ha : a≠0) (hb : b≠0) : V p (a*b)=V p a+V p b := NormAddPA.Checked.ValMulBridge.original p a b hp ha hb
theorem subAbsRel (a b : Nat) : a+(Int.subNatNat a b).natAbs=b ∨ b+(Int.subNatNat a b).natAbs=a := by
  cases Nat.le_total a b with
  | inl h =>
    have e : (Int.subNatNat a b).natAbs = b-a := by
      unfold Int.subNatNat
      cases e' : b-a with
      | zero => rw [subZero h]; rfl
      | succ d => rfl
    exact .inl ((congrArg (a+·) e).trans (addSub h))
  | inr h =>
    have e : (Int.subNatNat a b).natAbs = a-b := by
      unfold Int.subNatNat
      rw [subZero h]
      rfl
    exact .inr ((congrArg (b+·) e).trans (addSub h))
theorem absAddRel (x y : Int) : x.natAbs+y.natAbs=(x+y).natAbs ∨ x.natAbs+(x+y).natAbs=y.natAbs ∨ y.natAbs+(x+y).natAbs=x.natAbs := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact .inl rfl
    | negSucc b => exact .inr (subAbsRel a (b+1))
  | negSucc a =>
    cases y with
    | ofNat b => exact .inr ((subAbsRel b (a+1)).elim Or.inr Or.inl)
    | negSucc b =>
      apply Or.inl
      change (a+1)+(b+1)=(a+b+1)+1
      rw [Nat.add_add_add_comm a 1 b 1]
theorem valAddLower (p : Nat) (hp : primeNat p) (x y : Int) (hx : x≠0) (hy : y≠0) (hz : x+y≠0) (k : Nat) (h1 : k≤V p x.natAbs) (h2 : k≤V p y.natAbs) : k≤V p (x+y).natAbs := by
  have v := NormAddPA.Structural.original p x.natAbs y.natAbs (x+y).natAbs k hp (absNonzero hx) (absNonzero hy) (absNonzero hz) h1 h2
  exact (absAddRel x y).elim v.1 (fun h => h.elim v.2.1 v.2.2)
theorem normVal (p : Nat) (hp : primeNat p) (a : Int) (b : Nat) (ha : a≠0) (hb : b≠0) : R p (normSigned a b)=Int.ofNat (V p a.natAbs)-Int.ofNat (V p b) := by
  let z := normSigned a b
  let g := Nat.gcd a.natAbs b
  have hs := normAbsScale a b hb
  have hgz : g≠0 := nonzeroOfPos hs.1
  have hn : z.num.natAbs≠0 := fun e => absNonzero ha (hs.2.1.symm.trans ((congrArg (g*·) e).trans (Nat.mul_zero g)))
  have hn' : V p a.natAbs=V p g+V p z.num.natAbs := (congrArg (V p) hs.2.1).symm.trans (valMul p hp g z.num.natAbs hgz hn)
  have hd' : V p b=V p g+V p z.den := (congrArg (V p) hs.2.2).symm.trans (valMul p hp g z.den hgz z.den_nz)
  change Int.ofNat (V p z.num.natAbs)-Int.ofNat (V p z.den)=Int.ofNat (V p a.natAbs)-Int.ofNat (V p b)
  rw [hn',hd',Nat.add_comm (V p g) (V p z.num.natAbs),Nat.add_comm (V p g) (V p z.den)]
  calc
    Int.ofNat (V p z.num.natAbs)-Int.ofNat (V p z.den) = value (V p z.num.natAbs) (V p z.den) := (as_sub _ _).symm
    _ = value (V p z.num.natAbs+V p g) (V p z.den+V p g) := (cancel_right _ _ _).symm
    _ = _ := as_sub _ _
theorem normZero (d : Nat) (hd : d≠0) : normSigned 0 d=rint 0 := by
  have h := normAbsScale 0 d hd
  have e : (normSigned 0 d).num.natAbs=0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    exact Nat.not_lt_zero _ (h.2.1 ▸ Nat.mul_pos h.1 hp)
  exact ratFields ((absZero _).mp e) (zeroDen _ e)
theorem addNumNonzero (q r : Rat) (h : radd addCert q r≠rint 0) : addNum q r ≠ 0 := by
  intro e
  apply h
  exact (addReducedNorm addCert q r).trans ((congrArg (fun z => normSigned z (addDen q r)) e).trans (normZero _ (addDenNe q r)))
theorem intMulOne (z : Int) : z*1=z := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))
theorem intZeroMulNat (n : Nat) : (0:Int)*Int.ofNat n=0 := congrArg Int.ofNat (Nat.zero_mul n)
theorem intZeroAdd (z : Int) : (0:Int)+z=z := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => change Int.subNatNat 0 (n+1)=Int.negSucc n; unfold Int.subNatNat; rw [Nat.sub_zero]
theorem intAddZero (z : Int) : z+(0:Int)=z := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat (Nat.add_zero n)
  | negSucc n => exact intZeroAdd (Int.negSucc n)
theorem raddZeroLeft (r : Rat) : radd addCert (rint 0) r = r := by
  have g : addG (rint 0) r=1 := coprimeSwap (gcdOne r.den)
  unfold radd
  rw [dif_pos g]
  apply ratFields
  · change (0:Int) * Int.ofNat r.den + r.num * 1=r.num
    rw [intZeroMulNat,intMulOne,intZeroAdd]
  · exact Nat.one_mul _
theorem raddZeroRight (q : Rat) : radd addCert q (rint 0) = q := by
  have g : addG q (rint 0)=1 := gcdOne q.den
  unfold radd
  rw [dif_pos g]
  apply ratFields
  · change q.num * 1 + (0:Int) * Int.ofNat q.den=q.num
    rw [intMulOne,intZeroMulNat,intAddZero]
  · exact Nat.mul_one _
theorem addDenEq (q r : Rat) : addDen q r=q.den*addBD q r := by
  let g := addG q r
  let a := addAD q r
  let b := addBD q r
  have e1 : g*a=q.den := mulQuot (gcdGreatest q.den r.den).1
  have e2 : g*b=r.den := mulQuot (gcdGreatest q.den r.den).2.1
  change a*r.den=q.den*b
  calc
    a*r.den = a*(g*b) := congrArg (a*·) e2.symm
    _ = (a*g)*b := (mulAssoc _ _ _).symm
    _ = (g*a)*b := congrArg (·*b) (Nat.mul_comm a g)
    _ = q.den*b := congrArg (·*b) e1
theorem scaledVal (p : Nat) (hp : primeNat p) (q : Rat) (hq : q≠rint 0) (t : Nat) (ht : t≠0) : Int.ofNat (V p (q.num*Int.ofNat t).natAbs)-Int.ofNat (V p (q.den*t))=R p q := by
  rw [absMul]
  change Int.ofNat (V p (q.num.natAbs*t))-Int.ofNat (V p (q.den*t))=Int.ofNat (V p q.num.natAbs)-Int.ofNat (V p q.den)
  rw [valMul p hp _ _ (numeratorNonzero q hq) ht,valMul p hp _ _ q.den_nz ht]
  calc
    Int.ofNat (V p q.num.natAbs+V p t)-Int.ofNat (V p q.den+V p t) = value (V p q.num.natAbs+V p t) (V p q.den+V p t) := (as_sub _ _).symm
    _ = value (V p q.num.natAbs) (V p q.den) := cancel_right _ _ _
    _ = _ := as_sub _ _
theorem addLeCancel (a b d : Nat) : a+d≤b+d ↔ a≤b := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    exact ⟨fun h => ih.mp (Nat.le_of_succ_le_succ h),fun h => Nat.succ_le_succ (ih.mpr h)⟩
theorem diffLeSame (a b d : Nat) : Int.ofNat a-Int.ofNat d ≤ Int.ofNat b-Int.ofNat d ↔ a≤b := by
  rw [natSub,natSub]
  refine (NormAddKernel.Analysis.Difference.le _ _ _ _).trans ?_
  rw [Nat.add_comm d b]
  exact addLeCancel a b d
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.addCert
#print axioms NormAddPA.RatValuation.valAddLower
#print axioms NormAddPA.RatValuation.normVal
#print axioms NormAddPA.RatValuation.raddZeroLeft
#print axioms NormAddPA.RatValuation.raddZeroRight
#print axioms NormAddPA.RatValuation.scaledVal
#print axioms NormAddPA.RatValuation.diffLeSame
