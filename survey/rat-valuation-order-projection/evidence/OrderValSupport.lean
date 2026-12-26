import MulSupport
import DvdValSupport
namespace Peanlib.RatValuation
open Peanlib.Compare
open Peanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem mulDvdScale (g a b : Nat) (h : a ∣ b) : g*a ∣ g*b := by
  obtain ⟨q,e⟩ := h
  exact ⟨q,(congrArg (g * ·) e).trans (mulAssoc _ _ _).symm⟩

theorem gcdQuotCoprime (n d : Nat) (hd : d≠0) :
    Nat.Coprime (n / Nat.gcd n d) (d / Nat.gcd n d) := by
  let g := Nat.gcd n d
  let a := n/g
  let b := d/g
  let c := Nat.gcd a b
  have hg : 0<g := gcdPos n d hd
  have h1 : g*a=n := mulQuot (gcdGreatest n d).1
  have h2 : g*b=d := mulQuot (gcdGreatest n d).2.1
  have v1 : g*c ∣ n := h1 ▸ mulDvdScale g c a (gcdGreatest a b).1
  have v2 : g*c ∣ d := h2 ▸ mulDvdScale g c b (gcdGreatest a b).2.1
  have h3 : g*c ∣ g := (gcdGreatest n d).2.2 (g*c) v1 v2
  have h4 : c ∣ 1 := cancelDvd hg (Eq.mpr (congrArg (fun z => g*c ∣ z) (Nat.mul_one g)) h3)
  exact dvdEqual h4 ⟨c,(Nat.one_mul _).symm⟩

def normSigned (z : Int) (d : Nat) : Rat :=
  if hd : d=0 then rint 0
  else if hg : Nat.gcd z.natAbs d=1 then ⟨z,d,hd,hg⟩
  else
    let g := Nat.gcd z.natAbs d
    ⟨zquot z g,d/g,
      fun e => Nat.not_lt_zero _ (e ▸ quotPos _ _ (gcdGreatest z.natAbs d).2.1 hd),
      Eq.mpr (congrArg (fun t => Nat.Coprime t (d/g))
        (zquotAbs z g (gcdPos z.natAbs d hd) (gcdGreatest z.natAbs d).1))
        (gcdQuotCoprime z.natAbs d hd)⟩

def divSigned (a b : Int) : Rat :=
  Rat.divInt.match_3 (fun _ _ => Rat) a b
    (fun n d => inline (normSigned n d))
    (fun n d => normSigned (Int.neg n) d.succ)

theorem normAbsScale (z : Int) (d : Nat) (hd : d≠0) :
  let g := Nat.gcd z.natAbs d
  0<g ∧ g*(normSigned z d).num.natAbs=z.natAbs ∧ g*(normSigned z d).den=d := by
  dsimp only
  refine ⟨gcdPos z.natAbs d hd,?_⟩
  unfold normSigned
  rw [dif_neg hd]
  split
  · rename_i hg
    change Nat.gcd z.natAbs d*z.natAbs=z.natAbs ∧ Nat.gcd z.natAbs d*d=d
    rw [hg]
    exact ⟨Nat.one_mul _,Nat.one_mul _⟩
  · change Nat.gcd z.natAbs d * (zquot z (Nat.gcd z.natAbs d)).natAbs=z.natAbs ∧ Nat.gcd z.natAbs d*(d/Nat.gcd z.natAbs d)=d
    rw [zquotAbs z _ (gcdPos z.natAbs d hd) (gcdGreatest z.natAbs d).1]
    exact ⟨mulQuot (gcdGreatest z.natAbs d).1,mulQuot (gcdGreatest z.natAbs d).2.1⟩
theorem divAbsScale (a b : Int) (hb : b≠0) :
    let g := Nat.gcd a.natAbs b.natAbs
    0<g ∧ g*(divSigned a b).num.natAbs=a.natAbs ∧ g*(divSigned a b).den=b.natAbs := by
  cases b with
  | ofNat d => exact normAbsScale a d (fun e => hb (congrArg Int.ofNat e))
  | negSucc d =>
    have h := normAbsScale (Int.neg a) d.succ (fun e => Nat.noConfusion e)
    dsimp only at h ⊢
    rw [absNeg] at h
    exact h
theorem signedNonneg : ∀ a b : Nat, (value a b).NonNeg ↔ b ≤ a := by
  intro a
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk 0⟩
    | succ b =>
      rw [neg]
      exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  | succ a ih =>
    intro b
    cases b with
    | zero => rw [pos]; exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk _⟩
    | succ b =>
      rw [cancel]
      exact (ih b).trans Nat.succ_le_succ_iff.symm
theorem signedLe (a b c d : Nat) : value a b ≤ value c d ↔ a+d ≤ b+c := by
  change (value c d + -value a b).NonNeg ↔ _
  rw [← Peanis.Analysis.Difference.flip,← Peanis.Analysis.Difference.add,Nat.add_comm d a,Nat.add_comm c b]
  exact signedNonneg _ _
theorem divVal (p : Nat) (hp : primeNat p) (a b : Int) (ha : a≠0) (hb : b≠0) : R p (divSigned a b)=Int.ofNat (V p a.natAbs)-Int.ofNat (V p b.natAbs) := by
  let z := divSigned a b
  let g := Nat.gcd a.natAbs b.natAbs
  have hs := divAbsScale a b hb
  have hgz : g≠0 := nonzeroOfPos hs.1
  have hn : z.num.natAbs≠0 := fun e => absNonzero ha (hs.2.1.symm.trans ((congrArg (g*·) e).trans (Nat.mul_zero g)))
  have hn' : V p a.natAbs=V p g+V p z.num.natAbs := (congrArg (V p) hs.2.1).symm.trans (Peanlib.Structural.original p g z.num.natAbs hp hgz hn)
  have hd' : V p b.natAbs=V p g+V p z.den := (congrArg (V p) hs.2.2).symm.trans (Peanlib.Structural.original p g z.den hp hgz z.den_nz)
  change Int.ofNat (V p z.num.natAbs)-Int.ofNat (V p z.den)=Int.ofNat (V p a.natAbs)-Int.ofNat (V p b.natAbs)
  rw [hn',hd',Nat.add_comm (V p g) (V p z.num.natAbs),Nat.add_comm (V p g) (V p z.den)]
  calc
    Int.ofNat (V p z.num.natAbs)-Int.ofNat (V p z.den) = value (V p z.num.natAbs) (V p z.den) := (as_sub _ _).symm
    _ = value (V p z.num.natAbs+V p g) (V p z.den+V p g) := (cancel_right _ _ _).symm
    _ = _ := as_sub _ _
theorem valDvd (p n : Nat) (a : Int) (hp : primeNat p) (ha : a≠0) : Int.pow (Int.ofNat p) n ∣ a ↔ n ≤ V p a.natAbs := by
  refine (dvdPowAbs p n a).trans ?_
  have h := Peanlib.Checked.ValDvdBridge.original p n a.natAbs hp
  exact h.trans ⟨fun e => e.elim (fun z => False.elim (absNonzero ha z)) id,Or.inr⟩
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.divSigned
#print axioms Peanlib.RatValuation.divAbsScale
#print axioms Peanlib.RatValuation.signedLe
#print axioms Peanlib.RatValuation.divVal
#print axioms Peanlib.RatValuation.valDvd
