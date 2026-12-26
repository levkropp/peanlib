import NARatValSupport
open NormAddPA.Compare NormAddPA.RatValuation
namespace NormAddPA.RatValuation
abbrev dvdR (a b : Nat) : Prop := ∃ q : Nat, a*q=b
abbrev coprimeR (a b : Nat) : Prop := ∀ d : Nat, dvdR d a → dvdR d b → d=1

theorem reducedRealize (a b : Nat) (h : Nat.Coprime a b) : coprimeR a b := by
  intro d da db
  have e := (gcdGreatest a b).2.2 d ((dvdIff _ _).mp da) ((dvdIff _ _).mp db)
  have hg : Nat.gcd a b = 1 := h
  rw [hg] at e
  exact dvdEqual e ⟨d,(Nat.one_mul _).symm⟩

theorem ratFields {a b : Rat} (hn : a.num=b.num) (hd : a.den=b.den) : a=b := by
  cases a using Rat.rec with
  | mk' n d h c =>
    cases b using Rat.rec with
    | mk' m e h' c' =>
      change n=m at hn; change d=e at hd
      cases hn; cases hd
      rfl

theorem absNeg (a : Int) : (Int.neg a).natAbs = a.natAbs := by
  cases a with
  | ofNat a => exact Int.natAbs_negOfNat a
  | negSucc a => rfl

theorem natAbsZero {z : Int} (h : z.natAbs = 0) : z=0 := (absZero z).mp h

theorem coprimeSwap {a b : Nat} (h : Nat.Coprime a b) : Nat.Coprime b a :=
  let hg := gcdGreatest b a
  reducedRealize a b h _ ((dvdIff _ _).mpr hg.2.1) ((dvdIff _ _).mpr hg.1)

theorem intZeroNotLt : ¬ (0 : Int) < 0 := by decide

theorem negNumNeZero {a : Int} (h : a < 0) : a ≠ 0 :=
  fun e => intZeroNotLt (e ▸ h)

theorem posNumNeZero {a : Int} (h : 0 < a) : a ≠ 0 :=
  fun e => intZeroNotLt (e ▸ h)

def rinv (a : Rat) : Rat :=
  if h : a.num < 0 then
    ⟨Int.neg (Int.ofNat a.den),a.num.natAbs,fun e => negNumNeZero h (natAbsZero e),
      Eq.mpr (congrArg (fun v => Nat.Coprime v a.num.natAbs) (absNeg (Int.ofNat a.den))) (coprimeSwap a.reduced)⟩
  else if h : 0 < a.num then
    ⟨Int.ofNat a.den,a.num.natAbs,fun e => posNumNeZero h (natAbsZero e),coprimeSwap a.reduced⟩
  else a

theorem intNatNotNeg (a : Nat) : ¬ Int.ofNat a < (0 : Int) := by
  intro h
  change Int.NonNeg (Int.negSucc a) at h
  cases h

theorem intNatPos (a : Nat) : (0 : Int) < Int.ofNat (a+1) := by
  change Int.NonNeg (Int.subNatNat (a+1) 1)
  unfold Int.subNatNat
  have h : 1 - (a+1) = 0 := subZero (Nat.succ_le_succ (Nat.zero_le a))
  rw [h]
  exact Int.NonNeg.mk _

theorem intNegative (a : Nat) : Int.negSucc a < (0 : Int) := by
  cases a with
  | zero => exact Int.NonNeg.mk 0
  | succ a =>
    change Int.NonNeg (Int.ofNat (0+(a+1)))
    exact Int.NonNeg.mk _


theorem zeroDen (q : Rat) (e : q.num.natAbs=0) : q.den=1 := by
  have c := reducedRealize _ _ q.reduced
  exact c q.den ⟨0, (Nat.mul_zero _).trans e.symm⟩ ⟨1,Nat.mul_one _⟩
theorem natSub (a b : Nat) : Int.ofNat a - Int.ofNat b = Int.subNatNat a b := by
  cases b with
  | zero =>
    change Int.ofNat (a+0) = Int.subNatNat a 0
    unfold Int.subNatNat
    rw [Nat.zero_sub,Nat.sub_zero,Nat.add_zero]
  | succ b => rfl
theorem negSubNatNat (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => unfold Int.subNatNat; rw [Nat.sub_zero,Nat.zero_sub]; rfl
  | succ a ih =>
    cases b with
    | zero => unfold Int.subNatNat; rw [Nat.zero_sub,Nat.sub_zero]; rfl
    | succ b =>
      unfold Int.subNatNat
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact ih b
theorem negSubSwap (a b : Nat) : -(Int.ofNat a - Int.ofNat b) = Int.ofNat b - Int.ofNat a := by
  rw [natSub,natSub]
  exact negSubNatNat a b
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.rinv
#print axioms NormAddPA.RatValuation.zeroDen
#print axioms NormAddPA.RatValuation.negSubSwap
