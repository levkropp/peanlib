import Mathlib.Data.NNRat.Lemmas
import GRGraphSupport
import Lean.Util.CollectAxioms

namespace GaussianRat.RatCoreBridge
open GaussianRat.Compare

abbrev dvdR (a b : Nat) : Prop := ∃ q : Nat, a*q=b
abbrev coprimeR (a b : Nat) : Prop := ∀ d : Nat, dvdR d a → dvdR d b → d=1

theorem gcdOne (a : Nat) : Nat.Coprime a 1 :=
  dvdEqual (gcdGreatest a 1).2.1 ⟨Nat.gcd a 1,(Nat.one_mul _).symm⟩

theorem reducedRealize (a b : Nat) (h : Nat.Coprime a b) : coprimeR a b := by
  intro d da db
  have e := (gcdGreatest a b).2.2 d ((dvdIff _ _).mp da) ((dvdIff _ _).mp db)
  have hg : Nat.gcd a b = 1 := h
  rw [hg] at e
  exact dvdEqual e ⟨d,(Nat.one_mul _).symm⟩

def rint (z : Int) : Rat := ⟨z,1,fun e => Nat.noConfusion e,gcdOne z.natAbs⟩
def rnat (n : Nat) : Rat := rint (Int.ofNat n)
abbrev rzero : Rat := rint 0
abbrev rone : Rat := rint 1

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

def rneg (a : Rat) : Rat :=
  ⟨Int.neg a.num,a.den,a.den_nz,Eq.mpr (congrArg (fun v => Nat.Coprime v a.den) (absNeg a.num)) a.reduced⟩

abbrev rle (a b : Rat) : Prop := b.blt a = false
abbrev rlt (a b : Rat) : Prop := a.blt b = true

theorem denPos (a : Rat) : 0 < a.den := Nat.pos_of_ne_zero a.den_nz

theorem natAbsZero {z : Int} (h : z.natAbs = 0) : z=0 := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat h
  | negSucc n => exact False.elim (Nat.noConfusion h)

theorem natAbsPos {z : Int} (h : z ≠ 0) : 0 < z.natAbs :=
  Nat.pos_of_ne_zero (fun e => h (natAbsZero e))

def NNQ := {q : Rat // rle rzero q}
def nnnum (a : NNQ) : Nat := a.val.num.natAbs
def nnden (a : NNQ) : Nat := a.val.den
theorem nnNumInt (a : NNQ) : Int.ofNat (nnnum a) = a.val.num := by
  have h : rle rzero a.val := a.2
  cases e : a.val.num with
  | ofNat n => exact congrArg Int.ofNat (congrArg Int.natAbs e)
  | negSucc n =>
    have bad : a.val.blt rzero = true := by
      change (if a.val.num < 0 && 0 ≤ rzero.num then true else if a.val.num = 0 then decide (0 < rzero.num) else if 0 < a.val.num && rzero.num ≤ 0 then false else decide (a.val.num * (Int.ofNat rzero.den) < rzero.num * (Int.ofNat a.val.den))) = true
      rw [e]; cases n <;> rfl
    exact False.elim (Bool.noConfusion (h.symm.trans bad))

def nnzero : NNQ := ⟨rzero,rfl⟩
def nnone : NNQ := ⟨rone,rfl⟩

theorem nnFields {a b : NNQ} (hn : nnnum a=nnnum b) (hd : nnden a=nnden b) : a=b :=
  Subtype.ext (ratFields ((nnNumInt a).symm.trans ((congrArg Int.ofNat hn).trans (nnNumInt b))) hd)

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

theorem invDenRel (a : Rat) :
    (a.num.natAbs=0 → (rinv a).den=a.den) ∧
    (a.num.natAbs≠0 → (rinv a).den=a.num.natAbs) := by
  unfold rinv
  split
  · rename_i h
    exact ⟨fun e => False.elim (negNumNeZero h (natAbsZero e)),fun _ => rfl⟩
  · rename_i hn
    split
    · rename_i h
      exact ⟨fun e => False.elim (posNumNeZero h (natAbsZero e)),fun _ => rfl⟩
    · rename_i hp
      refine ⟨fun _ => rfl,fun e => False.elim ?_⟩
      cases hn' : a.num with
      | ofNat n =>
        cases n with
        | zero => exact e (congrArg Int.natAbs hn')
        | succ n => exact hp (Eq.mpr (congrArg (fun z : Int => 0<z) hn') (intNatPos n))
      | negSucc n =>
        exact hn (Eq.mpr (congrArg (fun z : Int => z<0) hn') (intNegative n))

def nnNat (a : Nat) : NNQ := ⟨rnat a, by
  change (rnat a).blt rzero = false
  unfold Rat.blt
  change (if (decide (Int.ofNat a < 0) && decide ((0 : Int) ≤ 0)) = true then true else if Int.ofNat a = 0 then decide ((0 : Int) < 0) else if (decide (0 < Int.ofNat a) && decide ((0 : Int) ≤ 0)) = true then false else decide (Int.ofNat a * (1 : Int) < 0 * (1 : Int))) = false
  have hn : ¬ (Int.ofNat a < 0) := intNatNotNeg a
  rw [decide_eq_false hn]
  cases a with
  | zero => rfl
  | succ a =>
    have h : (0 : Int) < Int.ofNat (a+1) := intNatPos a
    rw [decide_eq_true h]
    rfl⟩

theorem nnAbsEq (a : NNQ) : nnnum a = a.val.num.natAbs := rfl

theorem absEqZero {a : Int} : a.natAbs = 0 ↔ a=0 :=
  ⟨natAbsZero,fun e => congrArg Int.natAbs e⟩
theorem zeroOfAbsDen {a : Rat} (hn : a.num.natAbs=0) (hd : a.den=1) : a=rzero :=
  ratFields (natAbsZero hn) hd
theorem nnZeroOfAbsDen {a : NNQ} (hn : nnnum a=0) (hd : nnden a=1) : a=nnzero :=
  nnFields hn hd

end GaussianRat.RatCoreBridge


#print axioms GaussianRat.RatCoreBridge.rint
#print axioms GaussianRat.RatCoreBridge.rnat
#print axioms GaussianRat.RatCoreBridge.NNQ
#print axioms GaussianRat.RatCoreBridge.nnnum
#print axioms GaussianRat.RatCoreBridge.nnden
#print axioms GaussianRat.RatCoreBridge.ratFields
#print axioms GaussianRat.RatCoreBridge.nnFields
#print axioms GaussianRat.RatCoreBridge.nnNumInt
#print axioms GaussianRat.RatCoreBridge.nnNat
#print axioms GaussianRat.RatCoreBridge.nnzero
#print axioms GaussianRat.RatCoreBridge.nnone
#print axioms GaussianRat.RatCoreBridge.reducedRealize
