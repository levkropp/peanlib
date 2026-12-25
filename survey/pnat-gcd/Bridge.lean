import Mathlib.Data.PNat.Prime
import GraphHost
import Lean.Util.CollectAxioms

/- Full-domain interpretation of the positive-natural subtype, and the
   ordinary natural-number relations encoded by the PA graph formulas.
   All uses of divisibility, greatest/least common divisor and coprimality
   below are representation witnesses. Source theorem proofs are not used. -/
namespace Peanlib.PNatGcdBridge

abbrev ndvd (a b : Nat) : Prop := ∃ q : Nat, a * q = b
abbrev grel (a b g : Nat) : Prop := ndvd g a ∧ ndvd g b ∧ ∀ d : Nat, ndvd d a → ndvd d b → ndvd d g
abbrev lrel (a b l : Nat) : Prop := ndvd a l ∧ ndvd b l ∧ ∀ d : Nat, ndvd a d → ndvd b d → ndvd l d
abbrev crel (a b : Nat) : Prop := ∀ d : Nat, ndvd d a → ndvd d b → d = 1

theorem eta (a : PNat) : ∃ n : Nat, a = Nat.succPNat n := by
  cases a with
  | mk n h =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n => exact ⟨n,rfl⟩

def pmul (a b : PNat) : PNat := ⟨(a : Nat) * (b : Nat), Nat.mul_pos a.2 b.2⟩
def pdvd (a b : PNat) : Prop := ∃ q : PNat, b = pmul a q

theorem toNDvd {a b : PNat} (h : pdvd a b) : ndvd a.val b.val :=
  let ⟨q,hq⟩ := h; ⟨q.val,(congrArg PNat.val hq).symm⟩

theorem fromNDvd {a b : PNat} (h : ndvd a.val b.val) : pdvd a b := by
  obtain ⟨q,hq⟩ := h
  cases q with
  | zero =>
    have hb := b.2
    have e : 0 = b.val := (Nat.mul_zero a.val).symm.trans hq
    exact False.elim (Nat.not_lt_zero _ (Eq.mpr (congrArg (fun z : Nat => 0 < z) e) hb))
  | succ q => exact ⟨Nat.succPNat q,Subtype.ext hq.symm⟩

theorem naturalPosOfDvd {a b : Nat} (h : ndvd a b) (hb : 0 < b) : 0 < a := by
  cases a with
  | zero =>
    obtain ⟨q,hq⟩ := h
    have e : 0 = b := (Nat.zero_mul q).symm.trans hq
    exact False.elim (Nat.not_lt_zero _ (Eq.mpr (congrArg (fun z : Nat => 0 < z) e) hb))
  | succ n => exact Nat.succ_pos n

open Peanlib.Compare in
theorem gcdRealize (a b : Nat) : grel a b (Nat.gcd a b) :=
  let h := gcdGreatest a b
  ⟨(dvdIff _ _).mpr h.1, (dvdIff _ _).mpr h.2.1,
   fun d x y => (dvdIff _ _).mpr (h.2.2 d ((dvdIff _ _).mp x) ((dvdIff _ _).mp y))⟩

open Peanlib.Compare in
theorem lcmRealize (a b : Nat) : lrel a b (Nat.lcm a b) :=
  let h := lcmLeast a b
  ⟨(dvdIff _ _).mpr h.1, (dvdIff _ _).mpr h.2.1,
   fun d x y => (dvdIff _ _).mpr (h.2.2 d ((dvdIff _ _).mp x) ((dvdIff _ _).mp y))⟩

theorem flipG {a b g : Nat} (h : grel a b g) : grel b a g :=
  ⟨h.2.1,h.1,fun d x y => h.2.2 d y x⟩

def pgcd (a b : PNat) : PNat :=
  ⟨Nat.gcd a.val b.val,naturalPosOfDvd (gcdRealize a.val b.val).1 a.2⟩

def plcm (a b : PNat) : PNat :=
  ⟨Nat.lcm a.val b.val, naturalPosOfDvd
    ⟨Nat.gcd a.val b.val,(Nat.mul_comm _ _).trans (Peanlib.Compare.lcmIdentity a.val b.val)⟩
    (Nat.mul_pos a.2 b.2)⟩

def pco (a b : PNat) : Prop := pgcd a b = Nat.succPNat 0

theorem greal (a b : PNat) : grel a.val b.val (pgcd a b).val := gcdRealize a.val b.val

theorem lreal (a b : PNat) : lrel a.val b.val (plcm a b).val := lcmRealize a.val b.val

open Peanlib.Compare in
theorem creal (a b : PNat) : crel a.val b.val ↔ pco a b := by
  constructor
  · intro h
    exact Subtype.ext (h _ (greal a b).1 (greal a b).2.1)
  · intro h d da db
    have t := (greal a b).2.2 d da db
    have hg : (pgcd a b).val = 1 := congrArg PNat.val h
    rw [hg] at t
    exact dvdEqual ((dvdIff _ _).mp t) ⟨d,(Nat.one_mul _).symm⟩

theorem flipC {a b : Nat} (h : crel a b) : crel b a := fun d x y => h d y x

end Peanlib.PNatGcdBridge

open Lean in
run_cmd do
  let env ← getEnv
  for (n, d) in env.constants.map₂.toList do
    if (Name.isPrefixOf `Peanlib.PNatGcdBridge n) && d.isTheorem then
      let deps ← collectAxioms n
      unless deps.isEmpty do throwError "unexpected representation axioms in {n} = {deps}"