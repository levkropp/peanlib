import PowerView
import Mathlib.Data.Nat.Log
import Lean.Elab.Command
namespace Peanlib.LogGoHost
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev FloorSpec (b n q e : Nat) := ∀ x y : Nat, PowPA b e x → PowPA b e.succ y → NPair (nQuot n x q) (NPair (NLe x n) (NLt n y))
abbrev CeilSpec (b n q e : Nat) := ∀ x y : Nat, PowPA b e x → PowPA b e.succ y → NPair (nQuot y n q) (NPair (NLt x n) (NLe n y))
abbrev Row (ba bs qa qs ea es i b q e : Nat) := NPair (Cell ba bs i b) (NPair (Cell qa qs i q) (Cell ea es i e))
abbrev Total (k ba bs qa qs ea es : Nat) := ∀ i, NLe i k → NEx fun b => NEx fun q => NEx fun e => Row ba bs qa qs ea es i b q e
abbrev Range (n b k : Nat) := ∀ y, PowPA b k y → NLt n y
abbrev FloorFields (n cb cq ce b q e : Nat) := NPair (cb=b*b) (NPair
  (NLt n b → NPair (q=n) (e=0))
  (NLe b n → NPair (NLt cq b → NPair (q=cq) (e=2*ce)) (NLe b cq → NPair (nQuot cq b q) (e=(2*ce).succ))))
abbrev CeilFields (n cb cq ce b q e : Nat) := NPair (cb=b*b) (NPair
  (NLe n b → NPair (nQuot b n q) (e=0))
  (NLt b n → NPair (NLt cq b → NPair (q=cq) (e=(2*ce).succ)) (NLe b cq → NPair (nQuot cq b q) (e=2*ce))))
abbrev Transition (fields : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop) (n k ba bs qa qs ea es : Nat) :=
  ∀ i cb cq ce b q e, NLt i k → Row ba bs qa qs ea es i cb cq ce → Row ba bs qa qs ea es i.succ b q e → fields n cb cq ce b q e
abbrev FloorTrace := ∀ n k ba bs qa qs ea es : Nat, NLt 0 n → Total k ba bs qa qs ea es → Transition FloorFields n k ba bs qa qs ea es →
  ∀ i, NLe i k → ∀ b q e, Row ba bs qa qs ea es i b q e → NLt 1 b → Range n b i → FloorSpec b n q e
abbrev CeilTrace := ∀ n k ba bs qa qs ea es : Nat, NLt 1 n → Total k ba bs qa qs ea es → Transition CeilFields n k ba bs qa qs ea es →
  ∀ i, NLe i k → ∀ b q e, Row ba bs qa qs ea es i b q e → NLt 1 b → Range n b i → CeilSpec b n q e
abbrev Bundle := NPair AppendLaw (NPair FloorTrace CeilTrace)

def squareIter (b : Nat) : Nat → Nat
  | 0 => b
  | i+1 => squareIter b i * squareIter b i
def rowBase (b k i : Nat) : Nat := squareIter b (k-i)
theorem subStep {i k : Nat} (h : i<k) : k-i=(k-i.succ).succ := by
  induction i generalizing k with
  | zero => cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ i ih => cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rw [Nat.succ_sub_succ,Nat.succ_sub_succ]; exact ih (Nat.lt_of_succ_lt_succ h)
theorem rowSquare (b k i : Nat) (h : i<k) : rowBase b k i = rowBase b k i.succ * rowBase b k i.succ := by
  unfold rowBase
  rw [subStep h]
  rfl
theorem lastBase (b k : Nat) : rowBase b k k = b := by unfold rowBase; rw [Nat.sub_self]; rfl

theorem rowAt {ba bs qa qs ea es k : Nat} {bf qf ef : Nat → Nat} (bt : Table ba bs k.succ bf) (qt : Table qa qs k.succ qf) (et : Table ea es k.succ ef) (i : Nat) (hi : i≤k) : Row ba bs qa qs ea es i (bf i) (qf i) (ef i) := by
  have live := (nLtIff i k.succ).mpr (Nat.lt_succ_of_le hi)
  exact fun deny => deny (bt i live) (fun deny' => deny' (qt i live) (et i live))
theorem rowTotal {ba bs qa qs ea es k : Nat} {bf qf ef : Nat → Nat} (bt : Table ba bs k.succ bf) (qt : Table qa qs k.succ qf) (et : Table ea es k.succ ef) : Total k ba bs qa qs ea es := by
  intro i hi deny
  exact deny (bf i) (fun nq => nq (qf i) (fun ne => ne (ef i) (rowAt bt qt et i ((nLeIff _ _).mp hi))))
theorem rowUnique {ba bs qa qs ea es k : Nat} {bf qf ef : Nat → Nat} (bt : Table ba bs k.succ bf) (qt : Table qa qs k.succ qf) (et : Table ea es k.succ ef) {i b q e : Nat} (hi : i≤k) (r : Row ba bs qa qs ea es i b q e) : b=bf i ∧ q=qf i ∧ e=ef i := by
  have live := (nLtIff i k.succ).mpr (Nat.lt_succ_of_le hi)
  apply Decidable.byContradiction; intro deny
  apply r; intro hb rest; apply rest; intro hq he
  exact deny ⟨cellUnique hb (bt i live),cellUnique hq (qt i live),cellUnique he (et i live)⟩

theorem powRealize {a n z:Nat} (h:PowPA a n z) : z=Nat.pow a n := by
  apply Decidable.byContradiction; intro deny
  apply h; intro c cs; apply cs; intro d data; apply data; intro first rest; apply rest; intro next finish
  have row : ∀ i:Nat,i≤n→Cell c d i (Nat.pow a i) := by
    intro i; induction i with
    | zero=>intro _; exact first
    | succ i ih=>intro h; have live:i<n:=h; exact next i _ ((nLtIff _ _).mpr live) (ih (Nat.le_of_lt live))
  exact deny (cellUnique finish (row n (Nat.le_refl _)))
theorem rangeNative {n b k : Nat} (h : n < Nat.pow b k) : Range n b k := by
  intro y py; have e := powRealize py; exact (nLtIff _ _).mpr (e.symm ▸ h)

-- Only one structural unfolding of the actual stock native recursors is used.
-- The arithmetic invariant is entirely in the separately checked PA proof.
theorem floorFields (n b i : Nat) : FloorFields n (b*b) (Nat.log.go n (b*b) i).1 (Nat.log.go n (b*b) i).2 b (Nat.log.go n b i.succ).1 (Nat.log.go n b i.succ).2 := by
  intro deny; apply deny rfl; intro branches; apply branches
  · intro short
    have eq : Nat.log.go n b i.succ = (n,0) := (Nat.log.go.eq_2 n b i).trans (if_pos ((nLtIff _ _).mp short))
    intro bad
    exact bad (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · intro active; intro cases; apply cases
    · intro less
      have eq : Nat.log.go n b i.succ = ((Nat.log.go n (b*b) i).1, 2*(Nat.log.go n (b*b) i).2) := by
        rw [Nat.log.go.eq_2, if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp active))]
        cases h : Nat.log.go n (b*b) i with
        | mk q e =>
          have hlt := (nLtIff _ _).mp less
          rw [h] at hlt
          exact if_pos hlt
      intro bad
      have eqQ := congrArg (fun p : Nat × Nat => p.1) eq
      have eqE := congrArg (fun p : Nat × Nat => p.2) eq
      exact bad eqQ eqE
    · intro ge
      have eq : Nat.log.go n b i.succ = ((Nat.log.go n (b*b) i).1 / b, (2*(Nat.log.go n (b*b) i).2).succ) := by
        rw [Nat.log.go.eq_2, if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp active))]
        cases h : Nat.log.go n (b*b) i with
        | mk q e =>
          have hge := (nLeIff _ _).mp ge
          rw [h] at hge
          exact if_neg (Nat.not_lt_of_ge hge)
      intro bad; exact bad ((ndivIff _ _ _).mpr (congrArg Prod.fst eq)) (congrArg Prod.snd eq)

theorem ceilFields (n b i : Nat) : CeilFields n (b*b) (Nat.clog.go n (b*b) i).1 (Nat.clog.go n (b*b) i).2 b (Nat.clog.go n b i.succ).1 (Nat.clog.go n b i.succ).2 := by
  intro deny; apply deny rfl; intro branches; apply branches
  · intro short
    have eq : Nat.clog.go n b i.succ = (b/n,0) := (Nat.clog.go.eq_2 n b i).trans (if_pos ((nLeIff _ _).mp short))
    intro bad; exact bad ((ndivIff _ _ _).mpr (congrArg Prod.fst eq)) (congrArg Prod.snd eq)
  · intro active; intro cases; apply cases
    · intro less
      have eq : Nat.clog.go n b i.succ = ((Nat.clog.go n (b*b) i).1, (2*(Nat.clog.go n (b*b) i).2).succ) := by
        rw [Nat.clog.go.eq_2, if_neg (Nat.not_le_of_gt ((nLtIff _ _).mp active))]
        cases h : Nat.clog.go n (b*b) i with
        | mk q e =>
          have hlt := (nLtIff _ _).mp less
          rw [h] at hlt
          exact if_pos hlt
      intro bad
      have eqQ := congrArg (fun p : Nat × Nat => p.1) eq
      have eqE := congrArg (fun p : Nat × Nat => p.2) eq
      exact bad eqQ eqE
    · intro ge
      have eq : Nat.clog.go n b i.succ = ((Nat.clog.go n (b*b) i).1 / b, 2*(Nat.clog.go n (b*b) i).2) := by
        rw [Nat.clog.go.eq_2, if_neg (Nat.not_le_of_gt ((nLtIff _ _).mp active))]
        cases h : Nat.clog.go n (b*b) i with
        | mk q e =>
          have hge := (nLeIff _ _).mp ge
          rw [h] at hge
          exact if_neg (Nat.not_lt_of_ge hge)
      intro bad; exact bad ((ndivIff _ _ _).mpr (congrArg Prod.fst eq)) (congrArg Prod.snd eq)

end Peanlib.LogGoHost
#print axioms Peanlib.LogGoHost.rowSquare
#print axioms Peanlib.LogGoHost.floorFields
#print axioms Peanlib.LogGoHost.ceilFields
#print axioms Peanlib.LogGoHost.rowUnique
