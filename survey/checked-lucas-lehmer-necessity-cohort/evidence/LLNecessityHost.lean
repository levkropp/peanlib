import LLSuffHost
import Lean.Util.CollectAxioms
namespace Peanlib.LLNecessityHost
open Peanlib.ScopeListSum Peanlib.LLSuffHost

abbrev NecessityLaw := ∀ k e N m d z : Nat, NLt 0 k → LLPower k e → LLPower (k+2) N → m+1=N → LLSub m 2 d → PrimePA m → LTrace m d k z → z=0
abbrev RawTarget := ∀ p : Nat, 3≤p → CleanPrime (llQ p) → cleanLLTest p

theorem primePAOfClean (p : Nat) (hp : 1<p) (h : CleanPrime p) : PrimePA p := by
  intro no
  apply no ((nLtIff _ _).mpr hp)
  intro d hd hn
  apply Decidable.byContradiction
  intro bad
  apply hd
  intro q dq
  cases h.isUnit_or_isUnit (a:=d) (b:=q) dq.symm with
  | inl ud => exact hn ((cleanUnitOne d).mp ud)
  | inr uq =>
    have eq : q=1 := (cleanUnitOne q).mp uq
    exact bad ((Nat.mul_one d).symm.trans (eq ▸ dq))

theorem necessityConditional (law : NecessityLaw) : RawTarget := by
  intro p w prime
  let : Decidable (cleanLLTest p) := llZDecEq _ _ _
  apply Decidable.byContradiction
  intro deny
  apply LLNativePriorLinked.exportedNegative
  intro app rest; apply rest
  intro uniq rest; apply rest
  intro pos rest; apply rest
  intro ge2 rest; apply rest
  intro bound rest; apply rest
  intro negBound rest; apply rest
  intro small rest; apply rest
  intro shift rest; apply rest
  intro red rest; apply rest
  intro sqr rest; apply rest
  intro plain rest; apply rest
  intro ge3 rem
  let k := p-2
  let m := llQ p
  have hp : 1<p := Nat.le_trans (by decide : 2≤3) w
  have p2 : k+2=p := (Nat.add_comm _ _).trans (addSub (Nat.succ_le_of_lt hp))
  have kpos : 0<k := by
    apply Nat.pos_of_ne_zero
    intro hz
    have e : 2=p := by simpa only [hz,Nat.zero_add] using p2
    have hbad : 3≤2 := Eq.mp (congrArg (Nat.le 3) e.symm) w
    exact Nat.not_succ_le_self 2 hbad
  have mp : 1<m := llQGe2Value app ge2 p (Nat.succ_le_of_lt hp)
  have pr : PrimePA m := primePAOfClean m mp prime
  apply llTraceWitness app m (cleanLLNat m) (fun _=>rfl) k
  intro a b first steps last
  have trace : LTrace m (m-2) k (cleanLLNat m k) := by
    intro no
    apply no (4%m)
    intro noV
    apply noV a
    intro noA
    apply noA b
    intro noB
    exact noB (remGraphPA 4 m) (fun no1=>no1 first (fun no2=>no2 steps last))
  have powK := powerWitness app k
  have powN : LLPower (k+2) (Nat.pow 2 p) := p2.symm ▸ powerWitness app p
  have nz : cleanLLNat m k=0 := law k (Nat.pow 2 k) (Nat.pow 2 p) m (m-2) (cleanLLNat m k) ((nLtIff _ _).mpr kpos) powK powN (llQAddOne p) (llSubWitness m 2) pr trace
  have sn := llSignedNatEqValue app uniq pos ge2 bound negBound small shift p k (Nat.succ_le_of_lt hp)
  exact deny ((llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p hp).mpr (sn.symm.trans (congrArg Int.ofNat nz)))

#print axioms primePAOfClean
#print axioms necessityConditional
end Peanlib.LLNecessityHost


