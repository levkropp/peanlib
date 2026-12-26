import ChooseView
import PowerView
import Mathlib.Data.Nat.Digits.Lemmas
import Lean.Elab.Command
namespace Peanlib.DigitTotalHost
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
def digitSum (b n:Nat) : Nat := sumNat (cleanDigits b n)
def prefixSum (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum b n + digitSum b n
def cleanRange (b n:Nat) : Nat := sumNat ((List.range n).map (digitSum b))
def rawRange (b n:Nat) : Nat := (Finset.range n).sum (fun k => (Nat.digits b k).sum)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.DigitTotalHost.cleanRange) (mkConst `Peanlib.DigitTotalHost.rawRange) | throwError "not kernel defeq"
  IO.println "CLEAN DEF EQ"
#print axioms Peanlib.DigitTotalHost.cleanRange

theorem sumCons (x : Nat) (l : List Nat) : sumNat (x::l)=x+sumNat l := rfl

theorem rangeLoopSum (b n : Nat) (acc : List Nat) :
    sumNat ((List.range.loop n acc).map (digitSum b))=prefixSum b n+sumNat (acc.map (digitSum b)) := by
  induction n generalizing acc with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change sumNat ((List.range.loop n (n::acc)).map (digitSum b))=
      (prefixSum b n+digitSum b n)+sumNat (acc.map (digitSum b))
    rw [ih (n::acc)]
    change prefixSum b n+(digitSum b n+sumNat (acc.map (digitSum b)))=_
    exact (Nat.add_assoc _ _ _).symm

theorem rangePrefix (b n : Nat) : cleanRange b n=prefixSum b n := by
  exact (rangeLoopSum b n []).trans (Nat.add_zero _)

theorem digitSumZero (b : Nat) : digitSum b 0=0 := by
  unfold digitSum; rw [cleanDigitsZero]; rfl

theorem digitSumRec (b q r : Nat) (hb : 2≤b) (hr : r<b) :
    digitSum b (b*q+r)=digitSum b q+r := by
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  by_cases hz : b*q+r=0
  · have hq : q=0 := by
      cases q with
      | zero => rfl
      | succ q =>
        have hp := Nat.mul_pos bp (Nat.succ_pos q)
        exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)) hz)
    subst q
    have he : r=0 := (Nat.zero_add r).symm.trans ((congrArg (fun x=>x+r) (Nat.mul_zero b)).symm.trans hz)
    subst r; rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  · have hp := Nat.zero_lt_of_ne_zero hz
    have split := Peanlib.Compare.splitNat bp (b*q+r)
    have pair := Peanlib.Compare.splitUnique (Nat.mod_lt (b*q+r) bp) hr split
    unfold digitSum
    rw [cleanDigitsStepEq hb hp,pair.1,pair.2,sumCons]
    exact Nat.add_comm _ _

abbrev DRec (b N a c : Nat) := ∀ q r x y : Nat, NLt r b→NLt (b*q+r) N→Cell a c q x→Cell a c (b*q+r) y→y=x+r
abbrev SRec (N a c d e : Nat) := ∀ i x y z : Nat, NLt i N→Cell a c i x→Cell d e i y→Cell d e i.succ z→z=y+x

theorem dRecNative {b N a c : Nat} (hb : 2≤b) (tab : Table a c N.succ (digitSum b)) :
    DRec b N a c := by
  intro q r x y hr hbound hx hy
  have bound := (nLtIff _ _).mp hbound
  have oneB : 1≤b := Nat.le_trans (by decide : 1≤2) hb
  have boundQ : q≤b*q := by
    have hh:=Nat.mul_le_mul_right q oneB
    rw [Nat.one_mul] at hh
    exact hh
  have qLive : q<N.succ := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans boundQ (Nat.le_add_right _ _)) bound) (Nat.lt_succ_self _)
  have xeq := cellUnique hx (tab q ((nLtIff _ _).mpr qLive))
  have yeq := cellUnique hy (tab (b*q+r) ((nLtIff _ _).mpr (Nat.lt_trans bound (Nat.lt_succ_self _))))
  exact yeq.trans ((digitSumRec b q r hb ((nLtIff _ _).mp hr)).trans (congrArg (fun t=>t+r) xeq.symm))

theorem sRecNative {b N a c d e : Nat} (dig : Table a c N.succ (digitSum b))
    (pre : Table d e N.succ (prefixSum b)) : SRec N a c d e := by
  intro i x y z hi hx hy hz
  have live := (nLtIff _ _).mp hi
  have il := (nLtIff i N.succ).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have sl := (nLtIff i.succ N.succ).mpr (Nat.succ_lt_succ live)
  have xeq := cellUnique hx (dig i il)
  have yeq := cellUnique hy (pre i il)
  have zeq := cellUnique hz (pre i.succ sl)
  exact zeq.trans (congrArg₂ Nat.add yeq.symm xeq.symm)

abbrev ZeroLaw := ∀ b N a c d e z : Nat, NLe 2 b→Cell a c 0 0→Cell d e 0 0→DRec b N a c→SRec N a c d e→NLe 1 N→Cell d e 1 z→z=0
abbrev SuccLaw := ∀ b N a c d e L U z k : Nat, NLe 2 b→Cell a c 0 0→Cell d e 0 0→DRec b N a c→SRec N a c d e→PowPA b L U→NLe (U*b) N→Cell d e (U*b) z→ChoosePA b 2 k→z=L.succ*U*k
abbrev Bundle := NPair AppendLaw (NPair ZeroLaw SuccLaw)

theorem prefixZero (laws : Bundle) {b : Nat} (hb : 2≤b) : prefixSum b 1=0 := by
  apply Decidable.byContradiction; intro deny
  apply laws; intro append rest; apply rest; intro zeroLaw _
  have live0 : NLt 0 2 := (nLtIff _ _).mpr (by decide : 0<2)
  have live1 : NLt 1 2 := (nLtIff _ _).mpr (by decide : 1<2)
  apply tableExists append (digitSum b) 2; intro a ha; apply ha; intro c dig
  apply tableExists append (prefixSum b) 2; intro d hd; apply hd; intro e pre
  exact deny (zeroLaw b 1 a c d e _ ((nLeIff _ _).mpr hb) (Eq.mp (congrArg (Cell a c 0) (digitSumZero b)) (dig 0 live0)) (pre 0 live0)
    (dRecNative hb dig) (sRecNative dig pre) ((nLeIff _ _).mpr (Nat.le_refl _)) (pre 1 live1))

theorem prefixSucc (laws : Bundle) {b : Nat} (l : Nat) (hb : 2≤b) :
    prefixSum b (Nat.pow b l*b)=l.succ*Nat.pow b l*chooseNat b 2 := by
  apply Decidable.byContradiction; intro deny
  apply laws; intro append rest; apply rest; intro _ succLaw
  let N := Nat.pow b l*b
  have live0 : NLt 0 N.succ := (nLtIff _ _).mpr (Nat.zero_lt_succ _)
  have liveN : NLt N N.succ := (nLtIff _ _).mpr (Nat.lt_succ_self _)
  apply tableExists append (digitSum b) N.succ; intro a ha; apply ha; intro c dig
  apply tableExists append (prefixSum b) N.succ; intro d hd; apply hd; intro e pre
  exact deny (succLaw b N a c d e l (Nat.pow b l) _ _ ((nLeIff _ _).mpr hb)
    (Eq.mp (congrArg (Cell a c 0) (digitSumZero b)) (dig 0 live0)) (pre 0 live0) (dRecNative hb dig) (sRecNative dig pre)
    (powerWitness append b l) ((nLeIff _ _).mpr (Nat.le_refl _)) (pre N liveN) (chooseWitness append b 2))

theorem exactFrom (laws : Bundle) {b : Nat} (hb : 1<b) (l : Nat) :
    cleanRange b (Nat.pow b l) = l*Nat.pow b (l-1)*chooseNat b 2 := by
  rw [rangePrefix]
  cases l with
  | zero => change prefixSum b 1=0*chooseNat b 2; exact (prefixZero laws hb).trans (Nat.zero_mul _).symm
  | succ l => change prefixSum b (Nat.pow b l*b)=l.succ*Nat.pow b l*chooseNat b 2; exact prefixSucc laws l hb

end Peanlib.DigitTotalHost
#print axioms Peanlib.DigitTotalHost.digitSumRec
#print axioms Peanlib.DigitTotalHost.exactFrom
