import Replay
import GraphBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.InverseTriangle
open Peanlib.Compare
open Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev prod (k:Nat):=k*k.succ
abbrev nu (k u d:Nat):=prod k*u+2*d
abbrev nd (k d:Nat):=prod k*d
abbrev Form (k u d:Nat):=k*u+2*d=2*k*d
abbrev Local (k u d x y:Nat):=nPair (k=0→nPair (x=u) (y=d)) (nle 1 k→nPair (x=nu k u d) (y=nd k d))
abbrev Rule (n A B C D:Nat):=∀j u d x y,nle j.succ n→nCell A B j u→nCell C D j d→nCell A B j.succ x→nCell C D j.succ y→Local j u d x y
abbrev Inv (k u d:Nat):=nPair (nle 1 d) (nPair (k=0→u=0) (nle 1 k→Form k u d))
abbrev Trace (n:Nat):=nEx fun A=>nEx fun B=>nEx fun C=>nEx fun D=>nPair (nCell A B 0 0) (nPair (nCell C D 0 1) (Rule n A B C D))
abbrev Total := ∀ n:Nat,Trace n
abbrev Target := ∀ n A B C D x y:Nat,nCell A B 0 0→nCell C D 0 1→Rule n A B C D→nCell A B n x→nCell C D n y→Inv n x y
abbrev AppendLaw := ∀ a b n y,nEx fun c=>nEx fun d=>nPair (nCell c d n y) (∀ i x,nle i.succ n→nCell a b i x→nCell c d i x)
abbrev Bundle := nPair Total (nPair Target AppendLaw)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.InverseTriangle.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "inverse triangle complete PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.InverseTriangle.certified, levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun n no=>certified (fun v _=>v n no)
theorem codedTarget : Target := fun n A B C D x y hx hy r hxn hyn no=>certified (fun _ tail=>tail (fun v _=>v n A B C D x y hx hy r hxn hyn no))
theorem pairIff {a b:Prop}:nPair a b↔a∧b := by
  constructor
  · intro h;exact ⟨Classical.byContradiction (fun no=>h (fun x _=>no x)),Classical.byContradiction (fun no=>h (fun _ x=>no x))⟩
  · intro h no;exact no h.1 h.2
def read (a b i:Nat):Nat := a%cellMod b i
theorem readCell (a b i:Nat):nCell a b i (read a b i) := by
  intro reject
  apply reject ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.zero_lt_succ _)))
  intro no
  apply no (a/cellMod b i)
  unfold read
  rw [Nat.mul_comm (a/cellMod b i),Nat.add_comm]
  exact (Nat.mod_add_div _ _).symm
abbrev sum (n:Nat):Rat := ∑ k ∈ Finset.range n,(2:Rat)/((k:Rat)*((k:Rat)+1))
abbrev frac (u d:Nat):Rat := (u:Rat)/(d:Rat)
theorem restrict {n m A B C D:Nat} (h:m≤n) (rule:Rule n A B C D):Rule m A B C D :=
  fun j u d x y hj hu hd hx hy=>rule j u d x y ((nleIff _ _).mpr (Nat.le_trans ((nleIff _ _).mp hj) h)) hu hd hx hy
theorem tracePos (n A B C D:Nat)(h0:nCell A B 0 0)(h1:nCell C D 0 1)(rule:Rule n A B C D) : 0 < read C D n :=
  (nleIff _ _).mp (pairIff.mp (codedTarget n A B C D _ _ h0 h1 rule (readCell _ _ _) (readCell _ _ _))).1
theorem tracePosNative (n A B C D:Nat)(_h0:nCell A B 0 0)(h1:nCell C D 0 1)(rule:Rule n A B C D):0<read C D n := by
  induction n with
  | zero => rw [singleCell (readCell C D 0) h1];exact Nat.zero_lt_succ _
  | succ i ih =>
    have old := ih (restrict (Nat.le_succ i) rule)
    have step := pairIff.mp (rule i _ _ _ _ ((nleIff _ _).mpr (Nat.le_refl _)) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _))
    by_cases h:i=0
    · rw [(pairIff.mp (step.1 h)).2];exact old
    · have hi:=Nat.pos_of_ne_zero h
      rw [(pairIff.mp (step.2 ((nleIff _ _).mpr hi))).2]
      exact Nat.mul_pos (Nat.mul_pos hi (Nat.zero_lt_succ _)) old
theorem positiveRatioStep (i u d:Nat)(hi:0<i)(hd:0<d):frac (nu i u d) (nd i d)=frac u d+(2:Rat)/((i:Rat)*((i:Rat)+1)) := by
  have hi' : (i:Rat)≠0 := by exact_mod_cast Nat.ne_of_gt hi
  have hd' : (d:Rat)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have hs : (i:Rat)+1≠0 := by positivity
  unfold frac nu nd prod
  push_cast
  field_simp [hi',hd',hs]

theorem nativeTrace (n A B C D:Nat)(h0:nCell A B 0 0)(h1:nCell C D 0 1)(rule:Rule n A B C D) : sum n=frac (read A B n) (read C D n) := by
  induction n with
  | zero =>
    have e0:=singleCell (readCell A B 0) h0
    have e1:=singleCell (readCell C D 0) h1
    simp [sum,frac,e0,e1]
  | succ i ih =>
    have oldRule:=restrict (Nat.le_succ i) rule
    have old:=ih oldRule
    have step:=pairIff.mp (rule i _ _ _ _ ((nleIff _ _).mpr (Nat.le_refl _)) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _))
    rw [show sum i.succ=sum i+(2:Rat)/((i:Rat)*((i:Rat)+1)) by exact Finset.sum_range_succ _ _,old]
    by_cases h:i=0
    · have e:=pairIff.mp (step.1 h)
      rw [e.1,e.2,h]
      simp
    · have hi:=Nat.pos_of_ne_zero h
      have e:=pairIff.mp (step.2 ((nleIff _ _).mpr hi))
      rw [e.1,e.2]
      exact (positiveRatioStep i _ _ hi (tracePosNative i A B C D h0 h1 oldRule)).symm
abbrev RawTarget := ∀ n:Nat,sum n=if n=0 then 0 else 2-(2:Rat)/(n:Rat)
theorem codedToRaw (h:Target) : RawTarget := by
  intro n
  classical
  by_contra reject
  apply total n
  intro A a;apply a;intro B b;apply b;intro C c;apply c;intro D traces
  have t:=pairIff.mp traces
  have tt:=pairIff.mp t.2
  have r:=nativeTrace n A B C D t.1 tt.1 tt.2
  let u:=read A B n
  let d:=read C D n
  have inv:=pairIff.mp (h n A B C D u d t.1 tt.1 tt.2 (readCell _ _ _) (readCell _ _ _))
  have hd : 0<d := (nleIff _ _).mp inv.1
  have inv2:=pairIff.mp inv.2
  apply reject
  rw [r]
  by_cases hn:n=0
  · have eu:=inv2.1 hn
    change frac u d=if n=0 then 0 else 2-(2:Rat)/(n:Rat)
    simp [frac,hn,eu]
  · have hn' : (n:Rat)≠0 := by exact_mod_cast hn
    have hd' : (d:Rat)≠0 := by exact_mod_cast Nat.ne_of_gt hd
    have eNat:=inv2.2 ((nleIff _ _).mpr (Nat.pos_of_ne_zero hn))
    have eRat : (n:Rat)*(u:Rat)+2*(d:Rat)=2*(n:Rat)*(d:Rat) := by exact_mod_cast eNat
    change frac u d=if n=0 then 0 else 2-(2:Rat)/(n:Rat)
    simp only [if_neg hn,frac]
    field_simp [hn',hd']
    linear_combination eRat

theorem rawToCoded (h:RawTarget) : Target := by
  intro n A B C D x y h0 h1 r hx hy
  have ex:=singleCell hx (readCell A B n)
  have ey:=singleCell hy (readCell C D n)
  have hd:0<y:=ey.symm ▸ tracePosNative n A B C D h0 h1 r
  have hd' : (y:Rat)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have native:=nativeTrace n A B C D h0 h1 r
  have e : frac x y=if n=0 then 0 else 2-(2:Rat)/(n:Rat) := by rw [ex,ey,←native];exact h n
  intro reject
  apply reject ((nleIff _ _).mpr hd)
  intro reject'
  apply reject'
  · intro hn
    have e0 : (x:Rat)/(y:Rat)=0 := by simpa [frac,hn] using e
    have ex0:= (div_eq_zero_iff).mp e0 |>.resolve_right hd'
    exact_mod_cast ex0
  · intro hp
    have hn:=Nat.ne_of_gt ((nleIff _ _).mp hp)
    have hn' : (n:Rat)≠0 := by exact_mod_cast hn
    have er : (x:Rat)/(y:Rat)=2-2/(n:Rat) := by simpa [frac,hn] using e
    field_simp [hn',hd'] at er
    have eqRat : (n:Rat)*(x:Rat)+2*(y:Rat)=2*(n:Rat)*(y:Rat) := by linear_combination er
    exact_mod_cast eqRat

theorem semantic : RawTarget ↔ Target := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms total
#print axioms codedTarget
#print axioms sourceProof
#print axioms semantic
#print axioms rawToCoded
#print axioms codedToRaw
end Peanlib.InverseTriangle
