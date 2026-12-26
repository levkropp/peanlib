import FinTableBase
import Mathlib.Data.List.Sublists
namespace Peanlib.ListPowerShape
open Peanlib.FinTableBase
abbrev PowerGraph (m n y:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1)
  (NPair (∀ i x,NLt i n→Cell a b i x→Cell a b (i+1) (x*m)) (Cell a b n y))
abbrev UniqueLaw := ∀ m n x y,PowerGraph m n x→PowerGraph m n y→x=y
abbrev Cert := NPair AppendLaw UniqueLaw
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun law _=>law a b n y no)
theorem unique (cert:Cert) : UniqueLaw := fun m n x y hx hy=>Decidable.byContradiction fun no=>cert (fun _ law=>no (law m n x y hx hy))
def trace {α:Type u} (F:List α→Nat) : List α→Nat→Nat
  | [], _ => F []
  | a::l, j => if j=l.length+1 then F (a::l) else trace F l j
theorem traceLast {α:Type u} (F:List α→Nat) (l:List α) : trace F l l.length=F l := by
  cases l with
  | nil => rfl
  | cons a l => exact if_pos rfl
theorem traceBelow {α:Type u} (F:List α→Nat) (a:α) (l:List α) (j:Nat) (hj:j<l.length+1) :
    trace F (a::l) j=trace F l j := if_neg (Nat.ne_of_lt hj)
theorem traceZero {α:Type u} (F:List α→Nat) (l:List α) : trace F l 0=F [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (traceBelow F a l 0 (Nat.succ_pos _)).trans ih
theorem traceStep {α:Type u} (F:List α→Nat) (m:Nat) (step:∀ a l,F (a::l)=F l*m) (l:List α) (j:Nat) (hj:j<l.length) :
    trace F l (j+1)=trace F l j*m := by
  induction l generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero j hj)
  | cons a l ih =>
    change j<l.length+1 at hj
    by_cases e:j=l.length
    · subst j
      change trace F (a::l) (a::l).length=trace F (a::l) l.length*m
      rw [traceLast F (a::l),traceBelow F a l _ (Nat.lt_succ_self _),traceLast F l]
      exact step a l
    · have ht : j<l.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) e
      rw [traceBelow F a l _ (Nat.succ_lt_succ ht),traceBelow F a l _ hj]
      exact ih j ht
theorem traceGraph (app:AppendLaw) {α:Type u} (F:List α→Nat) (m:Nat) (ini:F []=1)
    (step:∀ a l,F (a::l)=F l*m) (l:List α) : PowerGraph m l.length (F l) := by
  intro no
  apply tableExists app (trace F l) (l.length+1)
  intro a ha
  apply ha
  intro b t
  apply no a
  intro nb
  apply nb b
  intro both
  have hzero : Cell a b 0 1 := Eq.mp (congrArg (Cell a b 0) ((traceZero F l).trans ini))
    (t 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
  apply both hzero
  intro sc
  apply sc
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (t i ((nLtIff _ _).mpr (Nat.lt_trans h (Nat.lt_succ_self _))))
    have tr := t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
    exact Eq.mp (congrArg (Cell a b (i+1)) ((traceStep F m step l i h).trans (congrArg (fun z=>z*m) ex.symm))) tr
  · exact Eq.mp (congrArg (Cell a b l.length) (traceLast F l)) (t l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
theorem nativeGraph (app:AppendLaw) (m n:Nat) : PowerGraph m n (Nat.pow m n) := by
  intro no
  apply tableExists app (Nat.pow m) (n+1)
  intro a ha
  apply ha
  intro b t
  apply no a
  intro nb
  apply nb b
  intro both
  apply both (t 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
  intro sc
  apply sc
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (t i ((nLtIff _ _).mpr (Nat.lt_trans h (Nat.lt_succ_self _))))
    rw [ex]
    exact t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact t n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
theorem doubleStep {α:Type u} (a:α) (r:List (List α)) :
    (r.flatMap (fun x=>[x,a::x])).length=r.length*2 := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    change ((r.flatMap (fun x=>[x,a::x])).length+1)+1=(r.length+1)*2
    rw [ih,Nat.succ_mul]
theorem sublistsStep {α:Type u} (a:α) (l:List α) : (a::l).sublists.length=l.sublists.length*2 :=
  doubleStep a l.sublists
theorem sublistsLength (cert:Cert) {α:Type u} (l:List α) : l.sublists.length=Nat.pow 2 l.length :=
  unique cert 2 l.length _ _ (traceGraph (append cert) (fun l:List α=>l.sublists.length) 2 rfl sublistsStep l)
    (nativeGraph (append cert) 2 l.length)
end Peanlib.ListPowerShape
#print axioms Peanlib.ListPowerShape.append
#print axioms Peanlib.ListPowerShape.unique
#print axioms Peanlib.ListPowerShape.traceLast
#print axioms Peanlib.ListPowerShape.traceBelow
#print axioms Peanlib.ListPowerShape.traceZero
#print axioms Peanlib.ListPowerShape.traceStep
#print axioms Peanlib.ListPowerShape.traceGraph
#print axioms Peanlib.ListPowerShape.nativeGraph
#print axioms Peanlib.ListPowerShape.doubleStep
#print axioms Peanlib.ListPowerShape.sublistsStep
#print axioms Peanlib.ListPowerShape.sublistsLength

