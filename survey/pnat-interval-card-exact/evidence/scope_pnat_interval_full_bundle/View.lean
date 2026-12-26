import FactorView
import Mathlib.Data.PNat.Interval
import Lean.Util.CollectAxioms
namespace Peanlib.PNatIntervalView
abbrev Pos := {n:Nat // 0<n}
def filterPos (l:List Nat) : List Nat := l.filter (fun n=>decide (0<n))
theorem posOfMem (l:List Nat) (x:Nat) (h:x∈filterPos l) : 0<x := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    change x∈(match decide (0<y) with | true => y::filterPos l | false => filterPos l) at h
    cases e:decide (0<y) with
    | false => rw [e] at h; exact ih h
    | true =>
      rw [e] at h
      cases h with
      | head => exact of_decide_eq_true e
      | tail _ h => exact ih h
def pList (start len:Nat) : List Pos :=
  (filterPos (List.range' start len)).attach.map (fun v=>⟨v.val,posOfMem (List.range' start len) v.val v.property⟩)
def pCount (start len:Nat) : Nat := (pList start len).length
open Peanlib.Compare Peanlib.ScopeListSum

theorem lenMap {α β:Type} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih

theorem pmapLen {α:Type u} {β:Type v} {P:α→Prop} (f:∀ a,P a→β) (l:List α) (H:∀ a∈l,P a) :
    (l.pmap f H).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (fun x hx=>H x (.tail a hx)))
theorem attachLen (l:List Nat) : l.attach.length=l.length := pmapLen _ _ _

theorem pCountLength (start len:Nat) : pCount start len=(filterPos (List.range' start len)).length :=
  (lenMap _ _).trans (attachLen _)

theorem filterAppend (f:Nat→Bool) (l r:List Nat) : (l++r).filter f=l.filter f++r.filter f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (match f a with | true=>a::(l++r).filter f | false=>(l++r).filter f)=(match f a with | true=>a::l.filter f | false=>l.filter f)++r.filter f
    cases e : f a with
    | false=>exact ih
    | true=>exact congrArg (List.cons a) ih

theorem rangeSnoc (start len:Nat) : List.range' start (len+1)=List.range' start len++[start+len] := by
  induction len generalizing start with
  | zero=>rfl
  | succ len ih=>
    change start::List.range' (start+1) (len+1) = start::(List.range' (start+1) len++[start+(len+1)])
    apply congrArg (List.cons start)
    exact (ih (start+1)).trans (congrArg (fun t=>List.range' (start+1) len++[t]) ((Nat.succ_add start len).trans (Nat.add_succ start len).symm))
theorem lenAppend {α:Type} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

def indic (x:Nat) : Nat := match decide (0<x) with | true=>1 | false=>0

theorem singletonCount (x:Nat) : (filterPos [x]).length=indic x := by
  unfold filterPos indic
  change (match decide (0<x) with | true=>[x] | false=>[]).length = _
  cases e:decide (0<x) <;> rfl

theorem countStep (start len:Nat) : pCount start (len+1)=pCount start len+indic (start+len) := by
  rw [pCountLength,pCountLength,rangeSnoc]
  unfold filterPos
  rw [filterAppend,lenAppend]
  exact congrArg ((List.filter (fun n=>decide (0<n)) (List.range' start len)).length + ·) (singletonCount (start+len))

abbrev Indicator (a i y:Nat) := NPair (a+i=0→y=0) (NLt 0 (a+i)→y=1)
abbrev CountPA (a n z:Nat) := NEx fun c=>NEx fun d=>NPair (Cell c d 0 0) (NPair (Cell c d n z) (∀ i:Nat,NLt i n→NEx fun x=>NEx fun y=>NPair (Cell c d i x) (NPair (Indicator a i y) (Cell c d (i+1) (x+y)))))
abbrev CountLaw := ∀ a:Nat,NLt 0 a→∀ n z:Nat,CountPA a n z→z=n
abbrev Bundle := NPair AppendLaw CountLaw

theorem indicatorValue (a i:Nat) : Indicator a i (indic (a+i)) := by
  intro no; apply no
  · intro h; unfold indic; rw [h]; rfl
  · intro h; unfold indic
    cases e:decide (0<a+i) with
    | true=>rfl
    | false=>exact False.elim ((of_decide_eq_false e) ((nLtIff _ _).mp h))

theorem countWitness (app:AppendLaw) (a n:Nat) : CountPA a n (pCount a n) := by
  intro no; apply tableExists app (pCount a) (n+1)
  intro c cx; apply cx; intro d tf
  apply no c; intro nd; apply nd d
  intro k1; apply k1 (firstCell tf); intro k2; apply k2 (lastCell tf)
  intro i hi reject
  have h := (nLtIff _ _).mp hi
  apply reject (pCount a i); intro ny; apply ny (indic (a+i))
  intro k; apply k (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
  intro k; apply k (indicatorValue a i)
  rw [←countStep a i]
  exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
end Peanlib.PNatIntervalView
#print axioms Peanlib.PNatIntervalView.posOfMem
#print axioms Peanlib.PNatIntervalView.pCount
#print axioms Peanlib.PNatIntervalView.pCountLength
#print axioms Peanlib.PNatIntervalView.countStep
#print axioms Peanlib.PNatIntervalView.countWitness


