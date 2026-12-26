import Replay
import FactorView
import Mathlib.Order.Interval.Finset.Nat
namespace Peanlib.DivCardExact
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

def rangeCount (a b n : Nat) : Nat := ((List.range' 1 n).filter (fun x=>decide (x*b≤a))).length

theorem rangeSnoc (a n : Nat) : List.range' a (n+1) = List.range' a n ++ [a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a :: List.range' (a+1) (n+1) = (a :: List.range' (a+1) n) ++ [a+(n+1)]
    rw [ih (a+1)]
    exact congrArg (fun t=>a :: (List.range' (a+1) n ++ [t])) ((Nat.add_assoc a 1 n).trans (congrArg (fun t=>a+t) (Nat.add_comm 1 n)))

theorem filterSnocLength (p : Nat→Bool) (l : List Nat) (t : Nat) :
    ((l++[t]).filter p).length = if p t then (l.filter p).length+1 else (l.filter p).length := by
  induction l with
  | nil => cases h:p t <;> rw [List.nil_append,List.filter.eq_2,h] <;> rfl
  | cons x l ih =>
    change ((x::(l++[t])).filter p).length = _
    rw [List.filter.eq_2,List.filter.eq_2]
    cases h:p x
    · rw [ih]
    · cases ht:p t <;> rw [ht] at ih <;> exact congrArg Nat.succ ih

theorem rangeCountHit (a b i : Nat) (h : i.succ*b≤a) : rangeCount a b (i+1)=rangeCount a b i+1 := by
  unfold rangeCount
  rw [rangeSnoc,filterSnocLength,Nat.add_comm 1 i]
  rw [show decide ((i+1)*b≤a)=true from decide_eq_true h]
  rfl
theorem rangeCountMiss (a b i : Nat) (h : ¬i.succ*b≤a) : rangeCount a b (i+1)=rangeCount a b i := by
  unfold rangeCount
  rw [rangeSnoc,filterSnocLength,Nat.add_comm 1 i]
  rw [show decide ((i+1)*b≤a)=false from decide_eq_false h]
  rfl

abbrev CountGraph (a b n k : Nat) := NEx fun c=>NEx fun d=>
  NPair (Cell c d 0 0) (NPair
    (∀ i x, NLt i n → Cell c d i x →
      NPair (NLe (i.succ*b) a→Cell c d i.succ x.succ) ((NLe (i.succ*b) a→False)→Cell c d i.succ x))
    (Cell c d n k))
abbrev Claim := ∀ a b q n k:Nat, NLt 0 b→nQuot a b q→NLe q n→CountGraph a b n k→q=k
theorem checked : NPair AppendLaw Claim := Replay.exportedNegative

theorem countGraph (app : AppendLaw) (a b n : Nat) : CountGraph a b n (rangeCount a b n) := by
  intro no
  apply tableExists app (rangeCount a b) (n+1)
  intro c hc;apply hc
  intro d tbl
  apply no c
  intro rejectD
  apply rejectD d
  intro reject
  apply reject (tbl 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _)))
  intro reject2
  apply reject2
  · intro i x hi hx deny
    have live:i<n := (nLtIff _ _).mp hi
    have old := tbl i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _)))
    have fresh := tbl i.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
    have e:x=rangeCount a b i := cellUnique hx old
    subst x
    apply deny
    · intro h
      exact Eq.mp (congrArg (Cell c d i.succ) (rangeCountHit a b i ((nLeIff _ _).mp h))) fresh
    · intro h
      exact Eq.mp (congrArg (Cell c d i.succ) (rangeCountMiss a b i (fun p=>h ((nLeIff _ _).mpr p)))) fresh
  · exact tbl n ((nLtIff _ _).mpr (Nat.lt_succ_self _))

theorem div_eq_filter_card (a b c : Nat) (hb : 0<b) (hc : a/b≤c) :
    a/b=rangeCount a b c := by
  apply Decidable.byContradiction
  intro bad
  apply checked
  intro app claim
  exact bad (claim a b (a/b) c (rangeCount a b c) ((nLtIff _ _).mpr hb)
    ((ndivIff _ _ _).mpr rfl) ((nLeIff _ _).mpr hc) (countGraph app a b c))
end Peanlib.DivCardExact
#print axioms Peanlib.DivCardExact.rangeSnoc
#print axioms Peanlib.DivCardExact.filterSnocLength
#print axioms Peanlib.DivCardExact.rangeCountHit
#print axioms Peanlib.DivCardExact.rangeCountMiss
#print axioms Peanlib.DivCardExact.checked
#print axioms Peanlib.DivCardExact.countGraph
#print axioms Peanlib.DivCardExact.div_eq_filter_card
