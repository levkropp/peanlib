import FintypeView
namespace Peanlib.PNatIntervalFullView
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PNatIntervalView Peanlib.PNatIntervalFintype
abbrev MinPA (a b z:Nat) := NPair (NLe a b→z=a) (NLe b a→z=b)
abbrev MaxPA (a b z:Nat) := NPair (NLe a b→z=b) (NLe b a→z=a)
abbrev SubPA (a b z:Nat) := NPair (NLe b a→b+z=a) (NLe a b→z=0)
abbrev SpanLaw := ∀ a b m M len x y:Nat,MinPA a b m→MaxPA a b M→SubPA (M+1) m len→SubPA a b x→SubPA b a y→len=(x+y)+1
abbrev FullBundle := NPair AppendLaw (NPair CountLaw SpanLaw)

theorem intSub (a b:Nat) : (b:Int)-(a:Int)=Int.subNatNat b a := by
  cases a with
  | zero=>unfold Int.subNatNat; rw [Nat.zero_sub]; exact (congrArg Int.ofNat (Nat.add_zero b)).trans (congrArg Int.ofNat (Nat.sub_zero b)).symm
  | succ a=>rfl

theorem absDiff (a b:Nat) : (Int.subNatNat b a).natAbs=if a≤b then b-a else a-b := by
  by_cases h:a≤b
  · unfold Int.subNatNat
    rw [Peanlib.Compare.subZero h,if_pos h]
    rfl
  · rw [if_neg h]
    have hn:a-b≠0 := fun e=>h (by
      have he:=Peanlib.Compare.addSub (Nat.le_of_lt (Nat.lt_of_not_ge h));rw [e,Nat.add_zero] at he;exact he ▸ Nat.le_refl _)
    unfold Int.subNatNat
    cases e:a-b with
    | zero=>exact False.elim (hn e)
    | succ k=>rfl

theorem absDelta (a b:Nat) : ((b:Int)-(a:Int)).natAbs=(a-b)+(b-a) := by
  rw [intSub,absDiff]
  by_cases h:a≤b
  · rw [if_pos h,Peanlib.Compare.subZero h,Nat.zero_add]
  · have h' := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [if_neg h,Peanlib.Compare.subZero h',Nat.add_zero]

theorem minPositive (a b:Pos) : 0<Nat.min a.val b.val := by
  change 0<(if a.val≤b.val then a.val else b.val)
  by_cases h:a.val≤b.val
  · rw [if_pos h]; exact a.property
  · rw [if_neg h]; exact b.property
end Peanlib.PNatIntervalFullView
#print axioms Peanlib.PNatIntervalFullView.absDelta
#print axioms Peanlib.PNatIntervalFullView.minPositive
