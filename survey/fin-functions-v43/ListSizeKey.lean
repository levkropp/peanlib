import FinTableBase
import Mathlib.Data.List.Sigma
namespace Peanlib.ListSizeKey
open Peanlib.FinTableBase
abbrev LowerLaw := ∀ a b:Nat,NLe b (a+b)
abbrev MonoLaw := ∀ w l r:Nat,NLe l r→NLe (w+l) (w+r)
abbrev TransLaw := ∀ a b d:Nat,NLe a b→NLe b d→NLe a d
abbrev Cert := NPair LowerLaw (NPair MonoLaw TransLaw)
theorem lower (c:Cert) : LowerLaw := fun a b no=>c (fun law _=>law a b no)
theorem mono (c:Cert) : MonoLaw := fun w l r h no=>c (fun _ p=>p (fun law _=>law w l r h no))
theorem trans (c:Cert) : TransLaw := fun a b d h k no=>c (fun _ p=>p (fun _ law=>law a b d h k no))
theorem consMono (c:Cert) {α:Type u} [SizeOf α] (a:α) (l r:List α) (h:sizeOf l≤sizeOf r) :
    sizeOf (a::l)≤sizeOf (a::r) :=
  (nLeIff _ _).mp (mono c (1+sizeOf a) (sizeOf l) (sizeOf r) ((nLeIff _ _).mpr h))
theorem keyEraseSize (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] [SizeOf (Sigma β)] (a:α) (l:List (Sigma β)) :
    sizeOf (List.kerase a l)≤sizeOf l := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons b l ih=>
    change sizeOf (bif decide (a=b.1) then l else b::List.kerase a l)≤sizeOf (b::l)
    by_cases h:a=b.1
    · rw [decide_eq_true h]
      exact (nLeIff _ _).mp (lower c (1+sizeOf b) (sizeOf l))
    · rw [decide_eq_false h]
      exact consMono c b _ l ih
theorem dedupSize (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] [SizeOf (Sigma β)] (l:List (Sigma β)) :
    sizeOf l.dedupKeys≤sizeOf l := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons b l ih=>
    change sizeOf (b::List.kerase b.1 l.dedupKeys)≤sizeOf (b::l)
    apply consMono c b
    exact (nLeIff _ _).mp (trans c (sizeOf (List.kerase b.1 l.dedupKeys)) (sizeOf l.dedupKeys) (sizeOf l)
      ((nLeIff _ _).mpr (keyEraseSize c b.1 l.dedupKeys)) ((nLeIff _ _).mpr ih))
end Peanlib.ListSizeKey
#print axioms Peanlib.ListSizeKey.lower
#print axioms Peanlib.ListSizeKey.mono
#print axioms Peanlib.ListSizeKey.trans
#print axioms Peanlib.ListSizeKey.consMono
#print axioms Peanlib.ListSizeKey.keyEraseSize
#print axioms Peanlib.ListSizeKey.dedupSize
