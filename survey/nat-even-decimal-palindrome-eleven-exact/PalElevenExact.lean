import GraphHost
import IterCell
import Replay
import PalAppendExact
import PalInverseExact
import Mathlib.Data.Nat.Digits.Div
import Lean.Elab.Command
namespace Peanlib.PalElevenExact
open Peanlib.Compare Peanlib.IterCell
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Power (a n z:Nat) := NEx fun c=>NEx fun d=>NPair (Cell c d 0 1) (NPair (∀ i x:Nat,NLt i n→Cell c d i x→Cell c d i.succ (x*a)) (Cell c d n z))
abbrev PowTotal := ∀ a n:Nat,NEx fun z=>Power a n z
abbrev WrapLaw := ∀ k x w p:Nat,Power 10 (2*k) p→nDvd 11 w→nDvd 11 (x+10*(w+p*x))
abbrev Bundle := NPair PowTotal WrapLaw
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.PalElevenExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "palindrome PA theorem mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PalElevenExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem powRealize {a n z:Nat} (p:Power a n z) : z=Nat.pow a n := by
  apply Decidable.byContradiction; intro deny
  apply p; intro c cs; apply cs; intro d tr; apply tr; intro first rest; apply rest; intro step last
  have row : ∀ i:Nat,i≤n→Cell c d i (Nat.pow a i) := by
    intro i; induction i with
    | zero=>intro _; exact first
    | succ i ih=>intro h; have live:i<n:=h; exact step i _ ((nLtIff _ _).mpr live) (ih (Nat.le_of_lt live))
  exact deny (cellUnique last (row n (Nat.le_refl _)))
theorem wrap {k x w:Nat} (h:11∣w) : 11∣(x+10*(w+Nat.pow 10 (2*k)*x)) := by
  apply (nDvdIff _ _).mp; intro deny; apply laws; intro total law
  apply total 10 (2*k); intro p hp
  have eq:=powRealize hp
  have z:=law k x w p hp ((nDvdIff _ _).mpr h)
  cases eq; exact z deny
abbrev horner := PalInversePA.ScopeListSum.hornerNat 10
abbrev digits := PalInversePA.ScopeListSum.cleanDigits 10
theorem palindromeDvd {l:List Nat} (p:l.Palindrome) (h:Even l.length) : 11∣horner l := by
  induction p with
  | nil=>exact ⟨0,rfl⟩
  | singleton x=>
    obtain ⟨k,hk⟩:=h
    change 1=k+k at hk
    cases k with
    | zero=>exact False.elim (Nat.noConfusion hk)
    | succ k=> exact False.elim (Nat.noConfusion (Nat.succ.inj (hk.trans (Nat.succ_add k k.succ))))
  | @cons_concat x l p ih=>
    obtain ⟨k,hk⟩:=h
    have len : (x::(l++[x])).length=l.length+2 := by
      change (l++[x]).length+1=l.length+2
      rw [PalAppendPA.ScopeListSum.appendLen]; rfl
    rw [len] at hk
    have evenInner : Even l.length := by
      cases k with
      | zero=>exact False.elim (Nat.noConfusion hk)
      | succ k=>exact ⟨k,Nat.succ.inj (Nat.succ.inj (hk.trans (Nat.succ_add k k.succ)))⟩
    obtain ⟨j,hj⟩:=evenInner
    have hj2 : l.length=2*j:=hj.trans (Nat.two_mul j).symm
    have hw:=wrap (k:=j) (x:=x) (ih ⟨j,hj⟩)
    have e : horner (x::(l++[x]))=x+10*(horner l + Nat.pow 10 (2*j)*x) := by
      change x+10*PalAppendPA.ScopeListSum.hornerNat 10 (l++[x])=x+10*(horner l+Nat.pow 10 (2*j)*x)
      rw [PalAppendPA.ScopeListSum.horner_exact_append,hj2]
      rfl
    exact e.symm ▸ hw
theorem elevenPal : ∀ {n:Nat}, (digits n).Palindrome → Even (digits n).length → 11∣n := by
  intro n p h
  have d:=palindromeDvd p h
  exact (PalInversePA.ScopeListSum.digits_exact_inverse 10 n) ▸ d
end Peanlib.PalElevenExact
#print axioms Peanlib.PalElevenExact.elevenPal

