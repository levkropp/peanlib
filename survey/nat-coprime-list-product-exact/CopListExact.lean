import ListSupport
import Replay
import Mathlib.Data.Nat.GCD.BigOperators
import Lean.Elab.Command
namespace Peanlib.CopListExact
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 8192
abbrev ListTotal (a b n:Nat) := ∀ k, NLt k n → NEx (fun z=>Cell a b k z)
abbrev ProdTotal (c d n:Nat) := ∀ k, NLe k n → NEx (fun z=>Cell c d k z)
abbrev ProdStep (a b c d n:Nat) := ∀ k p x, NLt k n → Cell c d k p → Cell a b k x → Cell c d (k+1) (p*x)
abbrev Cop (x y:Nat) := ∀ z,nDvd z x→nDvd z y→z=1
abbrev AllCode (a b n K:Nat) := ∀ j y, NLt j n→Cell a b j y→Cop y K
abbrev Law := ∀ a b c d n K p:Nat,ListTotal a b n→ProdTotal c d n→Cell c d 0 1→ProdStep a b c d n→Cell c d n p→NPair (AllCode a b n K→Cop p K) (Cop p K→AllCode a b n K)
abbrev Sym := ∀ x y:Nat,Cop x y→Cop y x
abbrev Bundle := NPair AppendLaw (NPair Law Sym)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.CopListExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "coprime list PA theorem mismatch"
  addDecl (.thmDecl {name:=`Peanlib.CopListExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem withProdTable (append:AppendLaw) (l:List Nat)
    (k:∀ a b c d,ListTotal a b l.length → ProdTotal c d l.length → Cell c d 0 1 → ProdStep a b c d l.length → Cell c d l.length (prodNat l) → Table a b l.length (readNat l)→False) : False := by
  apply tableExists append (readNat l) l.length; intro a na; apply na; intro b tab
  apply tableExists append (foldScan Nat.mul l 1) (l.length+1); intro c nc; apply nc; intro d pt
  have lt : ListTotal a b l.length := by
    intro i hi deny; exact deny (readNat l i) (tab i hi)
  have tot : ProdTotal c d l.length := by
    intro i hi deny; exact deny (foldScan Nat.mul l 1 i) (pt i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp hi))))
  have first : Cell c d 0 1 := pt 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have ps : ProdStep a b c d l.length := by
    intro i p x h hp hx
    have live := (nLtIff _ _).mp h
    have ep := cellUnique hp (pt i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    have ex := cellUnique hx (tab i h)
    cases ep; cases ex
    exact pt (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
  have last := pt l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have endEq := (foldEndMul l 1).trans (Nat.one_mul (prodNat l)); rw [endEq] at last
  exact k a b c d lt tot first ps last tab
theorem memRead {l:List Nat} {x:Nat} (h:x∈l) : ∃ i:Nat,i<l.length ∧ readNat l i=x := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail a h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i.succ,Nat.succ_lt_succ hi,e⟩
theorem leftIff : ∀ {l:List Nat} {k:Nat}, Nat.Coprime (prodNat l) k ↔ ∀ x∈l,Nat.Coprime x k := by
  intro l k; constructor
  · intro h x hx
    obtain ⟨i,hi,e⟩:=memRead hx
    apply Decidable.byContradiction; intro deny; apply laws; intro append rest; apply rest; intro law _
    apply withProdTable append l; intro a b c d ht pt st ps en tab
    have cert := law a b c d l.length k (prodNat l) ht pt st ps en
    apply cert; intro _ toAll
    have hcell:=tab i ((nLtIff _ _).mpr hi)
    exact deny (e ▸ (nCoprimeIff _ _).mp (toAll ((nCoprimeIff _ _).mpr h) i (readNat l i) ((nLtIff _ _).mpr hi) hcell))
  · intro h; apply Decidable.byContradiction; intro deny; apply laws; intro append rest; apply rest; intro law _
    apply withProdTable append l; intro a b c d ht pt st ps en tab
    have cert := law a b c d l.length k (prodNat l) ht pt st ps en
    apply cert; intro fromAll _
    apply deny; apply (nCoprimeIff _ _).mp; apply fromAll; intro i x hi cell
    have eq:=cellUnique cell (tab i hi)
    exact eq.symm ▸ (nCoprimeIff _ _).mpr (h _ (readNatMem l i ((nLtIff _ _).mp hi)))
theorem flipCop {a b:Nat} (h:Nat.Coprime a b) : Nat.Coprime b a := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ sym
  exact deny ((nCoprimeIff _ _).mp (sym a b ((nCoprimeIff _ _).mpr h)))
theorem rightIff : ∀ {k:Nat} {l:List Nat}, Nat.Coprime k (prodNat l) ↔ ∀ x∈l,Nat.Coprime k x := by
  intro k l; constructor
  · intro h x hx; exact flipCop (leftIff.mp (flipCop h) x hx)
  · intro h; exact flipCop (leftIff.mpr fun x hx=>flipCop (h x hx))
end Peanlib.CopListExact
#print axioms Peanlib.CopListExact.leftIff
#print axioms Peanlib.CopListExact.rightIff
