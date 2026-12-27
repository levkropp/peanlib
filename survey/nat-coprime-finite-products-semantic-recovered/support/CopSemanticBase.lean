import CopListAux
import Mathlib.Algebra.BigOperators.Fin
import Lean.Util.CollectAxioms
namespace Peanlib.CopSemanticBase
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.CopListExact
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev Coded := Peanlib.CopListExact.Law
abbrev ListLaw := ∀ (l:List Nat)(k:Nat),Nat.Coprime (prodNat l) k ↔ ∀ x∈l,Nat.Coprime x k
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "actual PA export missing"
  let ty:=mkConst `Peanlib.CopSemanticBase.Coded
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "closed PA law type mismatch"
  addDecl (.thmDecl {name:=`Peanlib.CopSemanticBase.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem appendTarget : AppendLaw := by
  intro a b n y no
  apply Peanlib.CopListExact.laws
  intro app _
  exact app a b n y no

theorem lawToList : Coded→ListLaw := by
  intro law l k; constructor
  · intro h x hx
    obtain ⟨i,hi,e⟩:=memRead hx
    apply Decidable.byContradiction; intro deny
    apply withProdTable appendTarget l; intro a b c d ht pt st ps en tab
    have cert := law a b c d l.length k (prodNat l) ht pt st ps en
    apply cert; intro _ toAll
    have hcell:=tab i ((nLtIff _ _).mpr hi)
    exact deny (e ▸ (nCoprimeIff _ _).mp (toAll ((nCoprimeIff _ _).mpr h) i (readNat l i) ((nLtIff _ _).mpr hi) hcell))
  · intro h; apply Decidable.byContradiction; intro deny
    apply withProdTable appendTarget l; intro a b c d ht pt st ps en tab
    have cert := law a b c d l.length k (prodNat l) ht pt st ps en
    apply cert; intro fromAll _
    apply deny; apply (nCoprimeIff _ _).mp; apply fromAll; intro i x hi cell
    have eq:=cellUnique cell (tab i hi)
    exact eq.symm ▸ (nCoprimeIff _ _).mpr (h _ (readNatMem l i ((nLtIff _ _).mp hi)))

def decode (a b i:Nat):Nat := a%modulus b i
theorem readCell (a b i:Nat):Cell a b i (decode a b i) := by
  intro bad
  apply bad ((nLtIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  intro deny
  exact deny (a/modulus b i) (Nat.div_add_mod' a (modulus b i)).symm
def prodPrefix (r:Nat→Nat):Nat→Nat
  | 0=>1
  | i+1=>prodPrefix r i*r i
def decodeList (a b n:Nat):List Nat := (List.range n).map (decode a b)
theorem prodListPrefix (a b n:Nat):prodNat (decodeList a b n)=prodPrefix (decode a b) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have e:decodeList a b (n+1)=decodeList a b n++[decode a b n]:=by
      unfold decodeList
      simp [List.range_succ,List.map_append]
    change (decodeList a b (n+1)).prod=_
    change (decodeList a b n).prod=_ at ih
    rw [e,List.prod_append_nat,ih,prodPrefix]
    simp

theorem productRead (a b c d n:Nat)(h0:Cell c d 0 1)(step:ProdStep a b c d n):
    ∀ i≤n,Cell c d i (prodPrefix (decode a b) i) := by
  intro i
  induction i with
  | zero=>intro _;exact h0
  | succ i ih=>
    intro hi
    have live:NLt i n:=(nLtIff _ _).mpr hi
    exact step i _ _ live (ih (Nat.le_trans (Nat.le_succ i) hi)) (readCell a b i)

theorem listToLaw : ListLaw→Coded := by
  intro list a b c d n k p _ _ h0 step he h
  let l:=decodeList a b n
  have hp:prodNat l=p:=(prodListPrefix a b n).trans (cellUnique (productRead a b c d n h0 step n (Nat.le_refl n)) he)
  have iffAll:AllCode a b n k↔∀ x∈l,Nat.Coprime x k:=by
    constructor
    · intro all x hx
      obtain ⟨i,hi,eq⟩:=List.mem_map.mp hx
      have hi':NLt i n:=(nLtIff _ _).mpr (List.mem_range.mp hi)
      exact eq ▸ (nCoprimeIff _ _).mp (all i _ hi' (readCell a b i))
    · intro all i x hi hx
      have hm:decode a b i∈l:=List.mem_map_of_mem (List.mem_range.mpr ((nLtIff _ _).mp hi))
      exact (cellUnique hx (readCell a b i)).symm ▸ (nCoprimeIff _ _).mpr (all _ hm)
  have listIff:=list l k
  have iffProd:Cop p k↔Nat.Coprime (prodNat l) k:=by rw [hp];exact nCoprimeIff _ _
  exact h (fun all=>iffProd.mpr (listIff.mpr (iffAll.mp all))) (fun cop=>iffAll.mpr (listIff.mp (iffProd.mp cop)))
end Peanlib.CopSemanticBase
#print axioms Peanlib.CopSemanticBase.codedTarget
#print axioms Peanlib.CopSemanticBase.lawToList
#print axioms Peanlib.CopSemanticBase.listToLaw
