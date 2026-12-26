import OrderView
import FactorSublistExact
import FactorSubpermExact
namespace Peanlib.PNatFactorOrderExact
open Peanlib.ScopeListSum Peanlib.PNatFactorsView Peanlib.PNatFactorFactory Peanlib.PNatFactorCountView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ {n k:Nat}, n∣k → k≠0 → List.Sublist (cleanPrimeFactorsList n) (cleanPrimeFactorsList k)))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name := `Peanlib.PNatFactorOrderExact.sublistUnified,levelParams := [],type := t,value := mkConst `FactorSublistPA.ScopeListSum.digits_exact_dvd})
  let u ← Elab.Term.elabType (← `(∀ {a b:Nat}, a≠0 → List.Subperm (cleanPrimeFactorsList a) (cleanPrimeFactorsList b) → a∣b))
  let u ← instantiateMVars u
  addDecl (.thmDecl {name := `Peanlib.PNatFactorOrderExact.subpermUnified,levelParams := [],type := u,value := mkConst `FactorSubpermPA.ScopeListSum.digits_exact_dvd_of})

theorem fromNatValues : ∀ l:List Nat, ∀ h:∀ p:Nat,p∈l → factorPrime p, (fromNat l h).map Subtype.val=l
  | [],_ => rfl
  | a::l,h => congrArg (List.cons a) (fromNatValues l (fun p hp=>h p (.tail a hp)))

theorem sublistMap (f:α → β) {a b:List α} (h:a.Sublist b) : (a.map f).Sublist (b.map f) := by
  induction h with
  | slnil=>exact .slnil
  | cons a _ ih=>exact .cons (f a) ih
  | cons_cons a _ ih=>exact .cons_cons (f a) ih

theorem permMap (f:α → β) {a b:List α} (h:a.Perm b) : (a.map f).Perm (b.map f) := by
  induction h with
  | nil=>exact .nil
  | cons a _ ih=>exact .cons (f a) ih
  | swap a b l=>exact .swap (f a) (f b) (l.map f)
  | trans _ _ ih1 ih2=>exact .trans ih1 ih2

theorem permRefl : ∀ l:List α,l.Perm l
  | []=>.nil
  | a::l=>.cons a (permRefl l)

theorem fromNatSublist {a b:List Nat} (h:a.Sublist b) :
    ∀ (ha:∀ p:Nat,p∈a → factorPrime p) (hb:∀ p:Nat,p∈b → factorPrime p),
    (fromNat a ha).Sublist (fromNat b hb) := by
  induction h with
  | slnil=>intro ha hb; exact .slnil
  | cons x hh ih=>
    intro ha hb
    exact .cons ⟨x,hb x (.head _)⟩ (ih ha (fun p h=>hb p (.tail x h)))
  | cons_cons x hh ih=>
    intro ha hb
    exact .cons_cons ⟨x,hb x (.head _)⟩ (ih (fun p h=>ha p (.tail x h)) (fun p h=>hb p (.tail x h)))

theorem projectSubperm {a b:List Nat} {ha:∀ p:Nat,p∈a → factorPrime p} {hb:∀ p:Nat,p∈b → factorPrime p}
    (h:List.Subperm (fromNat a ha) (fromNat b hb)) : List.Subperm a b := by
  obtain ⟨l,hp,hs⟩:=h
  refine ⟨l.map Subtype.val,?_,?_⟩
  · exact (fromNatValues a ha) ▸ permMap Subtype.val hp
  · exact (fromNatValues b hb) ▸ sublistMap Subtype.val hs

theorem factorLe {m n:PNat} : List.Subperm (factorPrimeList m) (factorPrimeList n) ↔ pDvd m n := by
  constructor
  · intro h
    exact (pDvdIff m n).mp (subpermUnified (Nat.ne_of_gt m.property) (projectSubperm h))
  · intro h
    have h' := sublistUnified ((pDvdIff m n).mpr h) (Nat.ne_of_gt n.property)
    exact ⟨factorPrimeList m,permRefl _,fromNatSublist h' (factorMembership m) (factorMembership n)⟩
end Peanlib.PNatFactorOrderExact
#print axioms Peanlib.PNatFactorOrderExact.factorLe
