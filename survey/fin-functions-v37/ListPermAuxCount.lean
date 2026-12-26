import ListCountMap
import Mathlib.Data.List.Permutation
namespace Peanlib.ListPermAuxCount
open Peanlib.ListNodupCount
open Peanlib.ListCountMap
open Peanlib.ListCountErase
theorem mapOrigin {α:Type u} {β:Type v} (f:α→β) (l:List α) (b:β) (h:b∈l.map f) : ∃ a∈l,f a=b := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih =>
    change b∈f a::l.map f at h
    cases h with
    | head=>exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h' =>
      obtain ⟨x,hx,e⟩:=ih h'; exact ⟨x,List.Mem.tail _ hx,e⟩
theorem auxCount (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l:List α) (x:α) :
    (List.permutations'Aux x l).count (x::l)=(l.takeWhile (fun y=>decide (x=y))).length+1 := by
  induction l with
  | nil =>
    change ([ [x] ]:List (List α)).count [x]=1
    rw [countStep,if_pos (beq_self_eq_true _)]; rfl
  | cons y l ih =>
    change ((x::y::l)::(List.permutations'Aux x l).map (List.cons y)).count (x::y::l)=_
    rw [countStep,if_pos (beq_self_eq_true _)]
    by_cases h:x=y
    · subst y
      have hc:=countMap c (List.permutations'Aux x l) (List.cons x) (fun s t e=> (List.cons.inj e).2) (x::l)
      rw [hc,ih]
      change 1+((l.takeWhile (fun y=>decide (x=y))).length+1)=(match decide (x=x) with | true=>x::l.takeWhile (fun y=>decide (x=y)) | false=>[]).length+1
      rw [decide_eq_true rfl, Nat.one_add]; rfl
    · have hn:(x::y::l)∉(List.permutations'Aux x l).map (List.cons y) := by
        intro hm
        obtain ⟨s,hs,e⟩:=mapOrigin (List.cons y) _ _ hm
        exact h (List.cons.inj e).1.symm
      rw [(countZero (listCert c) (x::y::l) _).mpr hn]
      change 1=(match decide (x=y) with | true=>y::l.takeWhile (fun z=>decide (x=z)) | false=>[]).length+1
      rw [decide_eq_false h]; rfl
end Peanlib.ListPermAuxCount
#print axioms Peanlib.ListPermAuxCount.mapOrigin
#print axioms Peanlib.ListPermAuxCount.auxCount

open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some c:=env.find? `Peanlib.ListPermAuxCount.auxCount | throwError "missing"
  for n in (c.value?.getD default).getUsedConstants do
    let axs ← Lean.collectAxioms n
    if !axs.isEmpty then IO.println (toString n++" "++toString axs)
