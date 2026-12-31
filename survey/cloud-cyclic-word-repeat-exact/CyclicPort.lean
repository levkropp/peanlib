import WordPort
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
namespace Peanlib.CloudCyclicWord
open Peanlib.CloudFiniteWord Peanlib.CloudNatCastMapPrime
universe u
variable {A:Type u}
set_option linter.translateGenerateName false
private theorem lastAppendCons (l:List A) (x:A) (r:List A) : (l++x::r).getLast?=(x::r).getLast? := by
  refine wordIndCons (motive:=fun l=>(l++x::r).getLast?=(x::r).getLast?) l rfl ?_
  intro a l ih
  cases l
  · exact ih
  · exact ih
private theorem lastConcat (l:List A) (x:A) : (l++[x]).getLast?=some x :=
  lastAppendCons l x []
private theorem chainJoin {R:A→A→Prop} {l m:List A} (h1:l.IsChain R) (h2:m.IsChain R)
    (h:∀ x∈l.getLast?,∀ y∈m.head?,R x y) : (l++m).IsChain R := by
  refine wordIndCons (motive:=fun l=>l.IsChain R→(∀ x∈l.getLast?,∀ y∈m.head?,R x y)→(l++m).IsChain R) l ?_ ?_ h1 h
  · intro _ _; exact h2
  · intro x l ih hl hb
    cases l with
    | nil =>
      cases m with
      | nil=>exact List.IsChain.singleton _
      | cons y m=>exact List.IsChain.cons_cons (hb x rfl y rfl) h2
    | cons y l =>
      have h:=List.isChain_cons_cons.mp hl
      exact List.IsChain.cons_cons h.1 (ih h.2 hb)
@[to_additive cycleEndsAdd]
theorem cycleEndsMul {l:List (A×Bool)} {a b:A×Bool} :
    FreeGroup.IsCyclicallyReduced (b::l++[a]) ↔
    FreeGroup.IsReduced (b::l++[a]) ∧ (a.1=b.1 → a.2=b.2) := by
  change (FreeGroup.IsReduced (b::l++[a]) ∧ (∀ x∈(b::l++[a]).getLast?,∀ y∈(b::l++[a]).head?, x.1=y.1→x.2=y.2)) ↔ _
  have e:(b::l++[a]).getLast?=some a := lastConcat (b::l) a
  rw [e]
  constructor
  · intro h; exact ⟨h.1,h.2 a rfl b rfl⟩
  · intro h; refine ⟨h.1,?_⟩
    intro x hx y hy
    cases hx;cases hy;exact h.2
private theorem appendNil (l:List A) : l++[]=l := by
  refine wordIndCons (motive:=fun l=>l++[]=l) l rfl ?_
  intro a l ih;exact congrArg (List.cons a) ih
@[to_additive cycleRepeatAdd]
theorem cycleRepeatMul {l:List (A×Bool)} (h:FreeGroup.IsCyclicallyReduced l) (n:Nat) :
    FreeGroup.IsCyclicallyReduced (List.replicate n l).flatten := by
  cases l with
  | nil =>
    refine propagate (fun k=>FreeGroup.IsCyclicallyReduced (List.replicate k ([]:List (A×Bool))).flatten) ?_ ?_ n
    · exact ⟨List.IsChain.nil,fun _ h _ _=>by cases h⟩
    · intro k ih;rw [List.replicate_succ,List.flatten_cons]; exact ih
  | cons x l =>
    cases n with
    | zero => exact ⟨List.IsChain.nil,fun _ h _ _=>by cases h⟩
    | succ n =>
      have aux : ∀ k:Nat, FreeGroup.IsCyclicallyReduced (List.replicate (k+1) (x::l)).flatten ∧
          (List.replicate (k+1) (x::l)).flatten.head?=some x ∧
          (List.replicate (k+1) (x::l)).flatten.getLast?=(x::l).getLast? := by
        intro k
        refine propagate (fun k=>FreeGroup.IsCyclicallyReduced (List.replicate (k+1) (x::l)).flatten ∧
          (List.replicate (k+1) (x::l)).flatten.head?=some x ∧
          (List.replicate (k+1) (x::l)).flatten.getLast?=(x::l).getLast?) ?_ ?_ k
        · have e:(List.replicate (0+1) (x::l)).flatten=x::l := by
            rw [List.replicate_succ,List.flatten_cons]
            exact appendNil _
          rw [e];exact ⟨h,rfl,rfl⟩
        · intro k ih
          let t := (List.replicate (k+1) (x::l)).flatten
          have e:(List.replicate ((k+1)+1) (x::l)).flatten=(x::l)++t := by rw [List.replicate_succ,List.flatten_cons]
          rw [e]
          have ht: t.head?=some x := ih.2.1
          have hl:t.getLast?=(x::l).getLast? := ih.2.2
          have lastEq:((x::l)++t).getLast?=(x::l).getLast? := by
            cases et:t with
            | nil=> rw [et] at ht;cases ht
            | cons y ys=>rw [et] at hl;exact (lastAppendCons (x::l) y ys).trans hl
          refine ⟨⟨chainJoin h.1 ih.1.1 ?_,?_⟩,rfl,lastEq⟩
          · intro a ha b hb
            rw [ht] at hb
            exact h.2 a ha b hb
          · intro a ha b hb
            rw [lastEq] at ha
            exact h.2 a ha b hb
      exact (aux n).1
private theorem assoc (l m n:List A) : (l++m)++n=l++(m++n) := by
  refine wordIndCons (motive:=fun l=>(l++m)++n=l++(m++n)) l rfl ?_
  intro a l ih;exact congrArg (List.cons a) ih
private theorem chainSuffix {R:A→A→Prop} (l m:List A) (h:(l++m).IsChain R) : m.IsChain R := by
  refine wordIndCons (motive:=fun l=>(l++m).IsChain R→m.IsChain R) l id ?_ h
  intro a l ih h
  cases l with
  | nil =>
    cases m with
    | nil=>exact List.IsChain.nil
    | cons b m=>exact (List.isChain_cons_cons.mp h).2
  | cons b l=>exact ih (List.isChain_cons_cons.mp h).2
private theorem chainPrefix {R:A→A→Prop} (l m:List A) (h:(l++m).IsChain R) : l.IsChain R := by
  refine wordIndCons (motive:=fun l=>(l++m).IsChain R→l.IsChain R) l (fun _=>List.IsChain.nil) ?_ h
  intro a l ih h
  cases l with
  | nil=>exact List.IsChain.singleton _
  | cons b l=>exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h).1 (ih (List.isChain_cons_cons.mp h).2)
private theorem chainOverlap {R:A→A→Prop} (l m n:List A)
    (h:(l++m).IsChain R) (g:(m++n).IsChain R) (hm:m≠[]) : (l++m++n).IsChain R := by
  rw [assoc]
  refine wordIndCons (motive:=fun l=>(l++m).IsChain R→(l++(m++n)).IsChain R) l (fun _=>g) ?_ h
  intro a l ih h
  cases l with
  | nil=>
    cases m with
    | nil=>exact False.elim (hm rfl)
    | cons b m=>exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h).1 g
  | cons b l=>exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h).1 (ih (List.isChain_cons_cons.mp h).2)
private theorem flattenReplicateRight (n:Nat) (l:List A) :
    (List.replicate (n+1) l).flatten=(List.replicate n l).flatten++l := by
  refine propagate (fun n=>(List.replicate (n+1) l).flatten=(List.replicate n l).flatten++l) ?_ ?_ n
  · rw [List.replicate_succ,List.flatten_cons];exact appendNil _
  · intro n ih
    rw [List.replicate_succ,List.flatten_cons,ih]
    have e:(List.replicate (n+1) l).flatten=l++(List.replicate n l).flatten := by rw [List.replicate_succ,List.flatten_cons]
    rw [←assoc,(e.symm.trans ih)]
@[to_additive cycleContextAdd]
theorem cycleContextMul {l m r:List (A×Bool)} (h:FreeGroup.IsCyclicallyReduced m)
    (g:FreeGroup.IsReduced (l++m++r)) {n:Nat} (hn:n≠0):
    FreeGroup.IsReduced (l++(List.replicate n m).flatten++r) := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    cases m with
    | nil =>
      have e: (List.replicate (n+1) ([]:List (A×Bool))).flatten=[] := by
        refine propagate (fun k=>(List.replicate k ([]:List (A×Bool))).flatten=[]) rfl ?_ (n+1)
        intro k ih;rw [List.replicate_succ,List.flatten_cons];exact ih
      rw [e];exact g
    | cons x t =>
      let w:=x::t
      let rep:List (A×Bool):=(List.replicate (n+1) w).flatten
      have er:rep=w++(List.replicate n w).flatten := by change (List.replicate (n+1) w).flatten=_;rw [List.replicate_succ,List.flatten_cons]
      have er2:rep=(List.replicate n w).flatten++w := flattenReplicateRight n w
      have hn':rep≠[]:=by intro e;rw [er] at e;change x::(t++(List.replicate n w).flatten)=[] at e;cases e
      have hw:w≠[]:=by change x::t≠[];intro e;cases e
      have hleft:FreeGroup.IsReduced (l++w) := chainPrefix (l++w) r g
      have hright:FreeGroup.IsReduced (w++r) := by
        have gg:=g;rw [assoc] at gg;exact chainSuffix l (w++r) gg
      have hc:FreeGroup.IsReduced rep := (cycleRepeatMul h (n+1)).1
      have hp:FreeGroup.IsReduced (l++rep) := by
        rw [er] at hc ⊢
        rw [←assoc]
        exact chainOverlap l w ((List.replicate n w).flatten) hleft hc hw
      have hs:FreeGroup.IsReduced (rep++r) := by
        rw [er2] at hc ⊢
        exact chainOverlap ((List.replicate n w).flatten) w r hc hright hw
      exact chainOverlap l rep r hp hs hn'
end Peanlib.CloudCyclicWord
