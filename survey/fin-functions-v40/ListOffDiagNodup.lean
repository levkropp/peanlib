import ListOffDiagIndex
namespace Peanlib.ListOffDiagNodup
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.ListNodupCount
open Peanlib.ListOffDiagIndex
theorem eraseNodup (c:Cert) {α:Type u} (l:List α) (k:Nat) (h:l.Nodup) : (l.eraseIdx k).Nodup := by
  induction l generalizing k with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    cases h with
    | cons hn hl=>
      cases k with
      | zero=>exact hl
      | succ k=>
        apply List.Pairwise.cons
        · intro b hb e
          obtain ⟨j,_,he⟩:=eraseOrigin c l k b hb
          exact hn b (he ▸ getOrigin l j) e
        · exact ih k hl
theorem mapNodup {α:Type u} {β:Type v} (f:α→β) (hf:Function.Injective f) (l:List α) (h:l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    cases h with
    | cons hn hl=>
      apply List.Pairwise.cons
      · intro b hb e; obtain ⟨k,hk,he⟩:=mapOrigin f l b hb
        exact hn k hk (hf (e.trans he.symm))
      · exact ih hl
theorem appendNodup {α:Type u} (l1 l2:List α) (h1:l1.Nodup) (h2:l2.Nodup) (cross:∀ a∈l1,∀ b∈l2,a≠b) :
    (l1++l2).Nodup := by
  induction l1 with
  | nil=>exact h2
  | cons a l1 ih=>
    cases h1 with
    | cons hn hl=>
      apply List.Pairwise.cons
      · intro b hb e
        cases appendCases l1 l2 b hb with
        | inl h'=>exact hn b h' e
        | inr h'=>exact cross a (List.Mem.head _) b h' e
      · exact ih hl (fun a ha b hb=>cross a (List.Mem.tail _ ha) b hb)
theorem appendNodupRight {α:Type u} (l1 l2:List α) (h:(l1++l2).Nodup) : l2.Nodup := by
  induction l1 with
  | nil=>exact h
  | cons a l1 ih=>cases h with | cons _ hl=>exact ih hl
theorem appendCross {α:Type u} (l1 l2:List α) (h:(l1++l2).Nodup) : ∀ a∈l1,∀ b∈l2,a≠b := by
  induction l1 with
  | nil=>intro a ha; exact nomatch ha
  | cons a l1 ih=>
    cases h with
    | cons hn hl=>
      intro x hx y hy e
      cases hx with
      | head=>exact hn y (appendRightMem l1 l2 y hy) e
      | tail _ hx'=>exact ih hl x hx' y hy e
theorem flatNodup {α:Type u} {β:Type v} (xs:List α) (f:α→List β) (hn:xs.Nodup)
    (rows:∀ a∈xs,(f a).Nodup) (cross:∀ a∈xs,∀ b∈xs,a≠b→∀ x∈f a,∀ y∈f b,x≠y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil=>exact List.Pairwise.nil
  | cons a xs ih=>
    cases hn with
    | cons hh hl=>
      change (f a++xs.flatMap f).Nodup
      apply appendNodup
      · exact rows a (List.Mem.head _)
      · exact ih hl (fun b hb=>rows b (List.Mem.tail _ hb))
          (fun b hb d hd e=>cross b (List.Mem.tail _ hb) d (List.Mem.tail _ hd) e)
      · intro x hx y hy
        obtain ⟨b,hb,hy'⟩:=flatOrigin f xs y hy
        exact cross a (List.Mem.head _) b (List.Mem.tail _ hb) (hh b hb) x hx y hy'
theorem flatCross {α:Type u} {β:Type v} (xs:List α) (f:α→List β) (hn:(xs.flatMap f).Nodup)
    (a b:α) (ha:a∈xs) (hb:b∈xs) (hne:a≠b) : ∀ x∈f a,∀ y∈f b,x≠y := by
  induction xs with
  | nil=>exact nomatch ha
  | cons c xs ih=>
    change (f c++xs.flatMap f).Nodup at hn
    cases ha with
    | head=>
      cases hb with
      | head=>exact False.elim (hne rfl)
      | tail _ hb'=>
        intro x hx y hy
        exact appendCross (f _) (xs.flatMap f) hn x hx y (flatBack f xs _ y hb' hy)
    | tail c ha'=>
      cases hb with
      | head=>
        intro x hx y hy e
        exact appendCross (f _) (xs.flatMap f) hn y hy x (flatBack f xs _ x ha' hx) e.symm
      | tail _ hb'=>exact ih (appendNodupRight _ _ hn) ha' hb'
theorem zipNodup (c:Cert) {α:Type u} (l:List α) (k:Nat) (h:l.Nodup) : (l.zipIdx k).Nodup := by
  induction l generalizing k with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    cases h with
    | cons hn hl=>
      apply List.Pairwise.cons
      · intro p hp e
        obtain ⟨b,i⟩:=p
        obtain ⟨j,_,hj⟩:=zipOrigin c l (k+1) b i hp
        exact hn b (hj ▸ getOrigin l j) (congrArg Prod.fst e)
      · exact ih (k+1) hl
theorem zipSameFirst (c:Cert) {α:Type u} (l:List α) (h:l.Nodup) (p q:α×Nat) (hp:p∈l.zipIdx 0) (hq:q∈l.zipIdx 0) (e:p.1=q.1) : p=q := by
  obtain ⟨a,i⟩:=p;obtain ⟨b,j⟩:=q
  obtain ⟨k,hk,hka⟩:=zipOrigin c l 0 a i hp
  obtain ⟨m,hm,hmb⟩:=zipOrigin c l 0 b j hq
  have he:=nodupInjective l h (hka.trans (e.trans hmb.symm))
  exact Prod.ext e (hk.symm.trans ((congrArg (fun z:Fin l.length=>0+z.val) he).trans hm))
theorem offDiagNodup (c:Cert) {α:Type u} (l:List α) (h:l.Nodup) : l.offDiag.Nodup := by
  let f:α×Nat→List (α×α):=fun p=>(l.eraseIdx p.2).map (Prod.mk p.1)
  apply flatNodup (l.zipIdx 0) f (zipNodup c l 0 h)
  · intro p _
    exact mapNodup (Prod.mk p.1) (fun x y e=>congrArg Prod.snd e) _ (eraseNodup c l p.2 h)
  · intro p hp q hq hn a ha b hb e
    obtain ⟨x,hx,ex⟩:=mapOrigin (Prod.mk p.1) _ a ha
    obtain ⟨y,hy,ey⟩:=mapOrigin (Prod.mk q.1) _ b hb
    exact hn (zipSameFirst c l h p q hp hq (congrArg (fun z:α×α=>z.1) (ex.trans (e.trans ey.symm))))
theorem ofOffDiagNodup (c:Cert) {α:Type u} (l:List α) (h:l.offDiag.Nodup) : l.Nodup := by
  apply injectiveNodup l
  intro i j e
  by_cases hn:i.val=j.val
  · exact Fin.eq_of_val_eq hn
  · let p := (l.get i,i.val)
    let q := (l.get j,j.val)
    let f:α×Nat→List (α×α):=fun p=>(l.eraseIdx p.2).map (Prod.mk p.1)
    have hp:p∈l.zipIdx 0 := by
      change (l.get i,i.val)∈l.zipIdx 0
      exact (congrArg (Prod.mk (l.get i)) (Nat.zero_add i.val)) ▸ zipBack c l 0 i
    have hq:q∈l.zipIdx 0 := by
      change (l.get j,j.val)∈l.zipIdx 0
      exact (congrArg (Prod.mk (l.get j)) (Nat.zero_add j.val)) ▸ zipBack c l 0 j
    have hne:p≠q := fun eq=>hn (congrArg Prod.snd eq)
    have hpi:(l.get i,l.get j)∈f p := mapBack (Prod.mk (l.get i)) (l.eraseIdx i.val) (l.get j) (eraseBack c l i.val j (fun e=>hn e.symm))
    have hqj:(l.get j,l.get i)∈f q := mapBack (Prod.mk (l.get j)) (l.eraseIdx j.val) (l.get i) (eraseBack c l j.val i hn)
    have he:(l.get i,l.get j)=(l.get j,l.get i) := Prod.ext e e.symm
    exact False.elim (flatCross (l.zipIdx 0) f h p q hp hq hne _ hpi _ hqj he)
theorem offDiagNodupIff (c:Cert) {α:Type u} (l:List α) : l.offDiag.Nodup↔l.Nodup :=
  ⟨ofOffDiagNodup c l,offDiagNodup c l⟩
end Peanlib.ListOffDiagNodup
#print axioms Peanlib.ListOffDiagNodup.eraseNodup
#print axioms Peanlib.ListOffDiagNodup.mapNodup
#print axioms Peanlib.ListOffDiagNodup.appendNodup
#print axioms Peanlib.ListOffDiagNodup.appendNodupRight
#print axioms Peanlib.ListOffDiagNodup.appendCross
#print axioms Peanlib.ListOffDiagNodup.flatNodup
#print axioms Peanlib.ListOffDiagNodup.flatCross
#print axioms Peanlib.ListOffDiagNodup.zipNodup
#print axioms Peanlib.ListOffDiagNodup.zipSameFirst
#print axioms Peanlib.ListOffDiagNodup.offDiagNodup
#print axioms Peanlib.ListOffDiagNodup.ofOffDiagNodup
#print axioms Peanlib.ListOffDiagNodup.offDiagNodupIff
