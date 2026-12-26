import PrefixRelationsExact
namespace Peanlib.PrefixOrderExact
open Peanlib.NatRangeExact Peanlib.PrefixExact Peanlib.PrefixRelationsExact

theorem prefixRefl {α:Type u} (l:List α) : List.IsPrefix l l := ⟨[],Peanlib.TakeBoundaryExact.appNil l⟩
theorem suffixRefl {α:Type u} (l:List α) : List.IsSuffix l l := ⟨[],rfl⟩
theorem infixRefl {α:Type u} (l:List α) : List.IsInfix l l := ⟨[],[],Peanlib.TakeBoundaryExact.appNil l⟩

theorem prefixTrans {α:Type u} (l m r:List α) (h:List.IsPrefix l m) (g:List.IsPrefix m r) : List.IsPrefix l r := by
  obtain ⟨u,e⟩:=h;obtain ⟨v,f⟩:=g
  exact ⟨u++v,(appendAssoc l u v).symm.trans ((congrArg (fun k=>k++v) e).trans f)⟩
theorem suffixTrans {α:Type u} (l m r:List α) (h:List.IsSuffix l m) (g:List.IsSuffix m r) : List.IsSuffix l r := by
  obtain ⟨u,e⟩:=h;obtain ⟨v,f⟩:=g
  exact ⟨v++u,(appendAssoc v u l).trans ((congrArg (List.append v) e).trans f)⟩
theorem infixTrans {α:Type u} (l m r:List α) (h:List.IsInfix l m) (g:List.IsInfix m r) : List.IsInfix l r := by
  obtain ⟨s,t,e⟩:=h;obtain ⟨u,v,f⟩:=g
  refine ⟨u++s,t++v,?_⟩
  calc
    ((u++s)++l)++(t++v) = (((u++s)++l)++t)++v := (appendAssoc ((u++s)++l) t v).symm
    _ = ((u++(s++l))++t)++v := congrArg (fun q=>(q++t)++v) (appendAssoc u s l)
    _ = (u++((s++l)++t))++v := congrArg (fun q=>q++v) (appendAssoc u (s++l) t)
    _ = (u++m)++v := congrArg (fun q=>(u++q)++v) e
    _ = r := f

theorem prefixAnti (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) (g:List.IsPrefix r l) : l=r :=
  prefixEqLen c l r h (Nat.le_antisymm (prefixLen h) (prefixLen g))
theorem suffixAnti (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsSuffix l r) (g:List.IsSuffix r l) : l=r := by
  obtain ⟨n,_,e⟩:=suffixSplit c l r h
  exact suffixEqLen l r ⟨r.take n,e.symm⟩ (Nat.le_antisymm (suffixLen h) (suffixLen g))

theorem prefixOrder (c:RangeCert) {α:Type u} : IsPartialOrder (List α) List.IsPrefix where
  refl := prefixRefl
  trans := prefixTrans
  antisymm := prefixAnti c

theorem suffixOrder (c:RangeCert) {α:Type u} : IsPartialOrder (List α) List.IsSuffix where
  refl := suffixRefl
  trans := suffixTrans
  antisymm := suffixAnti c

theorem infixOrder (c:RangeCert) {α:Type u} : IsPartialOrder (List α) List.IsInfix where
  refl := infixRefl
  trans := infixTrans
  antisymm := infixAnti c
end Peanlib.PrefixOrderExact
#print axioms Peanlib.PrefixOrderExact.prefixRefl
#print axioms Peanlib.PrefixOrderExact.suffixRefl
#print axioms Peanlib.PrefixOrderExact.infixRefl
#print axioms Peanlib.PrefixOrderExact.prefixTrans
#print axioms Peanlib.PrefixOrderExact.suffixTrans
#print axioms Peanlib.PrefixOrderExact.infixTrans
#print axioms Peanlib.PrefixOrderExact.prefixAnti
#print axioms Peanlib.PrefixOrderExact.suffixAnti
#print axioms Peanlib.PrefixOrderExact.prefixOrder
#print axioms Peanlib.PrefixOrderExact.suffixOrder
#print axioms Peanlib.PrefixOrderExact.infixOrder