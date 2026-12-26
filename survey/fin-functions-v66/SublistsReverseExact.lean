import SublistsComplementExact
namespace Peanlib.SublistsReverseExact
open Peanlib.NatRangeExact Peanlib.SublistsMembershipExact Peanlib.SublistsRelationsExact Peanlib.SublistsComplementExact Peanlib.RevzipExact Peanlib.InitsTailsExact Peanlib.InitsTailsRelations Peanlib.ReplicateExact Peanlib.PrefixExact

theorem flatMapMap {α:Type u} {β:Type v} {γ:Type w} (l:List α) (f:α→β) (g:β→List γ) : (l.map f).flatMap g=l.flatMap (fun a=>g (f a)) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.append (g (f a))) ih

theorem flatMapFlatMap {α:Type u} {β:Type v} {γ:Type w} (l:List α) (f:α→List β) (g:β→List γ) : (l.flatMap f).flatMap g=l.flatMap (fun a=>(f a).flatMap g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change (f a++l.flatMap f).flatMap g=(f a).flatMap g++l.flatMap (fun a=>(f a).flatMap g);rw [flatAppend,ih]

theorem mapFlatten {α:Type u} {β:Type v} {γ:Type w} (l:List α) (f:α→List β) (g:β→γ) : (l.flatMap f).map g=l.flatMap (fun a=>(f a).map g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change (f a++l.flatMap f).map g=(f a).map g++l.flatMap (fun a=>(f a).map g);rw [Peanlib.InitsTailsRelations.mapAppend,ih]

theorem appendSublists {α:Type u} (l r:List α) : (l++r).sublists=r.sublists.flatMap (fun x=>l.sublists.map (fun y=>y++x)) := by
  induction l with
  | nil=>
    change r.sublists=r.sublists.flatMap (fun x=>[x]);induction r.sublists with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
  | cons a l ih=>
    change (l++r).sublists.flatMap (fun x=>[x,a::x])=r.sublists.flatMap (fun x=>(l.sublists.flatMap (fun y=>[y,a::y])).map (fun y=>y++x))
    rw [ih,flatMapFlatMap]
    induction r.sublists with
    | nil=>rfl
    | cons x q iq=>
      change ((l.sublists.map (fun y=>y++x)).flatMap (fun z=>[z,a::z]))++_ = ((l.sublists.flatMap (fun y=>[y,a::y])).map (fun z=>z++x))++_
      rw [flatMapMap,mapFlatten]
      exact congrArg (List.append (l.sublists.flatMap (fun y=>[y++x,a::(y++x)]))) iq

theorem mapIdentity {α:Type u} (l:List α) (f:α→α) (h:∀ a,f a=a) : l.map f=l := by
  induction l with | nil=>rfl | cons a l ih=>change f a::l.map f=a::l;rw [h a,ih]

theorem appendNilLocal {α:Type u} (l:List α) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem concatSublists {α:Type u} (l:List α) (a:α) : (l++[a]).sublists=l.sublists++l.sublists.map (fun x=>x++[a]) := by
  rw [appendSublists]
  change l.sublists.map (fun y=>y++[]) ++ (l.sublists.map (fun y=>y++[a])++[])=_
  rw [mapIdentity _ _ appendNilLocal,appendNilLocal]

theorem reverseAll (c:RangeCert) {α:Type u} (l:List α) : l.reverse.sublists=l.sublists'.map List.reverse := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [reverseCons,concatSublists,primeCons c,Peanlib.InitsTailsRelations.mapAppend,ih]
    rw [Peanlib.InitsTailsRelations.mapMap,Peanlib.InitsTailsRelations.mapMap]
    apply congrArg (List.append (l.sublists'.map List.reverse))
    exact Peanlib.InitsTailsRelations.mapCongr _ _ _ (fun x=>(reverseCons a x).symm)

theorem allEqPrime (c:RangeCert) {α:Type u} (l:List α) : l.sublists=l.reverse.sublists'.map List.reverse := by
  have h:=reverseAll c l.reverse
  rw [Peanlib.RevzipExact.reverseReverse] at h
  exact h

theorem reversePrime (c:RangeCert) {α:Type u} (l:List α) : l.reverse.sublists'=l.sublists.map List.reverse := by
  rw [allEqPrime c l,Peanlib.InitsTailsRelations.mapMap,mapIdentity _ _ Peanlib.RevzipExact.reverseReverse]

theorem primeEqAll (c:RangeCert) {α:Type u} (l:List α) : l.sublists'=l.reverse.sublists.map List.reverse := by
  have h:=reversePrime c l.reverse
  rw [Peanlib.RevzipExact.reverseReverse] at h
  exact h

#print axioms appendSublists
#print axioms concatSublists
#print axioms reverseAll
#print axioms allEqPrime
#print axioms reversePrime
#print axioms primeEqAll
end Peanlib.SublistsReverseExact
