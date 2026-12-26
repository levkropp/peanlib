import InitsTailsExact
namespace Peanlib.InitsTailsRelations
open Peanlib.InitsTailsExact Peanlib.NatRangeExact Peanlib.RevzipExact

theorem headShape {α:Type u} (l:List α) (h:0<l.length) (a:α) (ha:l.get ⟨0,h⟩=a) : l=a::l.tail := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons b l=>exact congrArg (fun x=>x::l) ha

theorem initsHead (c:RangeCert) {α:Type u} (l:List α) : l.inits=[]::l.inits.tail := by
  have h:0<l.inits.length:=Eq.mpr (congrArg (Nat.lt 0) (initsLen c l)) (Nat.succ_pos _)
  exact headShape l.inits h [] (getInits c l 0 h)
theorem tailsHead (c:RangeCert) {α:Type u} (l:List α) : l.tails=l::l.tails.tail := by
  have h:0<l.tails.length:=Eq.mpr (congrArg (Nat.lt 0) (tailsLen c l)) (Nat.succ_pos _)
  exact headShape l.tails h l (getTails c l 0 h)

theorem mapId {α:Type u} (l:List α) : l.map id=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem mapAppend {α:Type u} {β:Type v} (l r:List α) (f:α→β) : (l++r).map f=l.map f++r.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih

theorem mapMap {α:Type u} {β:Type v} {γ:Type w} (l:List α) (f:α→β) (g:β→γ) : (l.map f).map g=l.map (fun x=>g (f x)) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (g (f a))) ih

theorem mapCongr {α:Type u} {β:Type v} (l:List α) (f g:α→β) (h:∀ a,f a=g a) : l.map f=l.map g := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg₂ List.cons (h a) ih

theorem mapReverse {α:Type u} {β:Type v} (l:List α) (f:α→β) : l.reverse.map f=(l.map f).reverse := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [reverseCons,mapAppend,ih]
    exact (reverseCons (f a) (l.map f)).symm

theorem tailsAppend (c:RangeCert) {α:Type u} (s t:List α) : (s++t).tails=(s.tails.map (fun l=>l++t))++t.tails.tail := by
  induction s with
  | nil=>exact tailsHead c t
  | cons a s ih=>exact congrArg (List.cons (a::s++t)) ih

theorem initsAppend (c:RangeCert) {α:Type u} (s t:List α) : (s++t).inits=s.inits++t.inits.tail.map (fun l=>s++l) := by
  induction s with
  | nil=>exact (initsHead c t).trans (congrArg (List.cons []) (mapId t.inits.tail).symm)
  | cons a s ih=>
    change []::((s++t).inits.map (List.cons a))=[]::(s.inits.map (List.cons a)++t.inits.tail.map (fun l=> (a::s)++l))
    rw [ih,mapAppend,mapMap]
    rfl

theorem initsDual (c:RangeCert) {α:Type u} (l:List α) : l.inits=(l.reverse.tails.map List.reverse).reverse := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [reverseCons,tailsAppend c,mapAppend,reverseAppend,mapMap]
    change []::(l.inits.map (List.cons a))=[]::(l.reverse.tails.map (fun t=>(t++[a]).reverse)).reverse
    have e:=mapCongr l.reverse.tails (fun t=>(t++[a]).reverse) (fun t=>a::t.reverse) (fun t=>reverseAppend t [a])
    rw [e,←mapMap l.reverse.tails List.reverse (List.cons a),←mapReverse _ (List.cons a),←ih]

theorem revMapRev (l:List (List α)) : (l.map List.reverse).map List.reverse=l := by
  rw [mapMap]
  exact (mapCongr l _ id (fun t=>reverseReverse t)).trans (mapId l)

theorem tailsDual (c:RangeCert) {α:Type u} (l:List α) : l.tails=(l.reverse.inits.map List.reverse).reverse := by
  have e:=initsDual c l.reverse
  rw [reverseReverse] at e
  rw [e,mapReverse,revMapRev,reverseReverse]

theorem initsReverse (c:RangeCert) {α:Type u} (l:List α) : l.reverse.inits=(l.tails.map List.reverse).reverse :=
  (initsDual c l.reverse).trans (congrArg (fun t=>(t.tails.map List.reverse).reverse) (reverseReverse l))
theorem tailsReverse (c:RangeCert) {α:Type u} (l:List α) : l.reverse.tails=(l.inits.map List.reverse).reverse :=
  (tailsDual c l.reverse).trans (congrArg (fun t=>(t.inits.map List.reverse).reverse) (reverseReverse l))

theorem reverseInitsMap (c:RangeCert) {α:Type u} (l:List α) : l.inits.map List.reverse=l.reverse.tails.reverse := by
  rw [initsDual c l,mapReverse,revMapRev]

theorem reverseTailsMap (c:RangeCert) {α:Type u} (l:List α) : l.tails.map List.reverse=l.reverse.inits.reverse := by
  rw [tailsDual c l,mapReverse,revMapRev]
end Peanlib.InitsTailsRelations
#print axioms Peanlib.InitsTailsRelations.headShape
#print axioms Peanlib.InitsTailsRelations.initsHead
#print axioms Peanlib.InitsTailsRelations.tailsHead
#print axioms Peanlib.InitsTailsRelations.mapId
#print axioms Peanlib.InitsTailsRelations.mapAppend
#print axioms Peanlib.InitsTailsRelations.mapMap
#print axioms Peanlib.InitsTailsRelations.mapCongr
#print axioms Peanlib.InitsTailsRelations.mapReverse
#print axioms Peanlib.InitsTailsRelations.tailsAppend
#print axioms Peanlib.InitsTailsRelations.initsAppend
#print axioms Peanlib.InitsTailsRelations.initsDual
#print axioms Peanlib.InitsTailsRelations.revMapRev
#print axioms Peanlib.InitsTailsRelations.tailsDual
#print axioms Peanlib.InitsTailsRelations.initsReverse
#print axioms Peanlib.InitsTailsRelations.tailsReverse
#print axioms Peanlib.InitsTailsRelations.reverseInitsMap
#print axioms Peanlib.InitsTailsRelations.reverseTailsMap