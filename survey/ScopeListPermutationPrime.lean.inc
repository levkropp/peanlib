namespace Peanlib.ScopeListSum
open Peanlib.ListPermRecClean
universe u v w
theorem permMapCF {α:Type u} {β:Type v} (f:α→β) {l r:List α} (p:l.Perm r) : (l.map f).Perm (r.map f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>exact ih.cons (f a)
  | swap a b l=>exact List.Perm.swap (f a) (f b) _
  | trans p q ih1 ih2=>exact ih1.trans ih2
theorem permFlatAppendCF {α:Type u} {β:Type v} (f:α→List β) (l r:List α) : (l++r).flatMap f=l.flatMap f++r.flatMap f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change f a++(l++r).flatMap f=(f a++l.flatMap f)++r.flatMap f; rw [ih,rotAppendAssoc]
theorem permFlatRightCF {α:Type u} {β:Type v} (f:α→List β) {l r:List α} (p:l.Perm r) : (l.flatMap f).Perm (r.flatMap f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>exact ih.append_left (f a)
  | swap a b l=>
    change (f b++(f a++l.flatMap f)).Perm (f a++(f b++l.flatMap f))
    rw [←rotAppendAssoc,←rotAppendAssoc]
    exact (permAppendCommCF (f b) (f a)).append_right _
  | trans p q ih1 ih2=>exact ih1.trans ih2
theorem permFlatLeftCF {α:Type u} {β:Type v} (l:List α) (f g:α→List β) (h:∀ a∈l,(f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>exact (h a (List.Mem.head _)).append (ih (fun b hb=>h b (List.Mem.tail _ hb)))
theorem permFlatSplitCF {α:Type u} {β:Type v} (l:List α) (f g:α→List β) :
    (l.flatMap fun x=>f x++g x).Perm (l.flatMap f++l.flatMap g) := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>
    change ((f a++g a)++l.flatMap (fun x=>f x++g x)).Perm ((f a++l.flatMap f)++(g a++l.flatMap g))
    apply ((ih.append_left (f a++g a))).trans
    rw [rotAppendAssoc,rotAppendAssoc]
    apply List.Perm.append_left
    rw [←rotAppendAssoc,←rotAppendAssoc]
    exact (permAppendCommCF (g a) (l.flatMap f)).append_right _
theorem permFlatSingletonCF {α:Type u} {β:Type v} (f:α→β) (l:List α) : l.flatMap (fun x=>[f x])=l.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem permFlatAssocCF {α:Type u} {β:Type v} {γ:Type w} (f:α→List β) (g:β→List γ) (l:List α) :
    (l.flatMap f).flatMap g=l.flatMap (fun x=>(f x).flatMap g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change (f a++l.flatMap f).flatMap g=(f a).flatMap g++l.flatMap (fun x=>(f x).flatMap g);rw [permFlatAppendCF,ih]
theorem permPrimeSegmentCF {α:Type u} (a b c:α) (l:List α) :
    ((List.permutations'Aux a l).map (List.cons c)).flatMap (List.permutations'Aux b) |>.Perm
       ((List.permutations'Aux a l).map (fun x=>b::c::x)++((List.permutations'Aux a l).flatMap (List.permutations'Aux b)).map (List.cons c)) := by
  rw [permFlatMapMapCF]
  change ((List.permutations'Aux a l).flatMap (fun x=>[b::c::x]++(List.permutations'Aux b x).map (List.cons c))).Perm _
  have h:=permFlatSplitCF (List.permutations'Aux a l) (fun x=>[b::c::x]) (fun x=>(List.permutations'Aux b x).map (List.cons c))
  rw [permFlatSingletonCF,←permMapFlatMapCF] at h
  exact h
theorem permPrimeDoublePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l:List α) :
    ((List.permutations'Aux a l).flatMap (List.permutations'Aux b)).Perm ((List.permutations'Aux b l).flatMap (List.permutations'Aux a)) := by
  induction l with
  | nil=>exact List.Perm.swap [a,b] [b,a] []
  | cons c l ih=>
    change ((b::a::c::l)::(a::b::c::l)::(((List.permutations'Aux b l).map (List.cons c)).map (List.cons a)++((List.permutations'Aux a l).map (List.cons c)).flatMap (List.permutations'Aux b))).Perm
      ((a::b::c::l)::(b::a::c::l)::(((List.permutations'Aux a l).map (List.cons c)).map (List.cons b)++((List.permutations'Aux b l).map (List.cons c)).flatMap (List.permutations'Aux a)))
    apply List.Perm.swap'
    rw [←basicMapComposePA shift unshift zero,←basicMapComposePA shift unshift zero]
    apply (List.Perm.append_left _ (permPrimeSegmentCF a b c l)).trans
    apply List.Perm.trans _ (List.Perm.append_left _ (permPrimeSegmentCF b a c l)).symm
    rw [←rotAppendAssoc,←rotAppendAssoc]
    exact (permAppendCommCF _ _).append (permMapCF (List.cons c) ih)
theorem permPrimeTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {s t:List α} (p:s.Perm t) :
    s.permutations'.Perm t.permutations' := by
  induction p with
  | nil=>exact List.Perm.refl _
  | cons a p ih=>exact permFlatRightCF (List.permutations'Aux a) ih
  | swap a b l=>
    change ((l.permutations'.flatMap (List.permutations'Aux a)).flatMap (List.permutations'Aux b)).Perm ((l.permutations'.flatMap (List.permutations'Aux b)).flatMap (List.permutations'Aux a))
    rw [permFlatAssocCF,permFlatAssocCF]
    exact permFlatLeftCF _ _ _ (fun x _=>permPrimeDoublePA shift unshift zero a b x)
  | trans p q ih1 ih2=>exact ih1.trans ih2
end Peanlib.ScopeListSum
