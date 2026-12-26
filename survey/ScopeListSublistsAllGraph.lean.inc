
namespace Peanlib.ScopeListSum
universe u v w
theorem subFlatAppendPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (f:α→List β) (l r:List α) :
    (l++r).flatMap f=l.flatMap f++r.flatMap f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change f a++(l++r).flatMap f=(f a++l.flatMap f)++r.flatMap f
    rw [ih]
    exact (basicAppendAssocPA shift zero _ _ _).symm
theorem subFlatAssocPA {α:Type u} {β:Type v} {γ:Type w} (shift:VecShift) (zero:VecZero)
    (f:α→List β) (g:β→List γ) (l:List α) : (l.flatMap f).flatMap g=l.flatMap (fun a=>(f a).flatMap g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a++l.flatMap f).flatMap g=(f a).flatMap g++l.flatMap (fun a=>(f a).flatMap g)
    rw [subFlatAppendPA shift zero,ih]
theorem subFlatMapInputPA {α:Type u} {β:Type v} {γ:Type w} (_shift:VecShift) (_zero:VecZero)
    (f:α→β) (g:β→List γ) (l:List α) : (l.map f).flatMap g=l.flatMap (fun a=>g (f a)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.append (g (f a))) ih
theorem subFlatMapOutPA {α:Type u} {β:Type v} {γ:Type w} (_shift:VecShift) (_zero:VecZero)
    (f:α→List β) (g:β→γ) (l:List α) : (l.flatMap f).map g=l.flatMap (fun a=>(f a).map g) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a++l.flatMap f).map g=(f a).map g++l.flatMap (fun a=>(f a).map g)
    rw [permAuxMapAppendCF,ih]
theorem subFlatCongrPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (f g:α→List β) (l:List α) (h:∀ a∈l,f a=g a) : l.flatMap f=l.flatMap g := by
  rw [←flattenMapCF,←flattenMapCF,basicMapCongrPA shift unshift zero l f g h]
def subAllTrace {α:Type u} : List α→List (List α)
  | []=>[[]]
  | a::l=> (subAllTrace l).flatMap (fun s=>[s,a::s])
theorem subAllTracePA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) :
    l.sublists=subAllTrace l := by
  induction l with
  | nil=>
    apply basicExtGetPA shift zero _ _ rfl
    intro i hi _
    cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ hi))
  | cons a l ih=>
    change l.sublists.flatMap (fun s=>[s,a::s])=(subAllTrace l).flatMap (fun s=>[s,a::s])
    exact congrArg (fun t:List (List α)=>t.flatMap (fun s=>[s,a::s])) ih
theorem subAllConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (a:α) (l:List α) :
    (a::l).sublists=l.sublists.flatMap (fun s=>[s,a::s]) :=
  (subAllTracePA shift zero (a::l)).trans (congrArg (fun t:List (List α)=>t.flatMap (fun s=>[s,a::s])) (subAllTracePA shift zero l).symm)
theorem subAllNilPA {α:Type u} (shift:VecShift) (zero:VecZero) : ([]:List α).sublists=[[]] := subAllTracePA shift zero []
theorem subAllSinglePA {α:Type u} (shift:VecShift) (zero:VecZero) (a:α) : [a].sublists=[[],[a]] := subAllTracePA shift zero [a]
theorem subAllAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:List α) :
    (l++r).sublists=r.sublists.flatMap (fun x=>l.sublists.map (fun s=>s++x)) := by
  induction l with
  | nil=>
    change r.sublists=r.sublists.flatMap (fun x=>[x])
    exact ((basicFlatMapPurePA shift unshift zero id r.sublists).trans (permMapIdCF _)).symm
  | cons a l ih=>
    change (a::(l++r)).sublists=_
    rw [subAllConsPA shift zero,ih,subFlatAssocPA shift zero,subAllConsPA shift zero]
    apply subFlatCongrPA shift unshift zero
    intro x _
    rw [subFlatMapInputPA shift zero,subFlatMapOutPA shift zero]
    rfl
theorem subAllConcatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (a:α) :
    (l++[a]).sublists=l.sublists++l.sublists.map (fun s=>s++[a]) := by
  rw [subAllAppendPA shift unshift zero,subAllSinglePA shift zero]
  change l.sublists.map (fun s=>s++[])++(l.sublists.map (fun s=>s++[a])++[])=_
  rw [basicAppendNilRightPA shift zero]
  have e:=basicMapCongrPA shift unshift zero l.sublists (fun s=>s++[]) id (fun s _=>basicAppendNilRightPA shift zero s)
  rw [e,permMapIdCF]
theorem subAllMapPA {α:Type u} {β:Type v} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) :
    (l.map f).sublists=l.sublists.map (List.map f) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (f a::l.map f).sublists=((a::l).sublists).map (List.map f)
    rw [subAllConsPA shift zero,ih,subAllConsPA shift zero,subFlatMapInputPA shift zero,subFlatMapOutPA shift zero]
    rfl
end Peanlib.ScopeListSum
