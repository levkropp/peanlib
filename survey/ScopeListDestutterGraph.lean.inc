
namespace Peanlib.ScopeListSum
universe u
def destTrace {α:Type u} (R:α→α→Prop) [DecidableRel R] (a:α) : List α→List α
  | []=>[a]
  | b::l=>if R a b then a::destTrace R b l else destTrace R a l
theorem destLenCF {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) :
    (l.destutter' R a).length=(destTrace R a l).length := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>
    rw [List.destutter',destTrace]
    by_cases h:R a b
    · rw [if_pos h,if_pos h];exact congrArg Nat.succ (ih b)
    · rw [if_neg h,if_neg h];exact ih a
theorem destReadPA {α:Type u} (unshift:VecUnshift) (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) (i:Nat)
    (hi:i<(l.destutter' R a).length) : (l.destutter' R a).rotGetOpt i=(destTrace R a l).rotGetOpt i := by
  induction l generalizing a i with
  | nil=>rfl
  | cons b l ih=>
    rw [List.destutter',destTrace]
    rw [List.destutter'] at hi
    by_cases h:R a b
    · rw [if_pos h,if_pos h]
      rw [if_pos h] at hi
      cases i with
      | zero=>rfl
      | succ i=>exact ih b i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi)))
    · rw [if_neg h,if_neg h]
      rw [if_neg h] at hi
      exact ih a i hi
theorem destTracePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : l.destutter' R a=destTrace R a l := by
  apply basicExtGetPA shift zero _ _ (destLenCF R l a)
  intro i hi hj
  exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((destReadPA unshift R l a i hi).trans (rotGetSome _ i hj)))
theorem destConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [DecidableRel R] (l:List α) (a b:α) :
    (b::l).destutter' R a=if R a b then a::l.destutter' R b else l.destutter' R a := by
  rw [destTracePA shift unshift zero R (b::l) a,destTrace]
  by_cases h:R a b
  · rw [if_pos h,if_pos h,destTracePA shift unshift zero R l b]
  · rw [if_neg h,if_neg h,destTracePA shift unshift zero R l a]
theorem destTraceSubCF {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) : (destTrace R a l).Sublist (a::l) := by
  induction l generalizing a with
  | nil=>exact .cons_cons a .slnil
  | cons b l ih=>
    rw [destTrace]
    by_cases h:R a b
    · rw [if_pos h];exact .cons_cons a (ih b)
    · rw [if_neg h]
      exact (ih a).trans (.cons_cons a (.cons b (List.Sublist.refl l)))
theorem destSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) :
    (l.destutter' R a).Sublist (a::l) :=
  (destTracePA shift unshift zero R l a).symm ▸ destTraceSubCF R l a
theorem destNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (R:α→α→Prop) [DecidableRel R] :
    ([]:List α).destutter R=[] := by
  apply basicExtGetPA shift zero _ _ rfl
  intro i _ hj
  exact False.elim (Nat.not_lt_zero _ hj)
theorem destConsWrapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [DecidableRel R] (l:List α) (a:α) :
    (a::l).destutter R=l.destutter' R a :=
  by
    apply basicExtGetPA shift zero _ _ rfl
    intro i hi hj
    have h1 : (a::l).destutter R=destTrace R a l := destTracePA shift unshift zero R l a
    have h2 : l.destutter' R a=destTrace R a l := destTracePA shift unshift zero R l a
    exact Option.some.inj ((rotGetSome _ i hi).symm.trans ((congrArg (fun t:List α=>t.rotGetOpt i) h1).trans ((congrArg (fun t:List α=>t.rotGetOpt i) h2).symm.trans (rotGetSome _ i hj))))
end Peanlib.ScopeListSum
