namespace Peanlib.ScopeBoolEquiv
open Peanlib.SumBasicExact Peanlib.ScopeBoolDecision
theorem bTagInjPA (c:Cert) (p q:Bool) (e:bTag p=bTag q) : p=q := by
  cases bCasesPA c p with
  | inl hp=>subst p;exact (bTagFalsePA c q e.symm).symm
  | inr hp=>subst p;exact (bTagTruePA c q e.symm).symm
theorem bNotCode (b:Bool) : bTag b+bTag (!b)=1 := by cases b <;> rfl
theorem bNotInvPA (c:Cert) (b:Bool) : (!(!b))=b := bTagInjPA c _ _ (swapCancel c (bNotCode b) (bNotCode (!b)))
theorem bNotInjPA (c:Cert) : Function.Injective Bool.not := by
  intro a b e
  exact (bNotInvPA c a).symm.trans ((congrArg Bool.not e).trans (bNotInvPA c b))
theorem bNotSurjPA (c:Cert) : Function.Surjective Bool.not := fun b=>⟨!b,bNotInvPA c b⟩
end Peanlib.ScopeBoolEquiv
