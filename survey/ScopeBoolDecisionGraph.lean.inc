namespace Peanlib.ScopeBoolDecision
open Peanlib.SumBasicExact
universe u
def bTag : Bool→Nat | false=>0 | true=>1
theorem bBound (b:Bool) : bTag b<2 := by cases b;exact (by decide:0<2);exact (by decide:1<2)
theorem bTagFalsePA (c:Cert) (b:Bool) (h:bTag b=0) : b=false := by cases b;exact rfl;exact False.elim (distinct c h.symm)
theorem bTagTruePA (c:Cert) (b:Bool) (h:bTag b=1) : b=true := by cases b;exact False.elim (distinct c h);exact rfl
theorem bCasesPA (c:Cert) (b:Bool) : b=false ∨ b=true := by
  by_cases e:bTag b=0
  · exact Or.inl (bTagFalsePA c b e)
  · exact Or.inr (bTagTruePA c b (bitOne c (bBound b) e))
theorem decTagPA (c:Cert) (p:Prop) [d:Decidable p] : (bTag (decide p)=0 ↔ ¬p) ∧ (bTag (decide p)=1 ↔ p) := by
  cases d with
  | isFalse h=>
    constructor
    · exact ⟨fun _=>h,fun _=>rfl⟩
    · exact ⟨fun e=>False.elim (distinct c e),fun hp=>False.elim (h hp)⟩
  | isTrue h=>
    constructor
    · exact ⟨fun e=>False.elim (distinct c e.symm),fun hp=>False.elim (hp h)⟩
    · exact ⟨fun _=>h,fun _=>rfl⟩
theorem decTruePA (c:Cert) (p:Prop) [Decidable p] : decide p=true ↔ p := by
  constructor
  · intro h;exact (decTagPA c p).2.mp (congrArg bTag h)
  · intro h;exact bTagTruePA c _ ((decTagPA c p).2.mpr h)
theorem decFalsePA (c:Cert) (p:Prop) [Decidable p] : decide p=false ↔ ¬p := by
  constructor
  · intro h;exact (decTagPA c p).1.mp (congrArg bTag h)
  · intro h;exact bTagFalsePA c _ ((decTagPA c p).1.mpr h)
theorem decCongrPA (c:Cert) (p q:Prop) [Decidable p] [Decidable q] (h:p↔q) : decide p=decide q := by
  cases bCasesPA c (decide p) with
  | inl e=>exact e.trans ((decFalsePA c q).mpr (fun hq=>(decFalsePA c p).mp e (h.mpr hq))).symm
  | inr e=>exact e.trans ((decTruePA c q).mpr (h.mp ((decTruePA c p).mp e))).symm
end Peanlib.ScopeBoolDecision
