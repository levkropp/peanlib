namespace Peanlib.ScopeOptionResidual
open Peanlib.SumBasicExact
universe u v w z
def oTag {α:Type u} : Option α → Nat | none=>0 | some _=>1
theorem oBound {α:Type u} (o:Option α) : oTag o<2 := by cases o; exact (by decide:0<2); exact (by decide:1<2)
theorem oCases (c:Cert) {α:Type u} (o:Option α) : o=none ∨ ∃ a,o=some a := by
  by_cases e:oTag o=0
  · cases o with
    | none=>exact Or.inl rfl
    | some _=>exact False.elim (distinct c e.symm)
  · have e1:=bitOne c (oBound o) e
    cases o with
    | none=>exact False.elim (distinct c e1)
    | some a=>exact Or.inr ⟨a,rfl⟩
theorem oIsSomePA (c:Cert) {α:Type u} (o:Option α) (h:oTag o=1) : o.isSome := by
  cases o with
  | none=>exact False.elim (distinct c h)
  | some _=>rfl
def oRead (c:Cert) {α:Type u} (d:α) (o:Option α) : α := if h:oTag o=1 then o.get (oIsSomePA c o h) else d
theorem oReadSome (c:Cert) {α:Type u} (d a:α) : oRead c d (some a)=a := by
  have h:=bitOne c (oBound (some a)) (distinct c |>.symm)
  unfold oRead
  rw [dif_pos h]
  rfl
theorem oSomeInj (c:Cert) {α:Type u} {a b:α} (h:some a=some b) : a=b := (oReadSome c a a).symm.trans ((congrArg (oRead c a) h).trans (oReadSome c a b))
theorem oSomeMem (c:Cert) {α:Type u} {a:α} {o:Option α} (h:a∈o) : o=some a := by
  cases oCases c o with
  | inl e=>exact False.elim (distinct c ((congrArg oTag e).symm.trans (congrArg oTag h)))
  | inr e=>obtain ⟨b,e⟩:=e;exact e.trans (congrArg some (oSomeInj c (e.symm.trans h)))
theorem mapFunctionInjPA (c:Cert) {α:Type u} {β:Type v} (f g:α→β) (h:Option.map f=Option.map g) : f=g := by
  -- Whole given equality permits projection without extensionality. The explicit tag decoder is definitionally the payload on mapped `some`.
  have hh:=congrArg (fun k:Option α→Option β=>fun a:α=>oRead c (f a) (k (some a))) h
  exact hh
end Peanlib.ScopeOptionResidual
