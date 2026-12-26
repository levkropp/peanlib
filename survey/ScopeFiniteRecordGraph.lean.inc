namespace Peanlib.ScopeFiniteRecord
open Peanlib.SumBasicExact
universe u v w z
def pprodCell {α:Sort u} {β:Sort v} (p q:PProd α β) (i:Nat) : Prop := if i=0 then p.1=q.1 else p.2=q.2
theorem pprodComponents (c:Cert) {α:Sort u} {β:Sort v} (p q:PProd α β) (h1:p.1=q.1) (h2:p.2=q.2) : p=q := by
  have h:∀ i:Nat,i<2 → pprodCell p q i:=by
    intro i hi
    by_cases e:i=0
    · subst i;exact h1
    · have ei:=bitOne c hi e;subst i;exact h2
  have h0:p.1=q.1:=h 0 (Nat.lt_trans (order01 c) (Nat.lt_succ_self 1))
  have h1:p.2=q.2:=h 1 (Nat.lt_succ_self 1)
  cases p with
  | mk a b=>cases q with
    | mk a' b'=>change a=a' at h0;change b=b' at h1;subst a';subst b';rfl
theorem pprodEta (c:Cert) {α:Sort u} {β:Sort v} (p:PProd α β) : PProd.mk p.1 p.2=p := pprodComponents c _ _ rfl rfl
theorem pprodForall (c:Cert) {α:Sort u} {β:Sort v} (p:PProd α β→Prop) : (∀ x,p x) ↔ ∀ a b,p ⟨a,b⟩ := by
  constructor
  · intro h a b;exact h ⟨a,b⟩
  · intro h x;exact pprodEta c x ▸ h x.1 x.2
theorem pprodExists (c:Cert) {α:Sort u} {β:Sort v} (p:PProd α β→Prop) : (∃ x,p x) ↔ ∃ a b,p ⟨a,b⟩ := by
  constructor
  · rintro ⟨x,h⟩;exact ⟨x.1,x.2,(pprodEta c x).symm ▸ h⟩
  · rintro ⟨a,b,h⟩;exact ⟨⟨a,b⟩,h⟩
theorem singleTag (c:Cert) {i:Nat} (hi:i<1) : i=0 := by
  by_cases e:i=0
  · exact e
  · have ei:=bitOne c (Nat.lt_trans hi (Nat.lt_succ_self 1)) e
    exact False.elim (Nat.lt_irrefl 1 (ei ▸ hi))
def pliftCell {α:Sort u} (x y:PLift α) (i:Nat) : Prop := i=0 ∧ x.down=y.down
theorem pliftComponents (c:Cert) {α:Sort u} (x y:PLift α) (h:x.down=y.down) : x=y := by
  have ht:∀ i:Nat,i<1 → pliftCell x y i:=fun _ hi=>⟨singleTag c hi,h⟩
  exact congrArg PLift.up (ht 0 (order01 c)).2
theorem pliftEta (c:Cert) {α:Sort u} (p:PLift α) : PLift.up p.down=p := pliftComponents c _ _ rfl
def uliftCell {α:Type u} (x y:ULift.{v} α) (i:Nat) : Prop := i=0 ∧ x.down=y.down
theorem uliftComponents (c:Cert) {α:Type u} (x y:ULift.{v} α) (h:x.down=y.down) : x=y := by
  have ht:∀ i:Nat,i<1 → uliftCell x y i:=fun _ hi=>⟨singleTag c hi,h⟩
  exact congrArg ULift.up (ht 0 (order01 c)).2
theorem uliftEta (c:Cert) {α:Type u} (p:ULift.{v} α) : ULift.up p.down=p := uliftComponents c _ _ rfl
end Peanlib.ScopeFiniteRecord
