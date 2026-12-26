universe u v
theorem liftRule {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
    (h : ∀ a b : α, r a b → f a = f b) (a : α) :
    Quot.lift f h (Quot.mk r a) = f a := rfl
theorem indRule {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop}
    (f : ∀ a : α, β (Quot.mk r a)) (a : α) :
    Quot.ind f (Quot.mk r a) = f a := rfl
#print axioms liftRule
#print axioms indRule
