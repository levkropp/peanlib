import IntMagnitudePorts
namespace Peanlib.SignedEncoding

theorem leBridge (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    (¬∀ w : Nat, (x.pos+y.neg)+w=x.neg+y.pos → False) ↔ a≤b := by
  refine (negLeIff _ _).trans ((le_iff x y).trans ?_)
  constructor
  · intro H; rw [← h,← k]; exact H
  · intro H; rw [h,k]; exact H

theorem impBridge {P Q A B : Prop} (p : P↔A) (q : Q↔B) :
    (P→Q) ↔ (A→B) :=
  ⟨fun h a => q.mp (h (p.mpr a)), fun h a => q.mpr (h (p.mp a))⟩

theorem andBridge {P Q A B : Prop} [Decidable A] [Decidable B]
    (p : P↔A) (q : Q↔B) : (¬(P→Q→False)) ↔ (A∧B) := by
  constructor
  · intro h
    exact ⟨Decidable.byContradiction (fun no => h (fun a _ => no (p.mp a))),
           Decidable.byContradiction (fun no => h (fun _ b => no (q.mp b)))⟩
  · intro ab no
    exact no (p.mpr ab.1) (q.mpr ab.2)

theorem iffBridge {P Q A B : Prop} [Decidable A] [Decidable B]
    (p : P↔A) (q : Q↔B) : (¬((P→Q)→(Q→P)→False)) ↔ (A↔B) :=
  (andBridge (impBridge p q) (impBridge q p)).trans
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem orBridge {P Q A B : Prop} [Decidable A]
    (p : P↔A) (q : Q↔B) : ((¬P)→Q) ↔ (A∨B) := by
  constructor
  · intro H
    by_cases h : A
    · exact Or.inl h
    · exact Or.inr (q.mp (H (fun x => h (p.mp x))))
  · intro H noP
    cases H with
    | inl h => exact False.elim (noP (p.mpr h))
    | inr h => exact q.mpr h

theorem trueBridge : (False→False) ↔ True :=
  ⟨fun _ => True.intro,fun _ h => h⟩

end Peanlib.SignedEncoding
#print axioms Peanlib.SignedEncoding.leBridge
#print axioms Peanlib.SignedEncoding.impBridge
#print axioms Peanlib.SignedEncoding.andBridge
#print axioms Peanlib.SignedEncoding.iffBridge
#print axioms Peanlib.SignedEncoding.orBridge
#print axioms Peanlib.SignedEncoding.trueBridge

