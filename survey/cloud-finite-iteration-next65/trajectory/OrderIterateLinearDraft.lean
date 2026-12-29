-- Source-only linear-order exact candidates, using checked finite-iteration
-- source proofs and only the order's supplied decidability/totality fields.
import OrderIterateDraft
namespace Peanlib.CloudOrderIterateLinear
open Function Peanlib.CloudOrderIterate
universe u
variable {α : Type u} [ord : LinearOrder α] {f g : α → α}
local instance (priority := 2000) cleanPartial : PartialOrder α := ord.toPartialOrder
local instance (priority := 2000) cleanPre : Preorder α := ord.toPartialOrder.toPreorder
local instance (priority := 2000) cleanLE : LE α := ord.toPartialOrder.toPreorder.toLE
local instance (priority := 2000) cleanLT : LT α := ord.toPartialOrder.toPreorder.toLT

private theorem ltOfNotGE {a b : α} (h : ¬b≤a) : a<b :=
  (lt_iff_le_not_ge).mpr ⟨(ord.le_total a b).elim id (fun hb => False.elim (h hb)),h⟩

private theorem monoFromStrict {p : α→α} (hp : StrictMono p) : Monotone p := by
  intro a b hab
  cases ord.toDecidableLE b a with
  | isTrue h => exact le_of_eq (congrArg p (le_antisymm hab h))
  | isFalse h => exact le_of_lt (hp (ltOfNotGE h))

private theorem commSymm (h : Function.Commute f g) : Function.Commute g f :=
  fun x => (h x).symm

theorem posLtIff (h : Function.Commute f g) (hf : Monotone f) (hg : StrictMono g)
    {x : α} {n : Nat} (hn : 0<n) : f^[n] x < g^[n] x ↔ f x < g x := by
  constructor
  · intro hl
    apply ltOfNotGE
    intro opp
    exact (not_lt_of_ge (commuteIterateLE (commSymm h) (monoFromStrict hg) hf opp n)) hl
  · intro hx
    exact commuteIteratePosLT h hf hg hx hn

theorem posLtIffPrime (h : Function.Commute f g) (hf : StrictMono f) (hg : Monotone g)
    {x : α} {n : Nat} (hn : 0<n) : f^[n] x < g^[n] x ↔ f x < g x := by
  constructor
  · intro hl
    apply ltOfNotGE
    intro opp
    exact (not_lt_of_ge (commuteIterateLE (commSymm h) hg (monoFromStrict hf) opp n)) hl
  · intro hx
    exact commuteIteratePosLTPrime h hf hg hx hn

theorem posLeIff (h : Function.Commute f g) (hf : Monotone f) (hg : StrictMono g)
    {x : α} {n : Nat} (hn : 0<n) : f^[n] x ≤ g^[n] x ↔ f x ≤ g x := by
  constructor
  · intro hl
    cases ord.toDecidableLE (f x) (g x) with
    | isTrue hle => exact hle
    | isFalse no =>
      exact False.elim (not_lt_of_ge hl
        (commuteIteratePosLTPrime (commSymm h) hg hf (ltOfNotGE no) hn))
  · intro hx
    exact commuteIterateLE h hf (monoFromStrict hg) hx n

theorem posLeIffPrime (h : Function.Commute f g) (hf : StrictMono f) (hg : Monotone g)
    {x : α} {n : Nat} (hn : 0<n) : f^[n] x ≤ g^[n] x ↔ f x ≤ g x := by
  constructor
  · intro hl
    cases ord.toDecidableLE (f x) (g x) with
    | isTrue hle => exact hle
    | isFalse no =>
      exact False.elim (not_lt_of_ge hl
        (commuteIteratePosLT (commSymm h) hg hf (ltOfNotGE no) hn))
  · intro hx
    exact commuteIterateLE h (monoFromStrict hf) hg hx n

theorem posEqIff (h : Function.Commute f g) (hf : Monotone f) (hg : StrictMono g)
    {x : α} {n : Nat} (hn : 0<n) : f^[n] x = g^[n] x ↔ f x = g x := by
  constructor
  · intro he
    exact le_antisymm ((posLeIff h hf hg hn).mp (le_of_eq he))
      ((posLeIffPrime (commSymm h) hg hf hn).mp (le_of_eq he.symm))
  · intro he
    exact le_antisymm ((posLeIff h hf hg hn).mpr (le_of_eq he))
      ((posLeIffPrime (commSymm h) hg hf hn).mpr (le_of_eq he.symm))
end Peanlib.CloudOrderIterateLinear
