import ADEExact
import Lean.Util.CollectAxioms
namespace Peanlib.ADEExact
open Peanlib.RatCoreBridge
abbrev one:PNat:=⟨1,by decide⟩
abbrev two:PNat:=⟨2,by decide⟩
abbrev three:PNat:=⟨3,by decide⟩
abbrev four:PNat:=⟨4,by decide⟩
abbrev five:PNat:=⟨5,by decide⟩
def triple (p q r:PNat) : Multiset PNat := Quot.mk _ [p,q,r]
abbrev Ad (p q r:PNat) := (∃ q' r',triple one q' r'=triple p q r)∨(∃ r',triple two two r'=triple p q r)∨triple two three three=triple p q r∨triple two three four=triple p q r∨triple two three five=triple p q r
theorem cases12 (n:Nat) (hp:0<n) (h:n<3) : n=1∨n=2 := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hp)
  | succ n=>cases n with
    | zero=>exact Or.inl rfl
    | succ n=>cases n with
      | zero=>exact Or.inr rfl
      | succ n=>exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) h)
theorem cases23 (n:Nat) (hp:2≤n) (h:n<4) : n=2∨n=3 := by
  cases n with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ hp)
  | succ n=>cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hp))
    | succ n=>cases n with
      | zero=>exact Or.inl rfl
      | succ n=>cases n with
        | zero=>exact Or.inr rfl
        | succ n=>exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))) h)
theorem cases345 (n:Nat) (hp:3≤n) (h:n<6) : n=3∨n=4∨n=5 := by
  cases n with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ hp)
  | succ n=>cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hp))
    | succ n=>cases n with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hp)))
      | succ n=>cases n with
        | zero=>exact Or.inl rfl
        | succ n=>cases n with
          | zero=>exact Or.inr (Or.inl rfl)
          | succ n=>cases n with
            | zero=>exact Or.inr (Or.inr rfl)
            | succ n=>exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))))) h)
theorem sortedClass : ∀ {p q r:PNat},p.val≤q.val→q.val≤r.val→ rlt rone (sum3 p.val q.val r.val)→Ad p q r := by
  intro p q r pq qr h
  cases cases12 p.val p.2 (ltThree pq qr h) with
  | inl hp=>
    have e:p=one:=Subtype.ext hp; cases e
    exact Or.inl ⟨q,r,rfl⟩
  | inr hp=>
    have e:p=two:=Subtype.ext hp; cases e
    cases cases23 q.val pq (ltFour qr h) with
    | inl hq=>have e:q=two:=Subtype.ext hq; cases e; exact Or.inr (Or.inl ⟨r,rfl⟩)
    | inr hq=>
      have e:q=three:=Subtype.ext hq; cases e
      cases cases345 r.val qr (ltSix h) with
      | inl hr=>have e:r=three:=Subtype.ext hr; cases e; exact Or.inr (Or.inr (Or.inl rfl))
      | inr hr=>cases hr with
        | inl hr=>have e:r=four:=Subtype.ext hr; cases e; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | inr hr=>have e:r=five:=Subtype.ext hr; cases e; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
end Peanlib.ADEExact
#print axioms Peanlib.ADEExact.sortedClass
