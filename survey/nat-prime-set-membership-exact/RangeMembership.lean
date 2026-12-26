import RangePAReplay
import Mathlib.Data.Finset.Range
namespace Peanlib.PrimeRangeExact
set_option maxHeartbeats 20000000
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev CutLaw := ∀ a b:Nat,NPair (NLe a (b+1)→((a=b+1→False)→NLe a b)) (((a=b+1→False)→NLe a b)→NLe a (b+1))

theorem cutCert : CutLaw := fun a b no=>RangePAReplay.exportedNegative (fun _ h=>h a b no)
theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h;exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no;let ⟨k,e⟩ := Nat.le.dest h;exact no k e
theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _
theorem cut (x n:Nat) : x<n+1↔x=n ∨ x<n := by
  constructor
  · intro h
    by_cases e:x=n
    · exact Or.inl e
    · exact Or.inr ((nLtIff _ _).mp (fun no=>cutCert (x+1) n (fun f _=>f ((nLtIff _ _).mpr h) (fun he=>e (Nat.succ.inj he)) no)))
  · intro h
    exact (nLtIff _ _).mp (fun no=>cutCert (x+1) n (fun _ f=>f (fun ne=>h.elim (fun e=>False.elim (ne (congrArg Nat.succ e))) (fun h=>(nLtIff _ _).mpr h)) no))
theorem loopMem (n x:Nat) (l:List Nat) : x∈List.range.loop n l↔x<n ∨ x∈l := by
  induction n generalizing l with
  | zero=>exact ⟨Or.inr,fun h=>h.elim (fun h=>False.elim (Nat.not_lt_zero _ h)) id⟩
  | succ n ih=>
    change x∈List.range.loop n (n::l)↔x<n+1 ∨ x∈l
    constructor
    · intro h
      cases (ih (n::l)).mp h with
      | inl g=>exact Or.inl ((cut x n).mpr (Or.inr g))
      | inr g=>cases g with | head=>exact Or.inl ((cut x x).mpr (Or.inl rfl)) | tail _ g=>exact Or.inr g
    · intro h
      apply (ih (n::l)).mpr
      cases h with
      | inl g=>cases (cut x n).mp g with | inl e=>exact Or.inr (e.symm ▸ List.Mem.head l) | inr g=>exact Or.inl g
      | inr g=>exact Or.inr (.tail n g)
theorem mem (n x:Nat) : x∈List.range n↔x<n :=
  ⟨fun h=>((loopMem n x []).mp h).elim id (fun h=>nomatch h),fun h=>(loopMem n x []).mpr (Or.inl h)⟩
end Peanlib.PrimeRangeExact
#print axioms Peanlib.PrimeRangeExact.mem
