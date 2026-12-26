import FinTableBase
import FinFindClean
namespace Peanlib.FinPredicate
open Peanlib.FinTableBase
abbrev CompareLaw := ∀ a b k j : Nat, (∀ i, NLt i k → ¬Cell a b i 1) → Cell a b j 1 → NLe k j
abbrev MinimumLaw := ∀ a b n : Nat, NEx (fun i => NPair (NLt i n) (Cell a b i 1)) → NEx (fun k => NPair (NLt k n) (NPair (Cell a b k 1) (∀ j, NLt j k → ¬Cell a b j 1)))
abbrev Cert := NPair AppendLaw (NPair CompareLaw MinimumLaw)
theorem append (cert : Cert) : AppendLaw := fun a b n y no => cert (fun h _ => h a b n y no)
theorem compare (cert : Cert) : CompareLaw := fun a b k j before entry no => cert (fun _ laws => laws (fun law _ => law a b k j before entry no))
theorem minimum (cert : Cert) : MinimumLaw := fun a b n h no => cert (fun _ laws => laws (fun _ law => law a b n h no))
def extendP {n : Nat} (p : Fin n → Prop) [DecidablePred p] (i : Nat) : Nat :=
  if h : i<n then if p ⟨i,h⟩ then 1 else 0 else 0
theorem cellPredIff {n a b : Nat} (p : Fin n → Prop) [DecidablePred p] (t : Table a b n (extendP p)) (i : Nat) (hi : i<n) :
    Cell a b i 1 ↔ p ⟨i,hi⟩ := by
  have encoded := t i ((nLtIff i n).mpr hi)
  have e : extendP p i=(if p ⟨i,hi⟩ then 1 else 0) := dif_pos hi
  constructor
  · intro h
    by_cases hp : p ⟨i,hi⟩
    · exact hp
    · have eq := (cellUnique h encoded).trans e
      rw [if_neg hp] at eq
      exact False.elim (Nat.noConfusion eq)
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (e.trans (if_pos hp))) encoded
theorem leastCode {n a b : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) (t : Table a b n (extendP p)) :
    ∀ j, NLt j (FinFindClean.find p h).val → ¬ Cell a b j 1 := by
  intro j hj hx
  have hj' := (nLtIff j (FinFindClean.find p h).val).mp hj
  have hn := Nat.lt_trans hj' (FinFindClean.find p h).isLt
  exact FinFindClean.findMin p h ⟨j,hn⟩ hj' ((cellPredIff p t j hn).mp hx)
theorem spec (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) : p (FinFindClean.find p h) := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (append cert) (extendP p) n
  intro a ha
  apply ha
  intro b t
  have existsEntry : NEx (fun i => NPair (NLt i n) (Cell a b i 1)) := by
    intro hn
    obtain ⟨i,hi⟩ := h
    exact hn i.val (fun k => k ((nLtIff _ _).mpr i.isLt) ((cellPredIff p t i.val i.isLt).mpr hi))
  apply minimum cert a b n existsEntry
  intro k hk
  apply hk
  intro hkn hmin
  apply hmin
  intro he hbefore
  have hklt : k<n := (nLtIff k n).mp hkn
  have h1 := (nLeIff _ _).mp (compare cert a b k (FinFindClean.find p h).val hbefore
      ((cellPredIff p t (FinFindClean.find p h).val (FinFindClean.find p h).isLt).mpr (FinFindClean.findSpec p h)))
  have h2 := (nLeIff _ _).mp (compare cert a b (FinFindClean.find p h).val k (leastCode p h t) he)
  have eq : (⟨k,hklt⟩ : Fin n)=FinFindClean.find p h := Fin.ext (Nat.le_antisymm h1 h2)
  exact no (Eq.mp (congrArg p eq) ((cellPredIff p t k hklt).mp he))
theorem leOfPos (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) (j : Fin n) (hj : p j) :
    FinFindClean.find p h ≤ j := by
  apply Decidable.byContradiction
  intro no
  exact tableExists (append cert) (extendP p) n fun a ha => ha fun b t =>
    no ((nLeIff _ _).mp (compare cert a b (FinFindClean.find p h).val j.val (leastCode p h t) ((cellPredIff p t j.val j.isLt).mpr hj)))
theorem min (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) (j : Fin n)
    (hj : j<FinFindClean.find p h) : ¬p j :=
  fun hp => Nat.not_lt_of_ge (leOfPos cert p h j hp) hj
theorem eqIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h=i ↔ p i ∧ ∀ j<i, ¬p j := by
  constructor
  · intro e
    subst i
    exact ⟨spec cert p h, min cert p h⟩
  · intro ⟨hi, hm⟩
    exact Fin.ext (Nat.le_antisymm (leOfPos cert p h i hi) (Nat.le_of_not_gt (fun hl => hm _ hl (spec cert p h))))
theorem ltIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h<i ↔ ∃ j<i, p j := by
  constructor
  · exact fun hi => ⟨FinFindClean.find p h,hi,spec cert p h⟩
  · intro ⟨j,hj,hp⟩
    exact Nat.lt_of_le_of_lt (leOfPos cert p h j hp) hj
theorem leIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h≤i ↔ ∃ j≤i, p j := by
  constructor
  · exact fun hi => ⟨FinFindClean.find p h,hi,spec cert p h⟩
  · intro ⟨j,hj,hp⟩
    exact Nat.le_trans (leOfPos cert p h j hp) hj
theorem ltFindIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    i<FinFindClean.find p h ↔ ∀ j≤i, ¬p j := by
  constructor
  · exact fun hi j hj => min cert p h j (Nat.lt_of_le_of_lt hj hi)
  · exact fun hb => Nat.lt_of_not_ge (fun hi => hb _ hi (spec cert p h))
theorem leFindIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    i≤FinFindClean.find p h ↔ ∀ j<i, ¬p j := by
  constructor
  · exact fun hi j hj => min cert p h j (Nat.lt_of_lt_of_le hj hi)
  · exact fun hb => Nat.le_of_not_gt (fun hi => hb _ hi (spec cert p h))
theorem eqZero (cert : Cert) {n : Nat} (p : Fin (n+1) → Prop) [DecidablePred p] (h:∃k,p k) :
    FinFindClean.find p h=⟨0,Nat.succ_pos n⟩ ↔ p ⟨0,Nat.succ_pos n⟩ := by
  constructor
  · exact fun e => Eq.mp (congrArg p e) (spec cert p h)
  · exact fun hp => Fin.ext (Nat.le_antisymm (leOfPos cert p h ⟨0,Nat.succ_pos n⟩ hp) (Nat.zero_le _))
theorem pos (cert : Cert) {n : Nat} (p : Fin (n+1) → Prop) [DecidablePred p] (h:∃k,p k) :
    (⟨0,Nat.succ_pos n⟩ : Fin (n+1))<FinFindClean.find p h ↔ ¬p ⟨0,Nat.succ_pos n⟩ := by
  constructor
  · exact fun hl hp => Nat.not_lt_of_ge (leOfPos cert p h ⟨0,Nat.succ_pos n⟩ hp) hl
  · exact fun hp => Nat.lt_of_not_ge (fun hl => hp ((eqZero cert p h).mp (Fin.ext (Nat.le_antisymm hl (Nat.zero_le _)))))
theorem monoLe (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] (i : Fin n)
    (hi : q i) (hpq : ∀ j≤i, q j → p j) :
    FinFindClean.find p ⟨i,hpq i (Nat.le_refl _) hi⟩ ≤ FinFindClean.find q ⟨i,hi⟩ :=
  leOfPos cert p _ _ (hpq _ (leOfPos cert q _ i hi) (spec cert q _))
theorem mono (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i, q i → p i) (hp : ∃i,p i) (hq : ∃i,q i) :
    FinFindClean.find p hp ≤ FinFindClean.find q hq :=
  leOfPos cert p hp _ (h _ (spec cert q hq))
theorem congrLe (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] (i : Fin n)
    (hi : p i) (hpq : ∀ j≤i, p j ↔ q j) :
    FinFindClean.find p ⟨i,hi⟩=FinFindClean.find q ⟨i,(hpq i (Nat.le_refl _)).mp hi⟩ :=
  Fin.ext (Nat.le_antisymm (monoLe cert p q i ((hpq i (Nat.le_refl _)).mp hi) (fun j hj => (hpq j hj).mpr))
    (monoLe cert q p i hi (fun j hj => (hpq j hj).mp)))
theorem congrAll (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∃i,p i) (hq : ∃i,q i) (h : ∀ {i}, p i ↔ q i) :
    FinFindClean.find p hp=FinFindClean.find q hq :=
  Fin.ext (Nat.le_antisymm (mono cert p q (fun _ => h.mpr) hp hq) (mono cert q p (fun _ => h.mp) hq hp))
end Peanlib.FinPredicate
#print axioms Peanlib.FinPredicate.append
#print axioms Peanlib.FinPredicate.compare
#print axioms Peanlib.FinPredicate.minimum
#print axioms Peanlib.FinPredicate.cellPredIff
#print axioms Peanlib.FinPredicate.leastCode
#print axioms Peanlib.FinPredicate.spec
#print axioms Peanlib.FinPredicate.leOfPos
#print axioms Peanlib.FinPredicate.min
#print axioms Peanlib.FinPredicate.eqIff
#print axioms Peanlib.FinPredicate.ltIff
#print axioms Peanlib.FinPredicate.leIff
#print axioms Peanlib.FinPredicate.ltFindIff
#print axioms Peanlib.FinPredicate.leFindIff
#print axioms Peanlib.FinPredicate.eqZero
#print axioms Peanlib.FinPredicate.pos

#print axioms Peanlib.FinPredicate.monoLe
#print axioms Peanlib.FinPredicate.mono
#print axioms Peanlib.FinPredicate.congrLe
#print axioms Peanlib.FinPredicate.congrAll
