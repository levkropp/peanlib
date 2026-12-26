import Lean.Util.CollectAxioms
import Replay
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Cycle
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option linter.defProp false
set_option linter.auxLemma false
namespace Peanlib.FinTableBase

abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤ y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x< y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r< m) (hs : s< m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat → Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i< n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)


end Peanlib.FinTableBase

namespace Peanlib.FinFindClean

theorem nonemptyPos {n : Nat} {p : Fin n → Prop} (h : ∃ k, p k) : 0< n := by
  obtain ⟨i,_⟩ := h
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

def findX {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) :
    {i : Fin n // p i ∧ ∀ j : Fin n, j< i → ¬p j} :=
  go n (fun j hm => False.elim (Nat.not_lt_zero _ (Eq.mp (congrArg (fun k : Nat => j< k) (Nat.sub_self n)) hm)))
where
  go (m : Nat) (hj : ∀ j (hm : j< n-m), ¬p ⟨j,Nat.lt_of_lt_of_le hm (Nat.sub_le n m)⟩) :
      {i : Fin n // p i ∧ ∀ j : Fin n, j< i → ¬p j} :=
    match m with
    | m+1 =>
      if hnm : p ⟨n-(m+1),Nat.sub_lt (nonemptyPos h) (Nat.succ_pos m)⟩
      then ⟨⟨n-(m+1),Nat.sub_lt (nonemptyPos h) (Nat.succ_pos m)⟩,⟨hnm,fun j hjlt => hj j.val hjlt⟩⟩
      else go m (fun j hm hjp => by
        have e : n-(m+1)=(n-m)-1 := Nat.sub_succ n m
        cases hdiff : n-m with
        | zero => exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun z : Nat => j< z) hdiff) hm)
        | succ t =>
          have hk : n-(m+1)=t := e.trans (congrArg (fun z : Nat => z-1) hdiff)
          have hjle : j≤ t := Nat.le_of_lt_succ (Eq.mp (congrArg (fun z : Nat => j< z) hdiff) hm)
          by_cases hJ : j=t
          · apply hnm
            have he : j=n-(m+1) := hJ.trans hk.symm
            exact Eq.mp (congrArg p (Fin.ext he)) hjp
          · have hjlt : j< n-(m+1) := Eq.mpr (congrArg (fun z : Nat => j< z) hk) (Nat.lt_of_le_of_ne hjle hJ)
            exact hj j hjlt hjp)
    | 0 => False.elim (h.elim (fun i hi => hj i.val i.isLt hi))

def find {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) : Fin n := (findX p h).1

theorem findSpec {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) : p (find p h) := (findX p h).2.1

theorem findMin {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h : ∃ k, p k) :
    ∀ j : Fin n, j< find p h → ¬p j := (findX p h).2.2

end Peanlib.FinFindClean

namespace Peanlib.FinPredicate
open Peanlib.FinTableBase
abbrev CompareLaw := ∀ a b k j : Nat, (∀ i, NLt i k → ¬Cell a b i 1) → Cell a b j 1 → NLe k j
abbrev MinimumLaw := ∀ a b n : Nat, NEx (fun i => NPair (NLt i n) (Cell a b i 1)) → NEx (fun k => NPair (NLt k n) (NPair (Cell a b k 1) (∀ j, NLt j k → ¬Cell a b j 1)))
abbrev Cert := NPair AppendLaw (NPair CompareLaw MinimumLaw)
theorem append (cert : Cert) : AppendLaw := fun a b n y no => cert (fun h _ => h a b n y no)
theorem compare (cert : Cert) : CompareLaw := fun a b k j before entry no => cert (fun _ laws => laws (fun law _ => law a b k j before entry no))
theorem minimum (cert : Cert) : MinimumLaw := fun a b n h no => cert (fun _ laws => laws (fun _ law => law a b n h no))
def extendP {n : Nat} (p : Fin n → Prop) [DecidablePred p] (i : Nat) : Nat :=
  if h : i< n then if p ⟨i,h⟩ then 1 else 0 else 0
theorem cellPredIff {n a b : Nat} (p : Fin n → Prop) [DecidablePred p] (t : Table a b n (extendP p)) (i : Nat) (hi : i< n) :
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
  have hklt : k< n := (nLtIff k n).mp hkn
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
    (hj : j< FinFindClean.find p h) : ¬p j :=
  fun hp => Nat.not_lt_of_ge (leOfPos cert p h j hp) hj
theorem eqIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h=i ↔ p i ∧ ∀ j< i, ¬p j := by
  constructor
  · intro e
    subst i
    exact ⟨spec cert p h, min cert p h⟩
  · intro ⟨hi, hm⟩
    exact Fin.ext (Nat.le_antisymm (leOfPos cert p h i hi) (Nat.le_of_not_gt (fun hl => hm _ hl (spec cert p h))))
theorem ltIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h< i ↔ ∃ j< i, p j := by
  constructor
  · exact fun hi => ⟨FinFindClean.find p h,hi,spec cert p h⟩
  · intro ⟨j,hj,hp⟩
    exact Nat.lt_of_le_of_lt (leOfPos cert p h j hp) hj
theorem leIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h≤ i ↔ ∃ j≤ i, p j := by
  constructor
  · exact fun hi => ⟨FinFindClean.find p h,hi,spec cert p h⟩
  · intro ⟨j,hj,hp⟩
    exact Nat.le_trans (leOfPos cert p h j hp) hj
theorem ltFindIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    i< FinFindClean.find p h ↔ ∀ j≤ i, ¬p j := by
  constructor
  · exact fun hi j hj => min cert p h j (Nat.lt_of_le_of_lt hj hi)
  · exact fun hb => Nat.lt_of_not_ge (fun hi => hb _ hi (spec cert p h))
theorem leFindIff (cert : Cert) {n : Nat} (p : Fin n → Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    i≤ FinFindClean.find p h ↔ ∀ j< i, ¬p j := by
  constructor
  · exact fun hi j hj => min cert p h j (Nat.lt_of_lt_of_le hj hi)
  · exact fun hb => Nat.le_of_not_gt (fun hi => hb _ hi (spec cert p h))
theorem eqZero (cert : Cert) {n : Nat} (p : Fin (n+1) → Prop) [DecidablePred p] (h:∃k,p k) :
    FinFindClean.find p h=⟨0,Nat.succ_pos n⟩ ↔ p ⟨0,Nat.succ_pos n⟩ := by
  constructor
  · exact fun e => Eq.mp (congrArg p e) (spec cert p h)
  · exact fun hp => Fin.ext (Nat.le_antisymm (leOfPos cert p h ⟨0,Nat.succ_pos n⟩ hp) (Nat.zero_le _))
theorem pos (cert : Cert) {n : Nat} (p : Fin (n+1) → Prop) [DecidablePred p] (h:∃k,p k) :
    (⟨0,Nat.succ_pos n⟩ : Fin (n+1))< FinFindClean.find p h ↔ ¬p ⟨0,Nat.succ_pos n⟩ := by
  constructor
  · exact fun hl hp => Nat.not_lt_of_ge (leOfPos cert p h ⟨0,Nat.succ_pos n⟩ hp) hl
  · exact fun hp => Nat.lt_of_not_ge (fun hl => hp ((eqZero cert p h).mp (Fin.ext (Nat.le_antisymm hl (Nat.zero_le _)))))
theorem monoLe (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] (i : Fin n)
    (hi : q i) (hpq : ∀ j≤ i, q j → p j) :
    FinFindClean.find p ⟨i,hpq i (Nat.le_refl _) hi⟩ ≤ FinFindClean.find q ⟨i,hi⟩ :=
  leOfPos cert p _ _ (hpq _ (leOfPos cert q _ i hi) (spec cert q _))
theorem mono (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i, q i → p i) (hp : ∃i,p i) (hq : ∃i,q i) :
    FinFindClean.find p hp ≤ FinFindClean.find q hq :=
  leOfPos cert p hp _ (h _ (spec cert q hq))
theorem congrLe (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] (i : Fin n)
    (hi : p i) (hpq : ∀ j≤ i, p j ↔ q j) :
    FinFindClean.find p ⟨i,hi⟩=FinFindClean.find q ⟨i,(hpq i (Nat.le_refl _)).mp hi⟩ :=
  Fin.ext (Nat.le_antisymm (monoLe cert p q i ((hpq i (Nat.le_refl _)).mp hi) (fun j hj => (hpq j hj).mpr))
    (monoLe cert q p i hi (fun j hj => (hpq j hj).mp)))
theorem congrAll (cert : Cert) {n : Nat} (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∃i,p i) (hq : ∃i,q i) (h : ∀ {i}, p i ↔ q i) :
    FinFindClean.find p hp=FinFindClean.find q hq :=
  Fin.ext (Nat.le_antisymm (mono cert p q (fun _ => h.mpr) hp hq) (mono cert q p (fun _ => h.mp) hq hp))
end Peanlib.FinPredicate

namespace Peanlib.FinCountClean
open Peanlib.FinPredicate
def count {n:Nat} (p:Fin n→Prop) [DecidablePred p] : Nat :=
  ((List.finRange n).filter (fun i => decide (p i))).length
def tally (f:Nat→Nat) : Nat→Nat
  | 0 => 0
  | k+1 => tally f k + f k
theorem filterStep {α:Type} (p:α→Bool) (a:α) (l:List α) :
    ((a::l).filter p).length=(if p a=true then 1 else 0)+(l.filter p).length := by
  change (match p a with | true => a::l.filter p | false => l.filter p).length=_
  cases h:p a with
  | false => exact (Nat.zero_add _).symm
  | true => exact (Nat.one_add _).symm
theorem foldCount {n:Nat} (p:Fin n→Prop) [DecidablePred p] (k:Nat) (hk:k≤ n) (l:List (Fin n)) :
    ((Fin.foldr.loop n List.cons k hk l).filter (fun i=>decide (p i))).length =
      tally (extendP p) k + (l.filter (fun i=>decide (p i))).length := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change ((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun i=>decide (p i))).length = _
    rw [ih (Nat.le_of_lt hk),filterStep]
    change tally (extendP p) k + ((if decide (p ⟨k,hk⟩)=true then 1 else 0) + (l.filter (fun i=>decide (p i))).length)
      = (tally (extendP p) k + extendP p k) + (l.filter (fun i=>decide (p i))).length
    have he : extendP p k=(if p ⟨k,hk⟩ then 1 else 0) := dif_pos hk
    rw [he]
    by_cases h:p ⟨k,hk⟩
    · rw [if_pos h,if_pos (decide_eq_true h)]
      exact (Nat.add_assoc _ _ _).symm
    · have hb : ¬decide (p ⟨k,hk⟩)=true := fun e=>h (of_decide_eq_true e)
      rw [if_neg h,if_neg hb]
      exact (Nat.add_assoc _ _ _).symm
theorem countTally {n:Nat} (p:Fin n→Prop) [DecidablePred p] : count p=tally (extendP p) n :=
  (foldCount p n (Nat.le_refl n) []).trans (Nat.add_zero _)
open Peanlib.FinTableBase
abbrev Steps (a b c d n : Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y → Cell c d (i+1) (y+x)
abbrev Shifted (a b e f n : Nat) := ∀ i x, NLt i n → Cell e f i x → Cell a b (i+1) x
abbrev HeadLaw := ∀ a b c d e f g h n x : Nat,
  Steps a b c d (n+1) → Steps e f g h n → Cell c d 0 0 → Cell g h 0 0 → Cell a b 0 x →
  Shifted a b e f n → ∀ i y z, NLe i n → Cell g h i y → Cell c d (i+1) z → z=x+y
abbrev Cert := NPair AppendLaw HeadLaw
theorem countAppend (cert : Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem headLaw (cert : Cert) : HeadLaw :=
  fun a b c d e f g h n x sa st ca ct h0 sh i y z hi hy hz => Decidable.byContradiction fun no =>
    cert (fun _ law=>no (law a b c d e f g h n x sa st ca ct h0 sh i y z hi hy hz))
theorem stepsCode (f:Nat→Nat) {a b c d n:Nat} (t:Table a b n f) (u:Table c d (n+1) (tally f)) :
    Steps a b c d n := by
  intro i x y hi hx hy
  have hi' := (nLtIff _ _).mp hi
  have hib : NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self n))
  have xeq := cellUnique hx (t i hi)
  have yeq := cellUnique hy (u i hib)
  have hnext := u (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi'))
  exact Eq.mpr (congrArg (Cell c d (i+1)) (congrArg₂ Nat.add yeq xeq)) hnext
theorem shiftCode {n : Nat} (p:Fin (n+1)→Prop) [DecidablePred p] {a b e f : Nat}
    (t:Table a b (n+1) (extendP p)) (u:Table e f n (extendP (fun i:Fin n=>p i.succ))) :
    Shifted a b e f n := by
  intro i x hi hx
  have hi' := (nLtIff i n).mp hi
  have e1 := cellUnique hx (u i hi)
  have e2l : extendP (fun j:Fin n=>p j.succ) i=(if p (⟨i,hi'⟩ : Fin n).succ then 1 else 0) := dif_pos hi'
  have e2r : extendP p (i+1)=(if p (⟨i,hi'⟩ : Fin n).succ then 1 else 0) := dif_pos (Nat.succ_lt_succ hi')
  have e2 := e2l.trans e2r.symm
  exact Eq.mpr (congrArg (Cell a b (i+1)) (e1.trans e2)) (t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi')))
theorem tallyHead (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] :
    tally (extendP p) (n+1)=extendP p 0+tally (extendP (fun i:Fin n=>p i.succ)) n := by
  apply Decidable.byContradiction
  intro no
  let f := extendP p
  let g := extendP (fun i:Fin n=>p i.succ)
  apply tableExists (countAppend cert) f (n+1)
  intro a ha
  apply ha
  intro b ta
  apply tableExists (countAppend cert) (tally f) (n+2)
  intro c hc
  apply hc
  intro d tc
  apply tableExists (countAppend cert) g n
  intro e he
  apply he
  intro f' te
  apply tableExists (countAppend cert) (tally g) (n+1)
  intro g' hg
  apply hg
  intro h tg
  have ca : Cell c d 0 0 := tc 0 ((nLtIff _ _).mpr (Nat.succ_pos _))
  have ct : Cell g' h 0 0 := tg 0 ((nLtIff _ _).mpr (Nat.succ_pos _))
  have h0 := ta 0 ((nLtIff _ _).mpr (Nat.succ_pos _))
  have hz := tc (n+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have hy := tg n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  exact no (headLaw cert a b c d e f' g' h n (f 0) (stepsCode f ta tc) (stepsCode g te tg) ca ct h0
    (shiftCode p ta te) n (tally g n) (tally f (n+1)) ((nLeIff _ _).mpr (Nat.le_refl n)) hy hz)
theorem succCountPrime (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] :
    count p=(if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then 1 else 0)+count (fun i:Fin n=>p i.succ) := by
  have h := tallyHead cert p
  rw [←countTally p,←countTally (fun i:Fin n=>p i.succ)] at h
  have h0 : extendP p 0=(if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then 1 else 0) := dif_pos (Nat.succ_pos n)
  exact h.trans (congrArg (fun z=>z+count (fun i:Fin n=>p i.succ)) h0)
theorem succCount (cert : Cert) {n:Nat} (p:Fin (n+1)→Prop) [DecidablePred p] :
    count p=if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then count (fun i:Fin n=>p i.succ)+1 else count (fun i:Fin n=>p i.succ) := by
  have h := succCountPrime cert p
  by_cases hp:p (⟨0,Nat.succ_pos n⟩ : Fin (n+1))
  · rw [if_pos hp] at h ⊢
    exact h.trans (Nat.add_comm _ _)
  · rw [if_neg hp] at h ⊢
    exact h.trans (Nat.zero_add _)
end Peanlib.FinCountClean

namespace Peanlib.FinSumClean
open Peanlib.FinCountClean
def sumFold (l:List Nat) : Nat := l.foldr Nat.add 0
def tailSum {n:Nat} (t:Fin n→Nat) (i:Nat) : Nat :=
  sumFold (((List.finRange n).filter (fun j=>decide (i≤ j.val))).map t)
def extendTerm {n:Nat} (t:Fin n→Nat) (i j:Nat) : Nat :=
  if h:j< n then if i≤ j then t ⟨j,h⟩ else 0 else 0
theorem sumStep {n:Nat} (t:Fin n→Nat) (i:Nat) (j:Fin n) (l:List (Fin n)) :
    sumFold (((j::l).filter (fun k=>decide (i≤ k.val))).map t) =
      (if i≤ j.val then t j else 0) + sumFold ((l.filter (fun k=>decide (i≤ k.val))).map t) := by
  change sumFold ((match decide (i≤ j.val) with | true=>j::l.filter (fun k=>decide (i≤ k.val)) | false=>l.filter (fun k=>decide (i≤ k.val))).map t)=_
  by_cases h:i≤ j.val
  · have he := decide_eq_true h
    rw [he,if_pos h]
    rfl
  · have he := decide_eq_false h
    rw [he,if_neg h]
    exact (Nat.zero_add _).symm
theorem foldSum {n:Nat} (t:Fin n→Nat) (i k:Nat) (hk:k≤ n) (l:List (Fin n)) :
    sumFold (((Fin.foldr.loop n List.cons k hk l).filter (fun j=>decide (i≤ j.val))).map t) =
      tally (extendTerm t i) k + sumFold ((l.filter (fun j=>decide (i≤ j.val))).map t) := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change sumFold (((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun j=>decide (i≤ j.val))).map t)=_
    rw [ih (Nat.le_of_lt hk),sumStep]
    change tally (extendTerm t i) k + ((if i≤ k then t ⟨k,hk⟩ else 0) + _) = (tally (extendTerm t i) k + extendTerm t i k)+_
    have e : extendTerm t i k=(if i≤ k then t ⟨k,hk⟩ else 0) := dif_pos hk
    rw [e]
    exact (Nat.add_assoc _ _ _).symm
theorem tailTally {n:Nat} (t:Fin n→Nat) (i:Nat) : tailSum t i=tally (extendTerm t i) n :=
  (foldSum t i n (Nat.le_refl n) []).trans (Nat.add_zero _)
open Peanlib.FinTableBase
abbrev Relation (a b e f n p t:Nat) := ∀ i x y, NLt i n→Cell a b i x→Cell e f i y→
  NPair (i=p→x=y+t) (i≠p→x=y)
abbrev DeltaLaw := ∀ a b c d e f g h n p t:Nat, Steps a b c d n→Steps e f g h n→Cell c d 0 0→Cell g h 0 0→
  Relation a b e f n p t→∀ k y z, NLe k n→Cell g h k y→Cell c d k z→
  NPair (NLe k p→z=y) (NLt p k→z=y+t)
abbrev ZeroLaw := ∀ a b c d n:Nat, Steps a b c d n→Cell c d 0 0→(∀ i,NLt i n→Cell a b i 0)→
  ∀ k y, NLe k n→Cell c d k y→y=0
abbrev Cert := NPair AppendLaw (NPair DeltaLaw ZeroLaw)
theorem sumAppend (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun law _=>law a b n y no)
theorem deltaLaw (cert:Cert) : DeltaLaw :=
  fun a b c d e f g h n p t s1 s2 ini1 ini2 rel k y z hk hy hz no => cert (fun _ both=>both (fun law _=>law a b c d e f g h n p t s1 s2 ini1 ini2 rel k y z hk hy hz no))
theorem zeroLaw (cert:Cert) : ZeroLaw :=
  fun a b c d n st ini z k y hk hy => Decidable.byContradiction fun no=>cert (fun _ both=>both (fun _ law=>no (law a b c d n st ini z k y hk hy)))
theorem relationCode {n:Nat} (t:Fin n→Nat) (i:Nat) (hi:i< n) {a b e f:Nat}
    (u:Table a b n (extendTerm t i)) (v:Table e f n (extendTerm t (i+1))) :
    Relation a b e f n i (t ⟨i,hi⟩) := by
  intro j x y hj hx hy no
  have hj' := (nLtIff j n).mp hj
  have ex := cellUnique hx (u j hj)
  have ey := cellUnique hy (v j hj)
  have ex' : extendTerm t i j=(if i≤ j then t ⟨j,hj'⟩ else 0) := dif_pos hj'
  have ey' : extendTerm t (i+1) j=(if i+1≤ j then t ⟨j,hj'⟩ else 0) := dif_pos hj'
  apply no
  · intro h
    subst j
    rw [if_pos (Nat.le_refl i)] at ex'
    rw [if_neg (Nat.not_succ_le_self i)] at ey'
    exact (ex.trans ex').trans ((Nat.zero_add _).symm.trans (congrArg (fun z=>z+t ⟨i,hi⟩) (ey.trans ey').symm))
  · intro h
    by_cases hb:i≤ j
    · have hp : i+1≤ j := Nat.lt_of_le_of_ne hb (fun he=>h he.symm)
      rw [if_pos hb] at ex'
      rw [if_pos hp] at ey'
      exact (ex.trans ex').trans (ey.trans ey').symm
    · have hn : ¬i+1≤ j := fun he=>hb (Nat.le_trans (Nat.le_succ i) he)
      rw [if_neg hb] at ex'
      rw [if_neg hn] at ey'
      exact (ex.trans ex').trans (ey.trans ey').symm
theorem tallyRec (cert:Cert) {n:Nat} (t:Fin n→Nat) (i:Nat) (hi:i< n) :
    tally (extendTerm t i) n=t ⟨i,hi⟩+tally (extendTerm t (i+1)) n := by
  apply Decidable.byContradiction
  intro no
  let F := extendTerm t i
  let G := extendTerm t (i+1)
  apply tableExists (sumAppend cert) F n
  intro a ha
  apply ha
  intro b ta
  apply tableExists (sumAppend cert) (tally F) (n+1)
  intro c hc
  apply hc
  intro d tc
  apply tableExists (sumAppend cert) G n
  intro e he
  apply he
  intro f te
  apply tableExists (sumAppend cert) (tally G) (n+1)
  intro g hg
  apply hg
  intro h tg
  have ini1 : Cell c d 0 0 := tc 0 ((nLtIff _ _).mpr (Nat.succ_pos n))
  have ini2 : Cell g h 0 0 := tg 0 ((nLtIff _ _).mpr (Nat.succ_pos n))
  have hy := tg n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
  have hz := tc n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
  exact deltaLaw cert a b c d e f g h n i (t ⟨i,hi⟩) (stepsCode F ta tc) (stepsCode G te tg) ini1 ini2
    (relationCode t i hi ta te) n (tally G n) (tally F n) ((nLeIff _ _).mpr (Nat.le_refl n)) hy hz
    (fun _ marked => no ((marked ((nLtIff _ _).mpr hi)).trans (Nat.add_comm _ _)))
theorem tailRec (cert:Cert) {n:Nat} (t:Fin n→Nat) (i:Nat) (hi:i< n) :
    tailSum t i=t ⟨i,hi⟩+tailSum t (i+1) :=
  (tailTally t i).trans ((tallyRec cert t i hi).trans (congrArg (fun z=>t ⟨i,hi⟩+z) (tailTally t (i+1)).symm))
theorem tallyZero (cert:Cert) (F:Nat→Nat) (n:Nat) (hz:∀ i< n,F i=0) : tally F n=0 := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (sumAppend cert) F n
  intro a ha
  apply ha
  intro b ta
  apply tableExists (sumAppend cert) (tally F) (n+1)
  intro c hc
  apply hc
  intro d tc
  have z : ∀ i, NLt i n→Cell a b i 0 :=
    fun i hi=>Eq.mp (congrArg (Cell a b i) (hz i ((nLtIff _ _).mp hi))) (ta i hi)
  exact no (zeroLaw cert a b c d n (stepsCode F ta tc) (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) z
    n (tally F n) ((nLeIff _ _).mpr (Nat.le_refl n)) (tc n ((nLtIff _ _).mpr (Nat.lt_succ_self n))))
theorem tailLast (cert:Cert) {n m:Nat} (t:Fin n→Nat) (i:Nat) (hi:i< n) (hm:m=i+1)
    (ht:∀ j:Fin n,m≤ j.val→t j=0) : tailSum t i=t ⟨i,hi⟩ := by
  have z : ∀ j< n,extendTerm t (i+1) j=0 := by
    intro j hj
    have e : extendTerm t (i+1) j=(if i+1≤ j then t ⟨j,hj⟩ else 0) := dif_pos hj
    by_cases h:i+1≤ j
    · exact e.trans ((if_pos h).trans (ht ⟨j,hj⟩ (Eq.mpr (congrArg (fun z=>z≤ j) hm) h)))
    · exact e.trans (if_neg h)
  have hz := (tailTally t (i+1)).trans (tallyZero cert (extendTerm t (i+1)) n z)
  exact (tailRec cert t i hi).trans ((congrArg (fun z=>t ⟨i,hi⟩+z) hz).trans (Nat.add_zero _))
end Peanlib.FinSumClean

namespace Peanlib.ListUnitShape
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
def unit (_:Nat) : Nat := 1
theorem unitIdentity (cert:FinSumClean.Cert) (n:Nat) : tally unit n=n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (sumAppend cert) unit n
  intro a ha
  apply ha
  intro b t
  apply tableExists (sumAppend cert) (tally unit) (n+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (sumAppend cert) (fun j=>j) (n+1)
  intro g hg
  apply hg
  intro h w
  have s : Steps a b g h n := by
    intro j x y hj hx hy
    have ex := cellUnique hx (t j hj)
    have ey := cellUnique hy (w j ((nLtIff _ _).mpr (Nat.lt_trans ((nLtIff _ _).mp hj) (Nat.lt_succ_self n))))
    rw [ex,ey]
    exact w (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hj)))
  have rel : Relation a b a b n n 0 := by
    intro j x y hj hx hy no'
    have e := cellUnique hx hy
    apply no'
    · intro _
      exact e
    · intro _
      exact e
  exact deltaLaw cert a b c d a b g h n n 0 (stepsCode unit t u) s
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) rel
    n n (tally unit n) ((nLeIff _ _).mpr (Nat.le_refl n))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun same _=>no (same ((nLeIff _ _).mpr (Nat.le_refl n))))
theorem iterateShape {α:Type u} (f:α→α) (a:α) (n:Nat) : (List.iterate f a n).length=tally unit n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (f a))
theorem accumShape {α:Type u} {β:Type v} {γ:Type w} (f:α→β→β×γ) (l:List α) (s:β) :
    (List.mapAccumr f l s).2.length=tally unit l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem succMin (a b:Nat) : min (a+1) (b+1) = min a b+1 := by
  change (if a+1≤ b+1 then a+1 else b+1)=(if a≤ b then a else b)+1
  by_cases h:a≤ b
  · rw [if_pos h,if_pos (Nat.succ_le_succ h)]
  · rw [if_neg h,if_neg (fun he=>h (Nat.le_of_succ_le_succ he))]
theorem accum2Shape {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (f:α→β→γ→γ×δ) (l:List α) (r:List β) (s:γ) :
    (List.mapAccumr₂ f l r s).2.length=tally unit (min l.length r.length) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      change (List.mapAccumr₂ f l r s).2.length+1=tally unit (min (l.length+1) (r.length+1))
      rw [succMin]
      exact congrArg Nat.succ (ih r)
theorem iterateLength (cert:FinSumClean.Cert) {α:Type u} (f:α→α) (a:α) (n:Nat) : (List.iterate f a n).length=n :=
  (iterateShape f a n).trans (unitIdentity cert n)
theorem accumLength (cert:FinSumClean.Cert) {α:Type u} {β:Type v} {γ:Type w} (f:α→β→β×γ) (l:List α) (s:β) :
    (List.mapAccumr f l s).2.length=l.length := (accumShape f l s).trans (unitIdentity cert l.length)
theorem accum2Length (cert:FinSumClean.Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (f:α→β→γ→γ×δ) (l:List α) (r:List β) (s:γ) :
    (List.mapAccumr₂ f l r s).2.length=min l.length r.length := (accum2Shape f l r s).trans (unitIdentity cert _)
end Peanlib.ListUnitShape

namespace Peanlib.NatRangeExact
open Peanlib.FinTableBase Peanlib.FinCountClean Peanlib.ListUnitShape
abbrev CutLaw := ∀ a b:Nat,NPair (NLe a (b+1)→((a=b+1→False)→NLe a b)) (((a=b+1→False)→NLe a b)→NLe a (b+1))
abbrev RangeCert := NPair Peanlib.FinSumClean.Cert CutLaw
theorem sumCert (c:RangeCert) : Peanlib.FinSumClean.Cert := fun no=>c (fun x _=>x no)
theorem cutCert (c:RangeCert) : CutLaw := fun a b no=>c (fun _ h=>h a b no)
theorem cut (c:RangeCert) (x n:Nat) : x< n+1↔x=n ∨ x< n := by
  constructor
  · intro h
    by_cases e:x=n
    · exact Or.inl e
    · exact Or.inr ((nLtIff _ _).mp (fun no=>cutCert c (x+1) n (fun f _=>f ((nLtIff _ _).mpr h) (fun he=>e (Nat.succ.inj he)) no)))
  · intro h
    exact (nLtIff _ _).mp (fun no=>cutCert c (x+1) n (fun _ f=>f (fun ne=>h.elim (fun e=>False.elim (ne (congrArg Nat.succ e))) (fun h=>(nLtIff _ _).mpr h)) no))
theorem loopMem (c:RangeCert) (n x:Nat) (l:List Nat) : x∈List.range.loop n l↔x< n ∨ x∈l := by
  induction n generalizing l with
  | zero=>exact ⟨Or.inr,fun h=>h.elim (fun h=>False.elim (Nat.not_lt_zero _ h)) id⟩
  | succ n ih=>
    change x∈List.range.loop n (n::l)↔x< n+1 ∨ x∈l
    constructor
    · intro h
      cases (ih (n::l)).mp h with
      | inl g=>exact Or.inl ((cut c x n).mpr (Or.inr g))
      | inr g=>cases g with | head=>exact Or.inl ((cut c x x).mpr (Or.inl rfl)) | tail _ g=>exact Or.inr g
    · intro h
      apply (ih (n::l)).mpr
      cases h with
      | inl g=>cases (cut c x n).mp g with | inl e=>exact Or.inr (e.symm ▸ List.Mem.head l) | inr g=>exact Or.inl g
      | inr g=>exact Or.inr (.tail n g)
theorem mem (c:RangeCert) (n x:Nat) : x∈List.range n↔x< n :=
  ⟨fun h=>((loopMem c n x []).mp h).elim id (fun h=>nomatch h),fun h=>(loopMem c n x []).mpr (Or.inl h)⟩
theorem notSelf (c:RangeCert) (n:Nat) : n∉List.range n := fun h=>Nat.lt_irrefl n ((mem c n n).mp h)
theorem selfSucc (c:RangeCert) (n:Nat) : n∈List.range (n+1) := (mem c (n+1) n).mpr ((cut c n n).mpr (Or.inl rfl))
theorem subset (c:RangeCert) (n m:Nat) : (∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m)↔n≤ m := by
  constructor
  · intro h
    by_cases e:n≤ m
    · exact e
    · exact False.elim (notSelf c m (h ((mem c n m).mpr (Nat.lt_of_not_ge e))))
  · intro h x hx
    exact (mem c m x).mpr (Nat.lt_of_lt_of_le ((mem c n x).mp hx) h)
theorem subsetForward (c:RangeCert) (n m:Nat) (h:n≤ m) : ∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m := (subset c n m).mpr h

theorem strictSubset (c:RangeCert) (n m:Nat) (h:n< m) : (∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m) ∧ ¬(∀ ⦃x:Nat⦄,x∈List.range m→x∈List.range n) :=
  ⟨subsetForward c n m (Nat.le_of_lt h),fun k=>Nat.not_le_of_gt h ((subset c m n).mp k)⟩
theorem memSucc (c:RangeCert) (a b:Nat) : a∈List.range b.succ↔a≤ b := ⟨fun h=>Nat.le_of_lt_succ ((mem c _ _).mp h),fun h=>(mem c _ _).mpr (Nat.lt_succ_of_le h)⟩
theorem memLe (c:RangeCert) (n x:Nat) (h:x∈List.range n) : x≤ n := Nat.le_of_lt ((mem c _ _).mp h)
theorem subNeZero (c:RangeCert) (n x:Nat) (h:x∈List.range n) : n-x≠0 := fun e=>
  Nat.not_le_of_gt ((mem c n x).mp h) (by
    obtain ⟨k,hk⟩:=Nat.le.dest (memLe c n x h)
    have p:=Peanlib.FinTableBase.readSub hk
    rw [e] at p
    rw [p,Nat.add_zero] at hk
    exact Nat.le_of_eq hk.symm)
theorem nonempty (c:RangeCert) (n:Nat) : (∃ x,x∈List.range n)↔n≠0 := by
  constructor
  · intro h e;subst n;obtain ⟨x,h⟩:=h;exact Nat.not_lt_zero _ ((mem c 0 x).mp h)
  · intro h;exact ⟨0,(mem c n 0).mpr (Nat.pos_of_ne_zero h)⟩
theorem nonemptySucc (c:RangeCert) (n:Nat) : ∃ x,x∈List.range (n+1) := ⟨n,selfSucc c n⟩
theorem nontrivial (c:RangeCert) (n:Nat) (hn:1< n) : ∃ x,x∈List.range n ∧ ∃ y,y∈List.range n ∧ x≠y :=
  ⟨0,(mem c n 0).mpr (Nat.lt_trans (Nat.succ_pos _) hn),1,(mem c n 1).mpr hn,(fun e=>Nat.noConfusion e)⟩
theorem loopLen (n:Nat) (l:List Nat) : (List.range.loop n l).length=tally unit n+l.length := by
  induction n generalizing l with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>
    change (List.range.loop n (n::l)).length=_
    rw [ih]
    change tally unit n+(l.length+1)=(tally unit n+1)+l.length
    exact (congrArg (Nat.add (tally unit n)) (Nat.add_comm l.length 1)).trans (Nat.add_assoc _ _ _).symm
theorem card (c:RangeCert) (n:Nat) : (List.range n).length=n := (loopLen n []).trans ((Nat.add_zero _).trans (unitIdentity (sumCert c) n))
theorem loopAppend (n:Nat) (l r:List Nat) : List.range.loop n (l++r)=List.range.loop n l++r := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>exact ih (n::l)
theorem rangeSucc (n:Nat) : List.range (n+1)=List.range n++[n] := loopAppend n [] [n]
theorem memSnoc (l:List Nat) (n x:Nat) (hx:x∈l++[n]) : x∈l ∨ x=n := by
  induction l with
  | nil=>cases hx with | head=>exact Or.inr rfl | tail _ h=>exact False.elim (nomatch h)
  | cons a l ih=>
    cases hx with
    | head=>exact Or.inl (.head _)
    | tail _ h=>cases ih h with | inl g=>exact Or.inl (.tail _ g) | inr g=>exact Or.inr g

theorem nodupSnoc (l:List Nat) (n:Nat) (h:l.Nodup) (hn:n∉l) : (l++[n]).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.cons (fun x hx=>nomatch hx) List.Pairwise.nil
  | cons a l ih=>
    cases h with
    | cons ha hl=>
      apply List.Pairwise.cons
      · intro x hx
        cases memSnoc l n x hx with
        | inl g=>exact ha _ g
        | inr e=>exact fun e'=>hn ((e'.trans e).symm ▸ List.Mem.head l)
      · exact ih hl (fun h=>hn (.tail a h))
theorem nodup (c:RangeCert) (n:Nat) : (List.range n).Nodup := by
  induction n with
  | zero=>exact .nil
  | succ n ih=>rw [rangeSucc];exact nodupSnoc _ n ih (notSelf c n)
end Peanlib.NatRangeExact

namespace Peanlib.NatRangeSubperm
open Peanlib.NatRangeExact

theorem snocSublist (l:List Nat) (n:Nat) : List.Sublist l (l++[n]) := by
  induction l with
  | nil=>exact .cons _ .slnil
  | cons a l ih=>exact .cons_cons a ih

theorem rangeSublist {m n:Nat} (h:m≤ n) : List.Sublist (List.range m) (List.range n) := by
  induction h with
  | refl=>exact List.Sublist.refl _
  | step h ih=>exact ih.trans (by rw [rangeSucc];exact snocSublist _ _)

theorem permLen {α:Type u} {l r:List α} (h:l.Perm r) : l.length=r.length := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg Nat.succ ih
  | swap a b t=>rfl
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem sublistLen {α:Type u} {l r:List α} (h:List.Sublist l r) : l.length≤ r.length := by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons a h ih=>exact Nat.le_trans ih (Nat.le_succ _)
  | cons_cons a h ih=>exact Nat.succ_le_succ ih
theorem permRefl {α:Type u} (l:List α) : l.Perm l := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>exact .cons a ih
theorem subperm (c:RangeCert) (m n:Nat) : (List.range m).Subperm (List.range n)↔m≤ n := by
  constructor
  · intro h
    obtain ⟨l,hp,hs⟩:=h
    have e:=permLen hp
    have hm:=sublistLen hs
    rw [e,card c m,card c n] at hm
    exact hm
  · intro h
    exact ⟨List.range m,permRefl _,rangeSublist h⟩
end Peanlib.NatRangeSubperm

namespace Peanlib.ReplicateExact
open Peanlib.FinCountClean Peanlib.ListUnitShape Peanlib.NatRangeExact Peanlib.NatRangeSubperm

theorem replicateShape {α:Type u} (n:Nat) (a:α) : (List.replicate n a).length=tally unit n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih
theorem card (c:RangeCert) {α:Type u} (n:Nat) (a:α) : (List.replicate n a).length=n := (replicateShape n a).trans (unitIdentity (sumCert c) n)
theorem memLength {α:Type u} {l:List α} {b:α} (h:b∈l) : 0< l.length := by cases h <;> exact Nat.succ_pos _
theorem memValue {α:Type u} {a b:α} {n:Nat} (h:b∈List.replicate n a) : b=a := by
  induction n with
  | zero=>exact False.elim (nomatch h)
  | succ n ih=>cases h with | head=>rfl | tail _ h=>exact ih h
theorem mem (c:RangeCert) {α:Type u} (a b:α) (n:Nat) : b∈List.replicate n a↔n≠0∧b=a := by
  constructor
  · intro h
    have hl:=memLength h
    rw [card c n a] at hl
    exact ⟨fun e=>Nat.not_lt_zero _ (e ▸ hl),memValue h⟩
  · intro h
    obtain ⟨hn,e⟩:=h
    cases n with
    | zero=>exact False.elim (hn rfl)
    | succ n=>subst b;exact List.Mem.head _
theorem eqMem (c:RangeCert) {α:Type u} (a b:α) (n:Nat) (h:b∈List.replicate n a) : b=a := ((mem c a b n).mp h).2
theorem singletonSubset (c:RangeCert) {α:Type u} (n:Nat) (a:α) : ∀ ⦃b:α⦄,b∈List.replicate n a→b∈[a] := by
  intro b h;have e:=eqMem c a b n h;subst b;exact List.Mem.head []

theorem permMem {α:Type u} {l r:List α} (p:l.Perm r) {x:α} (h:x∈l) : x∈r := by
  induction p with
  | nil=>exact False.elim (nomatch h)
  | cons a p ih=>cases h with | head=>exact .head _ | tail _ h=>exact .tail a (ih h)
  | swap a b l=>cases h with | head=>exact .tail _ (.head _) | tail _ h=>cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (.tail _ h)
  | trans p q ihp ihq=>exact ihq (ihp h)

theorem allReplicate {α:Type u} (a:α) (l:List α) (h:∀ x∈l,x=a) : l=List.replicate l.length a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have e:=h b (.head l)
    have hl:=ih (fun x hx=>h x (.tail b hx))
    change b::l=a::List.replicate l.length a
    exact (congrArg (List.cons b) hl).trans (congrArg (fun x=>x::List.replicate l.length a) e)

theorem repLeCoe (c:RangeCert) {α:Type u} (a:α) (n:Nat) (l:List α) : (List.replicate n a).Subperm l↔List.Sublist (List.replicate n a) l := by
  constructor
  · intro h
    obtain ⟨r,p,s⟩:=h
    have e:=allReplicate a r (fun x hx=>eqMem c a x n (permMem p hx))
    have f:=permLen p
    rw [card c n a] at f
    rw [f] at e
    exact e ▸ s
  · intro h;exact ⟨List.replicate n a,permRefl _,h⟩
theorem repSublist {α:Type u} (a:α) {k n:Nat} (h:k≤ n) : List.Sublist (List.replicate k a) (List.replicate n a) := by
  induction h with
  | refl=>exact List.Sublist.refl _
  | step h ih=>exact .cons a ih

theorem repLeRep (c:RangeCert) {α:Type u} (a:α) (k n:Nat) : (List.replicate k a).Subperm (List.replicate n a)↔k≤ n := by
  constructor
  · intro h
    have f:=sublistLen ((repLeCoe c a k _).mp h)
    rw [card c k a,card c n a] at f
    exact f
  · intro h
    exact (repLeCoe c a k _).mpr (repSublist a h)
theorem repMono (c:RangeCert) {α:Type u} (a:α) (k n:Nat) (h:k≤ n) : (List.replicate k a).Subperm (List.replicate n a) := (repLeRep c a k n).mpr h

theorem goEqual {α:Type u} [DecidableEq α] (a:α) (n k:Nat) : List.countP.go (fun x=>decide (a=x)) (List.replicate n a) k=tally unit n+k := by
  induction n generalizing k with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>
    change (bif decide (a=a) then List.countP.go (fun x=>decide (a=x)) (List.replicate n a) (k+1) else List.countP.go (fun x=>decide (a=x)) (List.replicate n a) k)=_
    rw [decide_eq_true rfl]
    change List.countP.go (fun x=>decide (a=x)) (List.replicate n a) (k+1)=(tally unit n+1)+k
    rw [ih]
    exact (congrArg (Nat.add (tally unit n)) (Nat.add_comm k 1)).trans (Nat.add_assoc _ _ _).symm

theorem goDifferent {α:Type u} [DecidableEq α] (a b:α) (e:b≠a) (n k:Nat) : List.countP.go (fun x=>decide (a=x)) (List.replicate n b) k=k := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (bif decide (a=b) then List.countP.go (fun x=>decide (a=x)) (List.replicate n b) (k+1) else List.countP.go (fun x=>decide (a=x)) (List.replicate n b) k)=k
    rw [decide_eq_false (fun h=>e h.symm)];exact ih

theorem countSelf (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (n:Nat) : (List.replicate n a).countP (fun x=>decide (a=x))=n :=
  (goEqual a n 0).trans ((Nat.add_zero _).trans (unitIdentity (sumCert c) n))
theorem countRep (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (n:Nat) : (List.replicate n b).countP (fun x=>decide (a=x))=if b=a then n else 0 := by
  by_cases e:b=a
  · subst b;rw [if_pos rfl];exact countSelf c a n
  · rw [if_neg e];exact goDifferent a b e n 0
theorem eqLength (c:RangeCert) {α:Type u} (a:α) (l:List α) : l=List.replicate l.length a↔∀ b∈l,b=a := by
  constructor
  · intro h b hb;exact eqMem c a b l.length (h ▸ hb)
  · exact allReplicate a l

theorem subsetOne (c:RangeCert) {α:Type u} (a:α) (l:List α) : (∀ ⦃b:α⦄,b∈l→b∈[a])↔∃ n,l=List.replicate n a := by
  constructor
  · intro h
    refine ⟨l.length,(eqLength c a l).mpr (fun b hb=>?_ )⟩
    have hm:=h hb
    cases hm with | head=>rfl | tail _ h=>exact False.elim (nomatch h)
  · intro h
    obtain ⟨n,e⟩:=h
    subst l;exact singletonSubset c n a

theorem rightInj (c:RangeCert) {α:Type u} (n:Nat) (hn:n≠0) : Function.Injective (fun a:α=>List.replicate n a) := by
  intro a b h
  change List.replicate n a=List.replicate n b at h
  exact eqMem c b a n (h ▸ (mem c a a n).mpr ⟨hn,rfl⟩)
theorem rightIff (c:RangeCert) {α:Type u} (a b:α) (n:Nat) (hn:n≠0) : List.replicate n a=List.replicate n b↔a=b := ⟨fun h=>rightInj c n hn h,fun h=>congrArg (List.replicate n) h⟩
theorem rightIffZero (c:RangeCert) {α:Type u} (a b:α) (n:Nat) : List.replicate n a=List.replicate n b↔n=0∨a=b := by
  by_cases h:n=0
  · subst n;exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  · exact ⟨fun e=>Or.inr ((rightIff c a b n h).mp e),fun g=>g.elim (fun e=>False.elim (h e)) (rightIff c a b n h).mpr⟩
theorem leftInj (c:RangeCert) {α:Type u} (a:α) : Function.Injective (fun n:Nat=>List.replicate n a) := by
  intro n m h
  exact (card c n a).symm.trans ((congrArg List.length h).trans (card c m a))
theorem leftIff (c:RangeCert) {α:Type u} (a:α) (n m:Nat) : List.replicate n a=List.replicate m a↔n=m := ⟨fun h=>leftInj c a h,fun e=>congrArg (fun k=>List.replicate k a) e⟩

theorem appendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendMem {α:Type u} (l r:List α) (x:α) (h:x∈l++r) : x∈l∨x∈r := by
  induction l with
  | nil=>exact Or.inr h
  | cons a l ih=>cases h with | head=>exact Or.inl (.head _) | tail _ h=>exact (ih h).elim (fun e=>Or.inl (.tail _ e)) Or.inr

theorem add (c:RangeCert) {α:Type u} (m n:Nat) (a:α) : List.replicate (m+n) a=List.replicate m a++List.replicate n a := by
  have hl:=allReplicate a (List.replicate m a++List.replicate n a) (fun x hx=>(appendMem _ _ _ hx).elim (eqMem c a x m) (eqMem c a x n))
  rw [appendLen,card c m a,card c n a] at hl
  exact hl.symm
end Peanlib.ReplicateExact

namespace Peanlib.TakeBoundaryExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact Peanlib.FinCountClean Peanlib.ListUnitShape

theorem minRight {m n:Nat} (h:n≤ m) : Nat.min m n=n := by
  by_cases g:m≤ n
  · exact (Nat.min_eq_left g).trans (Nat.le_antisymm g h)
  · exact if_neg g

theorem minLeftBound (m n:Nat) : Nat.min m n≤ m := by
  by_cases h:m≤ n
  · exact Eq.mpr (congrArg (fun k=>k≤ m) (show Nat.min m n=m from Nat.min_eq_left h)) (Nat.le_refl _)
  · exact Eq.mpr (congrArg (fun k=>k≤ m) (show Nat.min m n=n from if_neg h)) (Nat.le_of_lt (Nat.lt_of_not_ge h))

theorem minSucc (m n:Nat) : Nat.min (m+1) (n+1)=Nat.min m n+1 := by
  by_cases h:m≤ n
  · exact (show Nat.min (m+1) (n+1)=m+1 from Nat.min_eq_left (Nat.succ_le_succ h)).trans (congrArg Nat.succ (show Nat.min m n=m from Nat.min_eq_left h)).symm
  · have hn:n≤ m:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    exact (minRight (Nat.succ_le_succ hn)).trans (congrArg Nat.succ (minRight hn)).symm

theorem takeShape {α:Type u} (l:List α) (n:Nat) : (l.take n).length=tally unit (Nat.min n l.length) := by
  induction n generalizing l with
  | zero=>exact congrArg (tally unit) (show Nat.min 0 l.length=0 from Nat.min_eq_left (Nat.zero_le _)).symm
  | succ n ih=>
    cases l with
    | nil=>exact congrArg (tally unit) (minRight (Nat.zero_le (n+1))).symm
    | cons a l=>
      change (l.take n).length+1=tally unit (Nat.min (n+1) (l.length+1))
      rw [minSucc,ih]
      rfl

theorem takeLen (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : (l.take n).length=Nat.min n l.length := (takeShape l n).trans (unitIdentity (sumCert c) _)

theorem fullTake {α:Type u} (l:List α) (n:Nat) (h:(l.take n).length=l.length) : l.take n=l := by
  induction n generalizing l with
  | zero=>cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion h)
  | succ n ih=>cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l (Nat.succ.inj h))

theorem takeSelf (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.take n=l↔l.length≤ n := by
  constructor
  · intro h;have e:=(takeLen c l n).symm.trans (congrArg List.length h)
    exact Eq.mp (congrArg (fun k=>k≤ n) e) (minLeftBound n l.length)
  · intro h;exact fullTake l n ((takeLen c l n).trans (minRight h))
theorem selfTake (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l=l.take n↔l.length≤ n := ⟨fun h=>(takeSelf c l n).mp h.symm,fun h=>((takeSelf c l n).mpr h).symm⟩

theorem appNil {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem takeAppPrefix {α:Type u} (l r:List α) (n:Nat) (h:n≤ l.length) : (l++r).take n=l.take n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with | nil=>exact False.elim (Nat.not_succ_le_zero _ h) | cons a l=>exact congrArg (List.cons a) (ih l (Nat.le_of_succ_le_succ h))

theorem takeLeft (c:RangeCert) {α:Type u} (l r:List α) (n:Nat) : (l++r).take n=l.take n↔r=[]∨n≤ l.length := by
  constructor
  · intro h
    by_cases e:r=[]
    · exact Or.inl e
    · apply Or.inr
      by_cases hn:n≤ l.length
      · exact hn
      · have hl:l.length< n:=Nat.lt_of_not_ge hn
        have hr:0< r.length := by cases r with | nil=>exact False.elim (e rfl) | cons a r=>exact Nat.succ_pos _
        have ht:l.length<(l++r).length := Eq.mpr (congrArg (fun k=>l.length< k) (appendLen l r)) (Nat.lt_add_of_pos_right hr)
        have eqLen:Nat.min n (l++r).length=Nat.min n l.length := (takeLen c (l++r) n).symm.trans ((congrArg List.length h).trans (takeLen c l n))
        rw [minRight (Nat.le_of_lt hl)] at eqLen
        have hm:l.length< Nat.min n (l++r).length := by
          by_cases u:n≤(l++r).length
          · exact Eq.mpr (congrArg (fun t=>l.length< t) (show Nat.min n (l++r).length=n from Nat.min_eq_left u)) hl
          · exact Eq.mpr (congrArg (fun t=>l.length< t) (minRight (Nat.le_of_lt (Nat.lt_of_not_ge u)))) ht
        rw [eqLen] at hm;exact False.elim (Nat.lt_irrefl _ hm)
  · intro h;cases h with | inl e=>subst r;rw [appNil] | inr h=>exact takeAppPrefix l r n h

theorem leftTake (c:RangeCert) {α:Type u} (l r:List α) (n:Nat) : l.take n=(l++r).take n↔r=[]∨n≤ l.length :=
  ⟨fun h=>(takeLeft c l r n).mp h.symm,fun h=>((takeLeft c l r n).mpr h).symm⟩
theorem dropShape {α:Type u} (l:List α) (n:Nat) : (l.drop n).length=tally unit (l.length-n) := by
  induction n generalizing l with
  | zero=>
    induction l with
    | nil=>rfl
    | cons a l ih=>exact congrArg Nat.succ ih
  | succ n ih=>
    cases l with
    | nil=>exact congrArg (tally unit) (Nat.zero_sub (n+1)).symm
    | cons a l=>exact (ih l).trans (congrArg (tally unit) (Nat.succ_sub_succ l.length n)).symm

theorem dropLen (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : (l.drop n).length=l.length-n :=
  (dropShape l n).trans (unitIdentity (sumCert c) _)

theorem subPos {m n:Nat} (h:n< m) : 0< m-n := by
  induction n generalizing m with
  | zero=>exact h
  | succ n ih=>cases m with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ m=>exact Eq.mpr (congrArg (Nat.lt 0) (Nat.succ_sub_succ m n)) (ih (Nat.lt_of_succ_lt_succ h))

theorem dropGetNative {α:Type u} (l:List α) (n:Nat) (h:n< l.length) (hp:0<(l.drop n).length) : l.get ⟨n,h⟩::l.drop (n+1)=l.drop n := by
  induction n generalizing l with
  | zero=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hp) | cons a l=>rfl
  | succ n ih=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hp) | cons a l=>exact ih l (Nat.lt_of_succ_lt_succ h) hp

theorem dropGet (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:n< l.length) : l.get ⟨n,h⟩::l.drop (n+1)=l.drop n :=
  dropGetNative l n h (Eq.mpr (congrArg (Nat.lt 0) (dropLen c l n)) (subPos h))
theorem dropGetFin (c:RangeCert) {α:Type u} (l:List α) (n:Fin l.length) : l.get n::l.drop (n.val+1)=l.drop n.val := dropGet c l n.val n.isLt

theorem takeOneDrop (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:n< l.length) : (l.drop n).take 1=[l.get ⟨n,h⟩] := by
  rw [←dropGet c l n h];rfl

theorem takeConcatNative {α:Type u} (l:List α) (n:Nat) (h:n< l.length) (hl:(l.take n).length=n) : l.take n++[l.get ⟨n,h⟩]=l.take (n+1) := by
  induction n generalizing l with
  | zero=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ h) | cons a l=>rfl
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.noConfusion hl)
    | cons a l=>exact congrArg (List.cons a) (ih l (Nat.lt_of_succ_lt_succ h) (Nat.succ.inj hl))

theorem takeConcat (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:n< l.length) : l.take n++[l.get ⟨n,h⟩]=l.take (n+1) :=
  takeConcatNative l n h ((takeLen c l n).trans (Nat.min_eq_left (Nat.le_of_lt h)))
end Peanlib.TakeBoundaryExact

namespace Peanlib.ListLengthExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact Peanlib.FinCountClean Peanlib.ListUnitShape

theorem lenPos (c:RangeCert) {α:Type u} (l:List α) : 0< l.length↔l≠[] := by
  constructor
  · intro h e;subst l;exact Nat.not_lt_zero _ h
  · intro h
    cases l with
    | nil=>exact False.elim (h rfl)
    | cons a l=>
      have e:=unitIdentity (sumCert c) l.length
      exact Eq.mp (congrArg (fun k=>0< k+1) e) (Nat.succ_pos _)

theorem lenSucc (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.length=n+1↔∃ a t,a::t=l∧t.length=n := by
  constructor
  · intro h
    have ht:=(unitIdentity (sumCert c) l.length).trans h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion ht)
    | cons a l=>
      have he:tally unit l.length=n:=Nat.succ.inj ht
      exact ⟨a,l,rfl,(unitIdentity (sumCert c) l.length).symm.trans he⟩
  · intro h
    obtain ⟨a,t,e,ht⟩:=h
    exact (congrArg List.length e).symm.trans (congrArg Nat.succ ht)

theorem existsSucc (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:l.length=n+1) : ∃ a t,l=a::t := by
  obtain ⟨a,t,e,_⟩:=(lenSucc c l n).mp h
  exact ⟨a,t,e.symm⟩

theorem lenNil {α:Type u} (l:List α) (h:l.length=0) : l=[] := by
  cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion h)

theorem lenTwo (c:RangeCert) {α:Type u} (l:List α) : l.length=2↔∃ a b,l=[a,b] := by
  constructor
  · intro h
    obtain ⟨a,t,e,ht⟩:=(lenSucc c l 1).mp h
    obtain ⟨b,r,er,hr⟩:=(lenSucc c t 0).mp ht
    have z:=lenNil r hr
    subst r;subst t;exact ⟨a,b,e.symm⟩
  · intro h;obtain ⟨a,b,e⟩:=h;subst l;rfl

theorem lenThree (c:RangeCert) {α:Type u} (l:List α) : l.length=3↔∃ a b d,l=[a,b,d] := by
  constructor
  · intro h
    obtain ⟨a,t,e,ht⟩:=(lenSucc c l 2).mp h
    obtain ⟨b,d,er⟩:=(lenTwo c t).mp ht
    subst t;exact ⟨a,b,d,e.symm⟩
  · intro h;obtain ⟨a,b,d,e⟩:=h;subst l;rfl

theorem lenFour (c:RangeCert) {α:Type u} (l:List α) : l.length=4↔∃ a b d e,l=[a,b,d,e] := by
  constructor
  · intro h
    obtain ⟨a,t,e,ht⟩:=(lenSucc c l 3).mp h
    obtain ⟨b,d,f,er⟩:=(lenThree c t).mp ht
    subst t;exact ⟨a,b,d,f,e.symm⟩
  · intro h;obtain ⟨a,b,d,e,f⟩:=h;subst l;rfl

theorem lenTwoHead (c:RangeCert) {α:Type u} (l:List α) (h:l≠[]) : l.length=2↔l=[l.head h,l.getLast h] := by
  constructor
  · intro e
    obtain ⟨a,b,he⟩:=(lenTwo c l).mp e
    subst l;rfl
  · intro e
    exact (lenTwo c l).mpr ⟨l.head h,l.getLast h,e⟩

theorem injLength (c:RangeCert) {α:Type u} : Function.Injective (List.length:List α→Nat)↔Subsingleton α := by
  constructor
  · intro h;constructor;intro a b
    have he:List.replicate 1 a=List.replicate 1 b := h ((card c 1 a).trans (card c 1 b).symm)
    exact rightInj c 1 (fun e=>Nat.noConfusion e) he
  · intro h l r e
    cases l with
    | nil=>exact (lenNil r e.symm).symm
    | cons a l=>
      have h1:=allReplicate a (a::l) (fun x _=>h.elim x a)
      have h2:=allReplicate a r (fun x _=>h.elim x a)
      exact h1.trans ((congrArg (fun n=>List.replicate n a) e).trans h2.symm)

theorem injLengthInst (c:RangeCert) {α:Type u} [Subsingleton α] : Function.Injective (List.length:List α→Nat) := (injLength c).mpr inferInstance
end Peanlib.ListLengthExact

namespace Peanlib.LastBoundaryExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact Peanlib.TakeBoundaryExact

theorem subSelf (n:Nat) : n-n=0 := by
  induction n with | zero=>rfl | succ n ih=>exact (Nat.succ_sub_succ n n).trans ih

theorem lastLt {α:Type u} (l:List α) (h:l≠[]) : l.length-1< l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>change l.length+1-1< l.length+1;rw [Nat.add_one_sub_one];exact Nat.lt_succ_self _

theorem lastIndex {α:Type u} (l:List α) (h:l≠[]) : l.get ⟨l.length-1,lastLt l h⟩=l.getLast h := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact ih (fun e=>nomatch e)

theorem lastDrop (c:RangeCert) {α:Type u} (l:List α) (h:l≠[]) : l.drop (l.length-1)=[l.getLast h] := by
  have e:l.length-1+1=l.length := by
    cases l with
    | nil=>exact False.elim (h rfl)
    | cons a l=>change l.length+1-1+1=l.length+1;rw [Nat.add_one_sub_one]
  have emp:(l.drop l.length)=[] := Peanlib.ListLengthExact.lenNil _ ((dropLen c l l.length).trans (subSelf l.length))
  have hg:=dropGet c l (l.length-1) (lastLt l h)
  rw [e,emp,lastIndex l h] at hg
  exact hg.symm

theorem dropDrop {α:Type u} (l:List α) (m n:Nat) : (l.drop m).drop n=l.drop (m+n) := by
  induction m generalizing l with
  | zero=>rw [Nat.zero_add];rfl
  | succ m ih=>
    cases l with
    | nil=>cases n <;> rfl
    | cons a l=>
      rw [Nat.succ_add]
      exact ih l

theorem dropPrefix {α:Type u} (l r:List α) : (l++r).drop l.length=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact ih

theorem appendNonempty {α:Type u} (l r:List α) (h:r≠[]) : l++r≠[] := by
  cases l with | nil=>exact h | cons a l=>intro e;nomatch e

theorem appendLast (c:RangeCert) {α:Type u} (l r:List α) (h:r≠[]) : (l++r).getLast (appendNonempty l r h)=r.getLast h := by
  have he:(l++r).length-1=l.length+(r.length-1) := by
    rw [appendLen]
    cases r with
    | nil=>exact False.elim (h rfl)
    | cons b r=>change l.length+(r.length+1)-1=l.length+(r.length+1-1)
                rw [←Nat.add_assoc,Nat.add_one_sub_one,Nat.add_one_sub_one]
  have hd:(l++r).drop ((l++r).length-1)=r.drop (r.length-1) := by rw [he,←dropDrop,dropPrefix]
  have eq: [(l++r).getLast (appendNonempty l r h)]=[r.getLast h] := (lastDrop c (l++r) _).symm.trans (hd.trans (lastDrop c r h))
  exact (List.cons.inj eq).1

theorem appendSingleton (c:RangeCert) {α:Type u} (l:List α) (a:α) : (l++[a]).getLast (appendNonempty l [a] (fun e=>nomatch e))=a :=
  appendLast c l [a] (fun e=>nomatch e)

theorem dropLastTake {α:Type u} (l:List α) : l.dropLast=l.take (l.length-1) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg (List.cons a) ih

theorem takeDropAppend {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with | nil=>rfl | cons a l=>exact congrArg (List.cons a) (ih l)

theorem dropLastAppend (c:RangeCert) {α:Type u} (l:List α) (h:l≠[]) : l.dropLast++[l.getLast h]=l := by
  rw [dropLastTake,←lastDrop c l h];exact takeDropAppend l (l.length-1)

theorem lastQEq {α:Type u} (l:List α) (h:l≠[]) : l.getLast?=some (l.getLast h) := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with | nil=>rfl | cons b l=>exact ih (fun e=>nomatch e)

theorem lastQMem {α:Type u} (l:List α) (a:α) (h:a∈l.getLast?) : ∃ hn:l≠[],a=l.getLast hn := by
  have hn:l≠[] := fun e=>by subst l;nomatch h
  refine ⟨hn,?_⟩
  rw [lastQEq l hn] at h;cases h;rfl

theorem dropLastAppendQ (c:RangeCert) {α:Type u} (l:List α) (a:α) (h:a∈l.getLast?) : l.dropLast++[a]=l := by
  obtain ⟨hn,e⟩:=lastQMem l a h
  rw [e];exact dropLastAppend c l hn

theorem lastQAppend (c:RangeCert) {α:Type u} (l r:List α) (h:r≠[]) : (l++r).getLast?=r.getLast? := by
  rw [lastQEq (l++r) (appendNonempty l r h),lastQEq r h,appendLast c l r h]

theorem lastQAppendCons (c:RangeCert) {α:Type u} (l:List α) (a:α) (r:List α) : (l++a::r).getLast?=(a::r).getLast? := lastQAppend c l (a::r) (fun e=>nomatch e)

theorem memLastQAppend (c:RangeCert) {α:Type u} (l r:List α) (a:α) (h:a∈r.getLast?) : a∈(l++r).getLast? := by
  obtain ⟨hn,_⟩:=lastQMem r a h
  rw [lastQAppend c l r hn];exact h

theorem memDropLast (c:RangeCert) {α:Type u} (l:List α) (a:α) (h:a∈l) (hne:a≠l.getLast (fun e=>by subst l;nomatch h)) : a∈l.dropLast := by
  have hn:l≠[]:=fun e=>by subst l;nomatch h
  have hm:=Eq.mpr (congrArg (fun t=>a∈t) (dropLastAppend c l hn)) h
  cases appendMem _ _ _ hm with
  | inl h=>exact h
  | inr h=>cases h with | head=>exact False.elim (hne rfl) | tail _ h=>exact False.elim (nomatch h)

theorem memDropLastQ (c:RangeCert) {α:Type u} (l:List α) (a:α) (h:a∈l) (hne:some a≠l.getLast?) : a∈l.dropLast := by
  have hn:l≠[]:=fun e=>by subst l;nomatch h
  apply memDropLast c l a h
  intro e
  apply hne
  rw [lastQEq l hn,e]
theorem concatAppend {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih

theorem concatNonempty {α:Type u} (l:List α) (a:α) : l.concat a≠[] := fun e=>appendNonempty l [a] (fun h=>nomatch h) ((concatAppend l a).symm.trans e)

theorem lastCongr {α:Type u} {l r:List α} (hl:l≠[]) (hr:r≠[]) (e:l=r) : l.getLast hl=r.getLast hr := by subst r;rfl

theorem concatLast (c:RangeCert) {α:Type u} (l:List α) (a:α) : (l.concat a).getLast (concatNonempty l a)=a := by
  exact (lastCongr (concatNonempty l a) (appendNonempty l [a] (fun h=>nomatch h)) (concatAppend l a)).trans (appendSingleton c l a)
theorem lastDEq {α:Type u} (l:List α) (d:α) (h:l≠[]) : l.getLastD d=l.getLast h := by
  cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl

theorem memDropLastD (c:RangeCert) {α:Type u} (l:List α) (a d:α) (h:a∈l) (hne:a≠l.getLastD d) : a∈l.dropLast := by
  have hn:l≠[]:=fun e=>by subst l;nomatch h
  apply memDropLast c l a h
  intro e;exact hne (e.trans (lastDEq l d hn).symm)
end Peanlib.LastBoundaryExact

namespace Peanlib.CycleNextExact
open Peanlib.NatRangeExact Peanlib.LastBoundaryExact
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
theorem shiftFind {α:Type u} (p:α→Bool) (l:List α) (k:Nat) :
    List.findIdx.go p l (k+1)=List.findIdx.go p l k+1 := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then k+1 else List.findIdx.go p l (k+1+1))=(bif p a then k else List.findIdx.go p l (k+1))+1
    cases e:p a with | true=>rfl | false=>exact ih (k+1)
theorem idxCons {α:Type u} [BEq α] (a b:α) (l:List α) :
    List.idxOf a (b::l)=(bif b==a then 0 else List.idxOf a l+1) := by
  change (bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 1)=(bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 0+1)
  cases e:b==a with | true=>rfl | false=>exact shiftFind _ _ 0
theorem idxHead {α:Type u} [DecidableEq α] (a:α) (l:List α) : (a::l).idxOf a=0 := by
  rw [idxCons]
  change (bif a==a then 0 else List.idxOf a l+1)=0
  rw [beq_self_eq_true];rfl
theorem idxTail {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a≠b) :
    (b::l).idxOf a=l.idxOf a+1 := by
  have e:(b==a)=false:=by cases z:b==a with | false=>rfl | true=>exact False.elim (h (eq_of_beq z).symm)
  rw [idxCons,e]
  rfl
theorem memHeadCase {α:Type u} {a b:α} {l:List α} (h:a∈b::l) : a=b∨a∈l := by
  cases h with | head=>exact .inl rfl | tail _ h=>exact .inr h
theorem memTailOfNe {α:Type u} {a b:α} {l:List α} (h:a∈b::l) (hne:a≠b) : a∈l :=
  (memHeadCase h).elim (fun e=>False.elim (hne e)) id
def memDec {α:Type u} [DecidableEq α] (a:α) : (l:List α)→Decidable (a∈l)
  | []=>isFalse (fun h=>nomatch h)
  | b::l=>
    if e:a=b then isTrue (Eq.mp (congrArg (fun a=>a∈b::l) e.symm) (.head _))
    else match memDec a l with
      | isTrue h=>isTrue (.tail _ h)
      | isFalse h=>isFalse (fun hm=>h (memTailOfNe hm e))

theorem nonemptyOfMem {α:Type u} {a:α} {l:List α} (h:a∈l) : l≠[] := fun e=>Eq.mp (congrArg (fun l=>a∈l) e) h |> fun h=>nomatch h
theorem idxBound (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.idxOf a< l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    by_cases e:a=b
    · subst b;rw [idxHead];exact (cut c 0 l.length).mpr (match l.length with | 0=>.inl rfl | k+1=>.inr (Nat.succ_pos _))
    · rw [idxTail a b l e];exact Nat.succ_lt_succ (ih (memTailOfNe h e))
theorem idxAbsent (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∉l) :
    l.idxOf a=l.length := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have e:a≠b:=fun e=>h (Eq.mp (congrArg (fun x=>x∈b::l) e.symm) (.head _))
    rw [idxTail a b l e,ih (fun hm=>h (.tail _ hm))]
    rfl
theorem getEqIndex {α:Type u} (l:List α) {i j:Nat} (hi:i< l.length) (hj:j< l.length) (h:i=j) :
    l.get ⟨i,hi⟩=l.get ⟨j,hj⟩ := by subst j;rfl
theorem getMem {α:Type u} (l:List α) (i:Nat) (hi:i< l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))
theorem idxRead (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) :
    l.get ⟨l.idxOf a,idxBound c a l h⟩=a := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    by_cases e:a=b
    · subst b;exact getEqIndex (a::l) _ (Nat.succ_pos _) (idxHead a l)
    · have ht:=memTailOfNe h e
      exact (getEqIndex (b::l) _ (Nat.succ_lt_succ (idxBound c a l ht)) (idxTail a b l e)).trans (ih ht)
theorem memDropLastNative {α:Type u} {a:α} {l:List α} (h:a∈l.dropLast) : a∈l := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x l=>
      change a∈b::(x::l).dropLast at h
      cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (ih h)
theorem dropLastBound (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l.dropLast) :
    l.idxOf a+1< l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x r=>
      by_cases e:a=b
      · subst b;rw [idxHead];exact (cut c 1 (r.length+1)).mpr (match r.length with | 0=>.inl rfl | k+1=>.inr (Nat.succ_lt_succ (Nat.succ_pos _)))
      · have ht:=memTailOfNe h e
        rw [idxTail a b (x::r) e]
        exact Nat.succ_lt_succ (ih ht)
theorem nextOrAt (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∈l.dropLast) :
    l.nextOr a d=l.get ⟨l.idxOf a+1,dropLastBound c a l h⟩ := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x r=>
      change (if a=b then x else (x::r).nextOr a d)=_
      by_cases e:a=b
      · subst b;rw [if_pos rfl];exact (getEqIndex (a::x::r) _ (Nat.succ_lt_succ (Nat.succ_pos _)) (congrArg Nat.succ (idxHead a (x::r)))).symm
      · rw [if_neg e]
        have ht:=memTailOfNe h e
        have ge:=idxTail a b (x::r) e
        exact (ih ht).trans ((getEqIndex (b::x::r) _ (Nat.succ_lt_succ (dropLastBound c a (x::r) ht)) (congrArg Nat.succ ge)).symm)
theorem idxAppendAbsent {α:Type u} [DecidableEq α] (a:α) (l r:List α) (h:a∉l) :
    (l++r).idxOf a=l.length+r.idxOf a := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l ih=>
    have e:a≠b:=fun e=>h (Eq.mp (congrArg (fun x=>x∈b::l) e.symm) (.head _))
    change (b::(l++r)).idxOf a=l.length+1+r.idxOf a
    rw [idxTail a b (l++r) e,ih (fun hm=>h (.tail _ hm))]
    exact Nat.add_right_comm _ _ _
theorem appendLength {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem idxOutsideDropLast (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∉l.dropLast) :
    l.length≤ l.idxOf a+1 := by
  cases l with
  | nil=>exact Nat.zero_le _
  | cons b l=>
    let s:=b::l
    let hn:s≠[]:=fun e=>nomatch e
    have he:=dropLastAppend c s hn
    have ei:=idxAppendAbsent a s.dropLast [s.getLast hn] h
    have el:=appendLength s.dropLast [s.getLast hn]
    calc
      s.length = (s.dropLast++[s.getLast hn]).length := congrArg List.length he.symm
      _ = s.dropLast.length+1 := el
      _ ≤ (s.dropLast.length+[s.getLast hn].idxOf a)+1 := Nat.succ_le_succ (Nat.le_add_right _ _)
      _ = (s.dropLast++[s.getLast hn]).idxOf a+1 := congrArg Nat.succ ei.symm
      _ = s.idxOf a+1 := congrArg (fun l=>l.idxOf a+1) he
theorem nextOrDefaultNum (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α)
    (h:l.length≤ l.idxOf a+1) : l.nextOr a d=d := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    cases l with
    | nil=>rfl
    | cons x r=>
      change (if a=b then x else (x::r).nextOr a d)=d
      by_cases e:a=b
      · subst b
        rw [idxHead] at h
        have hl:(a::x::r).length>1:= (cut c 1 (r.length+1)).mpr
          (match r.length with | 0=>.inl rfl | k+1=>.inr (Nat.succ_lt_succ (Nat.succ_pos _)))
        exact False.elim (Nat.not_le_of_lt hl h)
      · rw [if_neg e]
        rw [idxTail a b (x::r) e] at h
        exact ih (Nat.le_of_succ_le_succ h)
theorem nextOrDefault (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∉l.dropLast) :
    l.nextOr a d=d := nextOrDefaultNum c a d l (idxOutsideDropLast c a l h)

theorem nextOrEqDefault (c:RangeCert) {α:Type u} [DecidableEq α] (a d e:α) (l:List α)
    (h:a∈l.dropLast) : l.nextOr a d=l.nextOr a e := (nextOrAt c a d l h).trans (nextOrAt c a e l h).symm
theorem nextOrMem (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (hd:d∈l) :
    l.nextOr a d∈l := by
  letI := memDec a l.dropLast
  by_cases h:a∈l.dropLast
  · rw [nextOrAt c a d l h];exact getMem l _ _
  · rw [nextOrDefault c a d l h];exact hd
theorem memOfNextOr (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:l.nextOr a d≠d) : a∈l := by
  letI := memDec a l.dropLast
  by_cases e:a∈l.dropLast
  · exact memDropLastNative e
  · exact False.elim (h (nextOrDefault c a d l e))
theorem dropLastOne {α:Type u} (l:List α) (a:α) : (l++[a]).dropLast=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases l with | nil=>rfl | cons x l=>exact congrArg (List.cons b) ih
theorem nextOrAppend (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∉l) :
    (l++[a]).nextOr a d=d :=
  nextOrDefault c a d (l++[a]) (fun h'=>h (Eq.mp (congrArg (fun l=>a∈l) (dropLastOne l a)) h'))
theorem lastMember {α:Type u} (l:List α) (hn:l≠[]) : l.getLast hn∈l := by
  induction l with
  | nil=>exact False.elim (hn rfl)
  | cons a l ih=>cases l with | nil=>exact .head _ | cons b l=>exact .tail _ (ih (fun e=>nomatch e))
theorem nextOrLast (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[])
    (h:l.getLast hn∉l.dropLast) (d:α) : l.nextOr (l.getLast hn) d=d :=
  nextOrDefault c _ d l h
theorem headFromGet {α:Type u} (l:List α) (hn:l≠[]) (h:0< l.length) : l.get ⟨0,h⟩=l.head hn := by
  cases l with | nil=>exact False.elim (hn rfl) | cons a l=>rfl
theorem nextLast (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[])
    (h:l.getLast hn∉l.dropLast) : l.next (l.getLast hn) (lastMember l hn)=l.head hn := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact nextOrLast c (a::l) hn h a
theorem nextMem (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.next a h∈l := by
  cases l with
  | nil=>nomatch h
  | cons b l=>exact nextOrMem c a b (b::l) (.head _)
theorem memAppendCase {α:Type u} {a:α} (l r:List α) (h:a∈l++r) : a∈l∨a∈r := by
  induction l with
  | nil=>exact .inr h
  | cons b l ih=>
    cases h with
    | head=>exact .inl (.head _)
    | tail _ h=>cases ih h with | inl hx=>exact .inl (.tail _ hx) | inr hr=>exact .inr hr
theorem singleMemEq {α:Type u} {a b:α} (h:a∈[b]) : a=b := by cases h with | head=>rfl | tail _ h=>nomatch h
theorem lastEqOfOutside (c:RangeCert) {α:Type u} (a:α) (l:List α) (ha:a∈l) (hn:l≠[]) (h:a∉l.dropLast) :
    a=l.getLast hn := by
  have e:=dropLastAppend c l hn
  have hm: a∈l.dropLast++[l.getLast hn]:=Eq.mp (congrArg (fun l=>a∈l) e.symm) ha
  exact (memAppendCase l.dropLast [l.getLast hn] hm).elim (fun hm=>False.elim (h hm)) singleMemEq
theorem dropLastLen (c:RangeCert) {α:Type u} (l:List α) : l.dropLast.length=l.length-1 :=
  (congrArg List.length (dropLastTake l)).trans ((Peanlib.TakeBoundaryExact.takeLen c l (l.length-1)).trans (Nat.min_eq_left (Nat.sub_le _ _)))
theorem idxLast (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) (h:a∉l.dropLast) :
    l.idxOf a=l.length-1 := by
  let hn:=nonemptyOfMem ha
  have e:=dropLastAppend c l hn
  have he:=lastEqOfOutside c a l ha hn h
  have eq:([l.getLast hn]:List α).idxOf a=0:=Eq.mp (congrArg (fun x=>([l.getLast hn]:List α).idxOf x=0) he.symm) (idxHead _ [])
  exact (congrArg (fun l=>l.idxOf a) e.symm).trans ((idxAppendAbsent a l.dropLast [l.getLast hn] h).trans
    ((congrArg (Nat.add l.dropLast.length) eq).trans ((Nat.add_zero _).trans (dropLastLen c l))))
theorem lengthPos {α:Type u} {a:α} {l:List α} (h:a∈l) : 0< l.length := by cases l with | nil=>nomatch h | cons a l=>exact Nat.succ_pos _
theorem lenPredSucc {α:Type u} (l:List α) (h:l≠[]) : l.length-1+1=l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>rfl
theorem nextIndex (c:RangeCert) (small:∀ n m:Nat,n< m→n%m=n) (self:∀ m:Nat,0< m→m%m=0) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    l.next a ha=l.get ⟨(l.idxOf a+1)%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := by
  cases l with
  | nil=>nomatch ha
  | cons b l=>
    let s:=b::l
    letI := memDec a s.dropLast
    by_cases h:a∈s.dropLast
    · change s.nextOr a b=_
      exact (nextOrAt c a b s h).trans (getEqIndex s _ _ (small _ _ (dropLastBound c a s h)).symm)
    · have ei: s.idxOf a+1=s.length:=(congrArg Nat.succ (idxLast c a s ha h)).trans (lenPredSucc s (fun e=>nomatch e))
      have ez:(s.idxOf a+1)%s.length=0 := (congrArg (fun x=>x%s.length) ei).trans (self _ (lengthPos ha))
      change s.nextOr a b=_
      exact (nextOrDefault c a b s h).trans ((getEqIndex s _ (Nat.succ_pos _) ez).symm)
theorem readInj (c:RangeCert) {α:Type u} (l:List α) (h:l.Nodup) (i j:Nat)
    (hi:i< l.length) (hj:j< l.length) (he:l.get ⟨i,hi⟩=l.get ⟨j,hj⟩) : i=j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases h with
    | cons hn hl=>
      cases i with
      | zero=>
        cases j with
        | zero=>rfl
        | succ j=>
          have e:a=l.get ⟨j,Nat.lt_of_succ_lt_succ hj⟩:=he
          exact False.elim (hn _ (getMem l j (Nat.lt_of_succ_lt_succ hj)) e)
      | succ i=>
        cases j with
        | zero=>
          have e:l.get ⟨i,Nat.lt_of_succ_lt_succ hi⟩=a:=he
          exact False.elim (hn _ (getMem l i (Nat.lt_of_succ_lt_succ hi)) e.symm)
        | succ j=>
          exact congrArg Nat.succ (ih hl i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) he)
theorem idxGet (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup)
    (i:Nat) (hi:i< l.length) : l.idxOf (l.get ⟨i,hi⟩)=i :=
  readInj c l h _ i (idxBound c _ l (getMem l i hi)) hi (idxRead c _ l (getMem l i hi))
theorem nextAtIndex (c:RangeCert) (small:∀ n m:Nat,n< m→n%m=n) (self:∀ m:Nat,0< m→m%m=0) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (i:Nat) (hi:i< l.length) :
    l.next (l.get ⟨i,hi⟩) (getMem l i hi)=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ :=
  (nextIndex c small self _ l (getMem l i hi)).trans (getEqIndex l _ _ (congrArg (fun x=>(x+1)%l.length) (idxGet c l h i hi)))
theorem nextCongr {α:Type u} [DecidableEq α] (l:List α) {x y:α} (hx:x∈l) (hy:y∈l) (e:x=y) : l.next x hx=l.next y hy := by subst y;rfl
theorem nextLastNodup (c:RangeCert) (small:∀ n m:Nat,n< m→n%m=n) (self:∀ m:Nat,0< m→m%m=0) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]) (h:l.Nodup) :
    l.next (l.getLast hn) (lastMember l hn)=l.head hn := by
  have el:=lastIndex l hn
  have ei: (l.length-1+1)%l.length=0 := (congrArg (fun x=>x%l.length) (lenPredSucc l hn)).trans (self _ (lengthPos (lastMember l hn)))
  have E:=nextAtIndex c small self l h (l.length-1) (lastLt l hn)
  exact (nextCongr l (getMem l _ _) (lastMember l hn) el).symm.trans (E.trans ((getEqIndex l _ (lengthPos (lastMember l hn)) ei).trans (headFromGet l hn _)))
def readOpt {α:Type u} : List α→Nat→Option α
  | [],_=>none
  | a::_,0=>some a
  | _::l,i+1=>readOpt l i
theorem readOptSome {α:Type u} (l:List α) (i:Nat) (h:i< l.length) :
    readOpt l i=some (l.get ⟨i,h⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)
theorem nextOrOpt (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∈l.dropLast) :
    some (l.nextOr a d)=readOpt l (l.idxOf a+1) :=
  (congrArg some (nextOrAt c a d l h)).trans (readOptSome l _ (dropLastBound c a l h)).symm

theorem idxBoundPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.idxOf a< l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    by_cases e:a=b
    · subst b;rw [idxHead];exact Nat.succ_pos _
    · rw [idxTail a b l e];exact Nat.succ_lt_succ (ih (memTailOfNe h e))
theorem dropLastBoundPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l.dropLast) :
    l.idxOf a+1< l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x r=>
      by_cases e:a=b
      · subst b;rw [idxHead];exact Nat.succ_lt_succ (Nat.succ_pos _)
      · have ht:=memTailOfNe h e
        rw [idxTail a b (x::r) e]
        exact Nat.succ_lt_succ (ih ht)
theorem assoc {α:Type u} (l r s:List α) : (l++r)++s=l++(r++s) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem adjacentInfix (c:RangeCert) {α:Type u} (l:List α) (i:Nat) (hi:i+1< l.length) :
    ([l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩,l.get ⟨i+1,hi⟩]:List α).IsInfix l := by
  let a:=l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩
  let b:=l.get ⟨i+1,hi⟩
  let p:=l.take i
  let r:=l.drop (i+2)
  refine ⟨p,r,?_⟩
  have h1:=Peanlib.TakeBoundaryExact.dropGet c l i (Nat.lt_trans (Nat.lt_succ_self _) hi)
  have h2:=Peanlib.TakeBoundaryExact.dropGet c l (i+1) hi
  have h:(a::b::r)=l.drop i:=(congrArg (List.cons a) h2).trans h1
  exact (assoc p [a,b] r).trans ((congrArg (List.append p) h).trans (takeDropAppend l i))
theorem nextOrInfix (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∈l.dropLast) :
    ([a,l.nextOr a d]:List α).IsInfix l := by
  have H:=adjacentInfix c l (l.idxOf a) (dropLastBound c a l h)
  have e1:=idxRead c a l (memDropLastNative h)
  have e2:=(nextOrAt c a d l h).symm
  exact Eq.mp (congrArg (fun s=>s.IsInfix l) (congrArg₂ List.cons e1 (congrArg (fun x=>[x]) e2))) H
theorem nextConsShift (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α)
    (h:a∈l.dropLast) (hne:a≠b) :
    (b::l).next a (.tail _ (memDropLastNative h))=l.next a (memDropLastNative h) := by
  cases l with
  | nil=>nomatch h
  | cons x r=>
    change (if a=b then x else (x::r).nextOr a b)=(x::r).nextOr a x
    rw [if_neg hne]
    exact nextOrEqDefault c a b x (x::r) h
theorem nextConcat (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α)
    (hne:a≠b) (h:a∉l) (ha:a∈b::l++[a]) :
    (b::l++[a]).next a ha=b :=
  nextOrAppend c a b (b::l) (fun hm=>(memHeadCase hm).elim hne h)
theorem nextConsEq (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a∈a::b::l) :
    (a::b::l).next a h=b := by
  have e:=nextOrAt c a a (a::b::l) (.head _)
  exact e.trans (getEqIndex (a::b::l) _ (Nat.succ_lt_succ (Nat.succ_pos _)) (congrArg Nat.succ (idxHead a (b::l))))
theorem nextConsEq' (c:RangeCert) {α:Type u} [DecidableEq α] (a b z:α) (l:List α) (h:a∈b::z::l) (e:a=b) :
    (b::z::l).next a h=z := by subst b;exact nextConsEq c a z l h
theorem nextGetLastCons (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α)
    (ha:a∈l) (hh:a∈b::l) (hne:a≠b)
    (he:a=(b::l).getLast (fun e=>nomatch e)) (hn:l.Nodup) : (b::l).next a hh=b := by
  cases l with
  | nil=>nomatch ha
  | cons x l=>
    have hlast:a=(x::l).getLast (fun e=>nomatch e):=he
    have hnlast:a∉(b::x::l).dropLast:=by
      intro hm
      have ht:=memTailOfNe hm hne
      have hb:=dropLastBound c a (x::l) ht
      have e1:(x::l).idxOf a=(x::l).length-1:=
        (congrArg (fun z=>(x::l).idxOf z) hlast).trans ((congrArg (fun z=>(x::l).idxOf z) (lastIndex (x::l) (fun e=>nomatch e)).symm).trans (idxGet c (x::l) hn _ (lastLt (x::l) (fun e=>nomatch e))))
      rw [e1,lenPredSucc (x::l) (fun e=>nomatch e)] at hb
      exact Nat.lt_irrefl _ hb
    exact nextOrDefault c a b (b::x::l) hnlast

theorem nextOrChoice {α:Type u} [DecidableEq α] (a d:α) (l:List α) :
    l.nextOr a d=d∨l.nextOr a d∈l := by
  induction l with
  | nil=>exact .inl rfl
  | cons b l ih=>
    cases l with
    | nil=>exact .inl rfl
    | cons x r=>
      change (if a=b then x else (x::r).nextOr a d)=d∨(if a=b then x else (x::r).nextOr a d)∈b::x::r
      by_cases e:a=b
      · rw [if_pos e];exact .inr (.tail _ (.head _))
      · rw [if_neg e];exact ih.elim Or.inl (fun hm=>Or.inr (.tail _ hm))
theorem nextMemPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.next a h∈l := by
  cases l with
  | nil=>nomatch h
  | cons b l=>
    change (b::l).nextOr a b∈b::l
    exact (nextOrChoice a b (b::l)).elim (fun e=>Eq.mp (congrArg (fun a=>a∈b::l) e.symm) (.head _)) id
theorem headMember {α:Type u} (l:List α) (hn:l≠[]) : l.head hn∈l := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact .head _

end Peanlib.CycleNextExact

namespace Peanlib.FinTupleRepeat
open Peanlib.FinTableBase
abbrev Cert := ∀ m n x xr q qp r rp rr:Nat,
  x+xr+1=m*n → n*q+r=x → n*qp+rp=xr → NLt r n → NLt rp n → r+rr+1=n → rp=rr
theorem addSub {x y:Nat} (h:x≤ y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (readSub e)).symm.trans e
theorem splitFuel (m:Nat) (hm:0< m) (fuel n:Nat) (hn:n< fuel) :
    m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤ n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]
      exact Nat.zero_add _
theorem splitCore {m:Nat} (hm:0< m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _
theorem remSmall {m n:Nat} (h:n< m) : Nat.modCore n m=n := by
  have hm:0< m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
theorem splitNat {m:Nat} (hm:0< m) (n:Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤ n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (splitCore hm n)
theorem modPos {m n:Nat} (i:Fin (m*n)) : 0< n :=
  Nat.pos_of_ne_zero (fun e=>Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt ((congrArg (Nat.mul m) e).trans rfl)))
def modNatCF {m n:Nat} (i:Fin (m*n)) : Fin n := ⟨i.val%n,Nat.mod_lt _ (modPos i)⟩
def repeatCF {n:Nat} {α:Sort u} (m:Nat) (a:Fin n→α) (i:Fin (m*n)) : α := a (modNatCF i)
theorem revPair {n:Nat} (i:Fin n) : i.val+i.rev.val+1=n :=
  (Nat.add_assoc i.val i.rev.val 1).trans ((congrArg (Nat.add i.val) (Nat.add_comm i.rev.val 1)).trans
  ((Nat.add_assoc i.val 1 i.rev.val).symm.trans (addSub (Nat.succ_le_of_lt i.isLt))))
theorem modReverse (cert:Cert) {m n:Nat} (i:Fin (m*n)) : modNatCF i.rev=(modNatCF i).rev :=
  Fin.eq_of_val_eq (cert m n i.val i.rev.val (i.val/n) (i.rev.val/n) (modNatCF i).val (modNatCF i.rev).val (modNatCF i).rev.val
    (revPair i) (splitNat (modPos i) i.val) (splitNat (modPos i) i.rev.val)
    ((nLtIff _ _).mpr (modNatCF i).isLt) ((nLtIff _ _).mpr (modNatCF i.rev).isLt) (revPair (modNatCF i)))
theorem repeatReverse (cert:Cert) {m n:Nat} {α:Sort u} (a:Fin n→α) (k:Fin (m*n)) :
    repeatCF m a k.rev=repeatCF m (a∘Fin.rev) k := congrArg a (modReverse cert k)
end Peanlib.FinTupleRepeat

namespace Peanlib.CycleModExact
open Peanlib.NatRangeExact Peanlib.CycleNextExact Peanlib.LastBoundaryExact Peanlib.FinTableBase
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
abbrev RGraph (n m r : Nat) : Prop := NPair (m = 0 → r = n) (NLt 0 m → NPair (NLt r m) (NEx fun q => m*q+r=n))
abbrev SmallLaw : Prop := ∀ (n m r : Nat), RGraph n m r → NLt n m → r = n
abbrev SelfLaw : Prop := ∀ (m r : Nat), RGraph m m r → NLt 0 m → r = 0
abbrev AddLaw : Prop := ∀ (n m r : Nat), RGraph (n+m) m r → NLt n m → r = n
abbrev Cert:=NPair RangeCert (NPair SmallLaw (NPair SelfLaw AddLaw))
theorem rangeCert (c:Cert) : RangeCert := fun no=>c (fun r _=>r no)
theorem remGraph (n m:Nat) (hm:0< m) : RGraph n m (n%m) := by
  intro no
  apply no
  · intro e;exact False.elim (Nat.ne_of_gt hm e)
  · intro h con
    apply con ((nLtIff _ _).mpr (Nat.mod_lt n hm))
    intro no
    exact no (n/m) (Peanlib.FinTupleRepeat.splitNat hm n)
theorem modSmall (c:Cert) (n m:Nat) (h:n< m) : n%m=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun sm _=>no (sm n m _ (remGraph n m (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) ((nLtIff _ _).mpr h))))
theorem modSelf (c:Cert) (m:Nat) (h:0< m) : m%m=0 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun _ z=>z (fun sm _=>no (sm m _ (remGraph m m h) ((nLtIff _ _).mpr h)))))
theorem modAdd (c:Cert) (n m:Nat) (h:n< m) : (n+m)%m=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun _ z=>z (fun _ sm=>no (sm n m _ (remGraph (n+m) m (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) ((nLtIff _ _).mpr h)))))
theorem nextIndex (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    l.next a ha=l.get ⟨(l.idxOf a+1)%l.length,Nat.mod_lt _ (lengthPos ha)⟩ :=
  Peanlib.CycleNextExact.nextIndex (rangeCert c) (modSmall c) (modSelf c) a l ha
theorem nextAtIndex (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (i:Nat) (hi:i< l.length) :
    l.next (l.get ⟨i,hi⟩) (getMem l i hi)=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ :=
  Peanlib.CycleNextExact.nextAtIndex (rangeCert c) (modSmall c) (modSelf c) l h i hi
theorem nextLastNodup (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]) (h:l.Nodup) :
    l.next (l.getLast hn) (lastMember l hn)=l.head hn :=
  Peanlib.CycleNextExact.nextLastNodup (rangeCert c) (modSmall c) (modSelf c) l hn h

-- The native recursive value algorithm is retained; only the proof-only tail
-- membership argument from the original sparse matcher is reconstructed.
def prevCF {α:Type u} [DecidableEq α] : (l:List α)→(a:α)→a∈l→α
  | [],_,h=>False.elim (nomatch h)
  | [y],_,_=>y
  | y::z::xs,a,h=>
    if hx:a=y then (z::xs).getLast (fun e=>nomatch e)
    else if a=z then y else prevCF (z::xs) a (memTailOfNe h hx)
theorem prevCongr {α:Type u} [DecidableEq α] (l:List α) {x y:α} (hx:x∈l) (hy:y∈l) (e:x=y) :
    prevCF l x hx=prevCF l y hy := by subst y;rfl
theorem idxPositive {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a≠b) :
    0<(b::l).idxOf a := by rw [idxTail a b l h];exact Nat.succ_pos _
theorem predSucc (n:Nat) (h:0< n) : n-1+1=n := by cases n with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ n=>rfl
theorem predBound (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) :
    l.idxOf a-1< l.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (idxBound (rangeCert c) a l h)
theorem prevAtPred (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (ha:a∈b::l) (h:a≠b) :
    prevCF (b::l) a ha=(b::l).get ⟨(b::l).idxOf a-1,predBound c a (b::l) ha⟩ := by
  induction l generalizing b with
  | nil=>exact False.elim (h (singleMemEq ha))
  | cons z l ih=>
    change (if hx:a=b then (z::l).getLast (fun e=>nomatch e) else if a=z then b else prevCF (z::l) a (memTailOfNe ha hx))=_
    rw [dif_neg h]
    have ht:=memTailOfNe ha h
    by_cases e:a=z
    · subst z;rw [if_pos rfl]
      have ei: (b::a::l).idxOf a-1=0:=by rw [idxTail a b (a::l) h,idxHead]
      exact (getEqIndex (b::a::l) _ (Nat.succ_pos _) ei).symm
    · rw [if_neg e]
      have ep: (z::l).idxOf a-1+1=(b::z::l).idxOf a-1:=by
        rw [idxTail a b (z::l) h,Nat.add_one_sub_one]
        exact predSucc _ (idxPositive a z l e)
      exact (ih z ht e).trans (getEqIndex (b::z::l) (Nat.succ_lt_succ (predBound c a (z::l) ht)) _ ep)
theorem prevHead (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈a::l) :
    prevCF (a::l) a ha=(a::l).getLast (fun e=>nomatch e) := by
  cases l with
  | nil=>rfl
  | cons b l=>
    change (if hx:a=a then (b::l).getLast (fun e=>nomatch e) else _)=_
    rw [dif_pos rfl]
    rfl
theorem predMod (c : Cert) (i n : Nat) (hi : Nat.lt i n) (hp : Nat.lt 0 i) :
    (i+(n-1))%n=i-1 := by
  have eq:i+(n-1)=(i-1)+n:= calc
    i+(n-1) = (i-1+1)+(n-1) := congrArg (fun x=>x+(n-1)) (predSucc i hp).symm
    _ = (i-1)+(1+(n-1)) := Nat.add_assoc _ _ _
    _ = (i-1)+(n-1+1) := congrArg (Nat.add (i-1)) (Nat.add_comm _ _)
    _ = (i-1)+n := congrArg (Nat.add (i-1)) (predSucc n (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
  exact (congrArg (fun x=>x%n) eq).trans (modAdd c (i-1) n (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi))
theorem prevIndex (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    prevCF l a ha=l.get ⟨(l.idxOf a+(l.length-1))%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := by
  cases l with
  | nil=>nomatch ha
  | cons b l=>
    by_cases e:a=b
    · subst b
      have eq: ((a::l).idxOf a+((a::l).length-1))%(a::l).length=(a::l).length-1:=by
        rw [idxHead,Nat.zero_add];exact modSmall c _ _ (lastLt (a::l) (fun e=>nomatch e))
      exact (prevHead c a l ha).trans ((lastIndex (a::l) (fun e=>nomatch e)).symm.trans
        ((getEqIndex (a::l) _ (lastLt (a::l) (fun e=>nomatch e)) eq).symm))
    · exact (prevAtPred c a b l ha e).trans
        ((getEqIndex (b::l) _ (predBound c a (b::l) ha)
          (predMod c _ _ (idxBound (rangeCert c) a (b::l) ha) (idxPositive a b l e))).symm)
theorem prevAtIndex (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (i:Nat) (hi:i< l.length) :
    prevCF l (l.get ⟨i,hi⟩) (getMem l i hi)=l.get ⟨(i+(l.length-1))%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ :=
  (prevIndex c _ l (getMem l i hi)).trans (getEqIndex l _ _ (congrArg (fun x=>(x+(l.length-1))%l.length) (idxGet (rangeCert c) l h i hi)))
theorem prevMem (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    prevCF l a ha∈l := by rw [prevIndex c a l ha];exact getMem l _ _
theorem succPred (c:Cert) (i n:Nat) (hi:i< n) : (((i+1)%n)+(n-1))%n=i := by
  by_cases h:i+1< n
  · rw [modSmall c _ _ h]
    have e:(i+1)+(n-1)=i+n:=(Nat.add_assoc _ _ _).trans ((congrArg (Nat.add i) (Nat.add_comm 1 (n-1))).trans (congrArg (Nat.add i) (predSucc n (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))))
    rw [e];exact modAdd c _ _ hi
  · have en:i+1=n:=Nat.le_antisymm hi (Nat.le_of_not_gt h)
    rw [en,modSelf c n (Nat.lt_of_le_of_lt (Nat.zero_le _) hi),Nat.zero_add]
    exact (modSmall c _ _ ((congrArg (fun x=>x-1) en) ▸ hi)).trans (congrArg (fun x=>x-1) en).symm
theorem predSuccMod (c:Cert) (i n:Nat) (hi:i< n) : (((i+(n-1))%n)+1)%n=i := by
  cases i with
  | zero=>
    rw [Nat.zero_add,modSmall c _ _ (Nat.sub_lt hi (Nat.succ_pos _)),predSucc n hi]
    exact modSelf c n hi
  | succ i=>
    rw [predMod c _ _ hi (Nat.succ_pos _)]
    exact modSmall c _ _ hi
theorem prevNext (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (a:α) (ha:a∈l) :
    prevCF l (l.next a ha) (nextMem (rangeCert c) a l ha)=a := by
  let i:=l.idxOf a
  have hi:=idxBound (rangeCert c) a l ha
  let j:Nat:=(i+1)%l.length
  have hj:j< l.length:=Nat.mod_lt _ (lengthPos ha)
  have he:l.next a ha=l.get ⟨j,hj⟩:=nextIndex c a l ha
  calc
    prevCF l (l.next a ha) (nextMem (rangeCert c) a l ha) =
      prevCF l (l.get ⟨j,hj⟩) (getMem l j hj) := prevCongr l _ _ he
    _ = l.get ⟨(j+(l.length-1))%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := prevAtIndex c l h j hj
    _ = l.get ⟨i,hi⟩ := getEqIndex l _ _ (succPred c i l.length hi)
    _ = a := idxRead (rangeCert c) a l ha
theorem nextPrev (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (a:α) (ha:a∈l) :
    l.next (prevCF l a ha) (prevMem c a l ha)=a := by
  let i:=l.idxOf a
  have hi:=idxBound (rangeCert c) a l ha
  let j:Nat:=(i+(l.length-1))%l.length
  have hj:j< l.length:=Nat.mod_lt _ (lengthPos ha)
  have he:prevCF l a ha=l.get ⟨j,hj⟩:=prevIndex c a l ha
  calc
    l.next (prevCF l a ha) (prevMem c a l ha) =
      l.next (l.get ⟨j,hj⟩) (getMem l j hj) := nextCongr l _ _ he
    _ = l.get ⟨(j+1)%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := nextAtIndex c l h j hj
    _ = l.get ⟨i,hi⟩ := getEqIndex l _ _ (predSuccMod c i l.length hi)
    _ = a := idxRead (rangeCert c) a l ha
theorem predBoundPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) :
    l.idxOf a-1< l.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (idxBoundPlain a l h)
theorem prevAtOpt (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (ha:a∈b::l) (hn:a≠b) :
    some (prevCF (b::l) a ha)=readOpt (b::l) ((b::l).idxOf a-1) :=
  (congrArg some (prevAtPred c a b l ha hn)).trans (readOptSome (b::l) _ (predBound c a (b::l) ha)).symm
theorem prevAtPredHead (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α)
    (h:a∈l) (hne:a≠l.head (nonemptyOfMem h)) :
    prevCF l a h=l.get ⟨l.idxOf a-1,predBound c a l h⟩ := by
  cases l with
  | nil=>nomatch h
  | cons b l=>exact prevAtPred c a b l h hne
theorem prevAtOptHead (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α)
    (h:a∈l) (hne:a≠l.head (nonemptyOfMem h)) :
    some (prevCF l a h)=readOpt l (l.idxOf a-1) :=
  (congrArg some (prevAtPredHead c a l h hne)).trans (readOptSome l _ (predBound c a l h)).symm
theorem prevInfix (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) (hne:a≠l.head (nonemptyOfMem h)) :
    ([prevCF l a h,a]:List α).IsInfix l := by
  cases l with
  | nil=>nomatch h
  | cons b r=>
    let l:=b::r
    let i:=l.idxOf a-1
    have ep:i+1=l.idxOf a:=predSucc _ (idxPositive a b r hne)
    have hi:i+1< l.length:=ep.symm ▸ idxBound (rangeCert c) a l h
    have E:=adjacentInfix (rangeCert c) l i hi
    have e1: l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩=prevCF l a h:=(prevAtPred c a b r h hne).symm
    have e2: l.get ⟨i+1,hi⟩=a:=(getEqIndex l hi (idxBound (rangeCert c) a l h) ep).trans (idxRead (rangeCert c) a l h)
    exact Eq.mp (congrArg (fun xs=>xs.IsInfix l) (congrArg₂ List.cons e1 (congrArg (fun x=>[x]) e2))) E
theorem prevHeadPA (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈a::l) :
    prevCF (a::l) a h=(a::l).getLast (fun e=>nomatch e) := by
  have e: ((a::l).idxOf a+((a::l).length-1))%(a::l).length=(a::l).length-1:=by
    rw [idxHead,Nat.zero_add];exact modSmall c _ _ (lastLt (a::l) (fun e=>nomatch e))
  exact (prevIndex c a (a::l) h).trans ((getEqIndex (a::l) _ (lastLt (a::l) (fun e=>nomatch e)) e).trans (lastIndex (a::l) (fun e=>nomatch e)))
theorem prevHeadPA' (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a∈b::l) (e:a=b) :
    prevCF (b::l) a h=(b::l).getLast (fun e=>nomatch e) := by subst b;exact prevHeadPA c a l h
theorem prevHeadValue (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]) (h:l.head hn∈l) :
    prevCF l (l.head hn) h=l.getLast hn := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact prevHeadPA c a l h
theorem prevSecond (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a∈b::a::l) (hne:a≠b) :
    prevCF (b::a::l) a h=b := by
  have e:(b::a::l).idxOf a-1=0:=by rw [idxTail a b (a::l) hne,idxHead]
  exact (prevAtPred c a b (a::l) h hne).trans (getEqIndex (b::a::l) _ (Nat.succ_pos _) e)
theorem prevSecond' (c:Cert) {α:Type u} [DecidableEq α] (a b z:α) (l:List α) (h:a∈b::z::l) (h1:a≠b) (h2:a=z) :
    prevCF (b::z::l) a h=b := by subst z;exact prevSecond c a b l h h1
theorem prevSkip (c:Cert) {α:Type u} [DecidableEq α] (a b z:α) (l:List α) (h:a∈b::z::l) (h1:a≠b) (h2:a≠z) :
    prevCF (b::z::l) a h=prevCF (z::l) a (memTailOfNe h h1) := by
  have ht:=memTailOfNe h h1
  have ep: (z::l).idxOf a-1+1=(b::z::l).idxOf a-1:=by
    rw [idxTail a b (z::l) h1,Nat.add_one_sub_one]
    exact predSucc _ (idxPositive a z l h2)
  exact (prevAtPred c a b (z::l) h h1).trans ((getEqIndex (b::z::l) (Nat.succ_lt_succ (predBound c a (z::l) ht)) _ ep).symm.trans (prevAtPred c a z l ht h2).symm)

theorem prevMemPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : prevCF l a h∈l := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>exact .head _
    | cons z r=>
      change (if hx:a=b then (z::r).getLast (fun e=>nomatch e) else if a=z then b else prevCF (z::r) a (memTailOfNe h hx))∈b::z::r
      by_cases e:a=b
      · rw [dif_pos e];exact .tail _ (lastMember (z::r) (fun e=>nomatch e))
      · rw [dif_neg e]
        by_cases ez:a=z
        · rw [if_pos ez];exact .head _
        · rw [if_neg ez];exact .tail _ (ih (memTailOfNe h e))

end Peanlib.CycleModExact

namespace Peanlib.CycleBoundary
open Peanlib.CycleNextExact Peanlib.CycleModExact Peanlib.NatRangeExact Peanlib.LastBoundaryExact
universe u
abbrev Cert := Peanlib.CycleModExact.Cert

theorem defaultNilPA (c:Cert) {α:Type u} [DecidableEq α] (x d:α) : List.nextOr [] x d=d :=
  nextOrDefault (rangeCert c) x d [] (fun h=>nomatch h)

theorem defaultSinglePA (c:Cert) {α:Type u} [DecidableEq α] (x y d:α) : List.nextOr [y] x d=d :=
  nextOrDefault (rangeCert c) x d [y] (fun h=>nomatch h)

theorem firstPairPA (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (x y d:α) :
    List.nextOr (x::y::l) x d=y := by
  have h:x∈(x::y::l).dropLast:=List.Mem.head _
  have eq:=nextOrAt (rangeCert c) x d (x::y::l) h
  have pos:(x::y::l).idxOf x+1=1:=congrArg Nat.succ (idxHead x (y::l))
  exact eq.trans (getEqIndex (x::y::l) _ (Nat.succ_lt_succ (Nat.zero_lt_succ _)) pos)

theorem nextOrConsNePA (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (y x d:α) (h:x≠y) :
    List.nextOr (y::l) x d=List.nextOr l x d := by
  cases l with
  | nil=>exact (defaultSinglePA c x y d).trans (defaultNilPA c x d).symm
  | cons z l=>
    let s:=z::l
    letI := memDec x s.dropLast
    by_cases hm:x∈s.dropLast
    · have hs:x∈(y::s).dropLast:=List.Mem.tail y hm
      have e1:=nextOrAt (rangeCert c) x d (y::s) hs
      have e2:=nextOrAt (rangeCert c) x d s hm
      have e:(y::s).idxOf x+1=(s.idxOf x+1)+1:=congrArg Nat.succ (idxTail x y s h)
      exact e1.trans ((getEqIndex (y::s) _ (Nat.succ_lt_succ (dropLastBound (rangeCert c) x s hm)) e).trans e2.symm)
    · have hs:x∉(y::s).dropLast:=fun h'=>hm (memTailOfNe h' h)
      exact (nextOrDefault (rangeCert c) x d (y::s) hs).trans (nextOrDefault (rangeCert c) x d s hm).symm

theorem nextSinglePA (c:Cert) {α:Type u} [DecidableEq α] (x y:α) (h:x∈[y]) : List.next [y] x h=y := by
  have eq:x=y:=singleMemEq h
  subst x
  have e:=nextIndex c y [y] h
  have ie:(([y]:List α).idxOf y+1)%([y]:List α).length=0:=by
    rw [idxHead]
    exact modSelf c 1 (Nat.zero_lt_succ _)
  exact e.trans (getEqIndex [y] _ (Nat.zero_lt_succ _) ie)

theorem prevSinglePA (c:Cert) {α:Type u} [DecidableEq α] (x y:α) (h:x∈[y]) : prevCF [y] x h=y := by
  have eq:x=y:=singleMemEq h
  subst x
  have e:=prevIndex c y [y] h
  have ie:(([y]:List α).idxOf y+(([y]:List α).length-1))%([y]:List α).length=0:=by
    rw [idxHead]
    exact modSmall c 0 1 (Nat.zero_lt_succ _)
  exact e.trans (getEqIndex [y] _ (Nat.zero_lt_succ _) ie)

end Peanlib.CycleBoundary

open Peanlib.CycleBoundary Peanlib.CycleModExact
universe u

namespace Peanlib.ScopeListSum
theorem scopeExact_cycbound_12bed0b1dff55691 : ∀ {α:Type u} [DecidableEq α],∀ (x d:α),List.nextOr [] x d=d := by
  intro α inst x d
  exact defaultNilPA Replay.exportedNegative x d

theorem scopeExact_cycbound_b32ea108b619f779 : ∀ {α:Type u} [DecidableEq α],∀ (x y d:α),List.nextOr [y] x d=d := by
  intro α inst x y d
  exact defaultSinglePA Replay.exportedNegative x y d

theorem scopeExact_cycbound_1c1fddb96dd220ab : ∀ {α:Type u} [DecidableEq α],∀ (l:List α) (x y d:α),List.nextOr (x::y::l) x d=y := by
  intro α inst l x y d
  exact firstPairPA Replay.exportedNegative l x y d

theorem scopeExact_cycbound_53b60c85766e1bb1 : ∀ {α:Type u} [DecidableEq α],∀ (l:List α) (y x d:α),x≠y→List.nextOr (y::l) x d=List.nextOr l x d := by
  intro α inst l y x d h
  exact nextOrConsNePA Replay.exportedNegative l y x d h

theorem scopeExact_cycbound_b858ee9d037311c6 : ∀ {α:Type u} [DecidableEq α],∀ (x y:α) (h:x∈[y]),List.next [y] x h=y := by
  intro α inst x y h
  exact nextSinglePA Replay.exportedNegative x y h

theorem scopeExact_cycbound_4270f8e55b6d92ef : ∀ {α:Type u} [DecidableEq α],∀ (x y:α) (h:x∈[y]),prevCF [y] x h=y := by
  intro α inst x y h
  exact prevSinglePA Replay.exportedNegative x y h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_12bed0b1dff55691
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_b32ea108b619f779
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_1c1fddb96dd220ab
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_53b60c85766e1bb1
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_b858ee9d037311c6
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_4270f8e55b6d92ef

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nextOr_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_cycbound_12bed0b1dff55691
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_12bed0b1dff55691

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nextOr_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_cycbound_b32ea108b619f779
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_b32ea108b619f779

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nextOr_self_cons_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_cycbound_1c1fddb96dd220ab
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_1c1fddb96dd220ab

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nextOr_cons_of_ne
  let proof := `Peanlib.ScopeListSum.scopeExact_cycbound_53b60c85766e1bb1
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_53b60c85766e1bb1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.next_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_cycbound_b858ee9d037311c6
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_b858ee9d037311c6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.prev_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_cycbound_4270f8e55b6d92ef
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cycbound_4270f8e55b6d92ef
