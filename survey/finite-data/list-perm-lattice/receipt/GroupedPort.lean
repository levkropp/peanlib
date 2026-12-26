import Lean.Util.CollectAxioms
import Mathlib.Data.List.Perm.Lattice
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Data.Nat.Count
import Mathlib.Data.List.Count
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Intervals
import Mathlib.Data.List.Lattice
import Mathlib.Data.List.Perm.Subperm
import Replay
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
namespace Peanlib.FinTableBase

abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False
abbrev NPair (P Q : Prop) := (P  →  Q  →  False)  →  False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat  →  Nat) := ∀ i, NLt i n  →  Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n  →  Cell a b i x  →  Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y  ↔  x ≤ y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y  ↔  x < y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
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
theorem tableExists (append : AppendLaw) (f : Nat  →  Nat) (n : Nat) :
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
    · have hi' : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)


end Peanlib.FinTableBase

namespace Peanlib.FinTable
open Peanlib.FinTableBase

abbrev MapsInto (a b n m : Nat) := ∀ i x : Nat, NLt i n  →  Cell a b i x  →  NLt x m
abbrev Inj (a b n : Nat) := ∀ i j x : Nat, NLt i n  →  NLt j n  →  Cell a b i x  →  Cell a b j x  →  i=j
abbrev Surj (a b n m : Nat) := ∀ x : Nat, NLt x m  →  NEx fun i => NPair (NLt i n) (Cell a b i x)
abbrev Missing (a b n y : Nat) := ¬ NEx fun i => NPair (NLt i n) (Cell a b i y)

abbrev InjectionLaw := ∀ m n a b : Nat, MapsInto a b n m  →  Inj a b n  →  NLe n m
abbrev MissingLaw := ∀ a b n m y : Nat, MapsInto a b n m  →  Inj a b n  →  NLt y m  →  Missing a b n y  →  NLt n m
abbrev SurjectionLaw := ∀ a b n m : Nat, Surj a b n m  →  NLe m n
abbrev FiniteCert := NPair AppendLaw (NPair InjectionLaw (NPair MissingLaw SurjectionLaw))

theorem appendLaw (cert : FiniteCert) : AppendLaw :=
  fun a b n y no => cert (fun ap _ => ap a b n y no)

theorem injectionLaw (cert : FiniteCert) : InjectionLaw :=
  fun m n a b hm hi no => cert (fun _ rest => rest (fun law _ => law m n a b hm hi no))

theorem missingLaw (cert : FiniteCert) : MissingLaw :=
  fun a b n m y hm hi hy hno no => cert (fun _ rest => rest (fun _ laws => laws (fun law _ => law a b n m y hm hi hy hno no)))

theorem surjectionLaw (cert : FiniteCert) : SurjectionLaw :=
  fun a b n m hs no => cert (fun _ rest => rest (fun _ laws => laws (fun _ law => law a b n m hs no)))

def extend {n m : Nat} (f : Fin n  →  Fin m) (i : Nat) : Nat :=
  if h : i < n then (f ⟨i,h⟩).val else 0

theorem tableEntry {m n a b : Nat} (f : Fin n  →  Fin m) (t : Table a b n (extend f)) (i : Nat) (hi : i < n) :
    Cell a b i (f ⟨i,hi⟩).val := by
  have h := t i ((nLtIff i n).mpr hi)
  have e : extend f i=(f ⟨i,hi⟩).val := dif_pos hi
  exact Eq.mp (congrArg (Cell a b i) e) h

theorem mapCode {m n a b : Nat} (f : Fin n  →  Fin m) (t : Table a b n (extend f)) : MapsInto a b n m := by
  intro i x hi hx
  have h := (nLtIff i n).mp hi
  have e := cellUnique hx (tableEntry f t i h)
  exact (nLtIff x m).mpr (Eq.mpr (congrArg (fun z : Nat => z < m) e) (f ⟨i,h⟩).isLt)

theorem injCode {m n a b : Nat} (f : Fin n  →  Fin m) (t : Table a b n (extend f)) (hf : Function.Injective f) : Inj a b n := by
  intro i j x hi hj hx hy
  have hi' := (nLtIff i n).mp hi
  have hj' := (nLtIff j n).mp hj
  have e1 := cellUnique hx (tableEntry f t i hi')
  have e2 := cellUnique hy (tableEntry f t j hj')
  exact congrArg Fin.val (hf (Fin.ext (e1.symm.trans e2)))

theorem surjCode {m n a b : Nat} (f : Fin n  →  Fin m) (t : Table a b n (extend f)) (hf : Function.Surjective f) : Surj a b n m := by
  intro x hx no
  obtain ⟨i,e⟩ := hf ⟨x,(nLtIff x m).mp hx⟩
  apply no i.val
  intro k
  exact k ((nLtIff i.val n).mpr i.isLt) (Eq.mp (congrArg (Cell a b i.val) (congrArg Fin.val e)) (tableEntry f t i.val i.isLt))

theorem missingCode {m n a b : Nat} (f : Fin n  →  Fin m) (t : Table a b n (extend f)) (y : Fin m)
    (hf : ¬ ∃ i : Fin n, f i=y) : Missing a b n y.val := by
  intro h
  apply h
  intro i k
  apply k
  intro hi hx
  have hi' := (nLtIff i n).mp hi
  exact hf ⟨⟨i,hi'⟩,Fin.ext (cellUnique (tableEntry f t i hi') hx)⟩

theorem leOfInjective (cert : FiniteCert) {m n : Nat} (f : Fin m  →  Fin n) (hf : Function.Injective f) : m ≤ n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLeIff m n).mp (injectionLaw cert n m a b (mapCode f t) (injCode f t hf)))

theorem ltOfInjectiveMissing (cert : FiniteCert) {m n : Nat} (f : Fin m  →  Fin n) (hf : Function.Injective f)
    (y : Fin n) (hy : ¬ ∃ i : Fin m, f i=y) : m < n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLtIff m n).mp (missingLaw cert a b m n y.val (mapCode f t) (injCode f t hf)
    ((nLtIff y.val n).mpr y.isLt) (missingCode f t y hy)))

theorem leOfSurjective (cert : FiniteCert) {m n : Nat} (f : Fin m  →  Fin n) (hf : Function.Surjective f) : n ≤ m := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLeIff n m).mp (surjectionLaw cert a b m n (surjCode f t hf)))

theorem leOfEmbedding (cert : FiniteCert) {m n : Nat} (f : Function.Embedding (Fin m) (Fin n)) : m ≤ n :=
  leOfInjective cert f.toFun f.inj'

theorem nonemptyEmbeddingIff (cert : FiniteCert) {n m : Nat} : Nonempty (Function.Embedding (Fin n) (Fin m))  ↔  n ≤ m := by
  constructor
  · intro h; obtain ⟨f⟩ := h; exact leOfEmbedding cert f
  · intro h
    exact ⟨⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩,fun i j e => Fin.ext (congrArg (@Fin.val m) e)⟩⟩
end Peanlib.FinTable

namespace Peanlib.FinFindClean

theorem nonemptyPos {n : Nat} {p : Fin n  →  Prop} (h : ∃ k, p k) : 0 < n := by
  obtain ⟨i,_⟩ := h
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

def findX {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) :
    {i : Fin n // p i ∧ ∀ j : Fin n, j < i  →  ¬p j} :=
  go n (fun j hm => False.elim (Nat.not_lt_zero _ (Eq.mp (congrArg (fun k : Nat => j < k) (Nat.sub_self n)) hm)))
where
  go (m : Nat) (hj : ∀ j (hm : j < n-m), ¬p ⟨j,Nat.lt_of_lt_of_le hm (Nat.sub_le n m)⟩) :
      {i : Fin n // p i ∧ ∀ j : Fin n, j < i  →  ¬p j} :=
    match m with
    | m+1 =>
      if hnm : p ⟨n-(m+1),Nat.sub_lt (nonemptyPos h) (Nat.succ_pos m)⟩
      then ⟨⟨n-(m+1),Nat.sub_lt (nonemptyPos h) (Nat.succ_pos m)⟩,⟨hnm,fun j hjlt => hj j.val hjlt⟩⟩
      else go m (fun j hm hjp => by
        have e : n-(m+1)=(n-m)-1 := Nat.sub_succ n m
        cases hdiff : n-m with
        | zero => exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun z : Nat => j < z) hdiff) hm)
        | succ t =>
          have hk : n-(m+1)=t := e.trans (congrArg (fun z : Nat => z-1) hdiff)
          have hjle : j ≤ t := Nat.le_of_lt_succ (Eq.mp (congrArg (fun z : Nat => j < z) hdiff) hm)
          by_cases hJ : j=t
          · apply hnm
            have he : j=n-(m+1) := hJ.trans hk.symm
            exact Eq.mp (congrArg p (Fin.ext he)) hjp
          · have hjlt : j < n-(m+1) := Eq.mpr (congrArg (fun z : Nat => j < z) hk) (Nat.lt_of_le_of_ne hjle hJ)
            exact hj j hjlt hjp)
    | 0 => False.elim (h.elim (fun i hi => hj i.val i.isLt hi))

def find {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) : Fin n := (findX p h).1

theorem findSpec {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) : p (find p h) := (findX p h).2.1

theorem findMin {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) :
    ∀ j : Fin n, j < find p h  →  ¬p j := (findX p h).2.2

end Peanlib.FinFindClean
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.find) (mkConst `Peanlib.FinFindClean.find) | throwError "kernel rejected Fin.find implementation"
  pure ()

namespace Peanlib.FinPredicate
open Peanlib.FinTableBase
abbrev CompareLaw := ∀ a b k j : Nat, (∀ i, NLt i k  →  ¬Cell a b i 1)  →  Cell a b j 1  →  NLe k j
abbrev MinimumLaw := ∀ a b n : Nat, NEx (fun i => NPair (NLt i n) (Cell a b i 1))  →  NEx (fun k => NPair (NLt k n) (NPair (Cell a b k 1) (∀ j, NLt j k  →  ¬Cell a b j 1)))
abbrev Cert := NPair AppendLaw (NPair CompareLaw MinimumLaw)
theorem append (cert : Cert) : AppendLaw := fun a b n y no => cert (fun h _ => h a b n y no)
theorem compare (cert : Cert) : CompareLaw := fun a b k j before entry no => cert (fun _ laws => laws (fun law _ => law a b k j before entry no))
theorem minimum (cert : Cert) : MinimumLaw := fun a b n h no => cert (fun _ laws => laws (fun _ law => law a b n h no))
def extendP {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (i : Nat) : Nat :=
  if h : i < n then if p ⟨i,h⟩ then 1 else 0 else 0
theorem cellPredIff {n a b : Nat} (p : Fin n  →  Prop) [DecidablePred p] (t : Table a b n (extendP p)) (i : Nat) (hi : i < n) :
    Cell a b i 1  ↔  p ⟨i,hi⟩ := by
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
theorem leastCode {n a b : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) (t : Table a b n (extendP p)) :
    ∀ j, NLt j (FinFindClean.find p h).val  →  ¬ Cell a b j 1 := by
  intro j hj hx
  have hj' := (nLtIff j (FinFindClean.find p h).val).mp hj
  have hn := Nat.lt_trans hj' (FinFindClean.find p h).isLt
  exact FinFindClean.findMin p h ⟨j,hn⟩ hj' ((cellPredIff p t j hn).mp hx)
theorem spec (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) : p (FinFindClean.find p h) := by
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
  have hklt : k < n := (nLtIff k n).mp hkn
  have h1 := (nLeIff _ _).mp (compare cert a b k (FinFindClean.find p h).val hbefore
      ((cellPredIff p t (FinFindClean.find p h).val (FinFindClean.find p h).isLt).mpr (FinFindClean.findSpec p h)))
  have h2 := (nLeIff _ _).mp (compare cert a b (FinFindClean.find p h).val k (leastCode p h t) he)
  have eq : (⟨k,hklt⟩ : Fin n)=FinFindClean.find p h := Fin.ext (Nat.le_antisymm h1 h2)
  exact no (Eq.mp (congrArg p eq) ((cellPredIff p t k hklt).mp he))
theorem leOfPos (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) (j : Fin n) (hj : p j) :
    FinFindClean.find p h  ≤  j := by
  apply Decidable.byContradiction
  intro no
  exact tableExists (append cert) (extendP p) n fun a ha => ha fun b t =>
    no ((nLeIff _ _).mp (compare cert a b (FinFindClean.find p h).val j.val (leastCode p h t) ((cellPredIff p t j.val j.isLt).mpr hj)))
theorem min (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h : ∃ k, p k) (j : Fin n)
    (hj : j < FinFindClean.find p h) : ¬p j :=
  fun hp => Nat.not_lt_of_ge (leOfPos cert p h j hp) hj
theorem eqIff (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h=i  ↔  p i ∧ ∀ j < i, ¬p j := by
  constructor
  · intro e
    subst i
    exact ⟨spec cert p h, min cert p h⟩
  · intro ⟨hi, hm⟩
    exact Fin.ext (Nat.le_antisymm (leOfPos cert p h i hi) (Nat.le_of_not_gt (fun hl => hm _ hl (spec cert p h))))
theorem ltIff (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h < i  ↔  ∃ j < i, p j := by
  constructor
  · exact fun hi => ⟨FinFindClean.find p h,hi,spec cert p h⟩
  · intro ⟨j,hj,hp⟩
    exact Nat.lt_of_le_of_lt (leOfPos cert p h j hp) hj
theorem leIff (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    FinFindClean.find p h ≤ i  ↔  ∃ j ≤ i, p j := by
  constructor
  · exact fun hi => ⟨FinFindClean.find p h,hi,spec cert p h⟩
  · intro ⟨j,hj,hp⟩
    exact Nat.le_trans (leOfPos cert p h j hp) hj
theorem ltFindIff (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    i < FinFindClean.find p h  ↔  ∀ j ≤ i, ¬p j := by
  constructor
  · exact fun hi j hj => min cert p h j (Nat.lt_of_le_of_lt hj hi)
  · exact fun hb => Nat.lt_of_not_ge (fun hi => hb _ hi (spec cert p h))
theorem leFindIff (cert : Cert) {n : Nat} (p : Fin n  →  Prop) [DecidablePred p] (h:∃k,p k) (i:Fin n) :
    i ≤ FinFindClean.find p h  ↔  ∀ j < i, ¬p j := by
  constructor
  · exact fun hi j hj => min cert p h j (Nat.lt_of_lt_of_le hj hi)
  · exact fun hb => Nat.le_of_not_gt (fun hi => hb _ hi (spec cert p h))
theorem eqZero (cert : Cert) {n : Nat} (p : Fin (n+1)  →  Prop) [DecidablePred p] (h:∃k,p k) :
    FinFindClean.find p h=⟨0,Nat.succ_pos n⟩  ↔  p ⟨0,Nat.succ_pos n⟩ := by
  constructor
  · exact fun e => Eq.mp (congrArg p e) (spec cert p h)
  · exact fun hp => Fin.ext (Nat.le_antisymm (leOfPos cert p h ⟨0,Nat.succ_pos n⟩ hp) (Nat.zero_le _))
theorem pos (cert : Cert) {n : Nat} (p : Fin (n+1)  →  Prop) [DecidablePred p] (h:∃k,p k) :
    (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) < FinFindClean.find p h  ↔  ¬p ⟨0,Nat.succ_pos n⟩ := by
  constructor
  · exact fun hl hp => Nat.not_lt_of_ge (leOfPos cert p h ⟨0,Nat.succ_pos n⟩ hp) hl
  · exact fun hp => Nat.lt_of_not_ge (fun hl => hp ((eqZero cert p h).mp (Fin.ext (Nat.le_antisymm hl (Nat.zero_le _)))))
theorem monoLe (cert : Cert) {n : Nat} (p q : Fin n  →  Prop) [DecidablePred p] [DecidablePred q] (i : Fin n)
    (hi : q i) (hpq : ∀ j ≤ i, q j  →  p j) :
    FinFindClean.find p ⟨i,hpq i (Nat.le_refl _) hi⟩  ≤  FinFindClean.find q ⟨i,hi⟩ :=
  leOfPos cert p _ _ (hpq _ (leOfPos cert q _ i hi) (spec cert q _))
theorem mono (cert : Cert) {n : Nat} (p q : Fin n  →  Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i, q i  →  p i) (hp : ∃i,p i) (hq : ∃i,q i) :
    FinFindClean.find p hp  ≤  FinFindClean.find q hq :=
  leOfPos cert p hp _ (h _ (spec cert q hq))
theorem congrLe (cert : Cert) {n : Nat} (p q : Fin n  →  Prop) [DecidablePred p] [DecidablePred q] (i : Fin n)
    (hi : p i) (hpq : ∀ j ≤ i, p j  ↔  q j) :
    FinFindClean.find p ⟨i,hi⟩=FinFindClean.find q ⟨i,(hpq i (Nat.le_refl _)).mp hi⟩ :=
  Fin.ext (Nat.le_antisymm (monoLe cert p q i ((hpq i (Nat.le_refl _)).mp hi) (fun j hj => (hpq j hj).mpr))
    (monoLe cert q p i hi (fun j hj => (hpq j hj).mp)))
theorem congrAll (cert : Cert) {n : Nat} (p q : Fin n  →  Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∃i,p i) (hq : ∃i,q i) (h : ∀ {i}, p i  ↔  q i) :
    FinFindClean.find p hp=FinFindClean.find q hq :=
  Fin.ext (Nat.le_antisymm (mono cert p q (fun _ => h.mpr) hp hq) (mono cert q p (fun _ => h.mp) hq hp))
end Peanlib.FinPredicate


namespace Peanlib.FinCountClean
open Peanlib.FinPredicate
def count {n:Nat} (p:Fin n → Prop) [DecidablePred p] : Nat :=
  ((List.finRange n).filter (fun i => decide (p i))).length
def tally (f:Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tally f k + f k
theorem filterStep {α:Type} (p:α → Bool) (a:α) (l:List α) :
    ((a::l).filter p).length=(if p a=true then 1 else 0)+(l.filter p).length := by
  change (match p a with | true => a::l.filter p | false => l.filter p).length=_
  cases h:p a with
  | false => exact (Nat.zero_add _).symm
  | true => exact (Nat.one_add _).symm
theorem foldCount {n:Nat} (p:Fin n → Prop) [DecidablePred p] (k:Nat) (hk:k ≤ n) (l:List (Fin n)) :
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
theorem countTally {n:Nat} (p:Fin n → Prop) [DecidablePred p] : count p=tally (extendP p) n :=
  (foldCount p n (Nat.le_refl n) []).trans (Nat.add_zero _)
open Peanlib.FinTableBase
abbrev Steps (a b c d n : Nat) := ∀ i x y, NLt i n  →  Cell a b i x  →  Cell c d i y  →  Cell c d (i+1) (y+x)
abbrev Shifted (a b e f n : Nat) := ∀ i x, NLt i n  →  Cell e f i x  →  Cell a b (i+1) x
abbrev HeadLaw := ∀ a b c d e f g h n x : Nat,
  Steps a b c d (n+1)  →  Steps e f g h n  →  Cell c d 0 0  →  Cell g h 0 0  →  Cell a b 0 x  → 
  Shifted a b e f n  →  ∀ i y z, NLe i n  →  Cell g h i y  →  Cell c d (i+1) z  →  z=x+y
abbrev Cert := NPair AppendLaw HeadLaw
theorem countAppend (cert : Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem headLaw (cert : Cert) : HeadLaw :=
  fun a b c d e f g h n x sa st ca ct h0 sh i y z hi hy hz => Decidable.byContradiction fun no =>
    cert (fun _ law=>no (law a b c d e f g h n x sa st ca ct h0 sh i y z hi hy hz))
theorem stepsCode (f:Nat → Nat) {a b c d n:Nat} (t:Table a b n f) (u:Table c d (n+1) (tally f)) :
    Steps a b c d n := by
  intro i x y hi hx hy
  have hi' := (nLtIff _ _).mp hi
  have hib : NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self n))
  have xeq := cellUnique hx (t i hi)
  have yeq := cellUnique hy (u i hib)
  have hnext := u (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi'))
  exact Eq.mpr (congrArg (Cell c d (i+1)) (congrArg₂ Nat.add yeq xeq)) hnext
theorem shiftCode {n : Nat} (p:Fin (n+1) → Prop) [DecidablePred p] {a b e f : Nat}
    (t:Table a b (n+1) (extendP p)) (u:Table e f n (extendP (fun i:Fin n=>p i.succ))) :
    Shifted a b e f n := by
  intro i x hi hx
  have hi' := (nLtIff i n).mp hi
  have e1 := cellUnique hx (u i hi)
  have e2l : extendP (fun j:Fin n=>p j.succ) i=(if p (⟨i,hi'⟩ : Fin n).succ then 1 else 0) := dif_pos hi'
  have e2r : extendP p (i+1)=(if p (⟨i,hi'⟩ : Fin n).succ then 1 else 0) := dif_pos (Nat.succ_lt_succ hi')
  have e2 := e2l.trans e2r.symm
  exact Eq.mpr (congrArg (Cell a b (i+1)) (e1.trans e2)) (t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi')))
theorem tallyHead (cert : Cert) {n:Nat} (p:Fin (n+1) → Prop) [DecidablePred p] :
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
theorem succCountPrime (cert : Cert) {n:Nat} (p:Fin (n+1) → Prop) [DecidablePred p] :
    count p=(if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then 1 else 0)+count (fun i:Fin n=>p i.succ) := by
  have h := tallyHead cert p
  rw [←countTally p,←countTally (fun i:Fin n=>p i.succ)] at h
  have h0 : extendP p 0=(if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then 1 else 0) := dif_pos (Nat.succ_pos n)
  exact h.trans (congrArg (fun z=>z+count (fun i:Fin n=>p i.succ)) h0)
theorem succCount (cert : Cert) {n:Nat} (p:Fin (n+1) → Prop) [DecidablePred p] :
    count p=if p (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) then count (fun i:Fin n=>p i.succ)+1 else count (fun i:Fin n=>p i.succ) := by
  have h := succCountPrime cert p
  by_cases hp:p (⟨0,Nat.succ_pos n⟩ : Fin (n+1))
  · rw [if_pos hp] at h ⊢
    exact h.trans (Nat.add_comm _ _)
  · rw [if_neg hp] at h ⊢
    exact h.trans (Nat.zero_add _)
end Peanlib.FinCountClean
theorem countRawTest {n:Nat} (p:Fin n → Prop) [DecidablePred p] :
    Finset.card (Finset.univ.filter p)=Peanlib.FinCountClean.count p := rfl

namespace Peanlib.FinSumClean
open Peanlib.FinCountClean
def sumFold (l:List Nat) : Nat := l.foldr Nat.add 0
def tailSum {n:Nat} (t:Fin n → Nat) (i:Nat) : Nat :=
  sumFold (((List.finRange n).filter (fun j=>decide (i ≤ j.val))).map t)
def extendTerm {n:Nat} (t:Fin n → Nat) (i j:Nat) : Nat :=
  if h:j < n then if i ≤ j then t ⟨j,h⟩ else 0 else 0
theorem sumStep {n:Nat} (t:Fin n → Nat) (i:Nat) (j:Fin n) (l:List (Fin n)) :
    sumFold (((j::l).filter (fun k=>decide (i ≤ k.val))).map t) =
      (if i ≤ j.val then t j else 0) + sumFold ((l.filter (fun k=>decide (i ≤ k.val))).map t) := by
  change sumFold ((match decide (i ≤ j.val) with | true=>j::l.filter (fun k=>decide (i ≤ k.val)) | false=>l.filter (fun k=>decide (i ≤ k.val))).map t)=_
  by_cases h:i ≤ j.val
  · have he := decide_eq_true h
    rw [he,if_pos h]
    rfl
  · have he := decide_eq_false h
    rw [he,if_neg h]
    exact (Nat.zero_add _).symm
theorem foldSum {n:Nat} (t:Fin n → Nat) (i k:Nat) (hk:k ≤ n) (l:List (Fin n)) :
    sumFold (((Fin.foldr.loop n List.cons k hk l).filter (fun j=>decide (i ≤ j.val))).map t) =
      tally (extendTerm t i) k + sumFold ((l.filter (fun j=>decide (i ≤ j.val))).map t) := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change sumFold (((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun j=>decide (i ≤ j.val))).map t)=_
    rw [ih (Nat.le_of_lt hk),sumStep]
    change tally (extendTerm t i) k + ((if i ≤ k then t ⟨k,hk⟩ else 0) + _) = (tally (extendTerm t i) k + extendTerm t i k)+_
    have e : extendTerm t i k=(if i ≤ k then t ⟨k,hk⟩ else 0) := dif_pos hk
    rw [e]
    exact (Nat.add_assoc _ _ _).symm
theorem tailTally {n:Nat} (t:Fin n → Nat) (i:Nat) : tailSum t i=tally (extendTerm t i) n :=
  (foldSum t i n (Nat.le_refl n) []).trans (Nat.add_zero _)
open Peanlib.FinTableBase
abbrev Relation (a b e f n p t:Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell e f i y → 
  NPair (i=p → x=y+t) (i≠p → x=y)
abbrev DeltaLaw := ∀ a b c d e f g h n p t:Nat, Steps a b c d n → Steps e f g h n → Cell c d 0 0 → Cell g h 0 0 → 
  Relation a b e f n p t → ∀ k y z, NLe k n → Cell g h k y → Cell c d k z → 
  NPair (NLe k p → z=y) (NLt p k → z=y+t)
abbrev ZeroLaw := ∀ a b c d n:Nat, Steps a b c d n → Cell c d 0 0 → (∀ i,NLt i n → Cell a b i 0) → 
  ∀ k y, NLe k n → Cell c d k y → y=0
abbrev Cert := NPair AppendLaw (NPair DeltaLaw ZeroLaw)
theorem sumAppend (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun law _=>law a b n y no)
theorem deltaLaw (cert:Cert) : DeltaLaw :=
  fun a b c d e f g h n p t s1 s2 ini1 ini2 rel k y z hk hy hz no => cert (fun _ both=>both (fun law _=>law a b c d e f g h n p t s1 s2 ini1 ini2 rel k y z hk hy hz no))
theorem zeroLaw (cert:Cert) : ZeroLaw :=
  fun a b c d n st ini z k y hk hy => Decidable.byContradiction fun no=>cert (fun _ both=>both (fun _ law=>no (law a b c d n st ini z k y hk hy)))
theorem relationCode {n:Nat} (t:Fin n → Nat) (i:Nat) (hi:i < n) {a b e f:Nat}
    (u:Table a b n (extendTerm t i)) (v:Table e f n (extendTerm t (i+1))) :
    Relation a b e f n i (t ⟨i,hi⟩) := by
  intro j x y hj hx hy no
  have hj' := (nLtIff j n).mp hj
  have ex := cellUnique hx (u j hj)
  have ey := cellUnique hy (v j hj)
  have ex' : extendTerm t i j=(if i ≤ j then t ⟨j,hj'⟩ else 0) := dif_pos hj'
  have ey' : extendTerm t (i+1) j=(if i+1 ≤ j then t ⟨j,hj'⟩ else 0) := dif_pos hj'
  apply no
  · intro h
    subst j
    rw [if_pos (Nat.le_refl i)] at ex'
    rw [if_neg (Nat.not_succ_le_self i)] at ey'
    exact (ex.trans ex').trans ((Nat.zero_add _).symm.trans (congrArg (fun z=>z+t ⟨i,hi⟩) (ey.trans ey').symm))
  · intro h
    by_cases hb:i ≤ j
    · have hp : i+1 ≤ j := Nat.lt_of_le_of_ne hb (fun he=>h he.symm)
      rw [if_pos hb] at ex'
      rw [if_pos hp] at ey'
      exact (ex.trans ex').trans (ey.trans ey').symm
    · have hn : ¬i+1 ≤ j := fun he=>hb (Nat.le_trans (Nat.le_succ i) he)
      rw [if_neg hb] at ex'
      rw [if_neg hn] at ey'
      exact (ex.trans ex').trans (ey.trans ey').symm
theorem tallyRec (cert:Cert) {n:Nat} (t:Fin n → Nat) (i:Nat) (hi:i < n) :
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
theorem tailRec (cert:Cert) {n:Nat} (t:Fin n → Nat) (i:Nat) (hi:i < n) :
    tailSum t i=t ⟨i,hi⟩+tailSum t (i+1) :=
  (tailTally t i).trans ((tallyRec cert t i hi).trans (congrArg (fun z=>t ⟨i,hi⟩+z) (tailTally t (i+1)).symm))
theorem tallyZero (cert:Cert) (F:Nat → Nat) (n:Nat) (hz:∀ i < n,F i=0) : tally F n=0 := by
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
  have z : ∀ i, NLt i n → Cell a b i 0 :=
    fun i hi=>Eq.mp (congrArg (Cell a b i) (hz i ((nLtIff _ _).mp hi))) (ta i hi)
  exact no (zeroLaw cert a b c d n (stepsCode F ta tc) (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) z
    n (tally F n) ((nLeIff _ _).mpr (Nat.le_refl n)) (tc n ((nLtIff _ _).mpr (Nat.lt_succ_self n))))
theorem tailLast (cert:Cert) {n m:Nat} (t:Fin n → Nat) (i:Nat) (hi:i < n) (hm:m=i+1)
    (ht:∀ j:Fin n,m ≤ j.val → t j=0) : tailSum t i=t ⟨i,hi⟩ := by
  have z : ∀ j < n,extendTerm t (i+1) j=0 := by
    intro j hj
    have e : extendTerm t (i+1) j=(if i+1 ≤ j then t ⟨j,hj⟩ else 0) := dif_pos hj
    by_cases h:i+1 ≤ j
    · exact e.trans ((if_pos h).trans (ht ⟨j,hj⟩ (Eq.mpr (congrArg (fun z=>z ≤ j) hm) h)))
    · exact e.trans (if_neg h)
  have hz := (tailTally t (i+1)).trans (tallyZero cert (extendTerm t (i+1)) n z)
  exact (tailRec cert t i hi).trans ((congrArg (fun z=>t ⟨i,hi⟩+z) hz).trans (Nat.add_zero _))
end Peanlib.FinSumClean
theorem sumRawTest {n m:Nat} (t:Fin n → Nat) (j:Fin m) : Fin.accumulate n m t j=Peanlib.FinSumClean.tailSum t j.val := rfl

namespace Peanlib.NatCountPA
open Peanlib.FinTableBase
open Peanlib.FinCountClean
def indicator (p:Nat → Prop) [DecidablePred p] (i:Nat) : Nat := if p i then 1 else 0
theorem goCount (p:Nat → Bool) (l:List Nat) (k:Nat) : List.countP.go p l k=(l.filter p).length+k := by
  induction l generalizing k with
  | nil => exact (Nat.zero_add k).symm
  | cons a l ih =>
    rw [filterStep]
    change (bif p a then List.countP.go p l (k+1) else List.countP.go p l k)=_
    cases h:p a with
    | false =>
      change List.countP.go p l k=(0+(l.filter p).length)+k
      exact (ih k).trans (congrArg (fun z=>z+k) (Nat.zero_add _).symm)
    | true =>
      change List.countP.go p l (k+1)=(1+(l.filter p).length)+k
      exact (ih (k+1)).trans ((Nat.add_assoc _ _ _).symm.trans ((Nat.add_right_comm _ _ _).trans (congrArg (fun z=>z+k) (Nat.add_comm _ _))))
theorem rangeCount (p:Nat → Prop) [DecidablePred p] (n:Nat) (l:List Nat) :
    ((List.range.loop n l).filter (fun i=>decide (p i))).length=tally (indicator p) n+(l.filter (fun i=>decide (p i))).length := by
  induction n generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change ((List.range.loop n (n::l)).filter (fun i=>decide (p i))).length=_
    rw [ih,filterStep]
    change tally (indicator p) n + ((if decide (p n)=true then 1 else 0)+(l.filter (fun i=>decide (p i))).length) = (tally (indicator p) n+indicator p n)+(l.filter (fun i=>decide (p i))).length
    unfold indicator
    by_cases h:p n
    · rw [if_pos h,if_pos (decide_eq_true h)]
      exact (Nat.add_assoc _ _ _).symm
    · rw [if_neg h,if_neg (fun e=>h (of_decide_eq_true e))]
      exact (Nat.add_assoc _ _ _).symm
theorem countTally (p:Nat → Prop) [DecidablePred p] (n:Nat) : Nat.count p n=tally (indicator p) n :=
  (goCount (fun i=>decide (p i)) (List.range n) 0).trans ((Nat.add_zero _).trans ((rangeCount p n []).trans (Nat.add_zero _)))
abbrev Bits (a b n:Nat) := ∀ i x, NLt i n → Cell a b i x → NLe x 1
abbrev ZeroLaw := ∀ c d y, Cell c d 0 0 → Cell c d 0 y → y=0
abbrev StepLaw := ∀ a b c d n k x y z,Steps a b c d n → NLt k n → Cell a b k x → Cell c d k y → Cell c d (k+1) z → z=y+x
abbrev BoundLaw := ∀ a b c d n,Steps a b c d n → Cell c d 0 0 → Bits a b n → ∀ k y,NLe k n → Cell c d k y → NLe y k
abbrev MonoLaw := ∀ a b c d n,Steps a b c d n → ∀ k y,NLe k n → Cell c d k y → ∀ i x,NLe i k → Cell c d i x → NLe x y
abbrev Cert := NPair AppendLaw (NPair ZeroLaw (NPair StepLaw (NPair BoundLaw MonoLaw)))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem zeroLaw (cert:Cert) : ZeroLaw := fun c d y h0 hy=>Decidable.byContradiction fun no=>cert (fun _ q=>q (fun h _=>no (h c d y h0 hy)))
theorem stepLaw (cert:Cert) : StepLaw := fun a b c d n k x y z st hk hx hy hz=>Decidable.byContradiction fun no=>
  cert (fun _ q=>q (fun _ q=>q (fun h _=>no (h a b c d n k x y z st hk hx hy hz))))
theorem boundLaw (cert:Cert) : BoundLaw := fun a b c d n st h0 hb k y hk hy no=>
  cert (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun h _=>h a b c d n st h0 hb k y hk hy no))))
theorem monoLaw (cert:Cert) : MonoLaw := fun a b c d n st k y hk hy i x hi hx no=>
  cert (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun _ h=>h a b c d n st k y hk hy i x hi hx no))))
theorem bitsCode (p:Nat → Prop) [DecidablePred p] {n a b:Nat} (t:Table a b n (indicator p)) : Bits a b n := by
  intro i x hi hx
  have ex := cellUnique hx (t i hi)
  have h : indicator p i ≤ 1 := by
    unfold indicator
    by_cases hp:p i
    · exact Eq.mpr (congrArg (fun z=>z ≤ 1) (if_pos hp)) (Nat.le_refl _)
    · exact Eq.mpr (congrArg (fun z=>z ≤ 1) (if_neg hp)) (Nat.zero_le _)
  exact (nLeIff _ _).mpr (Eq.mpr (congrArg (fun z=>z ≤ 1) ex) h)
theorem zero (cert:Cert) (p:Nat → Prop) [DecidablePred p] : Nat.count p 0=0 := by
  rw [countTally p 0]
  apply Decidable.byContradiction
  intro no
  exact tableExists (append cert) (tally (indicator p)) 1 fun c hc=>hc fun d tc=>
    no (zeroLaw cert c d _ (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos 0))) (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos 0))))
theorem succ (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count p n+(if p n then 1 else 0) := by
  rw [countTally p (n+1),countTally p n]
  apply Decidable.byContradiction
  intro no
  let f := indicator p
  apply tableExists (append cert) f (n+1)
  intro a ha
  apply ha
  intro b ta
  apply tableExists (append cert) (tally f) (n+2)
  intro c hc
  apply hc
  intro d tc
  exact no (stepLaw cert a b c d (n+1) n (f n) (tally f n) (tally f (n+1)) (stepsCode f ta tc)
    ((nLtIff _ _).mpr (Nat.lt_succ_self _)) (ta n ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
    (tc n ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n+1)))))
    (tc (n+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _))))
theorem le (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) : Nat.count p n ≤ n := by
  rw [countTally p n]
  apply Decidable.byContradiction
  intro no
  let f := indicator p
  exact tableExists (append cert) f n fun a ha=>ha fun b ta=>
    tableExists (append cert) (tally f) (n+1) fun c hc=>hc fun d tc=>
      no ((nLeIff _ _).mp (boundLaw cert a b c d n (stepsCode f ta tc) (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos n)))
        (bitsCode p ta) n _ ((nLeIff _ _).mpr (Nat.le_refl n)) (tc n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))))
theorem mono (cert:Cert) (p:Nat → Prop) [DecidablePred p] (a b:Nat) (h:a ≤ b) : Nat.count p a ≤ Nat.count p b := by
  rw [countTally p a,countTally p b]
  apply Decidable.byContradiction
  intro no
  let f := indicator p
  exact tableExists (append cert) f b fun c hc=>hc fun d td=>
    tableExists (append cert) (tally f) (b+1) fun e he=>he fun g tg=>
      no ((nLeIff _ _).mp (monoLaw cert c d e g b (stepsCode f td tg) b _ ((nLeIff _ _).mpr (Nat.le_refl b))
        (tg b ((nLtIff _ _).mpr (Nat.lt_succ_self b))) a _ ((nLeIff _ _).mpr h) (tg a ((nLtIff _ _).mpr (Nat.lt_succ_of_le h)))))
theorem one (cert:Cert) (p:Nat → Prop) [DecidablePred p] : Nat.count p 1=(if p 0 then 1 else 0) :=
  (succ cert p 0).trans ((congrArg (fun z=>z+(if p 0 then 1 else 0)) (zero cert p)).trans (Nat.zero_add _))
theorem succEq (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) (h:p n) : Nat.count p (n+1)=Nat.count p n+1 :=
  (succ cert p n).trans (congrArg (Nat.add (Nat.count p n)) (if_pos h))
theorem succZero (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) (h:¬p n) : Nat.count p (n+1)=Nat.count p n :=
  (succ cert p n).trans ((congrArg (Nat.add (Nat.count p n)) (if_neg h)).trans (Nat.add_zero _))
theorem ltSuccIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) : Nat.count p n < Nat.count p (n+1)  ↔  p n := by
  constructor
  · intro h
    by_cases hp:p n
    · exact hp
    · exact False.elim (Nat.lt_irrefl _ (Eq.mp (congrArg (fun z=>Nat.count p n < z) (succZero cert p n hp)) h))
  · exact fun h=>Eq.mpr (congrArg (fun z=>Nat.count p n < z) (succEq cert p n h)) (Nat.lt_succ_self _)
theorem succEqIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count p n+1  ↔  p n :=
  ⟨fun h=>(ltSuccIff cert p n).mp (Eq.mpr (congrArg (fun z=>Nat.count p n < z) h) (Nat.lt_succ_self _)),succEq cert p n⟩
theorem succZeroIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count p n  ↔  ¬p n :=
  ⟨fun h hp=>Nat.lt_irrefl _ (Eq.mp (congrArg (fun z=>Nat.count p n < z) h) ((ltSuccIff cert p n).mpr hp)),succZero cert p n⟩
theorem reflectLt (cert:Cert) (p:Nat → Prop) [DecidablePred p] (a b:Nat) (h:Nat.count p a < Nat.count p b) : a < b :=
  Nat.lt_of_not_ge (fun hh=>Nat.not_lt_of_ge (mono cert p b a hh) h)
theorem strictMono (cert:Cert) (p:Nat → Prop) [DecidablePred p] (m n:Nat) (hm:p m) (hmn:m < n) : Nat.count p m < Nat.count p n :=
  Nat.lt_of_lt_of_le ((ltSuccIff cert p m).mpr hm) (mono cert p (m+1) n hmn)
theorem inj (cert:Cert) (p:Nat → Prop) [DecidablePred p] (m n:Nat) (hm:p m) (hn:p n) (h:Nat.count p m=Nat.count p n) : m=n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun hl=>Nat.ne_of_lt (strictMono cert p n m hn hl) h.symm)
  · exact Nat.le_of_not_gt (fun hl=>Nat.ne_of_lt (strictMono cert p m n hm hl) h)
end Peanlib.NatCountPA

namespace Peanlib.FinDecision
theorem splitLT {p : Nat  →  Prop} (n:Nat) : (∃m, m < n ∧ p m) ∨ p n  ↔  ∃m, m < n+1 ∧ p m := by
  constructor
  · intro h
    cases h with
    | inl h =>
      obtain ⟨m,hm,hp⟩ := h
      exact ⟨m,Nat.lt_trans hm (Nat.lt_succ_self n),hp⟩
    | inr h => exact ⟨n,Nat.lt_succ_self n,h⟩
  · intro ⟨m,hm,hp⟩
    have hle := Nat.le_of_lt_succ hm
    by_cases he : m=n
    · exact Or.inr (Eq.mp (congrArg p he) hp)
    · exact Or.inl ⟨m,Nat.lt_of_le_of_ne hle he,hp⟩
@[instance_reducible] noncomputable def existsLT {p : Nat  →  Prop} [h:DecidablePred p] : DecidablePred fun n => ∃m:Nat, m < n ∧ p m
  | 0 => isFalse (fun ⟨m,hm,_⟩ => Nat.not_lt_zero m hm)
  | n+1 => @decidable_of_decidable_of_iff _ _ (@instDecidableOr _ _ (existsLT (p:=p) n) (h n)) (splitLT n)
noncomputable def existsFin {n:Nat} (P:Fin n → Prop) [DecidablePred P] : Decidable (∃i,P i) :=
  @decidable_of_iff (∃ i,P i) (∃k, k < n ∧ ((h:k < n) → P ⟨k,h⟩))
    ⟨fun ⟨k,a⟩=>⟨⟨k,a.1⟩,a.2 a.1⟩,fun ⟨i,e⟩=>⟨i.val,i.isLt,fun _=>e⟩⟩ (existsLT n)
end Peanlib.FinDecision
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Nat.decidableExistsFin) (mkConst `Peanlib.FinDecision.existsFin) | throwError "kernel rejected Fin existence decision"
  pure ()

namespace Peanlib.NatCountExtra
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.NatCountPA hiding Cert
set_option linter.style.haveILetI false
abbrev Bits₂ (a b n:Nat) := ∀ i, NLt i n → ¬Cell a b i 1 → Cell a b i 0
abbrev AllMark (a b x k:Nat) := ∀ i, NLt i k → Cell a b i x
abbrev Extreme (a b k y:Nat) :=
  NPair (NPair (y=k → AllMark a b 1 k) (AllMark a b 1 k → y=k))
    (NPair (y=0 → AllMark a b 0 k) (AllMark a b 0 k → y=0))
abbrev ExtremeLaw := ∀ a b c d n,Steps a b c d n → Cell c d 0 0 → Bits a b n → Bits₂ a b n → 
  ∀ k y,NLe k n → Cell c d k y → Extreme a b k y
abbrev CompInputs (a b e f n:Nat) := ∀ i x y,NLt i n → Cell a b i x → Cell e f i y → NLe x y
abbrev CompLaw := ∀ a b c d e f g h n,Steps a b c d n → Steps e f g h n → Cell c d 0 0 → Cell g h 0 0 → CompInputs a b e f n → 
  ∀ k y z,NLe k n → Cell c d k y → Cell g h k z → NLe y z
abbrev Shifted (a b e f offset len:Nat) := ∀ i x, NLt i len → Cell e f i x → Cell a b (offset+i) x
abbrev ShiftLaw := ∀ a b c d e f g h offset len x,Steps a b c d (offset+len) → Steps e f g h len → Cell c d offset x → Cell g h 0 0 → Shifted a b e f offset len → 
  ∀ k y z,NLe k len → Cell g h k y → Cell c d (offset+k) z → z=x+y
abbrev Cert := NPair AppendLaw (NPair ExtremeLaw (NPair CompLaw ShiftLaw))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem extremeLaw (cert:Cert) : ExtremeLaw := fun a b c d n st ini bits bits2 k y hk hy no=>
  cert (fun _ q=>q (fun h _=>h a b c d n st ini bits bits2 k y hk hy no))
theorem compLaw (cert:Cert) : CompLaw := fun a b c d e f g h n sa se i1 i2 inputs k y z hk hy hz no=>
  cert (fun _ q=>q (fun _ q=>q (fun law _=>law a b c d e f g h n sa se i1 i2 inputs k y z hk hy hz no)))
theorem shiftLaw (cert:Cert) : ShiftLaw :=
  fun a b c d e f g h offset len x s1 s2 ini1 ini2 sh k y z hk hy hz=>Decidable.byContradiction fun no=>
    cert (fun _ q=>q (fun _ q=>q (fun _ law=>no (law a b c d e f g h offset len x s1 s2 ini1 ini2 sh k y z hk hy hz))))
theorem oneIff {n a b:Nat} (p:Nat → Prop) [DecidablePred p] (t:Table a b n (indicator p)) (i:Nat) (hi:i < n) :
    Cell a b i 1 ↔ p i := by
  have hc := t i ((nLtIff _ _).mpr hi)
  constructor
  · intro h
    by_cases hp:p i
    · exact hp
    · exact False.elim (Nat.noConfusion ((cellUnique h hc).trans (if_neg hp)))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_pos hp)) hc
theorem zeroIff {n a b:Nat} (p:Nat → Prop) [DecidablePred p] (t:Table a b n (indicator p)) (i:Nat) (hi:i < n) :
    Cell a b i 0 ↔ ¬p i := by
  have hc := t i ((nLtIff _ _).mpr hi)
  constructor
  · intro h hp
    exact Nat.noConfusion ((cellUnique h hc).trans (if_pos hp))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_neg hp)) hc
theorem bits2Code {n a b:Nat} (p:Nat → Prop) [DecidablePred p] (t:Table a b n (indicator p)) : Bits₂ a b n :=
  fun i hi hn=>(zeroIff p t i ((nLtIff _ _).mp hi)).mpr (fun hp=>hn ((oneIff p t i ((nLtIff _ _).mp hi)).mpr hp))
theorem realizeExtreme (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat)
    (no:∀ a b, Table a b n (indicator p) → Extreme a b n (Nat.count p n) → False) : False := by
  apply tableExists (append cert) (indicator p) n
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally (indicator p)) (n+1)
  intro c hc
  apply hc
  intro d u
  have ex := extremeLaw cert a b c d n (stepsCode (indicator p) t u) (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n)))
    (bitsCode p t) (bits2Code p t) n (tally (indicator p) n) ((nLeIff _ _).mpr (Nat.le_refl n)) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
  exact no a b t (Eq.mpr (congrArg (Extreme a b n) (NatCountPA.countTally p n)) ex)
theorem full (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) : Nat.count p n=n ↔ ∀ i < n,p i := by
  constructor
  · intro he i hi
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme cert p n fun a b t ex=>ex (fun fx _=>fx (fun law _=>no ((oneIff p t i hi).mp (law he i ((nLtIff _ _).mpr hi)))))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme cert p n fun a b t ex=>ex (fun fx _=>fx (fun _ law=>no (law (fun i hi=>(oneIff p t i ((nLtIff _ _).mp hi)).mpr (h i ((nLtIff _ _).mp hi))))))
theorem empty (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) : Nat.count p n=0 ↔ ∀ i < n,¬p i := by
  constructor
  · intro he i hi hp
    exact realizeExtreme cert p n fun a b t ex=>ex (fun _ fx=>fx (fun law _=>(zeroIff p t i hi).mp (law he i ((nLtIff _ _).mpr hi)) hp))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme cert p n fun a b t ex=>ex (fun _ fx=>fx (fun _ law=>no (law (fun i hi=>(zeroIff p t i ((nLtIff _ _).mp hi)).mpr (h i ((nLtIff _ _).mp hi))))))
theorem nonzero (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) : Nat.count p n≠0 ↔ ∃ i < n,p i := by
  constructor
  · intro h
    letI := FinDecision.existsLT (p:=p) n
    apply Decidable.byContradiction
    intro no
    exact h ((empty cert p n).mpr (fun i hi hp=>no ⟨i,hi,hp⟩))
  · intro ⟨i,hi,hp⟩ h
    exact (empty cert p n).mp h i hi hp
theorem compCode {n a b e f:Nat} (p q:Nat → Prop) [DecidablePred p] [DecidablePred q]
    (t:Table a b n (indicator p)) (u:Table e f n (indicator q)) (hpq:∀ i < n,p i → q i) :
    CompInputs a b e f n := by
  intro i x y hi hx hy
  have ex := cellUnique hx (t i hi)
  have ey := cellUnique hy (u i hi)
  apply (nLeIff _ _).mpr
  apply Eq.mpr (congrArg (fun z=>z ≤ y) ex)
  apply Eq.mpr (congrArg (fun z=>indicator p i ≤ z) ey)
  unfold indicator
  by_cases hp:p i
  · have hq := hpq i ((nLtIff _ _).mp hi) hp
    rw [if_pos hp,if_pos hq]
  · rw [if_neg hp]
    exact Nat.zero_le _
theorem compare (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (n:Nat) (hpq:∀ i < n,p i → q i) :
    Nat.count p n ≤ Nat.count q n := by
  rw [NatCountPA.countTally p n,NatCountPA.countTally q n]
  apply Decidable.byContradiction
  intro no
  let P := indicator p
  let Q := indicator q
  apply tableExists (append cert) P n
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally P) (n+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (append cert) Q n
  intro e he
  apply he
  intro f v
  apply tableExists (append cert) (tally Q) (n+1)
  intro g hg
  apply hg
  intro h w
  exact no ((nLeIff _ _).mp (compLaw cert a b c d e f g h n (stepsCode P t u) (stepsCode Q v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (compCode p q t v hpq)
    n _ _ ((nLeIff _ _).mpr (Nat.le_refl n)) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))))
theorem shiftCode {offset len a b e f:Nat} (p:Nat → Prop) [DecidablePred p]
    (t:Table a b (offset+len) (indicator p)) (u:Table e f len (indicator (fun i=>p (offset+i)))) : Shifted a b e f offset len := by
  intro i x hi hx
  have e1 := cellUnique hx (u i hi)
  exact Eq.mpr (congrArg (Cell a b (offset+i)) e1)
    (t (offset+i) ((nLtIff _ _).mpr (Nat.add_lt_add_left ((nLtIff _ _).mp hi) offset)))
theorem addCount (cert:Cert) (p:Nat → Prop) [DecidablePred p] (a b:Nat) :
    Nat.count p (a+b)=Nat.count p a+Nat.count (fun i=>p (a+i)) b := by
  rw [NatCountPA.countTally p (a+b),NatCountPA.countTally p a,NatCountPA.countTally (fun i=>p (a+i)) b]
  apply Decidable.byContradiction
  intro no
  let P := indicator p
  let Q := indicator (fun i=>p (a+i))
  apply tableExists (append cert) P (a+b)
  intro c hc
  apply hc
  intro d t
  apply tableExists (append cert) (tally P) (a+b+1)
  intro e he
  apply he
  intro f u
  apply tableExists (append cert) Q b
  intro g hg
  apply hg
  intro h v
  apply tableExists (append cert) (tally Q) (b+1)
  intro i hi
  apply hi
  intro j w
  exact no (shiftLaw cert c d e f g h i j a b (tally P a) (stepsCode P t u) (stepsCode Q v w)
    (u a ((nLtIff _ _).mpr (Nat.lt_succ_of_le (Nat.le_add_right a b)))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos b)))
    (shiftCode p t v) b _ _ ((nLeIff _ _).mpr (Nat.le_refl b))
    (w b ((nLtIff _ _).mpr (Nat.lt_succ_self b))) (u (a+b) ((nLtIff _ _).mpr (Nat.lt_succ_self _))))
theorem tallyCongr (F G:Nat → Nat) (n:Nat) (h:∀ i < n,F i=G i) : tally F n=tally G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tally F n+F n=tally G n+G n
    exact congrArg₂ Nat.add (ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self n)))) (h n (Nat.lt_succ_self n))
theorem congrCount (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (n:Nat) (h:∀ i < n,p i ↔ q i) : Nat.count p n=Nat.count q n := by
  rw [NatCountPA.countTally p n,NatCountPA.countTally q n]
  apply tallyCongr
  intro i hi
  unfold indicator
  by_cases hp:p i
  · rw [if_pos hp,if_pos ((h i hi).mp hp)]
  · rw [if_neg hp,if_neg (fun hq=>hp ((h i hi).mpr hq))]
theorem addCountFlip (cert:Cert) (p:Nat → Prop) [DecidablePred p] (a b:Nat) :
    Nat.count p (a+b)=Nat.count (fun i=>p (i+b)) a+Nat.count p b := by
  have h := addCount cert p b a
  have e := congrCount (fun i=>p (b+i)) (fun i=>p (i+b)) a (fun i _=>Iff.intro
    (Eq.mp (congrArg p (Nat.add_comm b i))) (Eq.mpr (congrArg p (Nat.add_comm b i))))
  exact ((congrArg (Nat.count p) (Nat.add_comm a b)).trans h).trans ((Nat.add_comm _ _).trans (congrArg (fun z=>z+Nat.count p b) e))
theorem countOne (p:Nat → Prop) [DecidablePred p] : Nat.count p 1=(if p 0 then 1 else 0) :=
  (NatCountPA.countTally p 1).trans (Nat.zero_add _)
theorem succHead (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count (fun i=>p (i+1)) n+(if p 0 then 1 else 0) :=
  (addCountFlip cert p n 1).trans (congrArg (Nat.add (Nat.count (fun i=>p (i+1)) n)) (countOne p))
theorem countTrue (cert:Cert) (n:Nat) : Nat.count (fun _=>True) n=n :=
  (full cert (fun _=>True) n).mpr (fun _ _=>True.intro)
theorem countFalse (cert:Cert) (n:Nat) : Nat.count (fun _=>False) n=0 :=
  (empty cert (fun _=>False) n).mpr (fun _ _ h=>h)
theorem existsGap (cert:Cert) (p:Nat → Prop) [DecidablePred p] (a b:Nat) (h:Nat.count p a < Nat.count p b) :
    ∃ x, (a ≤ x ∧ x < b) ∧ p x := by
  have hab : a < b := by
    apply Nat.lt_of_not_ge
    intro hba
    obtain ⟨k,e⟩ := Nat.le.dest hba
    have he := (congrArg (Nat.count p) e.symm).trans (addCount cert p b k)
    have hle : Nat.count p b ≤ Nat.count p a := Eq.mpr (congrArg (fun z=>Nat.count p b ≤ z) he) (Nat.le_add_right _ _)
    exact Nat.not_lt_of_ge hle h
  obtain ⟨k,e⟩ := Nat.le.dest (Nat.le_of_lt hab)
  have he := (congrArg (Nat.count p) e.symm).trans (addCount cert p a k)
  have nz : Nat.count (fun i=>p (a+i)) k≠0 := by
    intro hz
    have e' : Nat.count p b=Nat.count p a := he.trans ((congrArg (Nat.add (Nat.count p a)) hz).trans (Nat.add_zero _))
    exact Nat.lt_irrefl _ (Eq.mp (congrArg (fun z=>Nat.count p a < z) e') h)
  obtain ⟨i,hi,hp⟩ := (nonzero cert (fun i=>p (a+i)) k).mp nz
  exact ⟨a+i,⟨Nat.le_add_right _ _,Eq.mp (congrArg (fun z=>a+i < z) e) (Nat.add_lt_add_left hi a)⟩,hp⟩
end Peanlib.NatCountExtra


namespace Peanlib.ListBoolCount
set_option linter.unusedVariables false
open Peanlib.FinTableBase
open Peanlib.FinCountClean hiding Cert
def bit {α:Type u} (p:α → Bool) (a:α) : Nat := if p a=true then 1 else 0
def readBool {α:Type u} (p:α → Bool) : List α → Nat → Nat
  | [],_=>0
  | a::_,0=>bit p a
  | _::l,i+1=>readBool p l i
theorem readOrigin {α:Type u} (p:α → Bool) (l:List α) (i:Nat) (hi:i < l.length) :
    ∃ a∈l,readBool p l i=bit p a := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero => exact ⟨a,.head _,rfl⟩
    | succ i =>
      obtain ⟨b,hb,e⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨b,.tail a hb,e⟩
theorem originRead {α:Type u} (p:α → Bool) (l:List α) (a:α) (ha:a∈l) :
    ∃ i, i < l.length ∧ readBool p l i=bit p a := by
  induction ha with
  | head l => exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩
theorem readComplement {α:Type u} (p:α → Bool) (l:List α) (i:Nat) (hi:i < l.length) :
    readBool p l i+readBool (fun a=>!p a) l i=1 := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero =>
      change bit p a+bit (fun a=>!p a) a=1
      change (if p a=true then 1 else 0)+(if (!p a)=true then 1 else 0)=1
      cases h:p a <;> rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
theorem tallyCons {α:Type u} (p:α → Bool) (a:α) (l:List α) (k:Nat) :
    tally (readBool p (a::l)) (k+1)=bit p a+tally (readBool p l) k := by
  induction k with
  | zero => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
  | succ k ih =>
    exact (congrArg (fun z=>z+readBool p l k) ih).trans (Nat.add_assoc _ _ _)
theorem filterStep {α:Type u} (p:α → Bool) (a:α) (l:List α) :
    ((a::l).filter p).length=bit p a+(l.filter p).length := by
  change (match p a with | true=>a::l.filter p | false=>l.filter p).length=_
  unfold bit
  cases h:p a with
  | false => exact (Nat.zero_add _).symm
  | true => exact (Nat.one_add _).symm
theorem filterTally {α:Type u} (p:α → Bool) (l:List α) :
    (l.filter p).length=tally (readBool p l) l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (filterStep p a l).trans ((congrArg (Nat.add (bit p a)) ih).trans (tallyCons p a l l.length).symm)
theorem goCount {α:Type u} (p:α → Bool) (l:List α) (k:Nat) :
    List.countP.go p l k=(l.filter p).length+k := by
  induction l generalizing k with
  | nil => exact (Nat.zero_add k).symm
  | cons a l ih =>
    rw [filterStep]
    change (bif p a then List.countP.go p l (k+1) else List.countP.go p l k)=_
    unfold bit
    cases h:p a with
    | false =>
      change List.countP.go p l k=(0+(l.filter p).length)+k
      exact (ih k).trans (congrArg (fun z=>z+k) (Nat.zero_add _).symm)
    | true =>
      change List.countP.go p l (k+1)=(1+(l.filter p).length)+k
      exact (ih (k+1)).trans ((Nat.add_assoc _ _ _).symm.trans ((Nat.add_right_comm _ _ _).trans (congrArg (fun z=>z+k) (Nat.add_comm _ _))))
theorem countTally {α:Type u} (p:α → Bool) (l:List α) : l.countP p=tally (readBool p l) l.length :=
  (goCount p l 0).trans ((Nat.add_zero _).trans (filterTally p l))
abbrev PartitionInputs (a b e f n:Nat) := ∀ i x y,NLt i n → Cell a b i x → Cell e f i y → x+y=1
abbrev PartitionLaw := ∀ a b c d e f g h n,Steps a b c d n → Steps e f g h n → Cell c d 0 0 → Cell g h 0 0 → PartitionInputs a b e f n → 
  ∀ k y z,NLe k n → Cell c d k y → Cell g h k z → y+z=k
abbrev Cert := NPair AppendLaw (NPair Peanlib.NatCountPA.BoundLaw (NPair Peanlib.NatCountExtra.ExtremeLaw PartitionLaw))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem boundLaw (cert:Cert) : Peanlib.NatCountPA.BoundLaw := fun a b c d n st ini bits k y hk hy no=>
  cert (fun _ q=>q (fun h _=>h a b c d n st ini bits k y hk hy no))
theorem extremeLaw (cert:Cert) : Peanlib.NatCountExtra.ExtremeLaw := fun a b c d n st ini bits bits2 k y hk hy no=>
  cert (fun _ q=>q (fun _ q=>q (fun h _=>h a b c d n st ini bits bits2 k y hk hy no)))
theorem partitionLaw (cert:Cert) : PartitionLaw :=
  fun a b c d e f g h n st1 st2 ini1 ini2 inp k y z hk hy hz=>Decidable.byContradiction fun no=>
    cert (fun _ q=>q (fun _ q=>q (fun _ law=>no (law a b c d e f g h n st1 st2 ini1 ini2 inp k y z hk hy hz))))
theorem bitsCode {α:Type u} (p:α → Bool) (l:List α) {a b:Nat} (t:Table a b l.length (readBool p l)) :
    Peanlib.NatCountPA.Bits a b l.length := by
  intro i x hi hx
  have ex := cellUnique hx (t i hi)
  obtain ⟨a',ha,e⟩ := readOrigin p l i ((nLtIff _ _).mp hi)
  apply (nLeIff _ _).mpr
  apply Eq.mpr (congrArg (fun z=>z ≤ 1) (ex.trans e))
  unfold bit
  cases hp:p a'
  · exact Nat.zero_le _
  · exact Nat.le_refl _
theorem bits2Code {α:Type u} (p:α → Bool) (l:List α) {a b:Nat} (t:Table a b l.length (readBool p l)) :
    Peanlib.NatCountExtra.Bits₂ a b l.length := by
  intro i hi hn
  obtain ⟨a',ha,e⟩ := readOrigin p l i ((nLtIff _ _).mp hi)
  cases hp:p a'
  · exact Eq.mp (congrArg (Cell a b i) (e.trans (if_neg (fun h=>Bool.noConfusion (hp.symm.trans h))))) (t i hi)
  · exact False.elim (hn (Eq.mp (congrArg (Cell a b i) (e.trans (if_pos hp))) (t i hi)))
theorem realizeExtreme {α:Type u} (cert:Cert) (p:α → Bool) (l:List α)
    (no:∀ a b, Table a b l.length (readBool p l) → Peanlib.NatCountExtra.Extreme a b l.length (l.countP p) → False) : False := by
  apply tableExists (append cert) (readBool p l) l.length
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally (readBool p l)) (l.length+1)
  intro c hc
  apply hc
  intro d u
  have ex := extremeLaw cert a b c d l.length (stepsCode (readBool p l) t u) (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
    (bitsCode p l t) (bits2Code p l t) l.length (tally (readBool p l) l.length) ((nLeIff _ _).mpr (Nat.le_refl _)) (u l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
  exact no a b t (Eq.mpr (congrArg (Peanlib.NatCountExtra.Extreme a b l.length) (countTally p l)) ex)
theorem countBound {α:Type u} (cert:Cert) (p:α → Bool) (l:List α) : l.countP p ≤ l.length := by
  rw [countTally]
  apply Decidable.byContradiction
  intro no
  exact tableExists (append cert) (readBool p l) l.length fun a ha=>ha fun b t=>
    tableExists (append cert) (tally (readBool p l)) (l.length+1) fun c hc=>hc fun d u=>
    no ((nLeIff _ _).mp (boundLaw cert a b c d l.length (stepsCode (readBool p l) t u)
      (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _))) (bitsCode p l t) l.length _ ((nLeIff _ _).mpr (Nat.le_refl _)) (u _ ((nLtIff _ _).mpr (Nat.lt_succ_self _)))))
theorem fullEq {α:Type u} (cert:Cert) (p:α → Bool) (l:List α) (h:∀ a∈l,p a=true) : l.countP p=l.length := by
  apply Decidable.byContradiction
  intro no
  exact realizeExtreme cert p l fun a b t ex=>ex (fun fx _=>fx (fun _ law=>no (law (fun i hi=>by
    obtain ⟨x,hx,e⟩ := readOrigin p l i ((nLtIff _ _).mp hi)
    exact Eq.mp (congrArg (Cell a b i) (e.trans (if_pos (h x hx)))) (t i hi)))))
theorem allOrMiss {α:Type u} (p:α → Bool) (l:List α) : (∀ a∈l,p a=true) ∨ (∃ a∈l,p a=false) := by
  induction l with
  | nil => exact Or.inl (fun _ h=>nomatch h)
  | cons a l ih =>
    cases hp:p a with
    | false => exact Or.inr ⟨a,.head _,hp⟩
    | true =>
      cases ih with
      | inl h =>
        apply Or.inl
        intro x hx
        cases hx with
        | head => exact hp
        | tail _ hx=>exact h x hx
      | inr h => obtain ⟨x,hx,hp⟩ := h; exact Or.inr ⟨x,.tail a hx,hp⟩
theorem ltLength {α:Type u} (cert:Cert) (l:List α) (p:α → Bool) :
    l.countP p < l.length ↔ ∃ a∈l,p a=false := by
  constructor
  · intro h
    cases allOrMiss p l with
    | inr hm => exact hm
    | inl hh => exact False.elim (Nat.ne_of_lt h (fullEq cert p l hh))
  · intro ⟨x,hx,hp⟩
    apply Nat.lt_of_le_of_ne (countBound cert p l)
    intro h
    exact realizeExtreme cert p l fun a b t ex=>ex (fun fx _=>fx (fun law _=>by
      obtain ⟨i,hi,e⟩ := originRead p l x hx
      have h1:=law h i ((nLtIff _ _).mpr hi)
      have h0:=Eq.mp (congrArg (Cell a b i) (e.trans (if_neg (fun h=>Bool.noConfusion (hp.symm.trans h))))) (t i ((nLtIff _ _).mpr hi))
      exact Nat.noConfusion (cellUnique h0 h1)))
theorem partInputs {α:Type u} (p:α → Bool) (l:List α) {a b e f:Nat}
    (t:Table a b l.length (readBool p l)) (u:Table e f l.length (readBool (fun x=>!p x) l)) :
    PartitionInputs a b e f l.length :=
  fun i x y hi hx hy=> (congrArg₂ Nat.add (cellUnique hx (t i hi)) (cellUnique hy (u i hi))).trans (readComplement p l i ((nLtIff _ _).mp hi))
theorem partition {α:Type u} (cert:Cert) (l:List α) (p:α → Bool) :
    l.length=(l.filter p).length+(l.filter (fun x=>!p x)).length := by
  rw [filterTally,filterTally]
  apply Decidable.byContradiction
  intro no
  let F := readBool p l
  let G := readBool (fun x=>!p x) l
  apply tableExists (append cert) F l.length
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally F) (l.length+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (append cert) G l.length
  intro e he
  apply he
  intro f v
  apply tableExists (append cert) (tally G) (l.length+1)
  intro g hg
  apply hg
  intro h w
  exact no (partitionLaw cert a b c d e f g h l.length (stepsCode F t u) (stepsCode G v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
    (partInputs p l t v) l.length _ _ ((nLeIff _ _).mpr (Nat.le_refl _))
    (u _ ((nLtIff _ _).mpr (Nat.lt_succ_self _))) (w _ ((nLtIff _ _).mpr (Nat.lt_succ_self _)))).symm
theorem countLtLength {α:Type u} [BEq α] [LawfulBEq α] (cert:Cert) (l:List α) (a:α) :
    l.count a < l.length ↔ ∃ b∈l,b≠a := by
  change l.countP (fun b=>b==a) < l.length ↔ _
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := (ltLength cert l (fun b=>b==a)).mp h
    refine ⟨b,hb,?_⟩
    intro e
    subst b
    exact Bool.noConfusion (he.symm.trans (beq_self_eq_true a))
  · intro ⟨b,hb,he⟩
    apply (ltLength cert l (fun b=>b==a)).mpr
    refine ⟨b,hb,?_⟩
    cases h:b==a with
    | false=>rfl
    | true=>exact False.elim (he (LawfulBEq.eq_of_beq h))
end Peanlib.ListBoolCount

namespace Peanlib.ListEraseIndex
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
def keep (cut j:Nat) : Nat := if j=cut then 0 else 1
theorem tallyHead (F:Nat → Nat) (n:Nat) : tally F (n+1)=F 0+tally (fun j=>F (j+1)) n := by
  induction n with
  | zero => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
  | succ n ih => exact (congrArg (fun z=>z+F (n+1)) ih).trans (Nat.add_assoc _ _ _)
theorem tallyCongr (F G:Nat → Nat) (n:Nat) (h:∀ j < n,F j=G j) : tally F n=tally G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg₂ Nat.add (ih (fun j hj=>h j (Nat.lt_trans hj (Nat.lt_succ_self n)))) (h n (Nat.lt_succ_self n))
theorem ones (n:Nat) : tally (fun _=>1) n=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih
theorem keepZeroShift (j:Nat) : keep 0 (j+1)=1 := rfl
theorem keepSuccShift (i j:Nat) : keep (i+1) (j+1)=keep i j := by
  unfold keep
  by_cases h:j=i
  · rw [if_pos h,if_pos (congrArg Nat.succ h)]
  · rw [if_neg h,if_neg (fun e=>h (Nat.succ.inj e))]
theorem shape {α:Type u} (l:List α) (i:Nat) : (l.eraseIdx i).length=tally (keep i) l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero =>
      change l.length=tally (keep 0) (l.length+1)
      symm
      exact (tallyHead (keep 0) l.length).trans (by
        have h := tallyCongr (fun j=>keep 0 (j+1)) (fun _=>1) l.length (fun j _=>keepZeroShift j)
        change 0+tally (fun j=>keep 0 (j+1)) l.length=l.length
        exact (Nat.zero_add _).trans (h.trans (ones _)))
    | succ i =>
      change (l.eraseIdx i).length+1=tally (keep (i+1)) (l.length+1)
      rw [ih,tallyHead]
      have h0 : keep (i+1) 0=1 := rfl
      have h1 := tallyCongr (fun j=>keep (i+1) (j+1)) (keep i) l.length (fun j _=>keepSuccShift i j)
      rw [h0,h1]
      exact Nat.add_comm _ _
theorem relationCode {n i a b e f:Nat}
    (t:Table a b n (fun _=>1)) (u:Table e f n (keep i)) :
    Relation a b e f n i 1 := by
  intro j x y hj hx hy no
  have ex := cellUnique hx (t j hj)
  have ey := cellUnique hy (u j hj)
  apply no
  · intro he
    have ey' := ey.trans (if_pos he)
    exact ex.trans (congrArg (fun z=>z+1) ey'.symm)
  · intro he
    exact ex.trans (ey.trans (if_neg he)).symm
theorem tallyErase (cert:FinSumClean.Cert) (i n:Nat) (hi:i < n) : tally (keep i) n+1=n := by
  apply Decidable.byContradiction
  intro no
  let F : Nat → Nat := fun _=>1
  let G := keep i
  apply tableExists (sumAppend cert) F n
  intro a ha
  apply ha
  intro b t
  apply tableExists (sumAppend cert) (tally F) (n+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (sumAppend cert) G n
  intro e he
  apply he
  intro f v
  apply tableExists (sumAppend cert) (tally G) (n+1)
  intro g hg
  apply hg
  intro h w
  exact deltaLaw cert a b c d e f g h n i 1 (stepsCode F t u) (stepsCode G v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (relationCode t v)
    n (tally G n) (tally F n) ((nLeIff _ _).mpr (Nat.le_refl n))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun _ changed=>no ((changed ((nLtIff _ _).mpr hi)).symm.trans (ones n)))
theorem eraseLength (cert:FinSumClean.Cert) {α:Type u} (l:List α) (i:Nat) (hi:i < l.length) :
    (l.eraseIdx i).length+1=l.length :=
  (congrArg Nat.succ (shape l i)).trans (tallyErase cert i l.length hi)
end Peanlib.ListEraseIndex



namespace Peanlib.ListNodupCount
open Peanlib.FinTableBase
open Peanlib.ListBoolCount
open Peanlib.NatCountExtra hiding Cert
theorem countZero (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : l.count a=0 ↔ a∉l := by
  change l.countP (fun b=>b==a)=0 ↔ a∉l
  constructor
  · intro hz hm
    exact realizeExtreme c (fun b=>b==a) l fun x y t ex=>ex (fun _ fx=>fx (fun law _=>by
      obtain ⟨i,hi,e⟩:=originRead (fun b=>b==a) l a hm
      have h0:=law hz i ((nLtIff _ _).mpr hi)
      have h1:=Eq.mp (congrArg (Cell x y i) (e.trans (if_pos (beq_self_eq_true a)))) (t i ((nLtIff _ _).mpr hi))
      exact Nat.noConfusion (cellUnique h0 h1)))
  · intro hm
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme c (fun b=>b==a) l fun x y t ex=>ex (fun _ fx=>fx (fun _ law=>no (law (fun i hi=>by
      obtain ⟨b,hb,e⟩:=readOrigin (fun b=>b==a) l i ((nLtIff _ _).mp hi)
      have hn : (b==a)≠true := fun h=>hm ((eq_of_beq h) ▸ hb)
      exact Eq.mp (congrArg (Cell x y i) (e.trans (if_neg hn))) (t i hi)))))
theorem countStep {α:Type u} [BEq α] (a b:α) (l:List α) :
    (b::l).count a=(if b==a then 1 else 0)+l.count a := by
  change (b::l).countP (fun x=>x==a)=_
  exact (countTally (fun x=>x==a) (b::l)).trans ((tallyCons (fun x=>x==a) b l l.length).trans (congrArg (Nat.add (bit (fun x=>x==a) b)) (countTally (fun x=>x==a) l).symm))
theorem lower (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:a∈l) : 1 ≤ l.count a :=
  Nat.pos_of_ne_zero (fun hz=>(countZero c a l).mp hz h)
theorem nodupBound (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (h:l.Nodup) : ∀ a,l.count a ≤ 1 := by
  induction l with
  | nil => intro a; exact Nat.zero_le _
  | cons b l ih =>
    cases h with
    | cons hn hl =>
      intro a
      rw [countStep]
      by_cases e:b==a
      · have be : b=a := eq_of_beq e
        have hm:a∉l := fun h=>hn a h be
        rw [if_pos e,(countZero c a l).mpr hm]
      · rw [if_neg e,Nat.zero_add]
        exact ih hl a
theorem boundNodup (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (h:∀ a,l.count a ≤ 1) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons b l ih =>
    apply List.Pairwise.cons
    · intro a ha e
      have hl := lower c b l (e.symm ▸ ha)
      have hb:=h b
      rw [countStep,if_pos (beq_self_eq_true b)] at hb
      exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.add_le_add_left hl 1) hb)
    · apply ih
      intro a
      have hb:=h a
      rw [countStep] at hb
      exact Nat.le_trans (Nat.le_add_left _ _) hb
theorem nodupIff (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : l.Nodup ↔ ∀ a,l.count a ≤ 1 :=
  ⟨nodupBound c l,boundNodup c l⟩
theorem memOrNot {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : a∈l ∨ a∉l := by
  induction l with
  | nil => exact Or.inr fun h=>nomatch h
  | cons b l ih =>
    by_cases he:b==a
    · exact Or.inl ((eq_of_beq he) ▸ List.Mem.head l)
    · cases ih with
      | inl hm => exact Or.inl (List.Mem.tail _ hm)
      | inr hm =>
        apply Or.inr
        intro h
        cases h with
        | head => exact he (beq_self_eq_true _)
        | tail _ h'=>exact hm h'
theorem nodupOne (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : l.Nodup ↔ ∀ a∈l,l.count a=1 := by
  constructor
  · intro h a ha; exact Nat.le_antisymm (nodupBound c l h a) (lower c a l ha)
  · intro h
    apply boundNodup c l
    intro a
    cases memOrNot a l with
    | inl hm => exact Nat.le_of_eq (h a hm)
    | inr hm => exact Nat.le_trans (Nat.le_of_eq ((countZero c a l).mpr hm)) (Nat.zero_le _)
theorem oneOfMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:l.Nodup) (ha:a∈l) : l.count a=1 :=
  (nodupOne c l).mp h a ha
end Peanlib.ListNodupCount

namespace Peanlib.ListNodupCount
theorem getOrigin {α:Type u} (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons b l ih =>
    obtain ⟨k,hk⟩:=i
    cases k with
    | zero => exact List.Mem.head _
    | succ k => exact List.Mem.tail _ (ih ⟨k,Nat.lt_of_succ_lt_succ hk⟩)
theorem memIndex {α:Type u} (l:List α) (a:α) (h:a∈l) : ∃ i:Fin l.length,l.get i=a := by
  induction h with
  | head l => exact ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
  | tail b h ih =>
    obtain ⟨i,e⟩:=ih
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩
theorem nodupInjective {α:Type u} (l:List α) (h:l.Nodup) : Function.Injective l.get := by
  induction l with
  | nil => intro i j e; exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons b l ih =>
    cases h with
    | cons hn hl =>
      intro i j e
      obtain ⟨i,hi⟩:=i; obtain ⟨j,hj⟩:=j
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          have he : b=l.get ⟨j,Nat.lt_of_succ_lt_succ hj⟩ := e
          exact False.elim (hn _ (getOrigin l _) he)
      | succ i =>
        cases j with
        | zero =>
          have he : l.get ⟨i,Nat.lt_of_succ_lt_succ hi⟩=b := e
          exact False.elim (hn _ (getOrigin l _) he.symm)
        | succ j =>
          have hq : (⟨i,Nat.lt_of_succ_lt_succ hi⟩:Fin l.length)=⟨j,Nat.lt_of_succ_lt_succ hj⟩ := ih hl e
          exact Fin.eq_of_val_eq (congrArg Nat.succ (congrArg Fin.val hq))
theorem injectiveNodup {α:Type u} (l:List α) (h:Function.Injective l.get) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons b l ih =>
    apply List.Pairwise.cons
    · intro a ha e
      have hb:b∈l:=e.symm ▸ ha
      obtain ⟨i,he⟩:=memIndex l b hb
      have eq : (⟨0,Nat.succ_pos l.length⟩:Fin (b::l).length)=⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ := h he.symm
      exact Nat.noConfusion (congrArg Fin.val eq)
    · apply ih
      intro i j e
      have eq : (⟨i.val+1,Nat.succ_lt_succ i.isLt⟩:Fin (b::l).length)=⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ := h e
      exact Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val eq))
theorem getBijective (c:Peanlib.ListBoolCount.Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) :
    Function.Bijective l.get  ↔  ∀ a,l.count a=1 := by
  constructor
  · intro h a
    obtain ⟨i,hi⟩:=h.2 a
    exact oneOfMem c l a (injectiveNodup l h.1) (hi ▸ getOrigin l i)
  · intro h
    constructor
    · exact nodupInjective l ((nodupOne c l).mpr (fun a _=>h a))
    · intro a
      cases memOrNot a l with
      | inl hm => exact memIndex l a hm
      | inr hm => exact False.elim (Nat.noConfusion ((h a).symm.trans ((countZero c a l).mpr hm)))
end Peanlib.ListNodupCount


namespace Peanlib.ListDedupCount
set_option linter.style.haveILetI false
open Peanlib.ListNodupCount
theorem elemIff {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : l.elem a=true  ↔  a∈l := by
  induction l with
  | nil => exact ⟨fun h=>False.elim (Bool.noConfusion h),fun h=>nomatch h⟩
  | cons b l ih =>
    change ((a==b) || l.elem a)=true  ↔  a∈b::l
    by_cases h:a==b
    · rw [h]
      exact ⟨fun _=>(eq_of_beq h).symm ▸ List.Mem.head l,fun _=>rfl⟩
    · have hf:(a==b)=false := by cases e:a==b; rfl; exact False.elim (h e)
      rw [hf]
      constructor
      · intro e; exact List.Mem.tail _ (ih.mp e)
      · intro e; cases e with
        | head => exact False.elim (h (beq_self_eq_true _))
        | tail _ e' => exact ih.mpr e'
def decMemCF {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : Decidable (a∈l) :=
  @decidable_of_decidable_of_iff (l.elem a=true) (a∈l) (instDecidableEqBool _ _) (elemIff a l)
theorem dedupStep {α:Type u} [DecidableEq α] (a:α) (l:List α) :
    (a::l).dedup=@ite (List α) (a∈l.dedup) (decMemCF a l.dedup) l.dedup (a::l.dedup) := by
  letI := decMemCF a l.dedup
  change (if ∀ b∈l.dedup,a≠b then a::l.dedup else l.dedup)=_
  by_cases hm:a∈l.dedup
  · have hn:¬∀ b∈l.dedup,a≠b := fun h=>h a hm rfl
    rw [if_neg hn,if_pos hm]
  · have hp:∀ b∈l.dedup,a≠b := fun b hb eb=>hm (eb.symm ▸ hb)
    rw [if_pos hp,if_neg hm]
theorem memDedup {α:Type u} [DecidableEq α] (a:α) (l:List α) : a∈l.dedup ↔ a∈l := by
  induction l generalizing a with
  | nil => exact Iff.rfl
  | cons b l ih =>
    rw [dedupStep]
    letI := decMemCF b l.dedup
    by_cases hm:b∈l.dedup
    · rw [if_pos hm]
      constructor
      · intro h; exact List.Mem.tail _ ((ih a).mp h)
      · intro h; cases h with
        | head => exact hm
        | tail _ h' => exact (ih a).mpr h'
    · rw [if_neg hm]
      constructor
      · intro h; cases h with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ ((ih a).mp h')
      · intro h; cases h with
        | head => exact List.Mem.head _
        | tail _ h' => exact List.Mem.tail _ ((ih a).mpr h')
theorem dedupNodup {α:Type u} [DecidableEq α] (l:List α) : l.dedup.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons b l ih =>
    rw [dedupStep]
    letI := decMemCF b l.dedup
    by_cases hm:b∈l.dedup
    · rw [if_pos hm]; exact ih
    · rw [if_neg hm]
      exact List.Pairwise.cons (fun a ha e=>hm (e.symm ▸ ha)) ih
theorem countDedup (c:Peanlib.ListBoolCount.Cert) {α:Type u} [DecidableEq α] (l:List α) (a:α) :
    l.dedup.count a=@ite Nat (a∈l) (decMemCF a l) 1 0 := by
  letI := decMemCF a l
  by_cases hm:a∈l
  · exact (oneOfMem c l.dedup a (dedupNodup l) ((memDedup a l).mpr hm)).trans (if_pos hm).symm
  · exact ((countZero c a l.dedup).mpr (fun h=>hm ((memDedup a l).mp h))).trans (if_neg hm).symm
end Peanlib.ListDedupCount

open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let lev := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `List.instDecidableMemOfLawfulBEq lev) (mkConst `Peanlib.ListDedupCount.decMemCF lev) | throwError "kernel rejected native List memory decision clone"
  pure ()

namespace Peanlib.ListCountErase
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.FinSumClean hiding Cert
open Peanlib.ListBoolCount hiding Cert
open Peanlib.ListEraseIndex
open Peanlib.ListNodupCount
open Peanlib.ListDedupCount
set_option linter.style.haveILetI false
abbrev Cert := NPair Peanlib.FinSumClean.Cert Peanlib.ListBoolCount.Cert
theorem sumCert (c:Cert) : Peanlib.FinSumClean.Cert := fun no=>c (fun x _=>x no)
theorem listCert (c:Cert) : Peanlib.ListBoolCount.Cert := fun no=>c (fun _ x=>x no)
def mask (F:Nat → Nat) (k j:Nat) : Nat := if j=k then 0 else F j
theorem bitHit {α:Type u} (p:α → Bool) (a:α) (h:bit p a=1) : p a=true := by
  cases e:p a with
  | false => exact False.elim (Nat.noConfusion ((if_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))).symm.trans h))
  | true => rfl
theorem bitMiss {α:Type u} (p:α → Bool) (a:α) (h:bit p a≠1) : p a=false := by
  cases e:p a with
  | false=>rfl
  | true=>exact False.elim (h (if_pos e))
theorem firstMark {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∈l) :
    ∃ k,k < l.length ∧ readBool (fun b=>b==a) l k=1 ∧ ∀ j < k,readBool (fun b=>b==a) l j≠1 := by
  induction l with
  | nil => exact False.elim (nomatch h)
  | cons b l ih =>
    by_cases e:b==a
    · exact ⟨0,Nat.succ_pos _,if_pos e,fun j hj=>False.elim (Nat.not_lt_zero _ hj)⟩
    · have hm:a∈l := by cases h with
        | head => exact False.elim (e (beq_self_eq_true _))
        | tail _ h'=>exact h'
      obtain ⟨k,hk,hit,prior⟩:=ih hm
      refine ⟨k+1,Nat.succ_lt_succ hk,hit,?_⟩
      intro j hj
      cases j with
      | zero => exact fun h=>Nat.noConfusion ((if_neg e).symm.trans h)
      | succ j=>exact prior j (Nat.lt_of_succ_lt_succ hj)
theorem markedValue {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (p:α → Bool) (a:α) (k:Nat)
    (hk:k < l.length) (hit:readBool (fun b=>b==a) l k=1) : readBool p l k=bit p a := by
  induction l generalizing k with
  | nil=>exact False.elim (Nat.not_lt_zero _ hk)
  | cons b l ih =>
    cases k with
    | zero => exact congrArg (bit p) (eq_of_beq (bitHit (fun b=>b==a) b hit))
    | succ k=>exact ih k (Nat.lt_of_succ_lt_succ hk) hit
theorem countPStep {α:Type u} (p:α → Bool) (b:α) (l:List α) : (b::l).countP p=bit p b+l.countP p :=
  (countTally p (b::l)).trans ((tallyCons p b l l.length).trans (congrArg (Nat.add (bit p b)) (countTally p l).symm))
theorem maskZeroShift (F:Nat → Nat) (j:Nat) : mask F 0 (j+1)=F (j+1) := rfl
theorem maskSuccShift (F:Nat → Nat) (k j:Nat) : mask F (k+1) (j+1)=mask (fun j=>F (j+1)) k j := by
  unfold mask
  by_cases h:j=k
  · rw [if_pos (congrArg Nat.succ h),if_pos h]
  · rw [if_neg (fun e=>h (Nat.succ.inj e)),if_neg h]
theorem eraseMask {α:Type u} [BEq α] [LawfulBEq α] (p:α → Bool) (l:List α) (a:α) (k:Nat) (hk:k < l.length)
    (hit:readBool (fun b=>b==a) l k=1) (prior:∀ j < k,readBool (fun b=>b==a) l j≠1) :
    (l.erase a).countP p=tally (mask (readBool p l) k) l.length := by
  induction l generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons b l ih =>
    cases k with
    | zero =>
      have hb:=bitHit (fun b=>b==a) b hit
      change (match b==a with | true=>l | false=>b::l.erase a).countP p=tally (mask (readBool p (b::l)) 0) (l.length+1)
      rw [hb,ListEraseIndex.tallyHead]
      change l.countP p=0+tally (fun j=>mask (readBool p (b::l)) 0 (j+1)) l.length
      exact (countTally p l).trans ((Nat.zero_add _).symm.trans (congrArg (Nat.add 0) (tallyCongr (readBool p l) (fun j=>mask (readBool p (b::l)) 0 (j+1)) l.length (fun j _=>(maskZeroShift (readBool p (b::l)) j).symm))))
    | succ k =>
      have hb:=bitMiss (fun b=>b==a) b (prior 0 (Nat.succ_pos k))
      change (match b==a with | true=>l | false=>b::l.erase a).countP p=tally (mask (readBool p (b::l)) (k+1)) (l.length+1)
      rw [hb,countPStep,ih k (Nat.lt_of_succ_lt_succ hk) hit (fun j hj=>prior (j+1) (Nat.succ_lt_succ hj)),ListEraseIndex.tallyHead]
      exact congrArg (Nat.add (bit p b)) (tallyCongr (mask (readBool p l) k) (fun j=>mask (readBool p (b::l)) (k+1) (j+1)) l.length (fun j _=>(maskSuccShift (readBool p (b::l)) k j).symm))
theorem maskCode (F:Nat → Nat) (n k:Nat) {a b e f:Nat} (t:Table a b n F) (u:Table e f n (mask F k)) :
    Relation a b e f n k (F k) := by
  intro j x y hj hx hy no
  have ex:=cellUnique hx (t j hj)
  have ey:=cellUnique hy (u j hj)
  apply no
  · intro h; subst j
    exact ex.trans ((Nat.zero_add _).symm.trans (congrArg (fun z=>z+F k) (ey.trans (if_pos rfl)).symm))
  · intro h
    exact ex.trans (ey.trans (if_neg h)).symm
theorem maskDelta (c:Peanlib.FinSumClean.Cert) (F:Nat → Nat) (n k:Nat) (hk:k < n) :
    tally F n=tally (mask F k) n+F k := by
  apply Decidable.byContradiction
  intro no
  let G:=mask F k
  apply tableExists (sumAppend c) F n
  intro a ha; apply ha; intro b t
  apply tableExists (sumAppend c) (tally F) (n+1)
  intro x hx; apply hx; intro y u
  apply tableExists (sumAppend c) G n
  intro e he; apply he; intro f v
  apply tableExists (sumAppend c) (tally G) (n+1)
  intro g hg; apply hg; intro h w
  exact deltaLaw c a b x y e f g h n k (F k) (stepsCode F t u) (stepsCode G v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (maskCode F n k t v)
    n (tally G n) (tally F n) ((nLeIff _ _).mpr (Nat.le_refl _))
    (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
    (fun _ changed=>no (changed ((nLtIff _ _).mpr hk)))
theorem eraseNo {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∉l) : l.erase a=l := by
  induction l with
  | nil=>rfl
  | cons b l ih =>
    have hb:(b==a)=false := by
      cases e:b==a with
      | false=>rfl
      | true=>exact False.elim (h ((eq_of_beq e) ▸ List.Mem.head _))
    change (match b==a with | true=>l | false=>b::l.erase a)=_
    rw [hb,ih (fun h'=>h (List.Mem.tail _ h'))]
theorem eraseCountDelta (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α → Bool) (l:List α) (a:α) (ha:a∈l) :
    l.countP p=(l.erase a).countP p+bit p a := by
  obtain ⟨k,hk,hit,prior⟩:=firstMark l a ha
  exact (countTally p l).trans ((maskDelta (sumCert c) (readBool p l) l.length k hk).trans
    ((congrArg (fun z=>z+readBool p l k) (eraseMask p l a k hk hit prior).symm).trans (congrArg (Nat.add ((l.erase a).countP p)) (markedValue l p a k hk hit))))
def eraseDecision {α:Type u} [BEq α] [LawfulBEq α] (p:α → Bool) (l:List α) (a:α) : Decidable (a∈l ∧ p a=true) :=
  @instDecidableAnd (a∈l) (p a=true) (decMemCF a l) (instDecidableEqBool _ _)
theorem eraseCount (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α → Bool) (l:List α) (a:α) :
    (l.erase a).countP p=l.countP p-@ite Nat (a∈l ∧ p a=true) (eraseDecision p l a) 1 0 := by
  letI := decMemCF a l
  letI := eraseDecision p l a
  by_cases hm:a∈l
  · have h:=eraseCountDelta c p l a hm
    by_cases hp:p a
    · rw [if_pos ⟨hm,hp⟩]
      have e := h.trans (congrArg (Nat.add ((l.erase a).countP p)) (if_pos hp))
      exact (congrArg (fun z=>z-1) e).symm
    · rw [if_neg (fun h=>hp h.2),Nat.sub_zero]
      exact (h.trans ((congrArg (Nat.add ((l.erase a).countP p)) (if_neg hp)).trans (Nat.add_zero _))).symm
  · rw [eraseNo l a hm,if_neg (fun h=>hm h.1),Nat.sub_zero]
end Peanlib.ListCountErase

namespace Peanlib.ListCountErase
open Peanlib.ListNodupCount Peanlib.ListDedupCount
set_option linter.style.haveILetI false
theorem eraseSingle (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a b:α) :
    (l.erase b).count a=l.count a-(if b==a then 1 else 0) := by
  letI := decMemCF b l
  have h:=eraseCount c (fun x=>x==a) l b
  change (l.erase b).count a=l.count a-@ite Nat (b∈l ∧ (b==a)=true) (eraseDecision (fun x=>x==a) l b) 1 0 at h
  by_cases hb:b==a
  · by_cases hm:b∈l
    · exact h.trans (congrArg (fun z=>l.count a-z) ((if_pos ⟨hm,hb⟩).trans (if_pos hb).symm))
    · have hn:a∉l := fun hh=>hm ((eq_of_beq hb).symm ▸ hh)
      rw [eraseNo l b hm,(countZero (listCert c) a l).mpr hn,if_pos hb]
  · exact h.trans (congrArg (fun z=>l.count a-z) ((if_neg (fun h=>hb h.2)).trans (if_neg hb).symm))

theorem diffStepCF {α:Type u} [BEq α] [LawfulBEq α] (l1 l2:List α) (b:α) :
    l1.diff (b::l2)=(l1.erase b).diff l2 := by
  change (if l1.elem b then (l1.erase b).diff l2 else l1.diff l2)=_
  by_cases h:l1.elem b
  · exact if_pos h
  · exact (if_neg h).trans (congrArg (fun z:List α=>z.diff l2) (eraseNo l1 b (fun hm=>h ((elemIff b l1).mpr hm))).symm)
theorem subSubCF (x y z:Nat) : x-y-z=x-(y+z) := by
  induction z with
  | zero=>exact (Nat.sub_zero _).trans (congrArg (Nat.sub x) (Nat.add_zero y).symm)
  | succ z ih=>exact (Nat.sub_succ (x-y) z).trans ((congrArg Nat.pred ih).trans (Nat.sub_succ x (y+z)).symm)
theorem countDiff (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l1 l2:List α) :
    (l1.diff l2).count a=l1.count a-l2.count a := by
  induction l2 generalizing l1 with
  | nil=>rfl
  | cons b l2 ih=>
    rw [diffStepCF,ih,eraseSingle c,countStep]
    exact subSubCF _ _ _
end Peanlib.ListCountErase
namespace Peanlib.ListCountErase
open Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.FinTableBase Peanlib.ListBoolCount
theorem leSubCF {a b c:Nat} (h:a+b ≤ c) : a ≤ c-b := by
  obtain ⟨k,e⟩:=Nat.le.dest h
  have he:b+(a+k)=c := ((Nat.add_assoc b a k).symm.trans (congrArg (fun z=>z+k) (Nat.add_comm b a))).trans e
  exact (readSub he) ▸ Nat.le_add_right a k
theorem countPerm {α:Type u} [BEq α] (a:α) {l1 l2:List α} (h:l1.Perm l2) : l1.count a=l2.count a := by
  induction h with
  | nil=>rfl
  | cons b h ih=>exact (countStep a b _).trans ((congrArg (Nat.add _) ih).trans (countStep a b _).symm)
  | swap x y l =>
    rw [countStep a y, countStep a x, countStep a x, countStep a y]
    exact (Nat.add_assoc _ _ _).symm.trans ((congrArg (fun z=>z+l.count a) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _))
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem countSublist {α:Type u} [BEq α] (a:α) {l1 l2:List α} (h:l1.Sublist l2) : l1.count a ≤ l2.count a := by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons b h ih=>exact Nat.le_trans ih ((countStep a b _).symm ▸ Nat.le_add_left _ _)
  | cons_cons b h ih =>
    rw [countStep a b,countStep a b]
    exact Nat.add_le_add_left ih _
theorem countSubperm {α:Type u} [BEq α] (a:α) {l1 l2:List α} (h:l1.Subperm l2) : l1.count a ≤ l2.count a := by
  obtain ⟨l,hp,hs⟩:=h
  exact (countPerm a hp) ▸ countSublist a hs
theorem countPDiffBounds (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α → Bool) (l1 l2:List α)
    (h:∀ a,l2.count a ≤ l1.count a) : (l1.diff l2).countP p=l1.countP p-l2.countP p := by
  induction l2 generalizing l1 with
  | nil=>rfl
  | cons b l2 ih =>
    have hm:b∈l1 := by
      cases memOrNot b l1 with
      | inl hm=>exact hm
      | inr hn=>
        have hb:=h b
        rw [countStep,if_pos (beq_self_eq_true b),(countZero (listCert c) b l1).mpr hn] at hb
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) hb))
    have hc : ∀ a,l2.count a ≤ (l1.erase b).count a := by
      intro a
      have ha:=h a
      rw [countStep] at ha
      rw [eraseSingle c]
      exact leSubCF ((Nat.add_comm _ _) ▸ ha)
    rw [diffStepCF,ih _ hc,countPStep]
    have he:=eraseCountDelta c p l1 b hm
    have hs : (l1.erase b).countP p=l1.countP p-bit p b := by
      have h' : bit p b+(l1.erase b).countP p=l1.countP p := (Nat.add_comm _ _).trans he.symm
      exact readSub h'
    rw [hs]
    exact subSubCF _ _ _
theorem countPDiff (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α → Bool) (l1 l2:List α)
    (h:l2.Subperm l1) : (l1.diff l2).countP p=l1.countP p-l2.countP p :=
  countPDiffBounds c p l1 l2 (fun a=>countSubperm a h)
end Peanlib.ListCountErase

namespace Peanlib.ListBagClean
open Peanlib.FinTableBase
theorem addSub {x y:Nat} (h:x ≤ y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (readSub e)).symm.trans e
theorem splitFuel (m:Nat) (hm:0 < m) (fuel n:Nat) (hn:n < fuel) :
    m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m ≤ n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]
      exact Nat.zero_add _
theorem splitCore {m:Nat} (hm:0 < m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _
theorem halfDecrease (n:Nat) (hn:0 < n) : n/2 < n := by
  apply Nat.lt_of_not_ge
  intro h
  have split := splitCore (m:=2) (Nat.succ_pos 1) n
  have qle := Nat.add_le_add h h
  have twice : 2*(n/2)=n/2+n/2 := (Nat.succ_mul 1 _).trans (congrArg (fun z=>z+n/2) (Nat.one_mul _))
  have dle : n/2+n/2 ≤ 2*(n/2) := Nat.le_of_eq twice.symm
  have rle : 2*(n/2) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans qle dle) rle) ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)
abbrev NatPS := PSigma (fun _ : Nat=>Nat)
def bitMeasure (p:NatPS) : Nat := PSigma.casesOn p (fun n _=>n)
def cleanBitStep (f:Bool → Bool → Bool) (p:NatPS)
    (rec:(q:NatPS) → InvImage (fun x y:Nat=>x < y) bitMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive:=fun p:NatPS=>((q:NatPS) → InvImage (fun x y:Nat=>x < y) bitMeasure q p → Nat) → Nat) p
    (fun n m r=>
      if h:n=0 then
        if _h':f false true=true then m else 0
      else if _h':m=0 then
        if _h'':f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (halfDecrease n (Nat.pos_of_ne_zero h))
        if _h'':f (decide b1) (decide b2)=true then val+val+1 else val+val) rec
def cleanBitwise (f:Bool → Bool → Bool) (n m:Nat) : Nat := WellFounded.Nat.fix bitMeasure (cleanBitStep f) ⟨n,m⟩
def cleanLand (n m:Nat) : Nat := cleanBitwise and n m
abbrev noBit {α:Type u} (l:List α) : Prop := cleanLand 1 (Nat.shiftRight 1 l.ctorIdx)≠1
theorem noBitCons {α:Type u} (a:α) (l:List α) : noBit (a::l) := by
  change (0:Nat)≠1
  exact fun h=>Nat.noConfusion h
def sparseCF {α:Type u} {motive:List α → Sort v} (l:List α) (nil:motive []) (other:noBit l → motive l) : motive l :=
  List.rec (motive:=fun t:List α=>(noBit t → motive t) → motive t)
    (fun _=>nil) (fun a tail _ other=>other (noBitCons a tail)) l other
def matchCF {α:Type u} (motive:List α → List α → Sort v) (l r:List α)
    (h1:∀ x,motive [] x) (h2:∀ x,motive x []) (h3:∀ a l r,motive (a::l) r) : motive l r :=
  List.casesOn (motive:=fun l=>motive l r) l (h1 r)
    (fun a l=>sparseCF (motive:=fun x=>motive (a::l) x) r (h2 (a::l)) (fun _=>h3 a l r))
abbrev Below {α:Type u} (l:List α) := List.below (motive:=fun _ :List α=>List α → List α) l
def bagBody {α:Type u} [BEq α] (l:List α) (f:Below l) (r:List α) : List α :=
  matchCF (fun l _=>Below l → List α) l r (fun _ _=>[]) (fun _ _=>[])
    (fun a _ r f=>if List.elem a r then a::f.1 (r.erase a) else f.1 r) f
def bagCF {α:Type u} [BEq α] (l r:List α) : List α := List.brecOn (motive:=fun _ :List α=>List α → List α) l bagBody r
end Peanlib.ListBagClean
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let levels := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `List.bagInter levels) (mkConst `Peanlib.ListBagClean.bagCF levels) | throwError "kernel rejected bagInter definition"
  pure ()

namespace Peanlib.ListBagInterExact
open Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListBagClean
abbrev Cert := Peanlib.ListCountErase.Cert
set_option linter.style.haveILetI false

theorem countPositiveMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:1 ≤ l.count a) : a∈l := by
  cases memOrNot a l with
  | inl h=>exact h
  | inr hn=>exact False.elim (Nat.not_succ_le_zero _ (((countZero (listCert c) a l).mpr hn) ▸ h))
theorem elemPositive (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) : l.elem a=true ↔ 1 ≤ l.count a :=
  ⟨fun h=>lower (listCert c) a l ((elemIff a l).mp h),fun h=>(elemIff a l).mpr (countPositiveMem c a l h)⟩
theorem elemZero (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l:List α) (h:l.count a=0) : l.elem a=false := by
  cases e:l.elem a with
  | false=>rfl
  | true=>exact False.elim (Nat.not_succ_le_zero _ (h ▸ (elemPositive c a l).mp e))
theorem bagPositive (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:1 ≤ r.count a) :
    bagCF (a::l) r=a::bagCF l (r.erase a) := by
  have e: r.elem a=true:=(elemPositive c a r).mpr h
  cases r with
  | nil=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons b r=>
    change (if (b::r).elem a then a::bagCF l ((b::r).erase a) else bagCF l (b::r)) = _
    rw [if_pos e]
theorem bagZero (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:r.count a=0) :
    bagCF (a::l) r=bagCF l r := by
  have e:=elemZero c a r h
  cases r with
  | nil=>cases l <;> rfl
  | cons b r=>
    change (if (b::r).elem a then a::bagCF l ((b::r).erase a) else bagCF l (b::r)) = _
    rw [if_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))]
theorem consMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈r) :
    bagCF (a::l) r=a::bagCF l (r.erase a) := bagPositive c a l r (lower (listCert c) a r h)
theorem consNotMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∉r) :
    bagCF (a::l) r=bagCF l r := bagZero c a l r ((countZero (listCert c) a r).mpr h)
theorem consIf (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l r:List α) :
    bagCF (a::l) r=@ite (List α) (a∈r) (decMemCF a r) (a::bagCF l (r.erase a)) (bagCF l r) := by
  letI := decMemCF a r
  by_cases h:a∈r
  · rw [if_pos h];exact consMem c a l r h
  · rw [if_neg h];exact consNotMem c a l r h

theorem minRight {a b:Nat} (h:b ≤ a) : Nat.min a b=b := by
  by_cases e:a ≤ b
  · exact (Nat.min_eq_left e).trans (Nat.le_antisymm e h)
  · exact if_neg e
theorem minLELeft (a b:Nat) : Nat.min a b ≤ a := by
  by_cases h:a ≤ b
  · exact (show Nat.min a b=a from Nat.min_eq_left h).symm ▸ Nat.le_refl _
  · exact (show Nat.min a b=b from if_neg h).symm ▸ Nat.le_of_lt (Nat.lt_of_not_ge h)
theorem minLERight (a b:Nat) : Nat.min a b ≤ b := by
  by_cases h:a ≤ b
  · exact (show Nat.min a b=a from Nat.min_eq_left h).symm ▸ h
  · exact (show Nat.min a b=b from if_neg h).symm ▸ Nat.le_refl _
theorem leMin {a b k:Nat} (h:k ≤ a) (g:k ≤ b) : k ≤ Nat.min a b := by
  by_cases e:a ≤ b
  · exact (show Nat.min a b=a from Nat.min_eq_left e).symm ▸ h
  · exact (show Nat.min a b=b from if_neg e).symm ▸ g
theorem minSucc (a b:Nat) : Nat.min (a+1) (b+1)=Nat.min a b+1 := by
  by_cases h:a ≤ b
  · exact (show Nat.min (a+1) (b+1)=a+1 from Nat.min_eq_left (Nat.succ_le_succ h)).trans (congrArg Nat.succ (show Nat.min a b=a from Nat.min_eq_left h)).symm
  · have hn:b ≤ a:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    exact (minRight (Nat.succ_le_succ hn)).trans (congrArg Nat.succ (minRight hn)).symm
theorem minDec {n:Nat} (a:Nat) (h:1 ≤ n) : 1+Nat.min a (n-1)=Nat.min (1+a) n := by
  cases n with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n=>rw [Nat.succ_sub_succ,Nat.sub_zero,Nat.one_add,Nat.one_add];exact (minSucc a n).symm
theorem bagCount (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) :
    (bagCF l r).count a=Nat.min (l.count a) (r.count a) := by
  induction l generalizing r with
  | nil=>exact (show Nat.min 0 (r.count a)=0 from Nat.min_eq_left (Nat.zero_le _)).symm
  | cons b l ih=>
    letI := decMemCF b r
    by_cases hb:b∈r
    · rw [consMem c b l r hb,countStep,ih,eraseSingle c,countStep]
      by_cases e:b==a
      · rw [if_pos e];exact minDec _ (lower (listCert c) a r ((eq_of_beq e) ▸ hb))
      · rw [if_neg e]
        exact (Nat.zero_add _).trans ((congrArg (Nat.min (l.count a)) (Nat.sub_zero _)).trans (congrArg (fun n=>Nat.min n (r.count a)) (Nat.zero_add _)).symm)
    · rw [consNotMem c b l r hb,ih,countStep]
      by_cases e:b==a
      · have ha:a∉r:=fun x=>hb ((eq_of_beq e).symm ▸ x)
        rw [(countZero (listCert c) a r).mpr ha,if_pos e]
        exact (minRight (Nat.zero_le _)).trans (minRight (Nat.zero_le _)).symm
      · rw [if_neg e,Nat.zero_add]
theorem bagMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) :
    a∈bagCF l r ↔ a∈l ∧ a∈r := by
  constructor
  · intro h
    have q:=lower (listCert c) a (bagCF l r) h
    rw [bagCount c] at q
    exact ⟨countPositiveMem c a l (Nat.le_trans q (minLELeft _ _)),countPositiveMem c a r (Nat.le_trans q (minLERight _ _))⟩
  · intro h
    apply countPositiveMem c
    rw [bagCount c]
    exact leMin (lower (listCert c) a l h.1) (lower (listCert c) a r h.2)
theorem nodupLeft (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:l.Nodup) : (bagCF l r).Nodup := by
  apply boundNodup (listCert c);intro a;rw [bagCount c]
  exact Nat.le_trans (minLELeft _ _) (nodupBound (listCert c) l h a)
theorem nodupRight (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:r.Nodup) : (bagCF l r).Nodup := by
  apply boundNodup (listCert c);intro a;rw [bagCount c]
  exact Nat.le_trans (minLERight _ _) (nodupBound (listCert c) r h a)
theorem bagSublist (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : (bagCF l r).Sublist l := by
  induction l generalizing r with
  | nil=>exact .slnil
  | cons a l ih=>cases e:r.count a with
    | zero=>rw [bagZero c a l r e];exact .cons a (ih _)
    | succ n=>rw [bagPositive c a l r (e.symm ▸ Nat.succ_le_succ (Nat.zero_le n))];exact .cons_cons a (ih _)
theorem noMemNil {α:Type u} (l:List α) (h:∀ a,a∉l) : l=[] := by cases l with | nil=>rfl | cons a l=>exact False.elim (h a (.head _))
theorem bagDisjoint (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) : bagCF l r=[] ↔ l.Disjoint r := by
  constructor
  · intro e a hl hr;exact (show a∉([]:List α) from fun h=>nomatch h) (e ▸ (bagMem c a l r).mpr ⟨hl,hr⟩)
  · intro h;apply noMemNil;intro a hm;have e:=(bagMem c a l r).mp hm;exact h e.1 e.2
end Peanlib.ListBagInterExact

namespace Peanlib.ListUnionInterExact
open Peanlib.ListBagInterExact Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListBagClean
abbrev Cert:=Peanlib.ListCountErase.Cert
set_option linter.style.haveILetI false

theorem insertOfMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (b:α) (l:List α) (h:b∈l) : l.insert b=l := by
  change (if l.elem b then l else b::l)=l
  rw [if_pos ((elemPositive c b l).mpr (lower (listCert c) b l h))]
theorem insertOfNotMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (b:α) (l:List α) (h:b∉l) : l.insert b=b::l := by
  change (if l.elem b then l else b::l)=b::l
  rw [if_neg (fun h'=>Bool.noConfusion ((elemZero c b l ((countZero (listCert c) b l).mpr h)).symm.trans h'))]
theorem insertMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (l:List α) : a∈l.insert b ↔ a=b∨a∈l := by
  cases memOrNot b l with
  | inl h=>
    rw [insertOfMem c b l h]
    exact ⟨Or.inr,fun h'=>h'.elim (fun e=>e.symm ▸ h) id⟩
  | inr h=>
    rw [insertOfNotMem c b l h]
    constructor
    · intro h';cases h' with | head=>exact Or.inl rfl | tail _ h'=>exact Or.inr h'
    · intro h';cases h' with | inl e=>exact e.symm ▸ List.Mem.head _ | inr e=>exact .tail _ e
theorem unionMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) : a∈l.union r ↔ a∈l∨a∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun e=>nomatch e) id⟩
  | cons b l ih=>
    change a∈(l.union r).insert b ↔ a∈b::l∨a∈r
    constructor
    · intro h;cases (insertMem c a b _).mp h with
      | inl e=>exact Or.inl (e.symm ▸ List.Mem.head _)
      | inr e=>cases ih.mp e with | inl e=>exact Or.inl (.tail _ e) | inr e=>exact Or.inr e
    · intro h;apply (insertMem c a b _).mpr;cases h with
      | inl h=>cases h with | head=>exact Or.inl rfl | tail _ h=>exact Or.inr (ih.mpr (Or.inl h))
      | inr h=>exact Or.inr (ih.mpr (Or.inr h))
theorem memUnionLeft (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈l) : a∈l.union r:=(unionMem c a l r).mpr (Or.inl h)
theorem memUnionRight (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈r) : a∈l.union r:=(unionMem c a l r).mpr (Or.inr h)
theorem forallUnion (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (p:α → Prop) (l r:List α) : (∀ a∈l.union r,p a) ↔ (∀ a∈l,p a)∧∀ a∈r,p a :=
  ⟨fun h=>⟨fun a ha=>h a (memUnionLeft c a l r ha),fun a ha=>h a (memUnionRight c a l r ha)⟩,fun h a ha=>((unionMem c a l r).mp ha).elim (h.1 a) (h.2 a)⟩
theorem subsetUnion (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:∀ a∈l,a∈r) : l.union r=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (l.union r).insert a=r
    rw [insertOfMem c a _ (memUnionRight c a l r (h a (.head _))),ih (fun a ha=>h a (.tail _ ha))]
theorem subRefl {α:Type u} (l:List α) : l.Sublist l := by induction l with | nil=>exact .slnil | cons a l ih=>exact .cons_cons a ih
theorem appendSublist {α:Type u} {l r:List α} (h:l.Sublist r) (s:List α) : (l++s).Sublist (r++s) := by
  induction h with | slnil=>exact subRefl s | cons a h ih=>exact .cons a ih | cons_cons a h ih=>exact .cons_cons a ih
theorem unionShape (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : ∃ t,t.Sublist l∧t++r=l.union r := by
  induction l with
  | nil=>exact ⟨[],.slnil,rfl⟩
  | cons a l ih=>
    obtain ⟨t,ht,e⟩:=ih
    change ∃ t,t.Sublist (a::l)∧t++r=(l.union r).insert a
    cases memOrNot a (l.union r) with
    | inl h=>exact ⟨t,.cons a ht,e.trans (insertOfMem c a _ h).symm⟩
    | inr h=>exact ⟨a::t,.cons_cons a ht,(congrArg (List.cons a) e).trans (insertOfNotMem c a _ h).symm⟩
theorem unionSuffix (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : r.IsSuffix (l.union r) := by obtain ⟨t,_,e⟩:=unionShape c l r;exact ⟨t,e⟩
theorem unionSublist (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) : (l.union r).Sublist (l++r) := by
  obtain ⟨t,ht,e⟩:=unionShape c l r
  exact e ▸ appendSublist ht r

theorem interConsMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈r) : (a::l).inter r=a::l.inter r := by
  change (match r.elem a with | true=>a::l.filter (fun x=>r.elem x) | false=>l.filter (fun x=>r.elem x))=a::l.inter r
  rw [(elemPositive c a r).mpr (lower (listCert c) a r h)];rfl
theorem interConsNot (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∉r) : (a::l).inter r=l.inter r := by
  change (match r.elem a with | true=>a::l.filter (fun x=>r.elem x) | false=>l.filter (fun x=>r.elem x))=l.inter r
  rw [elemZero c a r ((countZero (listCert c) a r).mpr h)];rfl
theorem interConsIf (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l r:List α) :
    (a::l).inter r=@ite (List α) (a∈r) (decMemCF a r) (a::l.inter r) (l.inter r) := by
  letI := decMemCF a r
  by_cases h:a∈r
  · rw [if_pos h];exact interConsMem c a l r h
  · rw [if_neg h];exact interConsNot c a l r h
theorem filterCount {α:Type u} [BEq α] [LawfulBEq α] (p:α → Bool) (a:α) (l:List α) :
    (l.filter p).count a=if p a then l.count a else 0 := by
  induction l with
  | nil=>cases p a <;> rfl
  | cons b l ih=>
    by_cases e:b==a
    · have eq:=eq_of_beq e
      subst b
      cases z:p a with
      | false=>
        rw [List.filter,z]
        change (l.filter p).count a=0
        exact ih.trans (if_neg (fun h=>Bool.noConfusion (z.symm.trans h)))
      | true=>
        rw [List.filter,z]
        change (a::l.filter p).count a=(a::l).count a
        rw [countStep,countStep]
        exact congrArg (Nat.add (if a==a then 1 else 0)) (ih.trans (if_pos z))
    · cases h:p b with
      | false=>rw [List.filter,h,countStep,if_neg e,Nat.zero_add];exact ih
      | true=>
        rw [List.filter,h,countStep,countStep,if_neg e]
        simp only [Nat.zero_add]
        exact ih
theorem interMem (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) : a∈l.inter r ↔ a∈l ∧ a∈r := by
  have eq:(l.inter r).count a=(if r.elem a then l.count a else 0):=filterCount (fun x=>r.elem x) a l
  constructor
  · intro h
    have q:=lower (listCert c) a (l.inter r) h
    cases e:r.elem a with
    | false=>exact False.elim (Nat.not_succ_le_zero _ ((eq.trans (if_neg (fun he=>Bool.noConfusion (e.symm.trans he)))) ▸ q))
    | true=>exact ⟨countPositiveMem c a l ((eq.trans (if_pos e)) ▸ q),(elemIff a r).mp e⟩
  · intro ⟨hl,hr⟩
    apply countPositiveMem c
    exact (eq.trans (if_pos ((elemPositive c a r).mpr (lower (listCert c) a r hr)))).symm ▸ lower (listCert c) a l hl
theorem interNilRight (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) : l.inter []=[] :=
  noMemNil _ (fun a h=>nomatch ((interMem c a l []).mp h).2)
theorem interSubsetL (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈l.inter r) : a∈l := ((interMem c a l r).mp h).1
theorem interSubsetR (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (h:a∈l.inter r) : a∈r := ((interMem c a l r).mp h).2
theorem interBoth (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (a:α) (l r:List α) (hl:a∈l) (hr:a∈r) : a∈l.inter r := (interMem c a l r).mpr ⟨hl,hr⟩
theorem interDisjoint (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) : l.inter r=[] ↔ l.Disjoint r := by
  constructor
  · intro e a hl hr;exact (show a∉([]:List α) from fun h=>nomatch h) (e ▸ interBoth c a l r hl hr)
  · intro h;apply noMemNil;intro a hm;have e:=(interMem c a l r).mp hm;exact h e.1 e.2
theorem subsetInter (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l r:List α) (h:∀ a∈l,a∈r) : l.inter r=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>rw [interConsMem c a l r (h a (.head _)),ih (fun a ha=>h a (.tail _ ha))]
theorem sublistMem {α:Type u} {l r:List α} (h:l.Sublist r) {a:α} (hm:a∈l) : a∈r := by
  induction h with
  | slnil=>exact False.elim (nomatch hm)
  | cons a h ih=>exact .tail _ (ih hm)
  | cons_cons a h ih=>cases hm with | head=>exact .head _ | tail _ h=>exact .tail _ (ih h)
theorem sublistInterL (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] (l:List α) {r s:List α} (h:r.Sublist s) : (l.inter r).Sublist (l.inter s) := by
  induction l with
  | nil=>exact .slnil
  | cons a l ih=>
    cases memOrNot a r with
    | inl hr=>rw [interConsMem c a l r hr,interConsMem c a l s (sublistMem h hr)];exact .cons_cons _ ih
    | inr hr=>
      rw [interConsNot c a l r hr]
      cases memOrNot a s with
      | inl hs=>rw [interConsMem c a l s hs];exact .cons _ ih
      | inr hs=>rw [interConsNot c a l s hs];exact ih
theorem sublistInterR (c:Cert) {α:Type u} [BEq α] [LawfulBEq α] {l r:List α} (s:List α) (h:l.Sublist r) : (l.inter s).Sublist (r.inter s) := by
  induction h with
  | slnil=>exact .slnil
  | cons a h ih=>cases memOrNot a s with
    | inl hs=>rw [interConsMem c a _ s hs];exact .cons _ ih
    | inr hs=>rw [interConsNot c a _ s hs];exact ih
  | cons_cons a h ih=>cases memOrNot a s with
    | inl hs=>rw [interConsMem c a _ s hs,interConsMem c a _ s hs];exact .cons_cons _ ih
    | inr hs=>rw [interConsNot c a _ s hs,interConsNot c a _ s hs];exact ih
theorem bagInterNilIff (c:Cert) {α:Type u} [DecidableEq α] (l r:List α) : bagCF l r=[] ↔ l.inter r=[] := (bagDisjoint c l r).trans (interDisjoint c l r).symm
end Peanlib.ListUnionInterExact

namespace Peanlib.ListSubpermCount
open Peanlib.ListCountErase
open Peanlib.ListNodupCount
open Peanlib.ListDedupCount
open Peanlib.FinTableBase
set_option linter.style.haveILetI false
theorem permRefl {α:Type u} (l:List α) : l.Perm l := by induction l with | nil=>exact List.Perm.nil | cons b l ih=>exact List.Perm.cons b ih
theorem permSymm {α:Type u} {l1 l2:List α} (h:l1.Perm l2) : l2.Perm l1 := by
  induction h with
  | nil=>exact List.Perm.nil
  | cons x h ih=>exact List.Perm.cons x ih
  | swap x y l=>exact List.Perm.swap y x l
  | trans _ _ ih1 ih2=>exact List.Perm.trans ih2 ih1
theorem erasePerm {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) (h:a∈l) :
    (a::l.erase a).Perm l := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons b l ih =>
    by_cases e:b==a
    · have he:b=a:=eq_of_beq e
      change (a::(match b==a with | true=>l | false=>b::l.erase a)).Perm (b::l)
      rw [e,he]
    · have hm:a∈l := by cases h with
        | head=>exact False.elim (e (beq_self_eq_true _))
        | tail _ hh=>exact hh
      change (a::(match b==a with | true=>l | false=>b::l.erase a)).Perm (b::l)
      have hf:(b==a)=false:=by cases hh:b==a; rfl; exact False.elim (e hh)
      rw [hf]
      exact List.Perm.trans (List.Perm.swap b a _) (List.Perm.cons b (ih hm))
theorem cancelStep (k n m:Nat) (h:k+n ≤ k+m) : n ≤ m := by
  obtain ⟨d,hd⟩:=Nat.le.dest h
  have e:k+(n+d)=k+m := (Nat.add_assoc _ _ _).symm.trans hd
  exact Nat.le.intro ((undo k (n+d)).symm.trans ((congrArg (fun z=>z-k) e).trans (undo k m)))
theorem countSubpermConverse (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (l1 l2:List α) (h:∀ a,l1.count a ≤ l2.count a) :
    l1.Subperm l2 := by
  induction l2 generalizing l1 with
  | nil =>
    cases l1 with
    | nil=>exact ⟨[],List.Perm.nil,List.Sublist.slnil⟩
    | cons b l1 =>
      have hb:=h b
      rw [countStep,if_pos (beq_self_eq_true b)] at hb
      exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) hb))
  | cons b l2 ih =>
    cases memOrNot b l1 with
    | inl hm =>
      have hl:∀ a,(l1.erase b).count a ≤ l2.count a := by
        intro a
        have ha:=h a
        rw [countStep] at ha
        rw [eraseSingle c]
        by_cases hb:b==a
        · have h' : l1.count a-1 ≤ l2.count a := by
            rw [if_pos hb] at ha
            have hu:(l1.count a-1)+1 ≤ l1.count a := by
              have eq : b=a:=eq_of_beq hb
              have hp:=lower (listCert c) a l1 (eq ▸ hm)
              obtain ⟨z,hz⟩:=Nat.le.dest hp
              have e : l1.count a=z+1 := hz.symm.trans (Nat.add_comm 1 z)
              rw [e]
              exact Nat.le_refl _
            exact cancelStep 1 _ _ (Nat.le_trans ((Nat.add_comm _ _) ▸ hu) ha)
          rw [if_pos hb]; exact h'
        · rw [if_neg hb,Nat.zero_add] at ha; rw [if_neg hb,Nat.sub_zero]; exact ha
      obtain ⟨m,hp,hs⟩:=ih (l1.erase b) hl
      exact ⟨b::m,List.Perm.trans (List.Perm.cons b hp) (erasePerm l1 b hm),List.Sublist.cons_cons b hs⟩
    | inr hm =>
      have hl:∀ a,l1.count a ≤ l2.count a := by
        intro a
        by_cases hb:b==a
        · have e:b=a:=eq_of_beq hb
          have hn:a∉l1 := fun hh=>hm (e.symm ▸ hh)
          rw [(countZero (listCert c) a l1).mpr hn];exact Nat.zero_le _
        · have ha:=h a;rw [countStep,if_neg hb,Nat.zero_add] at ha; exact ha
      obtain ⟨m,hp,hs⟩:=ih l1 hl
      exact ⟨m,hp,List.Sublist.cons b hs⟩
theorem subpermIff (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l1 l2:List α) :
    l1.Subperm l2 ↔ ∀ a,l1.count a ≤ l2.count a := ⟨fun h a=>countSubperm a h,countSubpermConverse c l1 l2⟩
theorem permConverse (c:Peanlib.ListCountErase.Cert) {α:Type u} [BEq α] [LawfulBEq α] (l1 l2:List α) (h:∀ a,l1.count a=l2.count a) :
    l1.Perm l2 := by
  induction l2 generalizing l1 with
  | nil =>
    cases l1 with
    | nil=>exact List.Perm.nil
    | cons b l1 =>
      have hb:=h b;rw [countStep,if_pos (beq_self_eq_true b)] at hb
      exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_of_eq hb)))
  | cons b l2 ih =>
    have hm:b∈l1 := by
      cases memOrNot b l1 with
      | inl hm=>exact hm
      | inr hn=>
        have hb:=h b;rw [countStep,if_pos (beq_self_eq_true b),(countZero (listCert c) b l1).mpr hn] at hb
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_of_eq hb.symm)))
    have hl:∀ a,(l1.erase b).count a=l2.count a := by
      intro a
      have he:=h a
      rw [countStep] at he
      rw [eraseSingle c,he]
      exact undo _ _
    exact List.Perm.trans (permSymm (erasePerm l1 b hm)) (List.Perm.cons b (ih _ hl))
end Peanlib.ListSubpermCount

namespace Peanlib.ListSubpermCount
open Peanlib.ListCountErase
open Peanlib.ListNodupCount
theorem countReplicate {α:Type u} [BEq α] (a b:α) (n:Nat) :
    (List.replicate n b).count a=if b==a then n else 0 := by
  induction n with
  | zero=>cases h:b==a <;> rfl
  | succ n ih=>
    change (b::List.replicate n b).count a=_
    rw [countStep,ih]
    by_cases h:b==a
    · rw [if_pos h,if_pos h,if_pos h];exact Nat.one_add _
    · rw [if_neg h,if_neg h,if_neg h]
theorem countAppend {α:Type u} [BEq α] (a:α) (l1 l2:List α) :
    (l1++l2).count a=l1.count a+l2.count a := by
  induction l1 with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l1 ih=>
    change (b::(l1++l2)).count a=(b::l1).count a+l2.count a
    rw [countStep,ih,countStep]
    exact (Nat.add_assoc _ _ _).symm
theorem pairCounts {α:Type u} [BEq α] (x a b:α) (m n:Nat) :
    (List.replicate m a++List.replicate n b).count x=(if a==x then m else 0)+(if b==x then n else 0) :=
  (countAppend x _ _).trans ((congrArg (fun z=>z+(List.replicate n b).count x) (countReplicate x a m)).trans (congrArg (Nat.add _) (countReplicate x b n)))
theorem pairCountA {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (m n:Nat) (h:a≠b) :
    (List.replicate m a++List.replicate n b).count a=m := by
  rw [pairCounts,if_pos (beq_self_eq_true a),if_neg (fun he=>h (eq_of_beq he).symm),Nat.add_zero]
theorem pairCountB {α:Type u} [BEq α] [LawfulBEq α] (a b:α) (m n:Nat) (h:a≠b) :
    (List.replicate m a++List.replicate n b).count b=n := by
  rw [pairCounts,if_pos (beq_self_eq_true b),if_neg (fun he=>h (eq_of_beq he)),Nat.zero_add]
theorem pairCountNo {α:Type u} [BEq α] [LawfulBEq α] (x a b:α) (m n:Nat) (ha:x≠a) (hb:x≠b) :
    (List.replicate m a++List.replicate n b).count x=0 := by
  rw [pairCounts,if_neg (fun he=>ha (eq_of_beq he).symm),if_neg (fun he=>hb (eq_of_beq he).symm)]
theorem permReplicatePair (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l:List α) (a b:α) (m n:Nat) (h:a≠b) :
    l.Perm (List.replicate m a++List.replicate n b)  ↔  l.count a=m ∧ l.count b=n ∧ l⊆[a,b] := by
  constructor
  · intro hp
    refine ⟨(countPerm a hp).trans (pairCountA a b m n h),(countPerm b hp).trans (pairCountB a b m n h),?_⟩
    intro x hx
    by_cases ha:x=a
    · exact ha.symm ▸ List.Mem.head _
    · by_cases hb:x=b
      · exact hb.symm ▸ List.Mem.tail a (List.Mem.head _)
      · exact False.elim ((countZero (listCert c) x l).mp ((countPerm x hp).trans (pairCountNo x a b m n ha hb)) hx)
  · intro hh
    apply permConverse c
    intro x
    by_cases ha:x=a
    · exact ha.symm ▸ hh.1.trans (pairCountA a b m n h).symm
    · by_cases hb:x=b
      · exact hb.symm ▸ hh.2.1.trans (pairCountB a b m n h).symm
      · have hn:x∉l := by
          intro hx
          have hw:=hh.2.2 hx
          cases hw with
          | head=>exact ha rfl
          | tail _ hw' =>
            cases hw' with
            | head=>exact hb rfl
            | tail _ hw''=>exact nomatch hw''
        exact ((countZero (listCert c) x l).mpr hn).trans (pairCountNo x a b m n ha hb).symm
end Peanlib.ListSubpermCount


namespace Peanlib.ScopeListSum
universe u
set_option linter.style.haveILetI false
open Peanlib.ListBagInterExact Peanlib.ListBagClean Peanlib.ListCountErase
open Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListUnionInterExact
abbrev LatticeCert := Peanlib.ListCountErase.Cert
theorem permLatticeBagRightPA {α:Type u} [DecidableEq α] (c:LatticeCert) (t:List α) {l r:List α} (h:l.Perm r) :
    (bagCF l t).Perm (bagCF r t) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [bagCount c,bagCount c,countPerm a h]
theorem permLatticeErasePA {α:Type u} [DecidableEq α] (c:LatticeCert) (a:α) {l r:List α} (h:l.Perm r) :
    (l.erase a).Perm (r.erase a) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro b
  rw [eraseSingle c,eraseSingle c,countPerm b h]
theorem permLatticeBagLeftPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l:List α) {t r:List α} (h:t.Perm r) :
    bagCF l t=bagCF l r := by
  induction l generalizing t r with
  | nil=>rfl
  | cons a l ih=>
    letI := decMemCF a t
    by_cases ht:a∈t
    · have hr:a∈r:=countPositiveMem c a r ((countPerm a h) ▸ lower (listCert c) a t ht)
      rw [consMem c a l t ht,consMem c a l r hr]
      exact congrArg (List.cons a) (ih (permLatticeErasePA c a h))
    · have hr:a∉r:=(countZero (listCert c) a r).mp ((countPerm a h).symm.trans ((countZero (listCert c) a t).mpr ht))
      rw [consNotMem c a l t ht,consNotMem c a l r hr]
      exact ih h
theorem permLatticeBagSymmPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l r:List α) :
    (bagCF l r).Perm (bagCF r l) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [bagCount c,bagCount c]
  exact Nat.le_antisymm (leMin (minLERight _ _) (minLELeft _ _)) (leMin (minLERight _ _) (minLELeft _ _))
theorem permLatticeMemAppendCF {α:Type u} (a:α) (l r:List α) : a∈l++r ↔ a∈l ∨ a∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun h=>nomatch h) id⟩
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>exact (ih.mp h).elim (fun h=>Or.inl (List.Mem.tail b h)) Or.inr
    · intro h
      cases h with
      | inl h=>
        cases h with
        | head=>exact List.Mem.head _
        | tail _ h=>exact List.Mem.tail _ (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail _ (ih.mpr (Or.inr h))
theorem permLatticeInterCountPA {α:Type u} [DecidableEq α] (c:LatticeCert) (a:α) (l r:List α) :
    (l.inter r).count a = @ite Nat (a∈r) (decMemCF a r) (l.count a) 0 := by
  change (l.filter (fun x=>r.elem x)).count a=_
  rw [filterCount]
  letI := decMemCF a r
  by_cases h:a∈r
  · have e:r.elem a=true:=(elemIff a r).mpr h
    rw [if_pos h,if_pos e]
  · have e:¬r.elem a=true:=fun e=>h ((elemIff a r).mp e)
    rw [if_neg h,if_neg e]
theorem permLatticeInterAppendPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l t r:List α) (h:t.Disjoint r) :
    (l.inter (t++r)).Perm (l.inter t++l.inter r) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [Peanlib.ListSubpermCount.countAppend,permLatticeInterCountPA c,permLatticeInterCountPA c,permLatticeInterCountPA c]
  letI := decMemCF a t
  letI := decMemCF a r
  letI := decMemCF a (t++r)
  by_cases ht:a∈t
  · have hr:a∉r:=h ht
    rw [if_pos ((permLatticeMemAppendCF a t r).mpr (Or.inl ht)),if_pos ht,if_neg hr,Nat.add_zero]
  · by_cases hr:a∈r
    · rw [if_pos ((permLatticeMemAppendCF a t r).mpr (Or.inr hr)),if_neg ht,if_pos hr,Nat.zero_add]
    · rw [if_neg (fun hm=>(permLatticeMemAppendCF a t r).mp hm |>.elim ht hr),if_neg ht,if_neg hr]
theorem permLatticeSublistInterPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l r s:List α) (h:l.Perm r) (hn:r.Nodup) (hs:s.Sublist l) :
    s.Perm (r.inter s) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [permLatticeInterCountPA c]
  letI := decMemCF a s
  by_cases ha:a∈s
  · rw [if_pos ha]
    have hlow:1 ≤ s.count a:=lower (listCert c) a s ha
    have hle:s.count a ≤ r.count a:=Nat.le_trans (countSublist a hs) (Nat.le_of_eq (countPerm a h))
    have hup:r.count a ≤ 1:=nodupBound (listCert c) r hn a
    exact Nat.le_antisymm hle (Nat.le_trans hup hlow)
  · rw [if_neg ha]
    exact (countZero (listCert c) a s).mpr ha
theorem permLatticeDropSubCF {α:Type u} (n:Nat) (l:List α) : (l.drop n).Sublist l := by
  induction n generalizing l with
  | zero=>exact subRefl l
  | succ n ih=>cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>exact List.Sublist.cons a (ih l)
theorem permLatticeDropSliceSubCF {α:Type u} (n m:Nat) (l:List α) : (List.dropSlice n m l).Sublist l := by
  induction n generalizing l with
  | zero=>cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>exact permLatticeDropSubCF m (a::l)
  | succ n ih=>
    cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>exact List.Sublist.cons_cons a (ih l)
end Peanlib.ScopeListSum

universe u

namespace Peanlib.ScopeListSum
theorem scopeExact_perm_lattice_661aea5ddf392aea : ∀ {α:Type u} [DecidableEq α] {l r:List α} (t:List α),l.Perm r → (Peanlib.ListBagClean.bagCF l t).Perm (Peanlib.ListBagClean.bagCF r t) := by
  intro α inst l r t h
  have cert : LatticeCert := Replay.exportedNegative
  exact permLatticeBagRightPA cert t h

theorem scopeExact_perm_lattice_becb2363fa6c94f9 : ∀ {α:Type u} [DecidableEq α] (l:List α) {t r:List α},t.Perm r → Peanlib.ListBagClean.bagCF l t=Peanlib.ListBagClean.bagCF l r := by
  intro α inst l t r h
  have cert : LatticeCert := Replay.exportedNegative
  exact permLatticeBagLeftPA cert l h

theorem scopeExact_perm_lattice_c360c97d9d7c0578 : ∀ {α:Type u} [DecidableEq α] {l r t w:List α},l.Perm r → t.Perm w → (Peanlib.ListBagClean.bagCF l t).Perm (Peanlib.ListBagClean.bagCF r w) := by
  intro α inst l r t w h g
  have cert : LatticeCert := Replay.exportedNegative
  exact (permLatticeBagRightPA cert t h).trans (permLatticeBagLeftPA cert r g ▸ List.Perm.refl (Peanlib.ListBagClean.bagCF r t))

theorem scopeExact_perm_lattice_6a14535613a32ded : ∀ {α:Type u} [DecidableEq α] (l r:List α),(Peanlib.ListBagClean.bagCF l r).Perm (Peanlib.ListBagClean.bagCF r l) := by
  intro α inst l r
  have cert : LatticeCert := Replay.exportedNegative
  exact permLatticeBagSymmPA cert l r

theorem scopeExact_perm_lattice_b8690232db7f42a7 : ∀ {α:Type u} [DecidableEq α] {l t r:List α},t.Disjoint r → (l.inter (t++r)).Perm (l.inter t++l.inter r) := by
  intro α inst l t r h
  have cert : LatticeCert := Replay.exportedNegative
  exact permLatticeInterAppendPA cert l t r h

theorem scopeExact_perm_lattice_3d95d51ec12a5839 : ∀ {α:Type u} [DecidableEq α] {l r:List α} (n:Nat),l.Perm r → r.Nodup → (l.take n).Perm (r.inter (l.take n)) := by
  intro α inst l r n h g
  have cert : LatticeCert := Replay.exportedNegative
  exact permLatticeSublistInterPA cert l r (l.take n) h g (List.take_sublist n l)

theorem scopeExact_perm_lattice_c04e1ca3241ef2e8 : ∀ {α:Type u} [DecidableEq α] {l r:List α} (n:Nat),l.Perm r → r.Nodup → (l.drop n).Perm (r.inter (l.drop n)) := by
  intro α inst l r n h g
  have cert : LatticeCert := Replay.exportedNegative
  exact permLatticeSublistInterPA cert l r (l.drop n) h g (permLatticeDropSubCF n l)

theorem scopeExact_perm_lattice_053a6d9ae1f9b79d : ∀ {α:Type u} [DecidableEq α] {l r:List α} (n m:Nat),l.Perm r → r.Nodup → (List.dropSlice n m l).Perm (r.inter (List.dropSlice n m l)) := by
  intro α inst l r n m h g
  have cert : LatticeCert := Replay.exportedNegative
  exact permLatticeSublistInterPA cert l r (List.dropSlice n m l) h g (permLatticeDropSliceSubCF n m l)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_661aea5ddf392aea
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_becb2363fa6c94f9
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_c360c97d9d7c0578
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_6a14535613a32ded
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_b8690232db7f42a7
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_3d95d51ec12a5839
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_c04e1ca3241ef2e8
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_053a6d9ae1f9b79d

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.bagInter_right
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_661aea5ddf392aea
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_661aea5ddf392aea

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.bagInter_left
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_becb2363fa6c94f9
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_becb2363fa6c94f9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.bagInter
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_c360c97d9d7c0578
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_c360c97d9d7c0578

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.bagInter_symm
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_6a14535613a32ded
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_6a14535613a32ded

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.inter_append
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_b8690232db7f42a7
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_b8690232db7f42a7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.take_inter
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_3d95d51ec12a5839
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_3d95d51ec12a5839

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.drop_inter
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_c04e1ca3241ef2e8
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_c04e1ca3241ef2e8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.dropSlice_inter
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_lattice_053a6d9ae1f9b79d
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
#print axioms Peanlib.ScopeListSum.scopeExact_perm_lattice_053a6d9ae1f9b79d
