import FinTableBase
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.Fin.Embedding
namespace Peanlib.FinTable
open Peanlib.FinTableBase

abbrev MapsInto (a b n m : Nat) := ∀ i x : Nat, NLt i n → Cell a b i x → NLt x m
abbrev Inj (a b n : Nat) := ∀ i j x : Nat, NLt i n → NLt j n → Cell a b i x → Cell a b j x → i=j
abbrev Surj (a b n m : Nat) := ∀ x : Nat, NLt x m → NEx fun i => NPair (NLt i n) (Cell a b i x)
abbrev Missing (a b n y : Nat) := ¬ NEx fun i => NPair (NLt i n) (Cell a b i y)

abbrev InjectionLaw := ∀ m n a b : Nat, MapsInto a b n m → Inj a b n → NLe n m
abbrev MissingLaw := ∀ a b n m y : Nat, MapsInto a b n m → Inj a b n → NLt y m → Missing a b n y → NLt n m
abbrev SurjectionLaw := ∀ a b n m : Nat, Surj a b n m → NLe m n
abbrev FiniteCert := NPair AppendLaw (NPair InjectionLaw (NPair MissingLaw SurjectionLaw))

theorem appendLaw (cert : FiniteCert) : AppendLaw :=
  fun a b n y no => cert (fun ap _ => ap a b n y no)

theorem injectionLaw (cert : FiniteCert) : InjectionLaw :=
  fun m n a b hm hi no => cert (fun _ rest => rest (fun law _ => law m n a b hm hi no))

theorem missingLaw (cert : FiniteCert) : MissingLaw :=
  fun a b n m y hm hi hy hno no => cert (fun _ rest => rest (fun _ laws => laws (fun law _ => law a b n m y hm hi hy hno no)))

theorem surjectionLaw (cert : FiniteCert) : SurjectionLaw :=
  fun a b n m hs no => cert (fun _ rest => rest (fun _ laws => laws (fun _ law => law a b n m hs no)))

def extend {n m : Nat} (f : Fin n → Fin m) (i : Nat) : Nat :=
  if h : i<n then (f ⟨i,h⟩).val else 0

theorem tableEntry {m n a b : Nat} (f : Fin n → Fin m) (t : Table a b n (extend f)) (i : Nat) (hi : i<n) :
    Cell a b i (f ⟨i,hi⟩).val := by
  have h := t i ((nLtIff i n).mpr hi)
  have e : extend f i=(f ⟨i,hi⟩).val := dif_pos hi
  exact Eq.mp (congrArg (Cell a b i) e) h

theorem mapCode {m n a b : Nat} (f : Fin n → Fin m) (t : Table a b n (extend f)) : MapsInto a b n m := by
  intro i x hi hx
  have h := (nLtIff i n).mp hi
  have e := cellUnique hx (tableEntry f t i h)
  exact (nLtIff x m).mpr (Eq.mpr (congrArg (fun z : Nat => z<m) e) (f ⟨i,h⟩).isLt)

theorem injCode {m n a b : Nat} (f : Fin n → Fin m) (t : Table a b n (extend f)) (hf : Function.Injective f) : Inj a b n := by
  intro i j x hi hj hx hy
  have hi' := (nLtIff i n).mp hi
  have hj' := (nLtIff j n).mp hj
  have e1 := cellUnique hx (tableEntry f t i hi')
  have e2 := cellUnique hy (tableEntry f t j hj')
  exact congrArg Fin.val (hf (Fin.ext (e1.symm.trans e2)))

theorem surjCode {m n a b : Nat} (f : Fin n → Fin m) (t : Table a b n (extend f)) (hf : Function.Surjective f) : Surj a b n m := by
  intro x hx no
  obtain ⟨i,e⟩ := hf ⟨x,(nLtIff x m).mp hx⟩
  apply no i.val
  intro k
  exact k ((nLtIff i.val n).mpr i.isLt) (Eq.mp (congrArg (Cell a b i.val) (congrArg Fin.val e)) (tableEntry f t i.val i.isLt))

theorem missingCode {m n a b : Nat} (f : Fin n → Fin m) (t : Table a b n (extend f)) (y : Fin m)
    (hf : ¬ ∃ i : Fin n, f i=y) : Missing a b n y.val := by
  intro h
  apply h
  intro i k
  apply k
  intro hi hx
  have hi' := (nLtIff i n).mp hi
  exact hf ⟨⟨i,hi'⟩,Fin.ext (cellUnique (tableEntry f t i hi') hx)⟩

theorem leOfInjective (cert : FiniteCert) {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) : m≤n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLeIff m n).mp (injectionLaw cert n m a b (mapCode f t) (injCode f t hf)))

theorem ltOfInjectiveMissing (cert : FiniteCert) {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f)
    (y : Fin n) (hy : ¬ ∃ i : Fin m, f i=y) : m<n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLtIff m n).mp (missingLaw cert a b m n y.val (mapCode f t) (injCode f t hf)
    ((nLtIff y.val n).mpr y.isLt) (missingCode f t y hy)))

theorem leOfSurjective (cert : FiniteCert) {m n : Nat} (f : Fin m → Fin n) (hf : Function.Surjective f) : n≤m := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLeIff n m).mp (surjectionLaw cert a b m n (surjCode f t hf)))

theorem leOfEmbedding (cert : FiniteCert) {m n : Nat} (f : Function.Embedding (Fin m) (Fin n)) : m≤n :=
  leOfInjective cert f.toFun f.inj'

theorem nonemptyEmbeddingIff (cert : FiniteCert) {n m : Nat} : Nonempty (Function.Embedding (Fin n) (Fin m)) ↔ n≤m := by
  constructor
  · intro h; obtain ⟨f⟩ := h; exact leOfEmbedding cert f
  · intro h
    exact ⟨⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩,fun i j e => Fin.ext (congrArg (@Fin.val m) e)⟩⟩
end Peanlib.FinTable
#print axioms Peanlib.FinTable.appendLaw
#print axioms Peanlib.FinTable.injectionLaw
#print axioms Peanlib.FinTable.missingLaw
#print axioms Peanlib.FinTable.surjectionLaw
#print axioms Peanlib.FinTable.tableEntry
#print axioms Peanlib.FinTable.mapCode
#print axioms Peanlib.FinTable.injCode
#print axioms Peanlib.FinTable.surjCode
#print axioms Peanlib.FinTable.missingCode
#print axioms Peanlib.FinTable.leOfInjective
#print axioms Peanlib.FinTable.ltOfInjectiveMissing
#print axioms Peanlib.FinTable.leOfSurjective
#print axioms Peanlib.FinTable.leOfEmbedding
#print axioms Peanlib.FinTable.nonemptyEmbeddingIff
