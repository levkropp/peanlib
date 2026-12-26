import Lean.Util.CollectAxioms
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Pigeonhole
import Replay
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.deprecated false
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

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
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
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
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
  if h : i<n then (f ⟨i,h⟩).val else 0

theorem tableEntry {m n a b : Nat} (f : Fin n  →  Fin m) (t : Table a b n (extend f)) (i : Nat) (hi : i<n) :
    Cell a b i (f ⟨i,hi⟩).val := by
  have h := t i ((nLtIff i n).mpr hi)
  have e : extend f i=(f ⟨i,hi⟩).val := dif_pos hi
  exact Eq.mp (congrArg (Cell a b i) e) h

theorem mapCode {m n a b : Nat} (f : Fin n  →  Fin m) (t : Table a b n (extend f)) : MapsInto a b n m := by
  intro i x hi hx
  have h := (nLtIff i n).mp hi
  have e := cellUnique hx (tableEntry f t i h)
  exact (nLtIff x m).mpr (Eq.mpr (congrArg (fun z : Nat => z<m) e) (f ⟨i,h⟩).isLt)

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

theorem leOfInjective (cert : FiniteCert) {m n : Nat} (f : Fin m  →  Fin n) (hf : Function.Injective f) : m≤n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLeIff m n).mp (injectionLaw cert n m a b (mapCode f t) (injCode f t hf)))

theorem ltOfInjectiveMissing (cert : FiniteCert) {m n : Nat} (f : Fin m  →  Fin n) (hf : Function.Injective f)
    (y : Fin n) (hy : ¬ ∃ i : Fin m, f i=y) : m<n := by
  apply Decidable.byContradiction
  intro no
  apply tableExists (appendLaw cert) (extend f) m
  intro a ta
  apply ta
  intro b t
  exact no ((nLtIff m n).mp (missingLaw cert a b m n y.val (mapCode f t) (injCode f t hf)
    ((nLtIff y.val n).mpr y.isLt) (missingCode f t y hy)))

theorem leOfSurjective (cert : FiniteCert) {m n : Nat} (f : Fin m  →  Fin n) (hf : Function.Surjective f) : n≤m := by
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

namespace Peanlib.FinEnumExact
open FinEnum Peanlib.FinTable
universe u v
theorem finInjEqPA (c:FiniteCert) {m n:Nat} (f:Fin m → Fin n) (g:Fin n → Fin m)
    (hf:Function.Injective f) (hg:Function.Injective g) : m=n :=
  Nat.le_antisymm (leOfInjective c f hf) (leOfInjective c g hg)
theorem finEquivEqPA (c:FiniteCert) {m n:Nat} (e:Fin m≃Fin n) : m=n :=
  finInjEqPA c e.toFun e.invFun (fun {i j} h=>(e.left_inv i).symm.trans ((congrArg e.invFun h).trans (e.left_inv j))) (fun {i j} h=>(e.right_inv i).symm.trans ((congrArg e.toFun h).trans (e.right_inv j)))
theorem cardUniquePA (c:FiniteCert) {α:Type u} (e1 e2:FinEnum α) : e1.card=e2.card :=
  finInjEqPA c (fun i=>e2.equiv.toFun (e1.equiv.invFun i)) (fun i=>e1.equiv.toFun (e2.equiv.invFun i))
    (fun {i j} h=>by
      have eq: e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun i))=e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun j)):=congrArg e2.equiv.invFun h
      rw [e2.equiv.left_inv,e2.equiv.left_inv] at eq
      exact (e1.equiv.right_inv i).symm.trans ((congrArg e1.equiv.toFun eq).trans (e1.equiv.right_inv j)))
    (fun {i j} h=>by
      have eq: e1.equiv.invFun (e1.equiv.toFun (e2.equiv.invFun i))=e1.equiv.invFun (e1.equiv.toFun (e2.equiv.invFun j)):=congrArg e1.equiv.invFun h
      rw [e1.equiv.left_inv,e1.equiv.left_inv] at eq
      exact (e2.equiv.right_inv i).symm.trans ((congrArg e2.equiv.toFun eq).trans (e2.equiv.right_inv j)))
theorem cardFinPA (c:FiniteCert) (n:Nat) (e:FinEnum (Fin n)) : e.card=n :=
  finEquivEqPA c e.equiv.symm
theorem cardULiftPA (c:FiniteCert) {α:Type u} [e1:FinEnum (ULift.{v} α)] [e2:FinEnum α] : e1.card=e2.card := by
  let f:Fin e1.card → Fin e2.card := fun i=>e2.equiv.toFun (e1.equiv.invFun i).down
  let g:Fin e2.card → Fin e1.card := fun i=>e1.equiv.toFun (ULift.up (e2.equiv.invFun i))
  have hf:Function.Injective f:=by
    intro i j h
    have eq:=congrArg e2.equiv.invFun h
    change e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun i).down)=e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun j).down) at eq
    rw [e2.equiv.left_inv,e2.equiv.left_inv] at eq
    have e:=congrArg (fun x:α=>e1.equiv.toFun (ULift.up x)) eq
    exact (e1.equiv.right_inv i).symm.trans (e.trans (e1.equiv.right_inv j))
  have hg:Function.Injective g:=by
    intro i j h
    have eq:=congrArg e1.equiv.invFun h
    change e1.equiv.invFun (e1.equiv.toFun (ULift.up (e2.equiv.invFun i)))=e1.equiv.invFun (e1.equiv.toFun (ULift.up (e2.equiv.invFun j))) at eq
    rw [e1.equiv.left_inv,e1.equiv.left_inv] at eq
    have e:=congrArg (fun x:ULift.{v} α=>e2.equiv.toFun x.down) eq
    exact (e2.equiv.right_inv i).symm.trans (e.trans (e2.equiv.right_inv j))
  exact finInjEqPA c f g hf hg
theorem cardZeroIffPA (c:FiniteCert) {α:Type u} [e:FinEnum α] : e.card=0↔IsEmpty α := by
  refine ⟨?_,?_⟩
  · intro h
    exact ⟨fun x=>Nat.not_lt_zero _ (Eq.mp (congrArg (fun k=>(e.equiv.toFun x).val<k) h) (e.equiv.toFun x).isLt)⟩
  · intro h
    let f:Fin e.card → Fin 0:=fun i=>False.elim (h.false (e.equiv.invFun i))
    exact Nat.eq_zero_of_le_zero (leOfInjective c f (fun {i}=>False.elim (h.false (e.equiv.invFun i))))
theorem cardPosIffPA (c:FiniteCert) {α:Type u} [e:FinEnum α] : 0<e.card↔Nonempty α := by
  refine ⟨fun h=>⟨e.equiv.invFun ⟨0,h⟩⟩,?_⟩
  intro h
  obtain ⟨x⟩:=h
  let f:Fin 1 → Fin e.card:=fun _=>e.equiv.toFun x
  have hf:Function.Injective f:=by
    intro i j _
    exact Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)).symm)
  exact leOfInjective c f hf
theorem cardOnePA (c:FiniteCert) (α:Type u) [e:FinEnum α] [uq:Unique α] : e.card=1 := by
  let f:Fin e.card → Fin 1:=fun _=>⟨0,Nat.one_pos⟩
  have hf:Function.Injective f:=by
    intro i j _
    have h: e.equiv.invFun i=e.equiv.invFun j := (uq.uniq _).trans (uq.uniq _).symm
    exact (e.equiv.right_inv i).symm.trans ((congrArg e.equiv.toFun h).trans (e.equiv.right_inv j))
  exact Nat.le_antisymm (leOfInjective c f hf) ((cardPosIffPA c).mpr ⟨uq.default⟩)
end Peanlib.FinEnumExact

universe u v
open FinEnum Peanlib.FinEnumExact

namespace Peanlib.ScopeListSum
theorem scopeExact_finenum_ea71c87226a6ad10 : type_of% @FinEnum.card_unique := by
  intro α e1 e2
  exact cardUniquePA Replay.exportedNegative e1 e2

theorem scopeExact_finenum_6a1c5fc707b57aa0 : type_of% @FinEnum.card_fin := by
  intro n e
  exact cardFinPA Replay.exportedNegative n e

theorem scopeExact_finenum_59ab8c4a36506e10 : type_of% @FinEnum.card_ulift := by
  intro α e1 e2
  exact cardULiftPA Replay.exportedNegative

theorem scopeExact_finenum_cab66674f26ca3d7 : type_of% @FinEnum.card_eq_zero_iff := by
  intro α e
  exact cardZeroIffPA Replay.exportedNegative

theorem scopeExact_finenum_2885cb7226c99358 : type_of% @FinEnum.card_eq_zero := by
  intro α e he
  exact (cardZeroIffPA Replay.exportedNegative).mpr he

theorem scopeExact_finenum_df8729db627df922 : type_of% @FinEnum.card_pos_iff := by
  intro α e
  exact cardPosIffPA Replay.exportedNegative

theorem scopeExact_finenum_5bf4b8c8637ad1cc : type_of% @FinEnum.card_pos := by
  intro α e he
  exact (cardPosIffPA Replay.exportedNegative).mpr he

theorem scopeExact_finenum_9914a99c27a8a349 : type_of% @FinEnum.card_ne_zero := by
  intro α e he
  exact Nat.ne_of_gt ((cardPosIffPA Replay.exportedNegative).mpr he)

theorem scopeExact_finenum_c4955a4332ea0125 : type_of% @FinEnum.card_eq_one := by
  intro α e uq
  exact cardOnePA Replay.exportedNegative α

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_ea71c87226a6ad10
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_6a1c5fc707b57aa0
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_59ab8c4a36506e10
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_cab66674f26ca3d7
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_2885cb7226c99358
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_df8729db627df922
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_5bf4b8c8637ad1cc
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_9914a99c27a8a349
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_c4955a4332ea0125

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_unique
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_ea71c87226a6ad10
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_ea71c87226a6ad10

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_fin
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_6a1c5fc707b57aa0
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_6a1c5fc707b57aa0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_ulift
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_59ab8c4a36506e10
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_59ab8c4a36506e10

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_eq_zero_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_cab66674f26ca3d7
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_cab66674f26ca3d7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_eq_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_2885cb7226c99358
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_2885cb7226c99358

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_pos_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_df8729db627df922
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_df8729db627df922

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_pos
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_5bf4b8c8637ad1cc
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_5bf4b8c8637ad1cc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_ne_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_9914a99c27a8a349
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_9914a99c27a8a349

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `FinEnum.card_eq_one
  let proof := `Peanlib.ScopeListSum.scopeExact_finenum_c4955a4332ea0125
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
#print axioms Peanlib.ScopeListSum.scopeExact_finenum_c4955a4332ea0125
