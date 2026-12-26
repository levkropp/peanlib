import Lean.Util.CollectAxioms
import Mathlib.Computability.PartrecCode
import Replay
set_option linter.unusedVariables false
namespace Peanlib.ScopeListSum

abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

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
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)

def readNat : List Nat → Nat → Nat
  | [], _ => 0
  | x::_, 0 => x
  | _::l, i+1 => readNat l i

theorem readNatMem (l : List Nat) (i : Nat) (h : i<l.length) : readNat l i ∈ l := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => exact .head l
    | succ i => exact .tail a (ih i (Nat.lt_of_succ_lt_succ h))

def scan (l : List Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => scan l v i + readNat l i

theorem scanCons (a : Nat) (l : List Nat) (v i : Nat) : scan (a::l) v (i+1) = scan l (v+a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t+readNat l i) ih

def sumNat (l : List Nat) : Nat := l.foldr Nat.add 0

theorem scanEnd (l : List Nat) (v : Nat) : scan l v l.length = v+sumNat l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact (scanCons a l v l.length).trans ((ih (v+a)).trans (Nat.add_assoc v a (sumNat l)))

def constScan (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => constScan a i+a

theorem constScanEnd (a n : Nat) : constScan a n=sumNat (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun t => t+a) ih).trans (Nat.add_comm _ _)
end Peanlib.ScopeListSum



namespace Peanlib.PartrecBounds
open Peanlib.ScopeListSum
open Nat.Partrec.Code
abbrev Cert := type_of% Replay.exportedNegative
abbrev PairG (a b p:Nat) := NPair (NLt a b→p=b*b+a) (NLe b a→p=a*a+a+b)
theorem pairG (a b:Nat) : PairG a b (Nat.pair a b) := by
  intro reject
  apply reject
  · intro h
    exact if_pos ((nLtIff _ _).mp h)
  · intro h
    exact if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp h))

theorem pairBoundPA (c:Cert) (a b:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.pair a b) ∧ encodeCode b<encodeCode (.pair a b) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro law rest
  apply law _ _ _ (pairG (encodeCode a) (encodeCode b))
  intro h1 h2
  exact bad ⟨(nLtIff _ _).mp h1,(nLtIff _ _).mp h2⟩

theorem compBoundPA (c:Cert) (a b:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.comp a b) ∧ encodeCode b<encodeCode (.comp a b) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro _ rest
  apply rest
  intro law rem
  apply law _ _ _ (pairG (encodeCode a) (encodeCode b))
  intro h1 h2
  exact bad ⟨(nLtIff _ _).mp h1,(nLtIff _ _).mp h2⟩

theorem precBoundPA (c:Cert) (a b:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.prec a b) ∧ encodeCode b<encodeCode (.prec a b) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro _ rest
  apply rest
  intro _ rem
  apply rem
  intro law last
  apply law _ _ _ (pairG (encodeCode a) (encodeCode b))
  intro h1 h2
  exact bad ⟨(nLtIff _ _).mp h1,(nLtIff _ _).mp h2⟩

theorem rfindBoundPA (c:Cert) (a:Nat.Partrec.Code) :
    encodeCode a<encodeCode (.rfind' a) := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro _ rest
  apply rest
  intro _ rem
  apply rem
  intro _ law
  exact bad ((nLtIff _ _).mp (law (encodeCode a)))
end Peanlib.PartrecBounds

open Peanlib.PartrecBounds Nat.Partrec.Code

namespace Peanlib.ScopeListSum
theorem scopeExact_partrec_bounds_aca6fdbf59f5c483 : ∀ a b:Nat.Partrec.Code,encodeCode a<encodeCode (.pair a b) ∧ encodeCode b<encodeCode (.pair a b) := by
  intro a b
  exact pairBoundPA Replay.exportedNegative a b

theorem scopeExact_partrec_bounds_cef615b3be787714 : ∀ a b:Nat.Partrec.Code,encodeCode a<encodeCode (.comp a b) ∧ encodeCode b<encodeCode (.comp a b) := by
  intro a b
  exact compBoundPA Replay.exportedNegative a b

theorem scopeExact_partrec_bounds_0a6dc22c92277606 : ∀ a b:Nat.Partrec.Code,encodeCode a<encodeCode (.prec a b) ∧ encodeCode b<encodeCode (.prec a b) := by
  intro a b
  exact precBoundPA Replay.exportedNegative a b

theorem scopeExact_partrec_bounds_afe5ac90c0f18ffe : ∀ a:Nat.Partrec.Code,encodeCode a<encodeCode (.rfind' a) := by
  intro a
  exact rfindBoundPA Replay.exportedNegative a

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_aca6fdbf59f5c483
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_cef615b3be787714
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_0a6dc22c92277606
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_afe5ac90c0f18ffe

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.Partrec.Code.encode_lt_pair
  let proof := `Peanlib.ScopeListSum.scopeExact_partrec_bounds_aca6fdbf59f5c483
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
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_aca6fdbf59f5c483

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.Partrec.Code.encode_lt_comp
  let proof := `Peanlib.ScopeListSum.scopeExact_partrec_bounds_cef615b3be787714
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
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_cef615b3be787714

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.Partrec.Code.encode_lt_prec
  let proof := `Peanlib.ScopeListSum.scopeExact_partrec_bounds_0a6dc22c92277606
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
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_0a6dc22c92277606

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.Partrec.Code.encode_lt_rfind'
  let proof := `Peanlib.ScopeListSum.scopeExact_partrec_bounds_afe5ac90c0f18ffe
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
#print axioms Peanlib.ScopeListSum.scopeExact_partrec_bounds_afe5ac90c0f18ffe
