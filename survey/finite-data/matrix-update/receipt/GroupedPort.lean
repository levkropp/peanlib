import Lean.Util.CollectAxioms
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.RowCol
import Replay
set_option linter.unusedVariables false
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False

abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)

abbrev NLt (x y : Nat) := NLe x.succ y

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

abbrev VecShift := ∀ n i,NLt i n→NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1)→NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j→(i=j→False)→NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j→NLt j k→NLt i k

theorem rotGetMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))

theorem rotMemGet {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ i,∃ hi:i<l.length,l.get ⟨i,hi⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

def _root_.List.rotGetOpt {α:Type u} : List α→Nat→Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>List.rotGetOpt l i

theorem rotGetSome {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.rotGetOpt i=some (l.get ⟨i,hi⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)


end Peanlib.ScopeListSum
namespace Peanlib.MatrixSelect
universe u v w
abbrev Cert := type_of% Replay.exportedNegative
abbrev NP (P Q:Prop) := (P→Q→False)→False
def pairTag (a b:Nat) := (a+b)*(a+b)+a
def sel (i j d z:Nat) := if i=j then d else z
abbrev Graph (i j d z x:Nat) := NP (i=j→x=d) (i≠j→x=z)
theorem selGraph (i j d z:Nat) : Graph i j d z (sel i j d z) :=
  fun reject=>reject (fun h=>if_pos h) (fun h=>if_neg h)
theorem uniquePA (cert:Cert) (i j d z x y:Nat) (hx:Graph i j d z x) (hy:Graph i j d z y) : x=y :=
  Decidable.byContradiction (fun no=>cert (fun law _=>no (law i j d z x y hx hy)))
theorem joinPA (cert:Cert) (t u i j d z x y:Nat) (hx:Graph i j d z x) (hy:Graph t u x z y) :
    Graph (pairTag t i) (pairTag u j) d z y :=
  fun reject=>cert (fun _ rest=>rest (fun law _=>law t u i j d z x y hx hy reject))
theorem addrLeftPA (cert:Cert) (t u i j:Nat) (h:pairTag t i=pairTag u j) : t=u :=
  Decidable.byContradiction (fun no=>cert (fun _ rest=>rest (fun _ addr=>addr t u i j (fun forward _=>forward h (fun ht _=>no ht)))))
theorem addrRightPA (cert:Cert) (t u i j:Nat) (h:pairTag t i=pairTag u j) : i=j :=
  Decidable.byContradiction (fun no=>cert (fun _ rest=>rest (fun _ addr=>addr t u i j (fun forward _=>forward h (fun _ hi=>no hi)))))
theorem addrBuildPA (cert:Cert) (t u i j:Nat) (h:t=u) (g:i=j) : pairTag t i=pairTag u j :=
  Decidable.byContradiction (fun no=>cert (fun _ rest=>rest (fun _ addr=>addr t u i j (fun _ back=>no (back (fun reject=>reject h g))))))
def pc (P:Prop) [Decidable P] : Nat := if P then 1 else 0
theorem pcYes (P:Prop) [Decidable P] (h:P) : pc P=1 := if_pos h
theorem pcNo (P:Prop) [Decidable P] (h:¬P) : pc P=0 := if_neg h
theorem pcRead (P:Prop) [Decidable P] (h:pc P=1) : P := by
  by_cases hp:P
  · exact hp
  · exact False.elim (Nat.noConfusion ((pcNo P hp).symm.trans h))
theorem pcGraph (P:Prop) [Decidable P] : Graph (pc P) 1 1 0 (pc P) :=
  fun reject=>reject id (fun no=>pcNo P (fun h=>no (pcYes P h)))
theorem pcSelectedPA (c:Cert) (P:Prop) [Decidable P] :
    pc P=sel (pc P) 1 1 0 := uniquePA c _ _ _ _ _ _ (pcGraph P) (selGraph _ _ _ _)
theorem andCodePA (c:Cert) (P Q:Prop) [Decidable P] [Decidable Q] :
    pc (P∧Q)=sel (pc P) 1 (sel (pc Q) 1 1 0) 0 := by
  have g:Graph (pairTag (pc P) (pc Q)) (pairTag 1 1) 1 0 (pc (P∧Q)) := by
    intro reject
    exact reject
      (fun h=>pcYes (P∧Q) ⟨pcRead P (addrLeftPA c _ _ _ _ h),pcRead Q (addrRightPA c _ _ _ _ h)⟩)
      (fun no=>pcNo (P∧Q) (fun h=>no (addrBuildPA c _ _ _ _ (pcYes P h.1) (pcYes Q h.2))))
  exact uniquePA c _ _ _ _ _ _ g (joinPA c _ _ _ _ _ _ _ _
    (selGraph (pc Q) 1 1 0) (selGraph (pc P) 1 (sel (pc Q) 1 1 0) 0))
def decode {A:Type u} (k:Nat) (x y:A) := if k=1 then x else y
theorem iteCode {A:Type u} (P:Prop) [Decidable P] (x y:A) :
    (if P then x else y)=decode (pc P) x y := by
  by_cases h:P
  · rw [if_pos h,pcYes P h];rfl
  · rw [if_neg h,pcNo P h];rfl
theorem iteValueYesPA (c:Cert) {A:Type u} (P:Prop) [Decidable P] (x y:A) (h:P) :
    (if P then x else y)=x :=
  (iteCode P x y).trans ((congrArg (fun k=>decode k x y) (pcSelectedPA c P)).trans
    (congrArg (fun k=>decode (sel k 1 1 0) x y) (pcYes P h)))
theorem iteValueNoPA (c:Cert) {A:Type u} (P:Prop) [Decidable P] (x y:A) (h:¬P) :
    (if P then x else y)=y :=
  (iteCode P x y).trans ((congrArg (fun k=>decode k x y) (pcSelectedPA c P)).trans
    (congrArg (fun k=>decode (sel k 1 1 0) x y) (pcNo P h)))
theorem iteApplyPA (c:Cert) {A:Type u} {B:Type v} (f:A→B) (P:Prop) [Decidable P] (x y:A) :
    f (if P then x else y)=if P then f x else f y := by
  by_cases h:P
  · exact (congrArg f (iteValueYesPA c P x y h)).trans (iteValueYesPA c P (f x) (f y) h).symm
  · exact (congrArg f (iteValueNoPA c P x y h)).trans (iteValueNoPA c P (f x) (f y) h).symm
theorem andYesPA (c:Cert) {A:Type u} (P Q:Prop) [Decidable P] [Decidable Q] (x y:A) (hp:P) (hq:Q) :
    (if P∧Q then x else y)=x :=
  (iteCode (P∧Q) x y).trans ((congrArg (fun k=>decode k x y) (andCodePA c P Q)).trans
    ((congrArg (fun k=>decode (sel k 1 (sel (pc Q) 1 1 0) 0) x y) (pcYes P hp)).trans
    (congrArg (fun k=>decode (sel 1 1 (sel k 1 1 0) 0) x y) (pcYes Q hq))))
theorem andNoPA (c:Cert) {A:Type u} (P Q:Prop) [Decidable P] [Decidable Q] (x y:A) (hn:¬(P∧Q)) :
    (if P∧Q then x else y)=y := by
  refine (iteCode (P∧Q) x y).trans ((congrArg (fun k=>decode k x y) (andCodePA c P Q)).trans ?_)
  by_cases hp:P
  · have hq:¬Q:=fun h=>hn ⟨hp,h⟩
    exact (congrArg (fun k=>decode (sel k 1 (sel (pc Q) 1 1 0) 0) x y) (pcYes P hp)).trans
      (congrArg (fun k=>decode (sel 1 1 (sel k 1 1 0) 0) x y) (pcNo Q hq))
  · exact congrArg (fun k=>decode (sel k 1 (sel (pc Q) 1 1 0) 0) x y) (pcNo P hp)
def singleCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] [DecidableEq N] [Zero R] (i:M) (j:N) (a:R) : Matrix M N R :=
  fun i' j'=>if i=i' ∧ j=j' then a else 0
def diagonalCF {N:Type u} {R:Type v} [DecidableEq N] [Zero R] (d:N→R) : Matrix N N R :=
  fun i j=>if i=j then d i else 0
def updateRowCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] (A:Matrix M N R) (i:M) (b:N→R) : Matrix M N R :=
  fun i'=>if i'=i then b else A i'
def updateColCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq N] (A:Matrix M N R) (j:N) (b:M→R) : Matrix M N R :=
  fun i j'=>if j'=j then b i else A i j'
end Peanlib.MatrixSelect

namespace Peanlib.MatrixSelect
universe u v w
def rowNative {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] (A:Matrix M N R) (i:M) (b:N→R) : Matrix M N R :=
  Function.update (β:=fun _=>N→R) A i b
def colNative {M:Type u} {N:Type v} {R:Type w} [DecidableEq N] (A:Matrix M N R) (j:N) (b:M→R) : Matrix M N R :=
  fun i=>Function.update (β:=fun _=>R) (A i) j (b i)
theorem rowNativeCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] (A:Matrix M N R) (i:M) (b:N→R) (i':M) :
    rowNative A i b i'=updateRowCF A i b i' := by
  change Function.update (β:=fun _=>N→R) A i b i'=(if i'=i then b else A i')
  by_cases h:i'=i
  · cases h
    unfold Function.update
    rw [dif_pos rfl,if_pos rfl]
  · unfold Function.update
    rw [dif_neg h,if_neg h]
theorem colNativeCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq N] (A:Matrix M N R) (j:N) (b:M→R) (i:M) (j':N) :
    colNative A j b i j'=updateColCF A j b i j' := by
  change Function.update (β:=fun _=>R) (A i) j (b i) j'=(if j'=j then b i else A i j')
  by_cases h:j'=j
  · cases h
    unfold Function.update
    rw [dif_pos rfl,if_pos rfl]
  · unfold Function.update
    rw [dif_neg h,if_neg h]
end Peanlib.MatrixSelect

universe u v w
open Peanlib.MatrixSelect

namespace Peanlib.ScopeListSum
theorem scopeExact_matrix_select_e738335c5761febf : ∀ {M:Type v} {N:Type w} {A:Type u} {m:Matrix M N A} {i:M} {b:N→A} [DecidableEq M],rowNative m i b i=b := by
  intro M N A m i b inst
  exact (rowNativeCF m i b i).trans (iteValueYesPA Replay.exportedNegative (i=i) b (m i) rfl)

theorem scopeExact_matrix_select_79418ab5c210a87a : ∀ {M:Type v} {N:Type w} {A:Type u} {m:Matrix M N A} {i:M} {j:N} {b:M→A} [DecidableEq N],colNative m j b i j=b i := by
  intro M N A m i j b inst
  exact (colNativeCF m j b i j).trans (iteValueYesPA Replay.exportedNegative (j=j) (b i) (m i j) rfl)

theorem scopeExact_matrix_select_c16f4e1e787b5a15 : ∀ {M:Type v} {N:Type w} {A:Type u} {m:Matrix M N A} {i:M} {b:N→A} [DecidableEq M] {i':M},i'≠i→ rowNative m i b i'=m i' := by
  intro M N A m i b inst i' h
  exact (rowNativeCF m i b i').trans (iteValueNoPA Replay.exportedNegative (i'=i) b (m i') h)

theorem scopeExact_matrix_select_90dbeddd384e22e7 : ∀ {M:Type v} {N:Type w} {A:Type u} {m:Matrix M N A} {i:M} {j:N} {b:M→A} [DecidableEq N] {j':N},j'≠j→ colNative m j b i j'=m i j' := by
  intro M N A m i j b inst j' h
  exact (colNativeCF m j b i j').trans (iteValueNoPA Replay.exportedNegative (j'=j) (b i) (m i j') h)

theorem scopeExact_matrix_select_ad25ff4c3161fc23 : ∀ {M:Type v} {N:Type w} {A:Type u} {m:Matrix M N A} {i:M} {j:N} {b:N→A} [DecidableEq M] {i':M},rowNative m i b i' j=(if i'=i then b j else m i' j) := by
  intro M N A m i j b inst i'
  exact (congrArg (fun f=>f j) (rowNativeCF m i b i')).trans (iteApplyPA Replay.exportedNegative (fun f=>f j) (i'=i) b (m i'))

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_e738335c5761febf
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_79418ab5c210a87a
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_c16f4e1e787b5a15
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_90dbeddd384e22e7
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_ad25ff4c3161fc23

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.updateRow_self
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_e738335c5761febf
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_e738335c5761febf

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.updateCol_self
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_79418ab5c210a87a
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_79418ab5c210a87a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.updateRow_ne
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_c16f4e1e787b5a15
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_c16f4e1e787b5a15

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.updateCol_ne
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_90dbeddd384e22e7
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_90dbeddd384e22e7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Matrix.updateRow_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_matrix_select_ad25ff4c3161fc23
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
#print axioms Peanlib.ScopeListSum.scopeExact_matrix_select_ad25ff4c3161fc23
