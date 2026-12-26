import Lean.Util.CollectAxioms
import Mathlib.Data.Fin.Fin2
import Replay
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False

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

abbrev VecShift := ∀ n i,NLt i n → NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1) → NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

abbrev SortStrict := ∀ i j:Nat,NLe i j → (i=j → False) → NLt i j

abbrev SortTrans := ∀ i j k:Nat,NLt i j → NLt j k → NLt i k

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

def _root_.List.rotGetOpt {α:Type u} : List α → Nat → Option α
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


theorem sortPairIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Prop) (l:List α) :
    List.Pairwise r l↔∀ (i j:Fin l.length),i.val<j.val → r (l.get i) (l.get j) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i j h;exact False.elim (Nat.not_lt_zero _ i.isLt)
    | @cons a l hhead htail ih=>
      intro i j hij
      obtain ⟨i,hi⟩:=i
      obtain ⟨j,hj⟩:=j
      cases i with
      | zero=>cases j with
        | zero=>exact False.elim (Nat.lt_irrefl _ hij)
        | succ j=>
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          exact hhead _ (rotGetMem l j hj')
      | succ i=>cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ hij)
        | succ j=>
          have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          have hij':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
          exact ih ⟨i,hi'⟩ ⟨j,hj'⟩ hij'
  · intro h
    induction l with
    | nil=>exact List.Pairwise.nil
    | cons a l ih=>
      apply List.Pairwise.cons
      · intro b hb
        obtain ⟨j,hj,e⟩:=rotMemGet hb
        have hj':j+1<l.length+1:=(nLtIff _ _).mp (shift l.length j ((nLtIff _ _).mpr hj))
        have h0:0<l.length+1:=(nLtIff _ _).mp (zero l.length)
        have h' := h ⟨0,h0⟩ ⟨j+1,hj'⟩ ((nLtIff _ _).mp (zero j))
        change r a (l.get ⟨j,hj⟩) at h'
        exact e ▸ h'
      · apply ih
        intro i j hij
        have hi':i.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
        have hj':j.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))
        have h':i.val+1<j.val+1:=(nLtIff _ _).mp (shift j.val i.val ((nLtIff _ _).mpr hij))
        exact h ⟨i.val+1,hi'⟩ ⟨j.val+1,hj'⟩ h'

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
abbrev F2Pair (P Q:Prop):Prop := (P → Q → False) → False
abbrev F2Zero := ∀ n:Nat,NLt 0 (n+1)
abbrev F2Shift := ∀ n i:Nat,NLt i n → NLt (i+1) (n+1)
abbrev F2Unshift := ∀ n i:Nat,NLt (i+1) (n+1) → NLt i n
abbrev F2Left := ∀ n i j:Nat,i+j+1=n → (i+1)+j+1=n+1
abbrev F2Right := ∀ n i j:Nat,i+j+1=n → i+(j+1)+1=n+1
abbrev F2Unique := ∀ n i j k:Nat,i+j+1=n → i+k+1=n → j=k
abbrev F2Cert := F2Pair F2Zero (F2Pair F2Shift (F2Pair F2Unshift (F2Pair F2Left (F2Pair F2Right F2Unique))))
theorem f2Zero (c:F2Cert) (n:Nat) : 0<n+1 := (nLtIff _ _).mp (fun no=>c (fun z _=>z n no))
theorem f2Shift (c:F2Cert) {n i:Nat} (h:i<n) : i+1<n+1 :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no)))
theorem f2Unshift (c:F2Cert) {n i:Nat} (h:i+1<n+1) : i<n :=
  (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n i ((nLtIff _ _).mpr h) no))))
theorem f2Left (c:F2Cert) (n i j:Nat) (h:i+j+1=n) : i+1+j+1=n+1 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n i j h)))))
theorem f2Right (c:F2Cert) (n i j:Nat) (h:i+j+1=n) : i+(j+1)+1=n+1 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n i j h))))))
theorem f2Unique (c:F2Cert) (n i j k:Nat) (h:i+j+1=n) (g:i+k+1=n) : j=k := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>no (law n i j k h g))))))
theorem f2BoundPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.toNat<n := by
  induction i with
  | fz=>exact f2Zero c _
  | fs i ih=>exact f2Shift c ih
-- Clean native recursor instances: no proposition extensionality in finite
-- bound proofs. Kernel checks against the actual raw recursors use proof
-- irrelevance, not a new extensional equivalence of functions.
def f2ZeroCF (n:Nat) : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
def f2SuccCF {n:Nat} (i:Fin n) : Fin (n+1) := ⟨i.val+1,Nat.succ_le_succ i.isLt⟩
def f2ToBody {n:Nat} (i:Fin2 n) (b:Fin2.below (motive:=fun n _=>Fin n) i) : Fin n :=
  match n,i with
  | _,Fin2.fz=>f2ZeroCF _
  | _,Fin2.fs _=>f2SuccCF b.1
noncomputable def f2ToCF {n:Nat} (i:Fin2 n) : Fin n :=
  Fin2.brecOn (motive:=fun n _=>Fin n) i @f2ToBody
def f2OfBody (n:Nat) (b:Nat.below (motive:=fun n=>Fin n → Fin2 n) n) (i:Fin n) : Fin2 n :=
  (match (motive:=(n:Nat) → (_:Fin n) → Nat.below (motive:=fun n=>Fin n → Fin2 n) n → Fin2 n) n,i with
  | 0,i=>fun _=>Fin.elim0 i
  | _+1,⟨0,_⟩=>fun _=>Fin2.fz
  | _+1,⟨i+1,h⟩=>fun b=>Fin2.fs (b.1 ⟨i,Nat.le_of_succ_le_succ h⟩)) b
def f2OfCF {n:Nat} (i:Fin n) : Fin2 n :=
  Nat.brecOn (motive:=fun n=>Fin n → Fin2 n) n f2OfBody i
theorem f2ToValuePA (_c:F2Cert) {n:Nat} (i:Fin2 n) : (f2ToCF i).val=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2OfValuePA (c:F2Cert) {n:Nat} (i:Fin n) : (f2OfCF i).toNat=i.val := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    obtain ⟨i,h⟩:=i
    cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih ⟨i,f2Unshift c h⟩)
theorem f2OfToDirect {n:Nat} (i:Fin2 n) : f2OfCF (f2ToCF i)=i := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Fin2.fs ih
theorem f2ValueInjPA (c:F2Cert) {n:Nat} (i j:Fin2 n) (e:i.toNat=j.toNat) : i=j := by
  have eqFin:f2ToCF i=f2ToCF j:=Fin.eq_of_val_eq ((f2ToValuePA c i).trans (e.trans (f2ToValuePA c j).symm))
  exact (f2OfToDirect i).symm.trans ((congrArg f2OfCF eqFin).trans (f2OfToDirect j))
theorem f2CastValueCF {n:Nat} (i:Fin2 n) : i.castSucc.toNat=i.toNat := by
  induction i with
  | fz=>rfl
  | fs i ih=>exact congrArg Nat.succ ih
theorem f2LastValueCF (n:Nat) : (@Fin2.last n).toNat=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih
theorem f2ComplementPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.toNat+i.rev.toNat+1=n := by
  induction i with
  | fz=>
    rename_i n
    change 0+(@Fin2.last n).toNat+1=n+1
    rw [f2LastValueCF,Nat.zero_add]
  | fs i ih=>
    change (i.toNat+1)+i.rev.castSucc.toNat+1=_
    rw [f2CastValueCF]
    exact f2Left c _ _ _ ih
theorem f2RevLastPA (c:F2Cert) (n:Nat) : (@Fin2.last n).rev=Fin2.fz := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c (@Fin2.last n)
  rw [f2LastValueCF] at h
  exact f2Unique c (n+1) n _ 0 h (by rw [Nat.add_zero])
theorem f2RevCastPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.castSucc.rev=Fin2.fs i.rev := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c i.castSucc
  rw [f2CastValueCF] at h
  exact f2Unique c (n+1) i.toNat _ _ h (f2Right c n _ _ (f2ComplementPA c i))
theorem f2RevRevPA (c:F2Cert) {n:Nat} (i:Fin2 n) : i.rev.rev=i := by
  apply f2ValueInjPA c
  have h:=f2ComplementPA c i
  have g:=f2ComplementPA c i.rev
  rw [Nat.add_comm i.toNat i.rev.toNat] at h
  exact f2Unique c n i.rev.toNat _ _ g h
theorem f2ToFS (c:F2Cert) {n:Nat} (i:Fin2 n) : f2ToCF (Fin2.fs i)=f2SuccCF (f2ToCF i) := by
  apply Fin.eq_of_val_eq
  exact (f2ToValuePA c _).trans (congrArg Nat.succ (f2ToValuePA c i)).symm
theorem f2OfZero (c:F2Cert) (n:Nat) : f2OfCF (f2ZeroCF n)=(@Fin2.fz n) :=
  f2ValueInjPA c _ _ (f2OfValuePA c _)
theorem f2OfSucc (c:F2Cert) {n:Nat} (i:Fin n) : f2OfCF (f2SuccCF i)=Fin2.fs (f2OfCF i) := by
  apply f2ValueInjPA c
  exact (f2OfValuePA c _).trans (congrArg Nat.succ (f2OfValuePA c i)).symm
theorem f2ToOf (c:F2Cert) {n:Nat} (i:Fin n) : f2ToCF (f2OfCF i)=i :=
  Fin.eq_of_val_eq ((f2ToValuePA c _).trans (f2OfValuePA c i))
theorem f2OfTo (c:F2Cert) {n:Nat} (i:Fin2 n) : f2OfCF (f2ToCF i)=i :=
  f2ValueInjPA c _ _ ((f2OfValuePA c _).trans (f2ToValuePA c i))
end Peanlib.ScopeListSum

universe u

namespace Peanlib.ScopeListSum
theorem scopeExact_fin2_825c23e8645bfba5 : ∀ n:Nat,Fin2.IsLT 0 (n+1) := by
  intro n
  have cert : F2Cert := Replay.exportedNegative
  exact ⟨f2Zero cert n⟩

theorem scopeExact_fin2_8b805afca17fea77 : ∀ (m n:Nat) [_l:Fin2.IsLT m n],Fin2.IsLT (m+1) (n+1) := by
  intro m n l
  have cert : F2Cert := Replay.exportedNegative
  exact ⟨f2Shift cert l.h⟩

theorem scopeExact_fin2_33090b0416d01dd2 : ∀ {n:Nat},(@Fin2.last n).rev=Fin2.fz := by
  intro n
  have cert : F2Cert := Replay.exportedNegative
  exact f2RevLastPA cert n

theorem scopeExact_fin2_57294bd9bc287019 : ∀ {n:Nat} (i:Fin2 n),i.castSucc.rev=Fin2.fs i.rev := by
  intro n i
  have cert : F2Cert := Replay.exportedNegative
  exact f2RevCastPA cert i

theorem scopeExact_fin2_6e7411f59b28d28c : ∀ {n:Nat} (i:Fin2 n),i.rev.rev=i := by
  intro n i
  have cert : F2Cert := Replay.exportedNegative
  exact f2RevRevPA cert i

theorem scopeExact_fin2_a4782bbf90b8e2a0 : ∀ {n:Nat},Function.Involutive (@Fin2.rev n) := by
  intro n i
  have cert : F2Cert := Replay.exportedNegative
  exact f2RevRevPA cert i

theorem scopeExact_fin2_78f1d314e1807eb9 : ∀ {n:Nat} (i:Fin2 n),f2ToCF (Fin2.fs i)=f2SuccCF (f2ToCF i) := by
  intro n i
  have cert : F2Cert := Replay.exportedNegative
  exact f2ToFS cert i

theorem scopeExact_fin2_989935a94b88bf7b : ∀ n:Nat,f2OfCF (f2ZeroCF n)=(@Fin2.fz n) := by
  intro n
  have cert : F2Cert := Replay.exportedNegative
  exact f2OfZero cert n

theorem scopeExact_fin2_5f0d2e209813c07f : ∀ {n:Nat} (i:Fin n),f2OfCF (f2SuccCF i)=Fin2.fs (f2OfCF i) := by
  intro n i
  have cert : F2Cert := Replay.exportedNegative
  exact f2OfSucc cert i

theorem scopeExact_fin2_c82b29c7c1015cb4 : ∀ {n:Nat} (i:Fin n),f2ToCF (f2OfCF i)=i := by
  intro n i
  have cert : F2Cert := Replay.exportedNegative
  exact f2ToOf cert i

theorem scopeExact_fin2_d1e432855670eced : ∀ {n:Nat} (i:Fin2 n),f2OfCF (f2ToCF i)=i := by
  intro n i
  have cert : F2Cert := Replay.exportedNegative
  exact f2OfTo cert i

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_825c23e8645bfba5
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_8b805afca17fea77
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_33090b0416d01dd2
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_57294bd9bc287019
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_6e7411f59b28d28c
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_a4782bbf90b8e2a0
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_78f1d314e1807eb9
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_989935a94b88bf7b
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_5f0d2e209813c07f
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_c82b29c7c1015cb4
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_d1e432855670eced

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.IsLT.zero
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_825c23e8645bfba5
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_825c23e8645bfba5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.IsLT.succ
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_8b805afca17fea77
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_8b805afca17fea77

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.rev_last
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_33090b0416d01dd2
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_33090b0416d01dd2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.rev_castSucc
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_57294bd9bc287019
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_57294bd9bc287019

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.rev_rev
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_6e7411f59b28d28c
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_6e7411f59b28d28c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.rev_involutive
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_a4782bbf90b8e2a0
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_a4782bbf90b8e2a0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.toFin_fs
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_78f1d314e1807eb9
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_78f1d314e1807eb9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.ofFin_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_989935a94b88bf7b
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_989935a94b88bf7b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.ofFin_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_5f0d2e209813c07f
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_5f0d2e209813c07f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.toFin_ofFin
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_c82b29c7c1015cb4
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_c82b29c7c1015cb4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin2.ofFin_toFin
  let proof := `Peanlib.ScopeListSum.scopeExact_fin2_d1e432855670eced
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin2_d1e432855670eced
