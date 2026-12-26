import Lean.Util.CollectAxioms
import Mathlib.Computability.Ackermann
import Replay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Peanlib.AckermannClean
abbrev Args := PSigma fun _:Nat=>Nat
@[instance_reducible] def ackWF : WellFoundedRelation Args :=
  invImage (fun x=>PSigma.casesOn x fun a b=>(a,b)) Prod.instWellFoundedRelation
def step (p:Args) (rec:∀ q:Args,ackWF.rel q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p=> (∀ q:Args,ackWF.rel q p → Nat) → Nat) p
    (fun a b IH=>
      (match (motive:=(a b:Nat) → (∀ q:Args,ackWF.rel q ⟨a,b⟩ → Nat) → Nat) a,b with
      | 0,n=>fun _=>n+1
      | m+1,0=>fun f=>f ⟨m,1⟩ (Prod.Lex.left 1 0 (Nat.lt_succ_self m))
      | m+1,n+1=>fun f=>
        f ⟨m,f ⟨m+1,n⟩ (Prod.Lex.right (m+1) (Nat.lt_succ_self n))⟩
          (Prod.Lex.left _ (n+1) (Nat.lt_succ_self m))) IH) rec
def ackUnary (p:Args) : Nat := ackWF.wf.fix step p
def ackCF (m n:Nat) : Nat := ackUnary ⟨m,n⟩
theorem ackZeroCF (n:Nat) : ackCF 0 n=n+1 := by unfold ackCF ackUnary;rw [WellFounded.fix_eq];rfl
theorem ackSuccZeroCF (m:Nat) : ackCF (m+1) 0=ackCF m 1 := by unfold ackCF ackUnary;rw [WellFounded.fix_eq];rfl
theorem ackSuccSuccCF (m n:Nat) : ackCF (m+1) (n+1)=ackCF m (ackCF (m+1) n) := by unfold ackCF ackUnary;rw [WellFounded.fix_eq];rfl
end Peanlib.AckermannClean

namespace Peanlib.AckermannGraph
open Peanlib.AckermannClean
abbrev NEx (P:Nat → Prop) := (∀ x,P x → False) → False
abbrev NP (P Q:Prop) := (P → Q → False) → False
abbrev NL (a b:Nat) := NEx (fun k=>a.succ+k=b)
abbrev Cell (a b i x:Nat) := NP (NL x (i.succ*b).succ) (NEx fun q=>a=q*(i.succ*b).succ+x)
abbrev Row (a b i m n z:Nat) := NP (Cell a b (3*i) m) (NP (Cell a b (3*i+1) n) (Cell a b (3*i+2) z))
abbrev Back (a b i m n z:Nat) := NEx fun j=>NP (NL j i) (Row a b j m n z)
abbrev PairStep (a b i m p k z:Nat) := NEx fun t=>NP (Back a b i m k t) (Back a b i p t z)
abbrev Rule (a b i m n z:Nat) := NP (m=0 → z=n.succ)
  (NP (∀ p,m=p.succ → n=0 → Back a b i p 1 z) (∀ p k,m=p.succ → n=k.succ → PairStep a b i m p k z))
abbrev Valid (a b N:Nat) := ∀ i m n z,NL i N → Row a b i m n z → Rule a b i m n z
abbrev Graph (m n z:Nat) := NEx fun a=>NEx fun b=>NEx fun N=>NP (Valid a b N.succ) (Row a b N m n z)
abbrev Cert :=
  NP (∀ n,Graph 0 n (n+1))
    (NP (∀ m z,Graph m 1 z → Graph (m+1) 0 z)
      (NP (∀ m n t z,Graph (m+1) n t → Graph m t z → Graph (m+1) (n+1) z)
        (NP (∀ n z,Graph 0 n z → z=n+1)
          (NP (∀ m z,Graph (m+1) 0 z → Graph m 1 z)
            (NP (∀ m n z,Graph (m+1) (n+1) z → NEx (fun t=>NP (Graph (m+1) n t) (Graph m t z)))
              (NP (∀ m n,NEx (fun z=>Graph m n z))
                (∀ m n x y,Graph m n x → Graph m n y → x=y)))))))
theorem startPA (c:Cert) (n:Nat) : Graph 0 n (n+1) := fun h=>c (fun a _=>a n h)
theorem stepZeroPA (c:Cert) (m z:Nat) (g:Graph m 1 z) : Graph (m+1) 0 z := fun h=>c (fun _ r=>r (fun a _=>a m z g h))
theorem stepSuccPA (c:Cert) (m n t z:Nat) (g:Graph (m+1) n t) (h:Graph m t z) : Graph (m+1) (n+1) z :=
  fun no=>c (fun _ r=>r (fun _ r=>r (fun a _=>a m n t z g h no)))
theorem atZeroPA (c:Cert) (n z:Nat) (g:Graph 0 n z) : z=n+1 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>no (a n z g))))))
theorem atSuccZeroPA (c:Cert) (m z:Nat) (g:Graph (m+1) 0 z) : Graph m 1 z :=
  fun h=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>a m z g h)))))
theorem atSuccSuccPA (c:Cert) (m n z:Nat) (g:Graph (m+1) (n+1) z) : NEx (fun t=>NP (Graph (m+1) n t) (Graph m t z)) :=
  fun h=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>a m n z g h))))))
theorem totalPA (c:Cert) (m n:Nat) : NEx (fun z=>Graph m n z) :=
  fun h=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>a m n h)))))))
theorem uniquePA (c:Cert) (m n x y:Nat) (gx:Graph m n x) (gy:Graph m n y) : x=y :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ a=>no (a m n x y gx gy)))))))))
theorem graphEqPA (c:Cert) (m n z:Nat) (g:Graph m n z) : ackCF m n=z := by
  induction m generalizing n z with
  | zero=>exact (ackZeroCF n).trans (atZeroPA c n z g).symm
  | succ m ihm=>
    induction n generalizing z with
    | zero=>exact (ackSuccZeroCF m).trans (ihm 1 z (atSuccZeroPA c m z g))
    | succ n ihn=>
      apply Decidable.byContradiction
      intro no
      exact atSuccSuccPA c m n z g (fun t ht=>ht (fun ha hb=>
        no ((ackSuccSuccCF m n).trans ((congrArg (ackCF m) (ihn t ha)).trans (ihm t z hb)))))
theorem graphNativePA (c:Cert) (m n:Nat) : Graph m n (ackCF m n) := by
  intro deny
  exact totalPA c m n (fun z g=>(show Graph m n (ackCF m n) from (graphEqPA c m n z g).symm ▸ g) deny)
theorem nativeGraphIffPA (c:Cert) (m n z:Nat) : Graph m n z↔ackCF m n=z :=
  ⟨graphEqPA c m n z,fun h=>h ▸ graphNativePA c m n⟩
theorem ackZeroPA (c:Cert) (n:Nat) : ackCF 0 n=n+1 :=
  uniquePA c 0 n _ _ (graphNativePA c 0 n) (startPA c n)
theorem ackSuccZeroPA (c:Cert) (m:Nat) : ackCF (m+1) 0=ackCF m 1 :=
  uniquePA c (m+1) 0 _ _ (graphNativePA c (m+1) 0) (stepZeroPA c m _ (graphNativePA c m 1))
theorem ackSuccSuccPA (c:Cert) (m n:Nat) : ackCF (m+1) (n+1)=ackCF m (ackCF (m+1) n) :=
  uniquePA c (m+1) (n+1) _ _ (graphNativePA c (m+1) (n+1))
    (stepSuccPA c m n _ _ (graphNativePA c (m+1) n) (graphNativePA c m (ackCF (m+1) n)))
end Peanlib.AckermannGraph

namespace Peanlib.AckermannAdvanced
open Peanlib.AckermannClean Peanlib.AckermannGraph
abbrev NLe (a b:Nat) := NEx fun k=>a+k=b
abbrev Composition :=
  ∀ m n p k t x z,NLe m p → NLe n p → Graph n k t → Graph m t x → Graph (p+2) k z → NL x z
abbrev SquareBound := ∀ m n x y,Graph m n x → Graph (m+3) n y → NLe ((x+1)*(x+1)) y
abbrev SquareComposition := ∀ m n x z,Graph m ((n+1)*(n+1)) x → Graph (m+4) n z → NL x z
abbrev Advanced := NP Composition (NP SquareBound SquareComposition)
abbrev C := type_of% Replay.exportedNegative
theorem totalCert (c:C) : Peanlib.AckermannGraph.Cert := fun h=>c (fun a _=>a h)
theorem advCert (c:C) : Advanced := fun h=>c (fun _ b=>b h)
theorem nLeOfLe {a b:Nat} (h:a≤b) : NLe a b := fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e
theorem leOfNLe {a b:Nat} (h:NLe a b) : a≤b := Decidable.byContradiction (fun no=>h (fun _k e=>no (Nat.le.intro e)))
theorem maxLeftCF (m n:Nat) : m≤max m n := by
  rw [Nat.max_def]
  by_cases h:m≤n
  · rw [if_pos h];exact h
  · rw [if_neg h]
theorem maxRightCF (m n:Nat) : n≤max m n := by
  rw [Nat.max_def]
  by_cases h:m≤n
  · rw [if_pos h]
  · rw [if_neg h];exact Nat.le_of_not_ge h
theorem powTwoCF (n:Nat) : Nat.pow n 2=n*n := by change 1*n*n=n*n;rw [Nat.one_mul]
theorem compositionPA (c:C) (m n k:Nat) : ackCF m (ackCF n k)<ackCF (max m n+2) k := by
  apply Decidable.byContradiction
  intro no
  let p:=max m n
  exact advCert c (fun law _=>no (leOfNLe (law m n p k _ _ _ (nLeOfLe (maxLeftCF m n)) (nLeOfLe (maxRightCF m n))
    (graphNativePA (totalCert c) n k) (graphNativePA (totalCert c) m (ackCF n k)) (graphNativePA (totalCert c) (p+2) k))))
theorem squareBoundPA (c:C) (m n:Nat) : Nat.pow (ackCF m n+1) 2≤ackCF (m+3) n := by
  rw [powTwoCF]
  apply Decidable.byContradiction
  intro no
  exact advCert c (fun _ r=>r (fun law _=>no (leOfNLe (law m n _ _ (graphNativePA (totalCert c) m n) (graphNativePA (totalCert c) (m+3) n)))))
theorem squareCompositionPA (c:C) (m n:Nat) : ackCF m (Nat.pow (n+1) 2)<ackCF (m+4) n := by
  rw [powTwoCF]
  apply Decidable.byContradiction
  intro no
  exact advCert c (fun _ r=>r (fun _ law=>no (leOfNLe (law m n _ _ (graphNativePA (totalCert c) m ((n+1)*(n+1))) (graphNativePA (totalCert c) (m+4) n)))))
end Peanlib.AckermannAdvanced

open Peanlib.AckermannClean Peanlib.AckermannGraph Peanlib.AckermannAdvanced

namespace Peanlib.ScopeListSum
theorem scopeExact_ack_adv_8e276fcac51acfde : ∀ m n k:Nat,ackCF m (ackCF n k)<ackCF (max m n+2) k := by
  intro m n k
  exact compositionPA Replay.exportedNegative m n k

theorem scopeExact_ack_adv_c111a19d1f2a4043 : ∀ m n:Nat,Nat.pow (ackCF m n+1) 2≤ackCF (m+3) n := by
  intro m n
  exact squareBoundPA Replay.exportedNegative m n

theorem scopeExact_ack_adv_20a99c769ff19530 : ∀ m n:Nat,ackCF m (Nat.pow (n+1) 2)<ackCF (m+4) n := by
  intro m n
  exact squareCompositionPA Replay.exportedNegative m n

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_ack_adv_8e276fcac51acfde
#print axioms Peanlib.ScopeListSum.scopeExact_ack_adv_c111a19d1f2a4043
#print axioms Peanlib.ScopeListSum.scopeExact_ack_adv_20a99c769ff19530

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_ack_lt_ack_max_add_two
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_adv_8e276fcac51acfde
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_adv_8e276fcac51acfde

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_add_one_sq_lt_ack_add_three
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_adv_c111a19d1f2a4043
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_adv_c111a19d1f2a4043

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_add_one_sq_lt_ack_add_four
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_adv_20a99c769ff19530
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_adv_20a99c769ff19530
