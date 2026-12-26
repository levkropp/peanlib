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

namespace Peanlib.AckermannRank3
open Peanlib.AckermannGraph Peanlib.AckermannClean
abbrev PowGraph (A n z:Nat) := NEx fun a=>NEx fun b=>NP (Cell a b 0 1)
  (NP (∀ i x,NL i n → Cell a b i x → Cell a b i.succ (x*A)) (Cell a b n z))
abbrev C := type_of% Replay.exportedNegative
theorem totalCert (c:C) : Peanlib.AckermannGraph.Cert := fun h=>c (fun a _=>a h)
theorem powTotalPA (c:C) (a n:Nat) : NEx (PowGraph a n) :=
  fun h=>c (fun _ r=>r (fun aLaw _=>aLaw a n h))
theorem nlOfLt {a b:Nat} (h:a<b) : NL a b := fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e
theorem powReadCF {A n z:Nat} (g:PowGraph A n z) : z=Nat.pow A n := by
  apply Decidable.byContradiction
  intro no
  apply g
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro h0 hs
  apply hs
  intro step last
  have atIndex (i:Nat) (hi:i≤n) : Cell a b i (Nat.pow A i) := by
    induction i with
    | zero=>exact h0
    | succ i ih=>exact step i _ (nlOfLt hi) (ih (Nat.le_of_lt hi))
  exact no (Peanlib.FinTableBase.cellUnique last (atIndex n (Nat.le_refl n)))
theorem powNativePA (c:C) (a n:Nat) : PowGraph a n (Nat.pow a n) := by
  intro deny
  exact powTotalPA c a n (fun z g=>(show PowGraph a n (Nat.pow a n) from powReadCF g ▸ g) deny)
theorem rankThreeLawPA (c:C) (n:Nat) : ackCF 3 n+3=Nat.pow 2 (n+3) :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ law=>no (law n _ _ (graphNativePA (totalCert c) 3 n) (powNativePA c 2 (n+3))))))
theorem rankThreePA (c:C) (n:Nat) : ackCF 3 n=Nat.pow 2 (n+3)-3 :=
  ((congrArg (fun k=>k-3) (Nat.add_comm (ackCF 3 n) 3)).trans (Peanlib.FinTableBase.undo 3 (ackCF 3 n))).symm.trans (congrArg (fun k=>k-3) (rankThreeLawPA c n))
end Peanlib.AckermannRank3

open Peanlib.AckermannClean Peanlib.AckermannGraph Peanlib.AckermannRank3

namespace Peanlib.ScopeListSum
theorem scopeExact_ack_rank3_c88f4ffb12ac6ba2 : ∀ n:Nat,ackCF 3 n=Nat.pow 2 (n+3)-3 := by
  intro n
  exact rankThreePA Replay.exportedNegative n

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_ack_rank3_c88f4ffb12ac6ba2

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_three
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_rank3_c88f4ffb12ac6ba2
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_rank3_c88f4ffb12ac6ba2
