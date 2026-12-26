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

namespace Peanlib.AckermannBounds
open Peanlib.AckermannGraph Peanlib.AckermannClean
abbrev Bounds :=
  NP (∀ m n z,Graph m n z → NL (m+n) z)
    (NP (∀ m n x y,Graph m n x → Graph m (n+1) y → NL x y)
      (NP (∀ m j i x y,NL i j → Graph m i x → Graph m j y → NL x y)
        (NP (∀ m n x y,Graph m n x → Graph (m+1) n y → NL x y)
          (NP (∀ n j i x y,NL i j → Graph i n x → Graph j n y → NL x y)
            (NP (∀ n z,Graph 1 n z → z=n+2)
              (∀ n z,Graph 2 n z → z=2*n+3))))))
abbrev C := type_of% Replay.exportedNegative
theorem totalCert (c:C) : Peanlib.AckermannGraph.Cert := fun h=>c (fun a _=>a h)
theorem boundsCert (c:C) : Bounds := fun h=>c (fun _ b=>b h)
theorem nlOfLt {a b:Nat} (h:a<b) : NL a b := fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e
theorem ltOfNL {a b:Nat} (h:NL a b) : a<b := Decidable.byContradiction (fun no=>h (fun _k e=>no (Nat.le.intro e)))
theorem lowerPA (c:C) (m n:Nat) : m+n<ackCF m n := by
  apply Decidable.byContradiction
  intro no
  exact boundsCert c (fun a _=>no (ltOfNL (a m n _ (graphNativePA (totalCert c) m n))))
theorem strictRightPA (c:C) (m:Nat) : StrictMono (ackCF m) := by
  intro i j hij
  apply Decidable.byContradiction
  intro no
  exact boundsCert c (fun _ r=>r (fun _ r=>r (fun a _=>no (ltOfNL (a m j i _ _ (nlOfLt hij) (graphNativePA (totalCert c) m i) (graphNativePA (totalCert c) m j))))))
theorem strictLeftPA (c:C) (n:Nat) : StrictMono (fun m=>ackCF m n) := by
  intro i j hij
  apply Decidable.byContradiction
  intro no
  exact boundsCert c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>no (ltOfNL (a n j i _ _ (nlOfLt hij) (graphNativePA (totalCert c) i n) (graphNativePA (totalCert c) j n))))))))
theorem onePA (c:C) (n:Nat) : ackCF 1 n=n+2 :=
  Decidable.byContradiction (fun no=>boundsCert c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>no (a n _ (graphNativePA (totalCert c) 1 n)))))))))
theorem twoPA (c:C) (n:Nat) : ackCF 2 n=2*n+3 :=
  Decidable.byContradiction (fun no=>boundsCert c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ a=>no (a n _ (graphNativePA (totalCert c) 2 n)))))))))
theorem monoCF {f:Nat → Nat} (h:StrictMono f) : Monotone f := by
  intro i j e
  by_cases eq:i=j
  · exact Nat.le_of_eq (congrArg f eq)
  · exact Nat.le_of_lt (h (Nat.lt_of_le_of_ne e eq))
theorem ltIffCF {f:Nat → Nat} (h:StrictMono f) (i j:Nat) : f i<f j↔i<j := by
  refine ⟨?_,fun e=>h e⟩
  intro he
  apply Decidable.byContradiction
  intro no
  exact (Nat.not_le_of_gt he) (monoCF h (Nat.le_of_not_gt no))
theorem leIffCF {f:Nat → Nat} (h:StrictMono f) (i j:Nat) : f i≤f j↔i≤j := by
  refine ⟨?_,fun e=>monoCF h e⟩
  intro he
  apply Decidable.byContradiction
  intro no
  exact (Nat.not_le_of_gt (h (Nat.lt_of_not_ge no))) he
theorem eqIffCF {f:Nat → Nat} (h:StrictMono f) (i j:Nat) : f i=f j↔i=j :=
  ⟨fun e=>Nat.le_antisymm ((leIffCF h i j).mp (Nat.le_of_eq e)) ((leIffCF h j i).mp (Nat.le_of_eq e.symm)),congrArg f⟩
theorem injCF {f:Nat → Nat} (h:StrictMono f) : Function.Injective f := fun {_ _} e=>(eqIffCF h _ _).mp e
theorem maxCF {f:Nat → Nat} (h:StrictMono f) (i j:Nat) : f (max i j)=max (f i) (f j) := by
  rw [Nat.max_def,Nat.max_def]
  by_cases e:i≤j
  · rw [if_pos e,if_pos (monoCF h e)]
  · rw [if_neg e,if_neg (fun he=>e ((leIffCF h i j).mp he))]
theorem posPA (c:C) (m n:Nat) : 0<ackCF m n := Nat.lt_of_le_of_lt (Nat.zero_le _) (lowerPA c m n)
theorem oneLtLeftPA (c:C) (m n:Nat) : 1<ackCF (m+1) n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_add_right (m+1) n)) (lowerPA c (m+1) n)
theorem oneLtRightPA (c:C) (m n:Nat) : 1<ackCF m (n+1) := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_add_left (n+1) m)) (lowerPA c m (n+1))
theorem monoBothPA (c:C) {m p n k:Nat} (hm:m≤p) (hn:n≤k) : ackCF m n≤ackCF p k :=
  Nat.le_trans (monoCF (strictLeftPA c n) hm) (monoCF (strictRightPA c p) hn)
theorem rightSuccLeLeftSuccPA (c:C) (m n:Nat) : ackCF m (n+1)≤ackCF (m+1) n := by
  cases n with
  | zero=>rw [ackSuccZeroPA (totalCert c)]
  | succ n=>
    rw [ackSuccSuccPA (totalCert c)]
    apply monoCF (strictRightPA c m)
    have h:n+1≤(m+1)+n:=by rw [Nat.succ_add];exact Nat.succ_le_succ (Nat.le_add_left n m)
    exact Nat.le_trans (Nat.succ_le_succ h) (lowerPA c (m+1) n)
end Peanlib.AckermannBounds

open Peanlib.AckermannClean Peanlib.AckermannGraph Peanlib.AckermannBounds

namespace Peanlib.ScopeListSum
theorem scopeExact_ack_bound_9ec2f4c667e5b7ea : ∀ n:Nat,ackCF 1 n=n+2 := by
  intro n
  exact onePA Replay.exportedNegative n

theorem scopeExact_ack_bound_ca6a7f7b57a51adb : ∀ n:Nat,ackCF 2 n=2*n+3 := by
  intro n
  exact twoPA Replay.exportedNegative n

theorem scopeExact_ack_bound_a2f3adba53e2e560 : ∀ m n:Nat,0<ackCF m n := by
  intro m n
  exact posPA Replay.exportedNegative m n

theorem scopeExact_ack_bound_50ab3bf5c2f4eac2 : ∀ m n:Nat,1<ackCF (m+1) n := by
  intro m n
  exact oneLtLeftPA Replay.exportedNegative m n

theorem scopeExact_ack_bound_97d78a018c62b725 : ∀ m n:Nat,1<ackCF m (n+1) := by
  intro m n
  exact oneLtRightPA Replay.exportedNegative m n

theorem scopeExact_ack_bound_b5be557c53f798ec : ∀ m:Nat,StrictMono (ackCF m) := by
  intro m
  exact strictRightPA Replay.exportedNegative m

theorem scopeExact_ack_bound_da359260fa236817 : ∀ m:Nat,Monotone (ackCF m) := by
  intro m
  exact monoCF (strictRightPA Replay.exportedNegative m)

theorem scopeExact_ack_bound_bde9e4bf1afd9c6f : ∀ m:Nat,Function.Injective (ackCF m) := by
  intro m
  exact injCF (strictRightPA Replay.exportedNegative m)

theorem scopeExact_ack_bound_6bf41c7ba51c32c3 : ∀ {m i j:Nat},ackCF m i<ackCF m j↔i<j := by
  intro m i j
  exact ltIffCF (strictRightPA Replay.exportedNegative m) i j

theorem scopeExact_ack_bound_7ed56adbf3cdf2d1 : ∀ {m i j:Nat},ackCF m i≤ackCF m j↔i≤j := by
  intro m i j
  exact leIffCF (strictRightPA Replay.exportedNegative m) i j

theorem scopeExact_ack_bound_850cfa67267c8153 : ∀ {m i j:Nat},ackCF m i=ackCF m j↔i=j := by
  intro m i j
  exact eqIffCF (strictRightPA Replay.exportedNegative m) i j

theorem scopeExact_ack_bound_6ce90fc300a5e16f : ∀ m i j:Nat,ackCF m (max i j)=max (ackCF m i) (ackCF m j) := by
  intro m i j
  exact maxCF (strictRightPA Replay.exportedNegative m) i j

theorem scopeExact_ack_bound_a36062ec84e9e510 : ∀ m n:Nat,m+n<ackCF m n := by
  intro m n
  exact lowerPA Replay.exportedNegative m n

theorem scopeExact_ack_bound_468d8b5a41585ebe : ∀ m n:Nat,m+n+1≤ackCF m n := by
  intro m n
  exact lowerPA Replay.exportedNegative m n

theorem scopeExact_ack_bound_43dfed9a2ec41a0a : ∀ m n:Nat,m<ackCF m n := by
  intro m n
  exact Nat.lt_of_le_of_lt (Nat.le_add_right m n) (lowerPA Replay.exportedNegative m n)

theorem scopeExact_ack_bound_9faf20cd7662a922 : ∀ m n:Nat,n<ackCF m n := by
  intro m n
  exact Nat.lt_of_le_of_lt (Nat.le_add_left n m) (lowerPA Replay.exportedNegative m n)

theorem scopeExact_ack_bound_7dd1a085e1066705 : ∀ n:Nat,StrictMono (fun m=>ackCF m n) := by
  intro n
  exact strictLeftPA Replay.exportedNegative n

theorem scopeExact_ack_bound_9772bee1abc0b842 : ∀ n:Nat,Monotone (fun m=>ackCF m n) := by
  intro n
  exact monoCF (strictLeftPA Replay.exportedNegative n)

theorem scopeExact_ack_bound_b26642a6a22c628b : ∀ n:Nat,Function.Injective (fun m=>ackCF m n) := by
  intro n
  exact injCF (strictLeftPA Replay.exportedNegative n)

theorem scopeExact_ack_bound_ca2764626ad5c006 : ∀ {i j n:Nat},ackCF i n<ackCF j n↔i<j := by
  intro i j n
  exact ltIffCF (strictLeftPA Replay.exportedNegative n) i j

theorem scopeExact_ack_bound_b270c162cf1f1696 : ∀ {i j n:Nat},ackCF i n≤ackCF j n↔i≤j := by
  intro i j n
  exact leIffCF (strictLeftPA Replay.exportedNegative n) i j

theorem scopeExact_ack_bound_ad5ac0d5c907b569 : ∀ {i j n:Nat},ackCF i n=ackCF j n↔i=j := by
  intro i j n
  exact eqIffCF (strictLeftPA Replay.exportedNegative n) i j

theorem scopeExact_ack_bound_4a17c4ee47c797c2 : ∀ i j n:Nat,ackCF (max i j) n=max (ackCF i n) (ackCF j n) := by
  intro i j n
  exact maxCF (strictLeftPA Replay.exportedNegative n) i j

theorem scopeExact_ack_bound_8b50a939b55d927b : ∀ {m p n k:Nat},m≤p→n≤k→ackCF m n≤ackCF p k := by
  intro m p n k hm hn
  exact monoBothPA Replay.exportedNegative hm hn

theorem scopeExact_ack_bound_6e8d10bcacb2e8a5 : ∀ m n:Nat,ackCF m (n+1)≤ackCF (m+1) n := by
  intro m n
  exact rightSuccLeLeftSuccPA Replay.exportedNegative m n

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_9ec2f4c667e5b7ea
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_ca6a7f7b57a51adb
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_a2f3adba53e2e560
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_50ab3bf5c2f4eac2
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_97d78a018c62b725
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_b5be557c53f798ec
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_da359260fa236817
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_bde9e4bf1afd9c6f
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_6bf41c7ba51c32c3
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_7ed56adbf3cdf2d1
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_850cfa67267c8153
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_6ce90fc300a5e16f
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_a36062ec84e9e510
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_468d8b5a41585ebe
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_43dfed9a2ec41a0a
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_9faf20cd7662a922
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_7dd1a085e1066705
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_9772bee1abc0b842
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_b26642a6a22c628b
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_ca2764626ad5c006
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_b270c162cf1f1696
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_ad5ac0d5c907b569
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_4a17c4ee47c797c2
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_8b50a939b55d927b
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_6e8d10bcacb2e8a5

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_one
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_9ec2f4c667e5b7ea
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_9ec2f4c667e5b7ea

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_two
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_ca6a7f7b57a51adb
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_ca6a7f7b57a51adb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_pos
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_a2f3adba53e2e560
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_a2f3adba53e2e560

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `one_lt_ack_succ_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_50ab3bf5c2f4eac2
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_50ab3bf5c2f4eac2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `one_lt_ack_succ_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_97d78a018c62b725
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_97d78a018c62b725

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_strictMono_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_b5be557c53f798ec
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_b5be557c53f798ec

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_mono_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_da359260fa236817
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_da359260fa236817

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_injective_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_bde9e4bf1afd9c6f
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_bde9e4bf1afd9c6f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_lt_iff_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_6bf41c7ba51c32c3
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_6bf41c7ba51c32c3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_le_iff_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_7ed56adbf3cdf2d1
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_7ed56adbf3cdf2d1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_inj_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_850cfa67267c8153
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_850cfa67267c8153

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `max_ack_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_6ce90fc300a5e16f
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_6ce90fc300a5e16f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `add_lt_ack
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_a36062ec84e9e510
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_a36062ec84e9e510

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `add_add_one_le_ack
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_468d8b5a41585ebe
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_468d8b5a41585ebe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `lt_ack_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_43dfed9a2ec41a0a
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_43dfed9a2ec41a0a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `lt_ack_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_9faf20cd7662a922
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_9faf20cd7662a922

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_strictMono_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_7dd1a085e1066705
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_7dd1a085e1066705

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_mono_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_9772bee1abc0b842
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_9772bee1abc0b842

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_injective_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_b26642a6a22c628b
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_b26642a6a22c628b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_lt_iff_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_ca2764626ad5c006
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_ca2764626ad5c006

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_le_iff_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_b270c162cf1f1696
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_b270c162cf1f1696

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_inj_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_ad5ac0d5c907b569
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_ad5ac0d5c907b569

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `max_ack_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_4a17c4ee47c797c2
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_4a17c4ee47c797c2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_le_ack
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_8b50a939b55d927b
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_8b50a939b55d927b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ack_succ_right_le_ack_succ_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ack_bound_6e8d10bcacb2e8a5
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
#print axioms Peanlib.ScopeListSum.scopeExact_ack_bound_6e8d10bcacb2e8a5
