namespace Peanlib.ScopeListSum
open Finset BinaryTree

def rawDyckCard (n:Nat) := Fintype.card {p:DyckWord // p.semilength=n}

theorem rawTreeCountNative (n:Nat) : (BinaryTree.treesOfNumNodesEq n).card=catalan n := by
  induction n using Nat.case_strong_induction_on with
  | hz => simp
  | hi n ih =>
    rw [BinaryTree.treesOfNumNodesEq_succ,Finset.card_biUnion,catalan_succ']
    · apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ H
      rw [Finset.card_map,Finset.card_product,ih _ (Finset.HasAntidiagonal.antidiagonal.fst_le H),ih _ (Finset.HasAntidiagonal.antidiagonal.snd_le H)]
    · simp_rw [Set.PairwiseDisjoint,Set.Pairwise,disjoint_left]
      aesop

open Lean Elab Command in
run_cmd liftTermElabM do
  let type ← Term.elabTerm (← `(∀ n:Nat,catalan n=cleanCat n)) none
  let value ← Term.elabTerm (← `(fun n:Nat=>@Eq.refl Nat (cleanCat n))) none
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  let env ← getEnv
  let .ok _ := Kernel.check env {} (Expr.letE `checked type value (.bvar 0) false) | throwError "actual clean Catalan conversion rejected"
  addDecl (.thmDecl {name:=`Peanlib.ScopeListSum.dyckCatNativeEq,levelParams:=[],type,value})

theorem rawTreeCountCF (n:Nat) : (BinaryTree.treesOfNumNodesEq n).card=cleanCat n := (rawTreeCountNative n).trans (dyckCatNativeEq n)

theorem rawDyckCountCF (n:Nat) : rawDyckCard n=cleanCat n := by
  have e:=Fintype.card_congr (DyckWord.equivTreesOfNumNodesEq n)
  unfold rawDyckCard
  exact e.trans ((Fintype.card_coe (treesOfNumNodesEq n)).trans (rawTreeCountCF n))

abbrev CatGraphRow (a b n c d z:Nat) := NPair (Cell c d 0 0) (NPair (CatRow a b n c d) (NPair (Cell c d (n+1) z) (Cell a b (n+1) z)))
abbrev CatExistGraph (a b N:Nat) := ∀ n,NLt n N→NEx fun c=>NEx fun d=>NEx fun z=>CatGraphRow a b n c d z
abbrev CatCardLaw := ∀ a b c d N u v,Cell a b 0 1→Cell c d 0 1→CatExistGraph a b N→CatExistGraph c d N→Cell a b N u→Cell c d N v→u=v

theorem dyckCardPair {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q

theorem catGraphWitness (app:AppendLaw) (N:Nat) (no:∀ a b,Cell a b 0 1→CatExistGraph a b N→CatCells a b N→False) : False := by
  apply catTableWitness app N
  intro a b start step cells
  have graph:CatExistGraph a b N := by
    intro n hn nos
    apply catRowWitness app a b N n (Nat.le_of_lt ((nLtIff _ _).mp hn)) cells
    intro c d r0 row tail
    let z:=catPrefix n (n+1)
    exact nos c (fun nos=>nos d (fun nos=>nos z (dyckCardPair r0 (dyckCardPair row (dyckCardPair tail (step n c d z hn r0 row tail))))))
  exact no a b start graph cells

theorem catGraphRead (a b N:Nat) (start:Cell a b 0 1) (graph:CatExistGraph a b N) : CatCells a b N := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero=>exact Eq.mpr (congrArg (Cell a b 0) cleanCatZero) start
    | succ n=>
      have hn:NLt n N := hi
      intro bad
      apply graph n hn
      intro c noC; apply noC
      intro d noD; apply noD
      intro z pair; apply pair; intro r0 rest; apply rest; intro row tail; apply tail; intro rz out
      have cells:CatCells a b n := fun j hj=>ih j (Nat.lt_succ_of_le ((nLeIff _ _).mp hj)) ((nLeIff _ _).mpr (Nat.le_trans ((nLeIff _ _).mp hj) (Nat.le_of_lt ((nLtIff _ _).mp hn))))
      have r:=catRowRead a b n n c d (Nat.le_refl _) cells r0 row (n+1) (Nat.le_refl _)
      have e:=cellUnique rz r
      have ep:cleanCat (n+1)=z := (cleanCatSucc n).trans ((catRangeEq n).trans e.symm)
      exact (Eq.mpr (congrArg (Cell a b (n+1)) ep) out) bad
end Peanlib.ScopeListSum
