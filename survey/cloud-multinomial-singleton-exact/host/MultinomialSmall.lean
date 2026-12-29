import FiniteExact
namespace Peanlib.ScopeListSum
universe u
theorem emptyClosed {α : Type u} (_f : α → Nat) :
    MultiFac (sumNat []) / prodNat (([] : List Nat).map MultiFac) = 1 := by
  rw [← multiClosedForm]
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro facTotal rest
  apply rest
  intro balance rest
  apply rest
  intro chooseTotal rest
  apply rest
  intro chooseFact chooseDiv
  exact bad (multiListRecValue app facTotal balance [])

theorem singletonClosed {α : Type u} (a : α) (f : α → Nat) :
    MultiFac (sumNat [f a]) / prodNat ([f a].map MultiFac) = 1 := by
  rw [← multiClosedForm]
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro facTotal rest
  apply rest
  intro balance rest
  apply rest
  intro chooseTotal rest
  apply rest
  intro chooseFact chooseDiv
  exact bad (multiListSingleton app facTotal balance (f a))

theorem listSpec (l : List Nat) :
    prodNat (l.map MultiFac) * cleanListMulti l = MultiFac (sumNat l) := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro facTotal rest
  apply rest
  intro balance rest
  apply rest
  intro chooseTotal rest
  apply rest
  intro chooseFact chooseDiv
  exact bad ((congrArg (prodNat (l.map MultiFac)*·) (multiListRecValue app facTotal balance l)).trans
    (multiTraceValue app facTotal balance l))

def pairList {α : Type u} [DecidableEq α] (a b : α) : List α := List.insert a [b]
def pairRatio {α : Type u} [DecidableEq α] (a b : α) (f : α → Nat) : Nat :=
  MultiFac (sumNat ((pairList a b).map f)) / prodNat ((pairList a b).map (fun x => MultiFac (f x)))

-- Direct finite pair computation, validated through the same PA quotient invariant.
theorem pairFormula {α : Type u} (f : α → Nat) {a b : α} [DecidableEq α] (h : a ≠ b) :
    pairRatio a b f = MultiFac (f a + f b) / (MultiFac (f a) * MultiFac (f b)) := by
  have hl : pairList a b = [a,b] := by
    unfold pairList List.insert
    change (if (decide (a=b) || false) = true then [b] else a::[b])=[a,b]
    rw [decide_eq_false h]
    rfl
  unfold pairRatio
  rw [hl]
  change MultiFac (f a+(f b+0))/(MultiFac (f a)*(MultiFac (f b)*1))=_
  let l := [f a, f b]
  have balance := listSpec l
  have value := multiClosedForm l
  have e : MultiFac (f a + f b) = (MultiFac (f a) * MultiFac (f b)) * cleanListMulti l := by
    change (MultiFac (f a)*(MultiFac (f b)*1))*cleanListMulti l =
      MultiFac (f a+(f b+0)) at balance
    rw [Nat.mul_one,Nat.add_zero] at balance
    exact balance.symm
  have positive : 0 < MultiFac (f a) * MultiFac (f b) :=
    Nat.mul_pos (Peanlib.Compare.facPos _) (Peanlib.Compare.facPos _)
  have q := multiQuotValue _ _ _ positive e
  exact value.symm.trans q.symm

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.singletonClosed
#print axioms Peanlib.ScopeListSum.pairFormula
#print axioms Peanlib.ScopeListSum.emptyClosed
