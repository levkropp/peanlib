import Replay
import FinTableBase
import FinTableSupport
import ModListScalar
import NatModList
import FinTupleRepeat
import FinBasicExact
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_3ee3bc870ce9 : type_of% @Nat.forall_lt_iff_fin := by
  intro n P
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.boundedForall certificate P

theorem exact_956c6cf243b8 : type_of% @Nat.exists_lt_iff_fin := by
  intro n P
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.boundedExists certificate P

theorem exact_39394467ad6f : type_of% @Fin.instCanLiftNatValLt := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.canLift certificate n

theorem exact_7a397a981c62 : ∀ {n:Nat} (i:Fin n), Peanlib.FinBasicExact.CleanNZ n := by
  intro n i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.nzOfFin certificate i

theorem exact_1be47793310f : type_of% @Fin.lt_or_ge := by
  intro n a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.ltOrGe certificate a b

theorem exact_1305c9029261 : type_of% @Fin.le_or_gt := by
  intro n a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.leOrGt certificate a b

theorem exact_b52c6c9959bc : ∀ (n:Nat) [h:Peanlib.FinBasicExact.CleanNZ n], (⟨0,Peanlib.FinBasicExact.posNZ⟩:Fin n)=Peanlib.FinBasicExact.zeroCF := by
  intro n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.mkZero certificate n

theorem exact_54d7d9b3fa63 : ∀ {n:Nat} [h:Peanlib.FinBasicExact.CleanNZ n], ∀ a:Fin n, Peanlib.FinBasicExact.zeroCF<a ↔ a≠Peanlib.FinBasicExact.zeroCF := by
  intro n inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.posIffNeZero certificate a

theorem exact_8c0f1b3e2f9c : type_of% @Fin.nontrivial_iff_two_le := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.nontrivialIff certificate n

theorem exact_2e1392e38f74 : type_of% @Fin.instNontrivial := by
  intro n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.nontrivialInst certificate n

theorem exact_6bb3a2c82cbd : type_of% @Fin.exists_ne_and_ne_of_two_lt := by
  intro n i j h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.existsTwoAvoid certificate i j h

theorem exact_2043133f1e38 : ∀ (n:Nat) [h:Peanlib.FinBasicExact.CleanNZ n], (Peanlib.FinBasicExact.zeroCF:Fin n)=Peanlib.FinBasicExact.zeroCF := by
  intro n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.defaultEqZero certificate n

theorem exact_618cbc8d3179 : ∀ (n:Nat) [h:Peanlib.FinBasicExact.CleanNZ n] (a:Nat), (Peanlib.FinBasicExact.natCastCF a:Fin n)=Peanlib.FinBasicExact.natCastCF a := by
  intro n inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.castEqOfNat certificate n a

theorem exact_14dfab8d6ade : ∀ (n:Nat) [h:Peanlib.FinBasicExact.CleanNZ n], (Peanlib.FinBasicExact.natCastCF n:Fin n)=Peanlib.FinBasicExact.zeroCF := by
  intro n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.natCastSelf certificate n

theorem exact_466b4d9792a1 : ∀ {a n:Nat} [h:Peanlib.FinBasicExact.CleanNZ n], (Peanlib.FinBasicExact.natCastCF a:Fin n)=Peanlib.FinBasicExact.zeroCF ↔ ∃ q:Nat,a=n*q := by
  intro a n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.natCastDvd certificate

theorem exact_670060bae733 : ∀ {n:Nat} [h:Peanlib.FinBasicExact.CleanNZ n], (Peanlib.FinBasicExact.natCastCF 0:Fin n)=Peanlib.FinBasicExact.zeroCF := by
  intro n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.natCastZero certificate n

theorem exact_104887541978 : ∀ {m n:Nat} (h:m<n), @Peanlib.FinBasicExact.natCastCF n ⟨fun e=>Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h) e⟩ m=⟨m,h⟩ := by
  intro m n h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.natCastMk certificate h

theorem exact_8512c15480ee : ∀ i:Fin 2,i≠Peanlib.FinBasicExact.zeroSucc 1 → i=Peanlib.FinBasicExact.oneSucc 1 := by
  intro i h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.oneOfNeZero certificate i h

theorem exact_14781ff44bdd : ∀ {n:Nat} {a b:Fin n}, a≤b → ∃ k:Fin n,k≤b ∧ b=Peanlib.FinBasicExact.addCF a k := by
  intro n a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.addOfLe certificate a b h

theorem exact_98d397efb784 : ∀ {n:Nat} {a b:Fin (n+1)}, a<b → ∃ k:Fin (n+1),k<b ∧ Peanlib.FinBasicExact.addCF k (Peanlib.FinBasicExact.oneSucc n)≤b ∧ b=Peanlib.FinBasicExact.addCF (Peanlib.FinBasicExact.addCF a k) (Peanlib.FinBasicExact.oneSucc n) := by
  intro n a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.addOfLt certificate a b h

theorem exact_640cf4f8241a : ∀ {n:Nat} {x:Fin (n+1)}, (∃ y:Fin n,y.succ=x) ↔ x≠Peanlib.FinBasicExact.zeroSucc n := by
  intro n x
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.existsSuccIff certificate x

theorem exact_2fce9f3a50c5 : ∀ {n:Nat} {x:Fin (n+1)}, x≠Peanlib.FinBasicExact.zeroSucc n → ∃ y:Fin n,y.succ=x := by
  intro n x h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.existsSuccOfNe certificate x h

theorem exact_a83e6f7711ab : ∀ {n:Nat} [h:Peanlib.FinBasicExact.CleanNZ n] {i:Fin n}, (Peanlib.FinBasicExact.zeroCF:Fin n) < i → (Peanlib.FinBasicExact.zeroSucc n:Fin (n+1)) < i.castSucc := by
  intro n inst i h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinBasicExact.castSuccPos certificate i h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_3ee3bc870ce9
#print axioms Peanlib.FinFunctionExact.exact_956c6cf243b8
#print axioms Peanlib.FinFunctionExact.exact_39394467ad6f
#print axioms Peanlib.FinFunctionExact.exact_7a397a981c62
#print axioms Peanlib.FinFunctionExact.exact_1be47793310f
#print axioms Peanlib.FinFunctionExact.exact_1305c9029261
#print axioms Peanlib.FinFunctionExact.exact_b52c6c9959bc
#print axioms Peanlib.FinFunctionExact.exact_54d7d9b3fa63
#print axioms Peanlib.FinFunctionExact.exact_8c0f1b3e2f9c
#print axioms Peanlib.FinFunctionExact.exact_2e1392e38f74
#print axioms Peanlib.FinFunctionExact.exact_6bb3a2c82cbd
#print axioms Peanlib.FinFunctionExact.exact_2043133f1e38
#print axioms Peanlib.FinFunctionExact.exact_618cbc8d3179
#print axioms Peanlib.FinFunctionExact.exact_14dfab8d6ade
#print axioms Peanlib.FinFunctionExact.exact_466b4d9792a1
#print axioms Peanlib.FinFunctionExact.exact_670060bae733
#print axioms Peanlib.FinFunctionExact.exact_104887541978
#print axioms Peanlib.FinFunctionExact.exact_8512c15480ee
#print axioms Peanlib.FinFunctionExact.exact_14781ff44bdd
#print axioms Peanlib.FinFunctionExact.exact_98d397efb784
#print axioms Peanlib.FinFunctionExact.exact_640cf4f8241a
#print axioms Peanlib.FinFunctionExact.exact_2fce9f3a50c5
#print axioms Peanlib.FinFunctionExact.exact_a83e6f7711ab
