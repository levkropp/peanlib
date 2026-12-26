import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import MatrixVecExact
import Mathlib.Data.Fin.VecNotation
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_696ca66b32a2 : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin n→α), @Peanlib.FinTupleCons.consCF n (fun _=>α) x u (Peanlib.FinTupleCons.zeroAt n)=x := by
  intro α n x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atZero certificate x u

theorem exact_42964aefa825 : ∀ {α:Type u} {n:Nat} (h:0<n+1) (x:α) (u:Fin n→α), @Peanlib.FinTupleCons.consCF n (fun _=>α) x u ⟨0,h⟩=x := by
  intro α n h x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atZeroExplicit certificate h x u

theorem exact_2cc7c18658ed : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin n→α) (i:Fin n), @Peanlib.FinTupleCons.consCF n (fun _=>α) x u i.succ=u i := by
  intro α n x u i
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atSucc certificate x u i

theorem exact_c7379c36abff : ∀ {α:Type u} {n:Nat} {i:Nat} (h:i+1<n+1) (x:α) (u:Fin n→α), @Peanlib.FinTupleCons.consCF n (fun _=>α) x u ⟨i+1,h⟩=u ⟨i,Nat.lt_of_succ_lt_succ h⟩ := by
  intro α n i h x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atSuccExplicit certificate h x u

theorem exact_77df7dcdb52b : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin (n+1)→α), @Peanlib.FinTupleCons.consCF (n+1) (fun _=>α) x u ((Peanlib.FinTupleCons.zeroAt n).succ)=u (Peanlib.FinTupleCons.zeroAt n) := by
  intro α n x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atOne certificate x u

theorem exact_e573f83aad9d : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin (n+2)→α), @Peanlib.FinTupleCons.consCF (n+2) (fun _=>α) x u ((Peanlib.FinTupleCons.zeroAt n).succ.succ)=Peanlib.MatrixVecExact.headCF (Peanlib.MatrixVecExact.tailCF u) := by
  intro α n x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atTwo certificate x u

theorem exact_2c64dbd34dc4 : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin (n+3)→α), @Peanlib.FinTupleCons.consCF (n+3) (fun _=>α) x u ((Peanlib.FinTupleCons.zeroAt n).succ.succ.succ)=Peanlib.MatrixVecExact.headCF (Peanlib.MatrixVecExact.tailCF (Peanlib.MatrixVecExact.tailCF u)) := by
  intro α n x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atThree certificate x u

theorem exact_025f61c6e6c1 : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin (n+4)→α), @Peanlib.FinTupleCons.consCF (n+4) (fun _=>α) x u ((Peanlib.FinTupleCons.zeroAt n).succ.succ.succ.succ)=Peanlib.MatrixVecExact.headCF (Peanlib.MatrixVecExact.tailCF (Peanlib.MatrixVecExact.tailCF (Peanlib.MatrixVecExact.tailCF u))) := by
  intro α n x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atFour certificate x u

theorem exact_b3d65c940d2e : ∀ {α:Type u} {n:Nat} (x:α) (u:Fin n→α), Peanlib.MatrixVecExact.headCF (@Peanlib.FinTupleCons.consCF n (fun _=>α) x u)=x := by
  intro α n x u
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.headCons certificate x u

theorem exact_3a75298f3698 : ∀ {α:Type u} (x:α) (u:Fin 0→α) (i:Fin 1), @Peanlib.FinTupleCons.consCF 0 (fun _=>α) x u i=x := by
  intro α x u i
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.atFinOne certificate x u i

theorem exact_ce17d1eb3cba : ∀ {α:Type u} {n:Nat} {x y:α} {u v:Fin n→α}, @Peanlib.FinTupleCons.consCF n (fun _=>α) x u=@Peanlib.FinTupleCons.consCF n (fun _=>α) y v ↔ x=y∧u=v := by
  intro α n x y u v
  have certificate := Replay.exportedNegative
  exact Peanlib.MatrixVecExact.consInj certificate x y u v
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_696ca66b32a2
#print axioms Peanlib.FinFunctionExact.exact_42964aefa825
#print axioms Peanlib.FinFunctionExact.exact_2cc7c18658ed
#print axioms Peanlib.FinFunctionExact.exact_c7379c36abff
#print axioms Peanlib.FinFunctionExact.exact_77df7dcdb52b
#print axioms Peanlib.FinFunctionExact.exact_e573f83aad9d
#print axioms Peanlib.FinFunctionExact.exact_2c64dbd34dc4
#print axioms Peanlib.FinFunctionExact.exact_025f61c6e6c1
#print axioms Peanlib.FinFunctionExact.exact_b3d65c940d2e
#print axioms Peanlib.FinFunctionExact.exact_3a75298f3698
#print axioms Peanlib.FinFunctionExact.exact_ce17d1eb3cba
