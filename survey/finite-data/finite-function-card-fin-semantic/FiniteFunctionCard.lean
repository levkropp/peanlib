import GraphBridge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace Peanlib.FiniteFunctionCard
open Peanlib.Compare
universe u v
abbrev RawFin : Prop := ∀ (α:Type u) [Fintype α] (n:Nat), Fintype.card (Fin n→α)=Nat.pow (Fintype.card α) n
abbrev RawFun : Prop := ∀ {α:Type u} {β:Type v} [DecidableEq α] [Fintype α] [Fintype β],
  Fintype.card (α→β)=Nat.pow (Fintype.card β) (Fintype.card α)
abbrev RawVector : Prop := ∀ {α:Type u} [Fintype α] (n:Nat),Fintype.card (List.Vector α n)=Nat.pow (Fintype.card α) n
abbrev CodedCard : Prop := ∀ b l p q : Nat,
  nTrace (fun _ x=>x*b) l p → nTrace (fun _ x=>x*b) l q → p=q
abbrev TotalPower : Prop := ∀ b l, nEx (nTrace (fun _ x=>x*b) l)

theorem rawCardZero (α:Type u) [Fintype α] : Fintype.card (Fin 0→α)=1 := by
  let e:(Fin 0→α)≃PUnit.{1} := {
    toFun:=fun _=>PUnit.unit,invFun:=fun _ i=>Fin.elim0 i,
    left_inv:=fun f=>funext (fun i=>Fin.elim0 i),right_inv:=fun x=>PUnit.casesOn x rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_unique)
theorem rawCardStep (α:Type u) [Fintype α] (n:Nat) :
    Fintype.card (Fin (n+1)→α)=Fintype.card (Fin n→α)*Fintype.card α :=
  (Fintype.card_congr (Fin.succFunEquiv α n)).trans (Fintype.card_prod _ _)
theorem rawToCodedFin (raw:RawFin.{u}) : CodedCard := by
  intro b l p q hp hq
  let α:=ULift.{u} (Fin b)
  have hc:Fintype.card α=b := (Fintype.card_ulift (Fin b)).trans (Fintype.card_fin b)
  have step (n:Nat) : Fintype.card (Fin (n+1)→α)=Fintype.card (Fin n→α)*b :=
    (rawCardStep α n).trans (congrArg (Fintype.card (Fin n→α)*·) hc)
  have ep:p=Fintype.card (Fin l→α) :=
    readTrace (f:=fun i=>Fintype.card (Fin i→α)) (rawCardZero α) step hp
  have eq:q=Nat.pow b l:=readTrace (f:=Nat.pow b) rfl (fun _=>rfl) hq
  exact ep.trans ((raw α l).trans ((congrArg (fun k=>Nat.pow k l) hc).trans eq.symm))
theorem codedToRawFin (total:TotalPower) (coded:CodedCard) : RawFin.{u} := by
  intro α inst l
  let b:=Fintype.card α
  let c:=Fintype.card (Fin l→α)
  have hc:nTrace (fun _ x=>x*b) l c :=
    (traceIff (f:=fun i=>Fintype.card (Fin i→α)) (rawCardZero α) (rawCardStep α) l c (total b l)).mpr rfl
  have hp := (nPowerIff total b l (Nat.pow b l)).mpr rfl
  exact coded b l c (Nat.pow b l) hc hp

theorem finToFun (raw:RawFin.{v}) : RawFun.{u,v} := by
  intro α β de fa fb
  let e := Equiv.arrowCongr (Fintype.equivFin α) (Equiv.refl β)
  exact (Fintype.card_congr e).trans (raw β (Fintype.card α))
theorem funToFin (raw:RawFun.{u,v}) : RawFin.{v} := by
  intro β fb n
  let α:=ULift.{u} (Fin n)
  have hc:Fintype.card α=n := (Fintype.card_ulift (Fin n)).trans (Fintype.card_fin n)
  let e : α≃Fin n := Equiv.ulift
  let g := Equiv.arrowCongr e (Equiv.refl β)
  have rawH : Fintype.card (α→β)=Nat.pow (Fintype.card β) (Fintype.card α) := raw
  exact (Fintype.card_congr g).symm.trans (rawH.trans (congrArg (Nat.pow (Fintype.card β)) hc))
theorem vectorToFin (raw:RawVector.{u}) : RawFin.{u} := by
  intro α f n
  exact (Fintype.card_congr (Equiv.vectorEquivFin α n)).symm.trans (raw n)
theorem finToVector (raw:RawFin.{u}) : RawVector.{u} := by
  intro α f n
  exact (Fintype.card_congr (Equiv.vectorEquivFin α n)).trans (raw α n)

theorem rawToCodedFun (raw:RawFun.{u,v}) : CodedCard := rawToCodedFin (funToFin raw)
theorem codedToRawFun (total:TotalPower) (coded:CodedCard) : RawFun.{u,v} := finToFun (codedToRawFin total coded)
theorem rawToCodedVector (raw:RawVector.{u}) : CodedCard := rawToCodedFin (vectorToFin raw)
theorem codedToRawVector (total:TotalPower) (coded:CodedCard) : RawVector.{u} := finToVector (codedToRawFin total coded)

theorem powerTotal : TotalPower := by
  intro b l deny
  apply Replay.exportedNegative
  intro total unique
  exact total b l deny
theorem codedTarget : CodedCard := by
  intro b l p q hp hq
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro total unique
  exact deny (unique b l p q hp hq)

theorem closedFin : RawFin.{u} ↔ CodedCard := ⟨rawToCodedFin,codedToRawFin powerTotal⟩
theorem closedFun : RawFun.{u,v} ↔ CodedCard := ⟨rawToCodedFun,codedToRawFun powerTotal⟩
theorem closedVector : RawVector.{u} ↔ CodedCard := ⟨rawToCodedVector,codedToRawVector powerTotal⟩
end Peanlib.FiniteFunctionCard
#print axioms Peanlib.FiniteFunctionCard.rawCardZero
#print axioms Peanlib.FiniteFunctionCard.rawCardStep
#print axioms Peanlib.FiniteFunctionCard.powerTotal
#print axioms Peanlib.FiniteFunctionCard.codedTarget
#print axioms Peanlib.FiniteFunctionCard.rawToCodedFin
#print axioms Peanlib.FiniteFunctionCard.codedToRawFin
#print axioms Peanlib.FiniteFunctionCard.closedFin
#print axioms Peanlib.FiniteFunctionCard.rawToCodedFun
#print axioms Peanlib.FiniteFunctionCard.codedToRawFun
#print axioms Peanlib.FiniteFunctionCard.closedFun
#print axioms Peanlib.FiniteFunctionCard.rawToCodedVector
#print axioms Peanlib.FiniteFunctionCard.codedToRawVector
#print axioms Peanlib.FiniteFunctionCard.closedVector
