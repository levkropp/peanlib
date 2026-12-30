import OptionBasicExact
import Replay
import Mathlib.Algebra.Order.GroupWithZero.Canonical
namespace Peanlib.CloudWithZeroWitness
open Peanlib.OptionBasicExact
universe u
variable {A:Type u}
private abbrev cert : Cert := Replay.exportedNegative
private theorem someLe [LE A] {a b:A} : WithBot.LE (some a) (some b)↔a≤b :=
  ⟨fun h=>by cases h with | coe_le_coe q=>exact q,WithBot.LE.coe_le_coe⟩
private theorem someLt [LT A] {a b:A} : WithBot.LT (some a) (some b)↔a<b :=
  ⟨fun h=>by cases h with | coe_lt_coe q=>exact q,WithBot.LT.coe_lt_coe⟩
section
variable [p:Preorder A]
local instance (priority:=3000) suppliedLE : LE A := p.toLE
local instance (priority:=3000) suppliedLT : LT A := p.toLT
theorem ltOfAddIff {a:Option A} {b:A} (ha:a≠none) : WithBot.LT a (some b)↔WithZero.unzero (x:=a) ha<b := by
  obtain e|⟨v,e⟩:=caseTag cert a
  · exact False.elim (ha e)
  · subst a;exact someLt
theorem toAddLt {a:Option A} {b:A} (ha:a≠none) (h:WithBot.LT a (some b)) : WithZero.unzero (x:=a) ha<b := (ltOfAddIff ha).mp h
theorem ofAddLt {a:Option A} {b:A} (ha:a≠none) (h:WithZero.unzero (x:=a) ha<b) : WithBot.LT a (some b) := (ltOfAddIff ha).mpr h
theorem leOfAddIff {a:Option A} {b:A} (ha:a≠none) : WithBot.LE a (some b)↔WithZero.unzero (x:=a) ha≤b := by
  obtain e|⟨v,e⟩:=caseTag cert a
  · exact False.elim (ha e)
  · subst a;exact someLe
theorem toAddLe {a:Option A} {b:A} (ha:a≠none) (h:WithBot.LE a (some b)) : WithZero.unzero (x:=a) ha≤b := (leOfAddIff ha).mp h
theorem ofAddLe {a:Option A} {b:A} (ha:a≠none) (h:WithZero.unzero (x:=a) ha≤b) : WithBot.LE a (some b) := (leOfAddIff ha).mpr h
end
theorem toAddEq {a:Option A} (h:a≠none) (b:A) : WithZero.unzero (x:=a) h=b↔a=some b := by
  obtain e|⟨v,e⟩:=caseTag cert a
  · exact False.elim (h e)
  · subst a
    exact ⟨fun e=>congrArg some e,fun e=>by cases e;rfl⟩
section
variable [l:LinearOrder A] {x y:Option A}
local instance (priority:=3000) suppliedPartial : PartialOrder A := l.toPartialOrder
local instance (priority:=3000) suppliedPreorder : Preorder A := l.toPartialOrder.toPreorder
local instance (priority:=3000) suppliedLELinear : LE A := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) suppliedLTLinear : LT A := l.toPartialOrder.toPreorder.toLT
theorem commonLe (hx:x≠none) (hy:y≠none) : ∃z:Option A,z≠none∧WithBot.LE z x∧WithBot.LE z y := by
  obtain e|⟨a,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x
    obtain f|⟨b,f⟩:=caseTag cert y
    · exact False.elim (hy f)
    · subst y
      obtain h|h:=l.le_total a b
      · exact ⟨some a,(fun e=>by cases e),someLe.mpr le_rfl,someLe.mpr h⟩
      · exact ⟨some b,(fun e=>by cases e),someLe.mpr h,someLe.mpr le_rfl⟩
theorem commonLt [NoMinOrder A] (hx:x≠none) (hy:y≠none) : ∃z:Option A,z≠none∧WithBot.LT z x∧WithBot.LT z y := by
  obtain ⟨z,hz,hzx,hzy⟩:=commonLe hx hy
  obtain e|⟨a,e⟩:=caseTag cert z
  · exact False.elim (hz e)
  · subst z
    obtain ⟨b,hb⟩:=NoMinOrder.exists_lt a
    obtain ex|⟨u,ex⟩:=caseTag cert x
    · subst x;cases hzx
    · subst x
      obtain ey|⟨v,ey⟩:=caseTag cert y
      · subst y;cases hzy
      · subst y
        exact ⟨some b,(fun e=>by cases e),someLt.mpr (lt_of_lt_of_le hb (someLe.mp hzx)),someLt.mpr (lt_of_lt_of_le hb (someLe.mp hzy))⟩
end
section
variable [p:PartialOrder A] {y:Option A} {a b:A}
local instance (priority:=3000) suppliedPreorderP : Preorder A := p.toPreorder
local instance (priority:=3000) suppliedLEP : LE A := p.toPreorder.toLE
theorem leUnzeroD (h:WithBot.LE (some b) y) : b≤WithZero.unzeroD a y := by
  obtain e|⟨u,e⟩:=caseTag cert y
  · subst y;cases h
  · subst y;exact someLe.mp h
end
end Peanlib.CloudWithZeroWitness
