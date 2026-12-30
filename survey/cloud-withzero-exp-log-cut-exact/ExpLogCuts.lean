import OptionBasicExact
import Replay
import Mathlib.Algebra.Order.GroupWithZero.Canonical
namespace Peanlib.CloudWithZeroExp
open Peanlib.OptionBasicExact
universe u
variable {A:Type u} [p:Preorder A] {a b:A}
local instance (priority:=3000) suppliedLE : LE A := p.toLE
local instance (priority:=3000) suppliedLT : LT A := p.toLT
private abbrev cert : Cert := Replay.exportedNegative
private theorem someLe {a b:A} : WithBot.LE (some a) (some b)↔a≤b := by
  constructor
  · intro h
    obtain hx|⟨u,hx⟩:=caseTag cert (some a)
    · cases hx
    · cases hx;cases h with | coe_le_coe q=>exact q
  · intro h
    obtain hx|⟨u,hx⟩:=caseTag cert (some b)
    · cases hx
    · cases hx;exact WithBot.LE.coe_le_coe h
private theorem someLt {a b:A} : WithBot.LT (some a) (some b)↔a<b := by
  constructor
  · intro h
    obtain hx|⟨u,hx⟩:=caseTag cert (some a)
    · cases hx
    · cases hx;cases h with | coe_lt_coe q=>exact q
  · intro h
    obtain hx|⟨u,hx⟩:=caseTag cert (some b)
    · cases hx
    · cases hx;exact WithBot.LT.coe_lt_coe h
private theorem zeroLe (x:Option A) : WithBot.LE none x := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · subst x;exact WithBot.LE.bot_le none
  · subst x;exact WithBot.LE.bot_le (some u)
private theorem zeroLtSome (a:A) : WithBot.LT none (some a) := by
  obtain e|⟨u,e⟩:=caseTag cert (some a)
  · cases e
  · cases e;exact WithBot.LT.bot_lt a
theorem expLeExp : WithBot.LE (some a) (some b)↔a≤b := someLe
theorem expLtExp : WithBot.LT (some a) (some b)↔a<b := someLt
theorem expPos : WithBot.LT none (some a) := zeroLtSome a
variable [AddGroup A]
def logCF {A:Type u} [AddGroup A] : Option A→A
  | none=>@Zero.zero A (@AddMonoid.toZero A (@SubNegMonoid.toAddMonoid A (@AddGroup.toSubNegMonoid A ‹AddGroup A›)))
  | some a=>a
variable {x y:Option A}
theorem logLeIff (hx:x≠none) : logCF x≤a↔WithBot.LE x (some a) := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact someLe.symm
theorem logLtIff (hx:x≠none) : logCF x<a↔WithBot.LT x (some a) := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact someLt.symm
theorem logLeLog (hx:x≠none) (hy:y≠none) : logCF x≤logCF y↔WithBot.LE x y := by
  obtain e|⟨u,e⟩:=caseTag cert y
  · exact False.elim (hy e)
  · subst y;exact logLeIff hx
theorem logLtLog (hx:x≠none) (hy:y≠none) : logCF x<logCF y↔WithBot.LT x y := by
  obtain e|⟨u,e⟩:=caseTag cert y
  · exact False.elim (hy e)
  · subst y;exact logLtIff hx
theorem leLogIff (hx:x≠none) : a≤logCF x↔WithBot.LE (some a) x := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact someLe.symm
theorem ltLogIff (hx:x≠none) : a<logCF x↔WithBot.LT (some a) x := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact someLt.symm
theorem leExpOfLogLe (h:logCF x≤a) : WithBot.LE x (some a) := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · subst x;exact zeroLe (some a)
  · subst x;exact someLe.mpr h
theorem ltExpOfLogLt (h:logCF x<a) : WithBot.LT x (some a) := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · subst x;exact zeroLtSome a
  · subst x;exact someLt.mpr h
theorem leLogOfExpLe (h:WithBot.LE (some a) x) : a≤logCF x := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · subst x;cases h
  · subst x;exact someLe.mp h
theorem ltLogOfExpLt (h:WithBot.LT (some a) x) : a<logCF x := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · subst x;cases h
  · subst x;exact someLt.mp h
theorem leExpLog : WithBot.LE x (some (logCF x)) := by
  obtain e|⟨u,e⟩:=caseTag cert x
  · subst x;exact zeroLe _
  · subst x;exact someLe.mpr le_rfl
end Peanlib.CloudWithZeroExp
