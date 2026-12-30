import OptionBasicExact
import Replay
import Mathlib.Algebra.Order.GroupWithZero.Canonical
namespace Peanlib.CloudWithZeroCuts
open Peanlib.OptionBasicExact
universe u
variable {A:Type u}
private abbrev cert : Cert := Replay.exportedNegative
private theorem someLe [LE A] {a b:A} : WithBot.LE (some a) (some b)↔a≤b :=
  ⟨fun h=>by cases h with | coe_le_coe q=>exact q,WithBot.LE.coe_le_coe⟩
private theorem someLt [LT A] {a b:A} : WithBot.LT (some a) (some b)↔a<b :=
  ⟨fun h=>by cases h with | coe_lt_coe q=>exact q,WithBot.LT.coe_lt_coe⟩
section LE
variable [LE A] {x y:Option A} {a b:A}
theorem leDef : WithBot.LE x y↔∀ a:A,x=some a→∃ b:A,y=some b∧a≤b := by
  constructor
  · intro h a ha
    subst x
    obtain e|⟨b,e⟩:=caseTag cert y
    · subst y;cases h
    · subst y;exact ⟨b,rfl,someLe.mp h⟩
  · intro h
    obtain e|⟨a,e⟩:=caseTag cert x
    · subst x;exact WithBot.LE.bot_le y
    · obtain ⟨b,hy,hab⟩:=h a e
      subst x;subst y;exact WithBot.LE.coe_le_coe hab
theorem coeLeCoe : WithBot.LE (some a) (some b)↔a≤b := by
  constructor
  · intro h
    obtain ⟨c,e,q⟩:=leDef.mp h a rfl
    cases e;exact q
  · intro h
    apply leDef.mpr
    intro c e
    cases e
    exact ⟨b,rfl,h⟩
theorem notCoeLeZero (a:A) : ¬WithBot.LE (some a) none := by
  intro h
  obtain ⟨b,e,_⟩:=leDef.mp h a rfl
  cases e
theorem zeroLe (a:Option A) : WithBot.LE none a := by
  apply leDef.mpr
  intro b h;cases h
theorem nonposIff : WithBot.LE x none↔x=none := by
  constructor
  · intro h
    obtain e|⟨a,e⟩:=caseTag cert x
    · exact e
    · subst x;exact False.elim (notCoeLeZero a h)
  · intro e;subst x;exact zeroLe none
theorem coeLeIff : WithBot.LE (some a) x↔∃b:A,x=some b∧a≤b := by
  constructor
  · intro h;exact leDef.mp h a rfl
  · intro ⟨b,e,h⟩
    subst x;exact coeLeCoe.mpr h
theorem leCoeIff : WithBot.LE x (some b)↔∀ a:A,x=some a→a≤b := by
  constructor
  · intro h a e
    obtain ⟨c,hc,hac⟩:=leDef.mp h a e
    cases hc;exact hac
  · intro h
    exact leDef.mpr (fun a e=>⟨b,rfl,h a e⟩)
theorem leUnzero (hy:y≠none) : a≤WithZero.unzero (x:=y) hy↔WithBot.LE (some a) y := by
  obtain e|⟨b,e⟩:=caseTag cert y
  · exact False.elim (hy e)
  · subst y;exact coeLeCoe.symm
theorem unzeroLe (hx:x≠none) : WithZero.unzero (x:=x) hx≤b↔WithBot.LE x (some b) := by
  obtain e|⟨a,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact coeLeCoe.symm
theorem unzeroLeUnzero (hx:x≠none) (hy:y≠none) : WithZero.unzero (x:=x) hx≤WithZero.unzero (x:=y) hy↔WithBot.LE x y := by
  obtain e|⟨b,e⟩:=caseTag cert y
  · exact False.elim (hy e)
  · subst y;exact unzeroLe hx
theorem oneLeCoe [One A] : WithBot.LE (some (1:A)) (some a)↔1≤a := coeLeCoe
theorem coeLeOne [One A] : WithBot.LE (some a) (some (1:A))↔a≤1 := coeLeCoe
theorem leUnzeroD (hx:x≠none) : b≤WithZero.unzeroD a x↔WithBot.LE (some b) x := by
  obtain e|⟨v,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact coeLeCoe.symm
theorem unzeroDLe (hx:x=none→a≤b) : WithZero.unzeroD a x≤b↔WithBot.LE x (some b) := by
  obtain e|⟨v,e⟩:=caseTag cert x
  · subst x;exact ⟨fun _=>zeroLe (some b),fun _=>hx rfl⟩
  · subst x;exact coeLeCoe.symm
theorem unzeroDMono (hx:x≠none) (h:WithBot.LE x y) : WithZero.unzeroD a x≤WithZero.unzeroD a y := by
  obtain e|⟨v,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x
    obtain ⟨w,e,hvw⟩:=coeLeIff.mp h
    subst y;exact hvw
end LE
section LT
variable [LT A] {x y:Option A} {a b:A}
theorem ltDef : WithBot.LT x y↔(x=none∧∃b:A,y=some b)∨∃a b:A,a<b∧x=some a∧y=some b := by
  constructor
  · intro h
    obtain hx|⟨a,hx⟩:=caseTag cert x
    · subst x
      obtain hy|⟨b,hy⟩:=caseTag cert y
      · subst y;cases h
      · exact Or.inl ⟨rfl,b,hy⟩
    · subst x
      obtain hy|⟨b,hy⟩:=caseTag cert y
      · subst y;cases h
      · subst y;exact Or.inr ⟨a,b,someLt.mp h,rfl,rfl⟩
  · intro h
    rcases h with ⟨rfl,b,rfl⟩|⟨a,b,hab,rfl,rfl⟩
    · exact WithBot.LT.bot_lt b
    · exact WithBot.LT.coe_lt_coe hab
theorem ltIffExists : WithBot.LT x y↔∃b:A,y=some b∧∀a:A,x=some a→a<b := by
  constructor
  · intro h
    obtain h|⟨a,b,hab,hx,hy⟩:=ltDef.mp h
    · obtain ⟨hx,b,hy⟩:=h
      exact ⟨b,hy,fun _ e=>False.elim (by rw [hx] at e;cases e)⟩
    · exact ⟨b,hy,fun c e=>by rw [hx] at e;cases e;exact hab⟩
  · intro ⟨b,hy,h⟩
    obtain hx|⟨a,hx⟩:=caseTag cert x
    · exact ltDef.mpr (Or.inl ⟨hx,b,hy⟩)
    · exact ltDef.mpr (Or.inr ⟨a,b,h a hx,hx,hy⟩)
theorem coeLtCoe : WithBot.LT (some a) (some b)↔a<b := by
  constructor
  · intro h
    obtain ⟨c,e,h⟩:=ltIffExists.mp h
    cases e;exact h a rfl
  · intro h
    exact ltDef.mpr (Or.inr ⟨a,b,h,rfl,rfl⟩)
theorem zeroLtCoe (a:A) : WithBot.LT none (some a) := ltDef.mpr (Or.inl ⟨rfl,a,rfl⟩)
theorem notLtZero (a:Option A) : ¬WithBot.LT a none := by
  intro h
  obtain ⟨b,e,_⟩:=ltIffExists.mp h
  cases e
theorem ltIffExistsCoe : WithBot.LT x y↔∃b:A,y=some b∧WithBot.LT x (some b) := by
  constructor
  · intro h
    obtain ⟨b,e,_⟩:=ltIffExists.mp h
    exact ⟨b,e,e ▸ h⟩
  · intro ⟨b,e,h⟩;subst y;exact h
theorem ltCoeIff : WithBot.LT x (some b)↔∀a:A,x=some a→a<b := by
  constructor
  · intro h
    obtain ⟨c,e,q⟩:=ltIffExists.mp h
    cases e;exact q
  · intro h
    exact ltIffExists.mpr ⟨b,rfl,h⟩
theorem posIff : WithBot.LT none x↔x≠none := by
  constructor
  · intro h e;subst x;exact notLtZero none h
  · intro h
    obtain e|⟨a,e⟩:=caseTag cert x
    · exact False.elim (h e)
    · subst x;exact zeroLtCoe a
theorem ltUnzero (hy:y≠none) : a<WithZero.unzero (x:=y) hy↔WithBot.LT (some a) y := by
  obtain e|⟨b,e⟩:=caseTag cert y
  · exact False.elim (hy e)
  · subst y;exact coeLtCoe.symm
theorem unzeroLt (hx:x≠none) : WithZero.unzero (x:=x) hx<b↔WithBot.LT x (some b) := by
  obtain e|⟨a,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact coeLtCoe.symm
theorem oneLtCoe [One A] : WithBot.LT (some (1:A)) (some a)↔1<a := coeLtCoe
theorem coeLtOne [One A] : WithBot.LT (some a) (some (1:A))↔a<1 := coeLtCoe
theorem ltUnzeroD (hx:x≠none) : b<WithZero.unzeroD a x↔WithBot.LT (some b) x := by
  obtain e|⟨v,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x;exact coeLtCoe.symm
theorem unzeroDLt (hx:x=none→a<b) : WithZero.unzeroD a x<b↔WithBot.LT x (some b) := by
  obtain e|⟨v,e⟩:=caseTag cert x
  · subst x;exact ⟨fun _=>zeroLtCoe b,fun _=>hx rfl⟩
  · subst x;exact coeLtCoe.symm
end LT
section Preorder
variable [p:Preorder A] {x y:Option A} {a b:A}
local instance (priority:=3000) suppliedLE : LE A := p.toLE
local instance (priority:=3000) suppliedLT : LT A := p.toLT
theorem leCoeUnzeroD (x:Option A) (b:A) : WithBot.LE x (some (WithZero.unzeroD b x)) := by
  obtain e|⟨a,e⟩:=caseTag cert x
  · subst x;exact zeroLe _
  · subst x;exact coeLeCoe.mpr le_rfl
theorem existsNonzeroLt [NoMinOrder A] (hx:x≠none) : ∃y:Option A,y≠none∧WithBot.LT y x := by
  obtain e|⟨a,e⟩:=caseTag cert x
  · exact False.elim (hx e)
  · subst x
    obtain ⟨z,h⟩:=NoMinOrder.exists_lt a
    exact ⟨some z,(fun e=>by cases e),coeLtCoe.mpr h⟩
end Preorder
end Peanlib.CloudWithZeroCuts
