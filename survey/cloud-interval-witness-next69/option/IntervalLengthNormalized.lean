import OptionBasicExact
import Replay
import Mathlib.Algebra.Order.Interval.Basic
namespace Peanlib.CloudIntervalLengthNormalized
open Peanlib.OptionBasicExact
universe u
variable {α:Type u}
abbrev cert : Cert := Replay.exportedNegative
set_option maxHeartbeats 0

-- Follow the supplied AddGroup fields directly. This avoids theorem-bearing
-- alternative superclass projections for zero, negation and subtraction.
local instance directZero [g:AddCommGroup α] : Zero α :=
  g.toAddGroup.toSubNegMonoid.toAddMonoid.toAddZeroClass.toAddZero.toZero
local instance directAdd [g:AddCommGroup α] : Add α :=
  g.toAddGroup.toSubNegMonoid.toAddMonoid.toAddSemigroup.toAdd
local instance directNeg [g:AddCommGroup α] : Neg α :=
  g.toAddGroup.toSubNegMonoid.toNeg
local instance directSub [g:AddCommGroup α] : Sub α :=
  g.toAddGroup.toSubNegMonoid.toSub

variable [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]

private theorem monoL {a b:α} (h:a≤b) (c:α) : a+c≤b+c := IsOrderedAddMonoid.add_le_add_left a b h c
private theorem monoR {a b:α} (h:a≤b) (c:α) : c+a≤c+b := IsOrderedAddMonoid.add_le_add_right a b h c

def lengthCF (s:Option (NonemptyInterval α)) : α :=
  match s with | none=>0 | some a=>a.snd-a.fst

private theorem diffNonneg {a b:α} (h:a≤b) : 0≤b-a := by
  rw [sub_eq_add_neg]
  have h' := monoL h (-a)
  rw [add_neg_cancel] at h'
  exact h'

private theorem negLe {a b:α} (h:a≤b) : -b≤-a := by
  have h' := monoL h (-a)
  rw [add_neg_cancel] at h'
  have q := monoR h' (-b)
  rw [add_zero,←add_assoc,neg_add_cancel,zero_add] at q
  exact q

def addPayloadCF (s t:NonemptyInterval α) : NonemptyInterval α :=
  ⟨(s.fst+t.fst,s.snd+t.snd),le_trans (monoL s.fst_le_snd _) (monoR t.fst_le_snd _)⟩

def negPayloadCF (s:NonemptyInterval α) : NonemptyInterval α :=
  ⟨(-s.snd,-s.fst),negLe s.fst_le_snd⟩

def subPayloadCF (s t:NonemptyInterval α) : NonemptyInterval α :=
  ⟨(s.fst-t.snd,s.snd-t.fst),by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact le_trans (monoL s.fst_le_snd _) (monoR (negLe t.fst_le_snd) _)⟩

def addCF (s t:Option (NonemptyInterval α)) : Option (NonemptyInterval α) :=
  s.bind fun a=>t.map (addPayloadCF a)

def negCF (s:Option (NonemptyInterval α)) : Option (NonemptyInterval α) := s.map negPayloadCF

def subCF (s t:Option (NonemptyInterval α)) : Option (NonemptyInterval α) :=
  s.bind fun a=>t.map (subPayloadCF a)

theorem lengthNonnegExact (s:Option (NonemptyInterval α)) : 0≤lengthCF s := by
  obtain h|⟨x,h⟩:=caseTag cert s
  · subst s;exact le_rfl
  · subst s;exact diffNonneg x.fst_le_snd

theorem lengthNegExact (s:Option (NonemptyInterval α)) : lengthCF (negCF s)=lengthCF s := by
  obtain h|⟨x,h⟩:=caseTag cert s
  · subst s;rfl
  · subst s
    change -x.fst - -x.snd = x.snd-x.fst
    rw [sub_eq_add_neg,neg_neg,add_comm,←sub_eq_add_neg]

private theorem swap4 (a b c d:α) : (a+b)+(c+d)=(a+c)+(b+d) := by
  calc
    (a+b)+(c+d)=a+(b+(c+d)) := add_assoc _ _ _
    _=a+(c+(b+d)) := congrArg (fun z=>a+z) (by rw [←add_assoc b c d,add_comm b c,add_assoc c b d])
    _=(a+c)+(b+d) := (add_assoc _ _ _).symm

theorem lengthAddLEExact (s t:Option (NonemptyInterval α)) : lengthCF (addCF s t)≤lengthCF s+lengthCF t := by
  obtain hs|⟨x,hs⟩:=caseTag cert s
  · subst s;change 0≤0+lengthCF t;rw [zero_add];exact lengthNonnegExact t
  subst s
  obtain ht|⟨y,ht⟩:=caseTag cert t
  · subst t;change 0≤lengthCF (some x)+0;rw [add_zero];exact lengthNonnegExact (some x)
  subst t
  change x.snd+y.snd-(x.fst+y.fst)≤(x.snd-x.fst)+(y.snd-y.fst)
  apply le_of_eq
  simp only [sub_eq_add_neg,neg_add_rev]
  calc
    (x.snd+y.snd)+(-y.fst + -x.fst) = (x.snd+y.snd)+(-x.fst + -y.fst) := congrArg (fun a=>x.snd+y.snd+a) (add_comm _ _)
    _ = (x.snd + -x.fst)+(y.snd + -y.fst) := swap4 _ _ _ _

theorem lengthSubLEExact (s t:Option (NonemptyInterval α)) : lengthCF (subCF s t)≤lengthCF s+lengthCF t := by
  obtain hs|⟨x,hs⟩:=caseTag cert s
  · subst s;change 0≤0+lengthCF t;rw [zero_add];exact lengthNonnegExact t
  subst s
  obtain ht|⟨y,ht⟩:=caseTag cert t
  · subst t;change 0≤lengthCF (some x)+0;rw [add_zero];exact lengthNonnegExact (some x)
  subst t
  change x.snd-y.fst-(x.fst-y.snd)≤(x.snd-x.fst)+(y.snd-y.fst)
  apply le_of_eq
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  calc
    (x.snd + -y.fst) + (y.snd + -x.fst) = (x.snd+y.snd)+(-y.fst + -x.fst) := swap4 _ _ _ _
    _ = (x.snd+y.snd)+(-x.fst + -y.fst) := congrArg (fun a=>x.snd+y.snd+a) (add_comm _ _)
    _ = (x.snd + -x.fst)+(y.snd + -y.fst) := (swap4 _ _ _ _).symm
end Peanlib.CloudIntervalLengthNormalized
