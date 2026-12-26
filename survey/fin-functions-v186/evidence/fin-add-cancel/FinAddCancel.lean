import Replay
import GraphHost
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinAddCancel
open Peanlib.Compare
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev NEx (P:Nat→Prop) := (∀ n,P n→False)→False
abbrev NP (P Q:Prop):=(P→Q→False)→False
abbrev MD (n a b:Nat) := NEx fun u=>NEx fun v=>a+n*u=b+n*v
abbrev LeftLaw := ∀ n a b k:Nat,nle (a+1) n→nle (b+1) n→MD n (k+a) (k+b)→a=b
abbrev RightLaw := ∀ n a b k:Nat,nle (a+1) n→nle (b+1) n→MD n (a+k) (b+k)→a=b
theorem cert : NP LeftLaw RightLaw := Replay.exportedNegative

theorem leftCF {n:Nat}(k a b:Fin n)(h:Fin.add k a=Fin.add k b):a=b := by
  apply Fin.eq_of_val_eq
  apply Stable.take
  intro deny;apply cert;intro law _
  have he:(k.val+a.val)%n=(k.val+b.val)%n:=congrArg Fin.val h
  exact deny (law n a.val b.val k.val ((nltIff _ _).mpr a.isLt) ((nltIff _ _).mpr b.isLt) ((nModEqIff _ _ _).mpr he))
theorem rightCF {n:Nat}(k a b:Fin n)(h:Fin.add a k=Fin.add b k):a=b := by
  apply Fin.eq_of_val_eq
  apply Stable.take
  intro deny;apply cert;intro _ law
  have he:(a.val+k.val)%n=(b.val+k.val)%n:=congrArg Fin.val h
  exact deny (law n a.val b.val k.val ((nltIff _ _).mpr a.isLt) ((nltIff _ _).mpr b.isLt) ((nModEqIff _ _ _).mpr he))
theorem exact_instIsCancelAdd (n:Nat):@IsCancelAdd (Fin n) Fin.instAdd where
  add_left_cancel a b c h:=leftCF a b c h
  add_right_cancel a b c h:=rightCF a b c h
end Peanlib.FinAddCancel
#print axioms Peanlib.FinAddCancel.cert
#print axioms Peanlib.FinAddCancel.exact_instIsCancelAdd
