import FinTableBase
import Mathlib.Data.Nat.Init
namespace Peanlib.NatStrongIndExact
open Peanlib.FinTableBase
abbrev Cert := NPair (∀ m n:Nat,NLt m n.succ→(m=n→False)→NLt m n) (∀ m n:Nat,NLe m n→NLt m n.succ)
 theorem split (c:Cert) {m n:Nat} (h:m<n.succ) (e:m≠n):m<n := (nLtIff _ _).mp (fun no=>c (fun a _=>a m n ((nLtIff _ _).mpr h) e no))
 theorem advance (c:Cert) {m n:Nat} (h:m≤n):m<n.succ := (nLtIff _ _).mp (fun no=>c (fun _ t=>t m n ((nLeIff _ _).mpr h) no))
 theorem strong (c:Cert) {p:Nat→Prop} (n:Nat) (h:∀ n, (∀ m<n,p m)→p n):p n := by
  have before:∀ k m:Nat,m<k→p m := by
    intro k
    induction k with
    | zero => intro m hm; exact False.elim (Nat.not_lt_zero _ hm)
    | succ k ih =>
      intro m hm
      by_cases e:m=k
      · exact e.symm ▸ h k (fun m hmk=>ih m hmk)
      · exact ih m (split c hm e)
  exact h n (before n)
 theorem caseStrong (c:Cert) {p:Nat→Prop} (a:Nat) (hz:p 0) (hi:∀ n,(∀ m≤n,p m)→p (n+1)):p a := by
  apply strong c a
  intro n ih
  cases n with
  | zero => exact hz
  | succ n => exact hi n (fun m hm=>ih m (advance c hm))
end Peanlib.NatStrongIndExact
#print axioms Peanlib.NatStrongIndExact.strong
#print axioms Peanlib.NatStrongIndExact.caseStrong
