import FinXorNumGraph
import Mathlib.Data.Nat.Basic
namespace Peanlib.NatBoundedIndExact
open Peanlib.Compare
abbrev SubGraph (x y z:Nat) := nPair (nle y x→y+z=x) (nle x y→z=0)
abbrev Cert := ∀ x y z:Nat,SubGraph x y z→nle y x→y+z=x
 theorem decode (c:Cert) {m n:Nat} (h:m≤n):m+(n-m)=n := c n m (n-m) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)
 theorem leInd (c:Cert) {m:Nat} {P:∀ n:Nat,m≤n→Prop} (base:P m m.le_refl) (succ:∀ n hmn,P n hmn→P (n+1) (Nat.le_succ_of_le hmn)) : ∀ n hmn,P n hmn := by
  intro n hn
  have walk:∀ d:Nat,∀ h:m≤m+d,P (m+d) h := by
    intro d
    induction d with
    | zero => intro h; exact base
    | succ d ih => intro h; exact succ (m+d) (Nat.le_add_right _ _) (ih (Nat.le_add_right _ _))
  exact (Eq.mp (congrArg (fun n=>∀ h:m≤n,P n h) (decode c hn)) (walk (n-m))) hn
 theorem setBounded (c:Cert) {k n:Nat} {S:Set Nat} (hk:k∈S) (step:∀ m:Nat,m∈S→m+1∈S) (h:k≤n):n∈S :=
  leInd c (P:=fun n _=>n∈S) hk (fun m _=>step m) n h
 theorem setAll (c:Cert) {S:Set Nat} (h0:0∈S) (step:∀ m:Nat,m∈S→m+1∈S) (n:Nat):n∈S :=
  setBounded c h0 step (Nat.zero_le n)
end Peanlib.NatBoundedIndExact
#print axioms Peanlib.NatBoundedIndExact.leInd
#print axioms Peanlib.NatBoundedIndExact.setBounded
#print axioms Peanlib.NatBoundedIndExact.setAll
