import CyclicSupport
import ENatPowSupport
import IntPrimeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.LucasSupport
open Peanlib.CyclicSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ENatPow Peanlib.Compare Peanlib.SignedBits Peanlib.IntPrime
abbrev NPr (n:Nat) : Prop := (nle 2 n → (∀ d:Nat, ((∀ k:Nat,d*k=n→False)→False) → (d=1→False) → d=n)→False)→False
abbrev M (m x y:Nat) := (∀ u:Nat, ((∀ v:Nat,x+m*u=y+m*v→False)→False)→False)→False
abbrev Per (m a n:Nat) : Prop := (∀ z:Nat, (PowG a n z → M m z 1→False)→False → False) → False
-- The outer existential's body is the translated conjunction.
abbrev Period (m a n:Nat) : Prop := (∀ z:Nat, ((PowG a n z → M m z 1→False)→False) → False) → False
abbrev NoReduced (m a n:Nat) : Prop := ∀ q k z:Nat, NPr q→nDvd q n→nQuot n q k→PowG a k z→M m z 1→False
theorem prToGraph (p:Nat) (h:znatPrime p) : NPr p := by
  apply (Peanlib.ENatPowCompare.nPrimeIff p).mpr
  exact ⟨znatPrimeLowerCF p h,fun d hd=>primeNatDvdCF p d h hd⟩
theorem prFromGraph (p:Nat) (h:NPr p) : znatPrime p := by
  have hp := (Peanlib.ENatPowCompare.nPrimeIff p).mp h
  refine primeFromNoSmallXCF p hp.1 ?_
  rintro ⟨d,hlo,hhi,hd⟩
  cases hp.2 d hd with
  | inl e => exact Nat.not_lt_of_ge (Nat.le_of_eq e) hhi
  | inr e => exact Nat.ne_of_lt hlo e
theorem primeTwo : znatPrime 2 := primeFromNoSmallXCF 2 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  (by rintro ⟨d,hl,hm,_⟩; exact Nat.not_lt_of_ge hm hl)
theorem powResidue (m k:Nat) (a:ZMod m.succ) : zpow m.succ k a=zone m.succ ↔ Nat.pow a.val k%m.succ=1%m.succ := by
  have E:=zmodPowValCF splitCert m.succ k a (fun h=>Nat.noConfusion h)
  exact ⟨fun h=>E.symm.trans (congrArg Fin.val h), fun h=>finEqCF _ _ (E.trans h)⟩
theorem periodGraph (m k:Nat) (a:ZMod m.succ) (ha:zpow m.succ k a=zone m.succ) : Period m.succ a.val k := by
  intro no
  apply no (Nat.pow a.val k)
  intro f
  exact f (powReal a.val k) ((nModEqIff _ _ _).mpr ((powResidue m k a).mp ha))
theorem reducedGraph (m k:Nat) (a:ZMod m.succ)
    (hd:∀ q:Nat,znatPrime q→q∣k→zpow m.succ (k/q) a≠zone m.succ) : NoReduced m.succ a.val k := by
  intro q d z hpr hdiv hquot hpow hm
  apply hd q (prFromGraph q hpr) ((nDvdIff _ _).mp hdiv)
  apply (powResidue m (k/q) a).mpr
  have E:d=k/q := (ndivIff _ _ _).mp hquot
  have Z:z=Nat.pow a.val d := (powGraph _ _ _).mp hpow
  exact (congrArg (fun t=>Nat.pow a.val t%m.succ) E.symm).trans ((congrArg (fun t=>t%m.succ) Z.symm).trans ((nModEqIff _ _ _).mp hm))
abbrev Cert : Prop := ∀ m a n:Nat, m=n.succ→nle 1 n→Period m a n→NoReduced m a n→NPr m
theorem lucasCF (C:Cert) (p:Nat) (a:ZMod p) (ha:zpow p (p-1) a=zone p)
  (hd:∀ q:Nat,znatPrime q→q∣p-1→zpow p ((p-1)/q) a≠zone p) : znatPrime p := by
  cases p with
  | zero => exact False.elim (hd 2 primeTwo (dvdToZero 2) (zpowZeroCF 0 a))
  | succ p =>
    cases p with
    | zero => exact False.elim (hd 2 primeTwo (dvdToZero 2) (zpowZeroCF 1 a))
    | succ n =>
      apply prFromGraph
      exact C n.succ.succ a.val n.succ rfl ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le n)))
        (periodGraph n.succ n.succ a ha) (reducedGraph n.succ n.succ a hd)
end Peanlib.LucasSupport
#print axioms Peanlib.LucasSupport.prToGraph
#print axioms Peanlib.LucasSupport.prFromGraph
#print axioms Peanlib.LucasSupport.primeTwo
#print axioms Peanlib.LucasSupport.periodGraph
#print axioms Peanlib.LucasSupport.reducedGraph
#print axioms Peanlib.LucasSupport.lucasCF
