import LucasSupport
import OrderPrimeIsoFormal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.OrderPrimeSemantic
open Peanlib.LucasSupport Peanlib.ENatPow Peanlib.Compare Peanlib.ZModInt Peanlib.SignedBits
abbrev OrdG (m g d:Nat) : Prop := nPair (nle 1 d) (∀ k:Nat,nPair (Period m g k→nDvd d k) (nDvd d k→Period m g k))
abbrev Coded : Prop := ∀ p n Q m:Nat,NPr p→nle 3 p→PowG p n Q→PowG p n.succ m→OrdG m p.succ Q
abbrev Raw : Prop := ∀ {p:Nat},p.Prime→p≠2→∀ n:Nat,orderOf (1+p : ZMod (p^(n+1)))=p^n
theorem codedTarget : Coded := Peanlib.OrderPrimeIsoFormal.exportedNegative
theorem periodResidue (m g k:Nat) : Period m g k ↔ Nat.pow g k%m=1%m := by
  constructor
  · intro h
    cases Nat.decEq (Nat.pow g k%m) (1%m) with
    | isTrue yes => exact yes
    | isFalse no =>
      exfalso
      apply h
      intro z hz
      apply hz
      intro hp hm
      have he : z=Nat.pow g k := (powGraph _ _ _).mp hp
      exact no ((congrArg (·%m) he.symm).trans ((nModEqIff _ _ _).mp hm))
  · intro h no
    apply no (Nat.pow g k)
    intro f
    exact f (powReal _ _) ((nModEqIff _ _ _).mpr h)
theorem periodNative (m g k:Nat) : Period m g k ↔ (g:ZMod m)^k=1 := by
  calc
    Period m g k ↔ Nat.pow g k%m=1%m := periodResidue m g k
    _ ↔ ((Nat.pow g k:Nat):ZMod m)=((1:Nat):ZMod m) := (ZMod.natCast_eq_natCast_iff' (Nat.pow g k) 1 m).symm
    _ ↔ (g:ZMod m)^k=1 := by
      change ((g^k:Nat):ZMod m)=((1:Nat):ZMod m) ↔ (g:ZMod m)^k=1
      rw [Nat.cast_pow,Nat.cast_one]
theorem nPairClassical {P Q:Prop} : nPair P Q ↔ P∧Q := by
  classical
  constructor
  · intro h
    by_contra no
    exact h (fun p q=>no ⟨p,q⟩)
  · rintro ⟨p,q⟩ f
    exact f p q
theorem ordToNative (m g d:Nat) (H:OrdG m g d) : orderOf (g:ZMod m)=d := by
  have hh := (nPairClassical.mp H).2
  have law (k:Nat) : Period m g k ↔ nDvd d k := by
    exact ⟨(nPairClassical.mp (hh k)).1,(nPairClassical.mp (hh k)).2⟩
  have a : orderOf (g:ZMod m)∣d :=
    orderOf_dvd_iff_pow_eq_one.mpr ((periodNative m g d).mp ((law d).mpr ((nDvdIff _ _).mpr (Nat.dvd_refl d))))
  have b : d∣orderOf (g:ZMod m) :=
    (nDvdIff _ _).mp ((law _).mp ((periodNative m g _).mpr (pow_orderOf_eq_one (g:ZMod m))))
  exact Nat.dvd_antisymm a b
theorem ordFromNative (m g d:Nat) (hd:0<d) (H:orderOf (g:ZMod m)=d) : OrdG m g d := by
  intro f
  apply f ((nleIff _ _).mpr hd)
  intro k no
  apply no
  · intro per
    have dv := orderOf_dvd_iff_pow_eq_one.mpr ((periodNative m g k).mp per)
    exact (nDvdIff _ _).mpr (H ▸ dv)
  · intro dv
    apply (periodNative m g k).mpr
    exact orderOf_dvd_iff_pow_eq_one.mp (H.symm ▸ ((nDvdIff _ _).mp dv))
theorem codedToRaw (H:Coded) : Raw := by
  intro p hp hp2 n
  have h3 : 3≤p := Nat.lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hc := H p n (Nat.pow p n) (Nat.pow p n.succ) (prToGraph p hp) ((nleIff _ _).mpr h3) (powReal p n) (powReal p n.succ)
  have e := ordToNative (Nat.pow p n.succ) p.succ (Nat.pow p n) hc
  change orderOf (1+(p:ZMod (Nat.pow p n.succ)))=Nat.pow p n
  calc
    _ = orderOf (p.succ : ZMod (Nat.pow p n.succ)) := congrArg orderOf (by rw [Nat.cast_succ,add_comm])
    _ = _ := e
theorem rawToCoded (H:Raw) : Coded := by
  intro p n Q m hp h3 hq hm
  have pPrime : p.Prime := prFromGraph p hp
  have p3 : 3≤p := (nleIff _ _).mp h3
  have p2 : p≠2 := Nat.ne_of_gt p3
  have Qeq : Q=Nat.pow p n := (powGraph _ _ _).mp hq
  have meq : m=Nat.pow p n.succ := (powGraph _ _ _).mp hm
  have positive : 0<Nat.pow p n := Nat.pow_pos pPrime.pos
  have e : orderOf (p.succ : ZMod (Nat.pow p n.succ))=Nat.pow p n := by
    change orderOf ((p+1:Nat):ZMod (p^(n+1)))=p^n
    rw [Nat.cast_add,Nat.cast_one]
    exact (congrArg orderOf (add_comm (p:ZMod (p^(n+1))) 1)).trans (H pPrime p2 n)
  exact Eq.mp (congrArg (fun q=>OrdG m p.succ q) Qeq.symm)
    (Eq.mp (congrArg (fun k=>OrdG k p.succ (Nat.pow p n)) meq.symm) (ordFromNative _ _ _ positive e))
theorem closedSemanticEquivalence : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.OrderPrimeSemantic
#print axioms Peanlib.OrderPrimeSemantic.codedTarget
#print axioms Peanlib.OrderPrimeSemantic.periodResidue
#print axioms Peanlib.OrderPrimeSemantic.rawToCoded
#print axioms Peanlib.OrderPrimeSemantic.codedToRaw
#print axioms Peanlib.OrderPrimeSemantic.closedSemanticEquivalence
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let s ← getConstInfo `ZMod.orderOf_one_add_prime
  let .ok true := Kernel.isDefEq env {} s.type (mkConst `Peanlib.OrderPrimeSemantic.Raw) | throwError "actual raw full theorem type mismatch"
  logInfo "actual full source kernel-defeq to raw semantic theorem"
