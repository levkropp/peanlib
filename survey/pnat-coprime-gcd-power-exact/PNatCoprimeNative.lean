import LTEValuationHost
import Mathlib.Data.PNat.Prime
namespace Peanlib.PNatCoprimeNative
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
theorem gcdPositive (a b:PNat) : 0<Nat.gcd a.val b.val := by
  apply Nat.zero_lt_of_ne_zero
  intro h
  have hd := (gcdGreatest a.val b.val).1
  obtain ⟨k,eq⟩ := hd
  rw [h,Nat.zero_mul] at eq
  exact (Nat.ne_of_gt a.property) eq
def pGcd (m n : PNat) : PNat := ⟨Nat.gcd m.val n.val, gcdPositive m n⟩
def pOne : PNat := ⟨1,Nat.succ_pos 0⟩
def pMul (m n : PNat) : PNat := ⟨m.val*n.val,Nat.mul_pos m.property n.property⟩
abbrev PC (m n : PNat) := pGcd m n=pOne
abbrev G (a b g : Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d,nDvd d a→nDvd d b→nDvd d g))
abbrev C (a b : Nat) := ∀ d,nDvd d a→nDvd d b→d=1
abbrev PowTotal := ∀ a n,nEx (nTrace (fun _ x=>x*a) n)
abbrev GcdLaw := ∀ a b c x y z : Nat,C b c→G a b x→G a c y→G a (b*c) z→z=x*y
abbrev PowLaw := ∀ a b k l x y : Nat,C a b→nTrace (fun _ x=>x*a) k x→nTrace (fun _ x=>x*b) l y→C x y
abbrev Bundle := nPair PowTotal (nPair GcdLaw PowLaw)

theorem pCoprimeGraph {m n : PNat} (h : PC m n) : C m.val n.val :=
  (nCoprimeIff _ _).mpr (congrArg Subtype.val h)

theorem gcdSource (laws : Bundle) (k : PNat) {m n : PNat} (h : PC m n) :
    pGcd k (pMul m n)=pMul (pGcd k m) (pGcd k n) := by
  apply Subtype.eq
  change Nat.gcd k.val (m.val*n.val)=Nat.gcd k.val m.val * Nat.gcd k.val n.val
  apply Decidable.byContradiction; intro deny
  apply laws; intro _ rest; apply rest; intro l _
  exact deny (l k.val m.val n.val _ _ _ (pCoprimeGraph h)
    ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl) ((nGcdIff _ _ _).mpr rfl))

theorem powSource (laws : Bundle) {m n : PNat} (k l : Nat) (h : PC m n) :
    Nat.Coprime (Nat.pow m.val k) (Nat.pow n.val l) := by
  change Nat.gcd (Nat.pow m.val k) (Nat.pow n.val l)=1
  apply Decidable.byContradiction; intro deny
  apply laws; intro total rest; apply rest; intro _ law
  exact deny ((nCoprimeIff _ _).mp (law m.val n.val k l _ _ (pCoprimeGraph h)
    ((nPowerIff total _ _ _).mpr rfl) ((nPowerIff total _ _ _).mpr rfl)))

end Peanlib.PNatCoprimeNative
#print axioms Peanlib.PNatCoprimeNative.gcdSource
#print axioms Peanlib.PNatCoprimeNative.powSource
