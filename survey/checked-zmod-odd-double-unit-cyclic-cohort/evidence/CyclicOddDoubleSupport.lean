import CyclicTwoPowSupport
import ZModMapSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicOddDoubleSupport
open Peanlib.CyclicSupport Peanlib.CyclicFixedExact Peanlib.CyclicTwoPowSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ENatPow Peanlib.Compare Peanlib.SignedBits
abbrev OddG (n:Nat) : Prop := (∀ a:Nat,n=2*a+1→False)→False
abbrev InG (n:Nat) : Prop := ∀ a b x y:Nat,U (2*n) a b → U (2*n) x y → NM n a x → a=x
abbrev LiftG (n:Nat) : Prop := ∀ a b:Nat,U n a b → NEx fun x=>NEx fun y=>nPair (U (2*n) x y) (nPair (NM n x a) (NM n y b))
abbrev ReachG (m g h x:Nat) : Prop := NEx fun k=>NEx fun z=> ((nPair (PowG g k z) (NM m z x)→False)→nPair (PowG h k z) (NM m z x))
abbrev CycG (m:Nat) : Prop := NEx fun g=>NEx fun h=>nPair (U m g h) (∀ x y:Nat,U m x y→ReachG m g h x)
abbrev FullCert : Prop := ∀ n:Nat,OddG n→nPair (InG n) (nPair (LiftG n) (nPair (CycG (2*n)→CycG n) (CycG n→CycG (2*n))))
abbrev cleanOdd (n:Nat) := ∃ a:Nat,n=2*a+1
theorem oddToG (n:Nat) (h:cleanOdd n) : OddG n := fun f=>let ⟨a,e⟩:=h; f a e
theorem getInj (C:FullCert) (n:Nat) (hn:cleanOdd n) : InG n := by
  intro a b x y hu hv hm
  cases Nat.decEq a x with
  | isTrue h => exact h
  | isFalse h =>
    exact False.elim (C n (oddToG n hn) (fun inj _=>h (inj a b x y hu hv hm)))
theorem getLift (C:FullCert) (n:Nat) (hn:cleanOdd n) : LiftG n := by
  intro a b hu no
  exact C n (oddToG n hn) (fun _ rest=>rest (fun lift _=>lift a b hu no))
def doubleMap (m:Nat) : zunits (2*m.succ)→zunits m.succ :=
  zunitsMap splitCert (2*m.succ) m.succ ⟨2,Nat.mul_comm 2 m.succ⟩
theorem mapVal (m:Nat) (a:zunits (2*m.succ)) : (doubleMap m a).val.val = a.val.val % m.succ := rfl
theorem mapPowVal (m k:Nat) (a:ZMod (2*m.succ)) :
    zcastZ (2*m.succ) m.succ (zpow (2*m.succ) k a) = zpow m.succ k (zcastZ (2*m.succ) m.succ a) := by
  induction k with
  | zero => rw [zpowZeroCF,zpowZeroCF]; exact zcastMapOneCF splitCert _ _ ⟨2,Nat.mul_comm 2 m.succ⟩
  | succ k ih => rw [zpowSuccCF,zpowSuccCF,zcastMapMulCF splitCert _ _ ⟨2,Nat.mul_comm 2 m.succ⟩,ih]
theorem mapIntPow (m:Nat) (g:zunits (2*m.succ)) (k:Int) :
    doubleMap m (uIntPow (2*m.succ) g k) = uIntPow m.succ (doubleMap m g) k := by
  apply unitExt
  cases k with
  | ofNat k => exact mapPowVal m k g.val
  | negSucc k => exact mapPowVal m k.succ g.inv
theorem mapInj (C:FullCert) (m:Nat) (hn:cleanOdd m.succ) (a b:zunits (2*m.succ)) (E:doubleMap m a=doubleMap m b) : a=b := by
  apply unitExt
  apply finEqCF
  have ev : a.val.val%m.succ=b.val.val%m.succ := congrArg (fun u:zunits m.succ=>u.val.val) E
  exact getInj C m.succ hn a.val.val a.inv.val b.val.val b.inv.val
    (unitGraph (2*m.succ-1) a) (unitGraph (2*m.succ-1) b) ((nModEqIff _ _ _).mpr ev)
theorem mapSurj (C:FullCert) (m:Nat) (hn:cleanOdd m.succ) (a:zunits m.succ) :
    ∃ b:zunits (2*m.succ),doubleMap m b=a := by
  let N := 2*m.succ
  let P := fun x y : Nat => (x*y)%N=1%N ∧ x%m.succ=a.val.val%m.succ ∧ y%m.succ=a.inv.val%m.succ
  let d := boundedExDec (fun x=>∃ y:Nat,y<N∧P x y) (fun x=>boundedExDec (P x) (fun y=>inferInstanceAs (Decidable (P x y))) N) N
  cases d with
  | isFalse no =>
    exfalso
    apply getLift C m.succ hn a.val.val a.inv.val (unitGraph m a)
    intro x hx
    apply hx
    intro y hy
    apply hy
    intro hu rest
    apply rest
    intro h1 h2
    have props := (UIff _ _ _).mp hu
    exact no ⟨x,props.1,y,props.2.1,props.2.2,(nModEqIff _ _ _).mp h1,(nModEqIff _ _ _).mp h2⟩
  | isTrue ok =>
    obtain ⟨x,hx,y,hy,hm,ha,hb⟩:=ok
    let b : zunits (2*m.succ) := targetUnit (2*m.succ-1) x y ((UIff _ _ _).mpr ⟨hx,hy,hm⟩)
    refine ⟨b,unitExt (finEqCF _ _ ?_)⟩
    exact ha.trans (smallModPACF splitCert _ _ a.val.isLt)
theorem doubleCF (C:FullCert) (n:Nat) (hn:cleanOdd n) : cleanCyclic (2*n) ↔ cleanCyclic n := by
  cases n with
  | zero => obtain ⟨k,h⟩:=hn; exact False.elim (Nat.noConfusion h)
  | succ m =>
    constructor
    · rintro ⟨g,surj⟩
      refine @IsCyclic.mk (zunits m.succ) (cleanUnitPow m.succ) ⟨doubleMap m g,?_⟩
      intro a
      obtain ⟨b,hb⟩:=mapSurj C m hn a
      obtain ⟨j,hj⟩:=surj b
      exact ⟨j,(mapIntPow m g j).symm.trans ((congrArg (doubleMap m) hj).trans hb)⟩
    · rintro ⟨g,surj⟩
      obtain ⟨b,hb⟩:=mapSurj C m hn g
      refine @IsCyclic.mk (zunits (2*m.succ)) (cleanUnitPow (2*m.succ)) ⟨b,?_⟩
      intro a
      obtain ⟨j,hj⟩:=surj (doubleMap m a)
      refine ⟨j,mapInj C m hn _ _ ?_⟩
      exact (mapIntPow m b j).trans ((congrArg (fun t=>uIntPow m.succ t j) hb).trans hj)
end Peanlib.CyclicOddDoubleSupport
#print axioms Peanlib.CyclicOddDoubleSupport.getInj
#print axioms Peanlib.CyclicOddDoubleSupport.getLift
#print axioms Peanlib.CyclicOddDoubleSupport.mapInj
#print axioms Peanlib.CyclicOddDoubleSupport.mapSurj
#print axioms Peanlib.CyclicOddDoubleSupport.doubleCF
