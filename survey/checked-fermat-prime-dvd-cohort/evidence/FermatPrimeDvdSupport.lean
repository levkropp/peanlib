import FermatIntEquivSupport
import IntPrimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatPrimeDvd
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntXgcd Peanlib.Compare Peanlib.ENatPow Peanlib.FermatBasic Peanlib.FermatIntEquiv Peanlib.SignedMagnitude Peanlib.SignedEncoding
theorem primeGraph (p:Int) (hp:iPrime p) :
    ((nle 2 p.natAbs → (∀ d : Nat, nDvd d p.natAbs → (d = 1 → False) → d = p.natAbs) → False) → False) := by
  let h := (intPrimeIffCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative p).mp hp
  apply (Peanlib.ENatPowCompare.nPrimeIff _).mpr
  refine ⟨znatPrimeLowerCF _ h,?_⟩
  intro d hd
  obtain ⟨w,hw⟩ := hd
  cases h.isUnit_or_isUnit (a:=d) (b:=w) hw with
  | inl hu=>exact Or.inl ((znatUnitOneCF d).mp hu)
  | inr hu=>exact Or.inr ((Nat.mul_one d).symm.trans ((congrArg (d*·) ((znatUnitOneCF w).mp hu)).symm.trans hw.symm))
theorem sumZeroGraph (a b c:Int) (h:Int.add (Int.add a b) c=0) :
    ((encode a).pos+(encode b).pos)+(encode c).pos=((encode a).neg+(encode b).neg)+(encode c).neg := by
  let A:=encode a
  let B:=encode b
  let C:=encode c
  have e:Eqv (rawAdd (rawAdd A B) C) ⟨0,0⟩ := (eqv_iff _ _).mpr (by
    calc
      decode (rawAdd (rawAdd A B) C)=Int.add (decode (rawAdd A B)) (decode C):=rawAdd_correct _ _
      _=Int.add (Int.add (decode A) (decode B)) (decode C):=congrArg (fun x=>Int.add x (decode C)) (rawAdd_correct _ _)
      _=Int.add (Int.add a (decode B)) (decode C):=congrArg (fun x=>Int.add (Int.add x (decode B)) (decode C)) (decode_encode a)
      _=Int.add (Int.add a b) (decode C):=congrArg (fun x=>Int.add (Int.add a x) (decode C)) (decode_encode b)
      _=Int.add (Int.add a b) c:=congrArg (Int.add (Int.add a b)) (decode_encode c)
      _=decode ⟨0,0⟩:=h)
  exact (Nat.add_zero _).symm.trans (e.trans (Nat.add_zero _))
end Peanlib.FermatPrimeDvd
#print axioms Peanlib.FermatPrimeDvd.primeGraph
#print axioms Peanlib.FermatPrimeDvd.sumZeroGraph
