import Arithmetic
import RatIntDivGraph
import NNRatProductSupport
import Mathlib.Data.Int.GCD
namespace Peanlib.IntGcdDivAliases
open Peanlib.Compare Peanlib.SignedDiv Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatSignedNormalizeBridge
set_option linter.deprecated false
set_option linter.auxLemma false

-- The genuine PA theorem supplies scaling of the greatest-common-divisor graph
-- by a natural factor, including factor zero.
theorem scale (x y k : Nat) : Nat.gcd (k*x) (k*y)=k*Nat.gcd x y := by
  exact (gcdFromGraph (Replay.arithmetic x y (Nat.gcd x y) k (gcdGraph x y))).symm

theorem absQuotScale (a c : Int) (h : c ∣ a) :
    c.natAbs*(a/c).natAbs=a.natAbs :=
  (absMul c (a/c)).symm.trans (congrArg Int.natAbs (edivExact c a h).symm)

theorem gcd_div {a b c : Int} (ha : c∣a) (hb : c∣b) :
    Int.gcd (a/c) (b/c)=Int.gcd a b / c.natAbs := by
  let k:=c.natAbs
  let u:=(a/c).natAbs
  let v:=(b/c).natAbs
  have ea : k*u=a.natAbs := absQuotScale a c ha
  have eb : k*v=b.natAbs := absQuotScale b c hb
  have E : k*Nat.gcd u v=Nat.gcd a.natAbs b.natAbs :=
    (scale u v k).symm.trans (congrArg₂ Nat.gcd ea eb)
  change Nat.gcd u v = Nat.gcd a.natAbs b.natAbs / k
  by_cases z : k=0
  · have cz : c=0 := natAbsZero z
    have eu : u=0 := congrArg Int.natAbs ((congrArg (Int.ediv a) cz).trans (Peanlib.SignedDiv.divZero a))
    have ev : v=0 := congrArg Int.natAbs ((congrArg (Int.ediv b) cz).trans (Peanlib.SignedDiv.divZero b))
    rw [eu,ev,z]
    exact (Peanlib.Compare.byZero _).symm
  · have hk : 0<k := Nat.pos_of_ne_zero z
    have divs : k∣Nat.gcd a.natAbs b.natAbs := ⟨Nat.gcd u v,E.symm⟩
    exact mulCancel hk (E.trans (mulQuot divs).symm)

theorem gcd_div_gcd_div_gcd {i j : Int} (h : 0<Int.gcd i j) :
    Int.gcd (i/Int.ofNat (Int.gcd i j)) (j/Int.ofNat (Int.gcd i j))=1 := by
  let g := Int.gcd i j
  have D := Peanlib.Compare.gcdGreatest i.natAbs j.natAbs
  have hi : Int.ofNat g ∣ i := absDvdToInt ((dvdIff _ _).mpr D.1)
  have hj : Int.ofNat g ∣ j := absDvdToInt ((dvdIff _ _).mpr D.2.1)
  have e := gcd_div hi hj
  have d : g/g=1 := mulCancel h ((mulQuot (dvdSelf g)).trans (Nat.mul_one g).symm)
  exact e.trans d

end Peanlib.IntGcdDivAliases
#print axioms Peanlib.IntGcdDivAliases.scale
#print axioms Peanlib.IntGcdDivAliases.gcd_div
#print axioms Peanlib.IntGcdDivAliases.gcd_div_gcd_div_gcd
