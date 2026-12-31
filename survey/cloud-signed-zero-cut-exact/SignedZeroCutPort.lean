import GroupZeroPowerPort
namespace Peanlib.CloudSignedZeroCut
open Peanlib.CloudGroupZeroPower
universe u
variable {G:Type u} [g:GroupWithZero G]
local instance (priority:=4000) cleanM : Monoid G := g.toMonoidWithZero.toMonoid
local instance (priority:=4000) cleanOne : One G := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanZero : Zero G := g.toMonoidWithZero.toMulZeroOneClass.toMulZeroClass.toZero
local instance (priority:=4000) cleanZpow : ZPow G := g.toDivInvMonoid.toZPow
local instance (priority:=4000) cleanD : DivInvMonoid G := g.toDivInvMonoid
theorem signedZeroCond (n:Int) : (0:G)^n=if n=0 then 1 else 0 := by
  cases n with
  | ofNat k=>
    cases k with
    | zero=>exact DivInvMonoid.zpow_zero' 0
    | succ k=>exact zeroSigned _ (fun h=>Nat.noConfusion (Int.ofNat.inj h))
  | negSucc k=>exact zeroSigned _ (fun h=>nomatch h)
private theorem oneNZ : (1:G)≠0 := by
  intro e
  obtain ⟨x,y,hxy⟩:=g.toNontrivial.exists_pair_ne
  have e0 (z:G):z=0:=by
    calc z=z*1:=(mul_one z).symm
      _=z*0:=congrArg (fun u:G=>z*u) e
      _=0:=mul_zero z
  exact hxy ((e0 x).trans (e0 y).symm)
theorem signedZeroOne {n:Int} : (0:G)^n=1↔n=0 := by
  constructor
  · intro h;cases n with
    | ofNat k=>
      cases k with
      | zero=>rfl
      | succ k=>exact False.elim (oneNZ ((zeroSigned _ (fun e=>Nat.noConfusion (Int.ofNat.inj e))).symm.trans h |>.symm))
    | negSucc k=>exact False.elim (oneNZ ((zeroSigned (Int.negSucc k) (fun e=>nomatch e)).symm.trans h |>.symm))
  · intro h;subst n;exact DivInvMonoid.zpow_zero' 0
end Peanlib.CloudSignedZeroCut
