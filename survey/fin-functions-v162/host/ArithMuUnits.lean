import ArithMuProduct
import Lean.Util.CollectAxioms
namespace Peanlib.ArithMuUnits
open Peanlib.ArithMuInv Peanlib.ArithMuProduct Peanlib.ArithMu Peanlib.ArithExpansion
universe u v

abbrev dMon {R:Type u} [CommGroupWithZero R] : DivInvMonoid R := GroupWithZero.toDivInvMonoid (self:=inferInstance)
abbrev UnitR {R:Type u} [CommGroupWithZero R] := @Units R (dMon (R:=R)).toMonoid

def invCF {R:Type u} [CommGroupWithZero R] (a:R) : R := @Inv.inv R (dMon (R:=R)).toInv a

def zpowCF {R:Type u} [CommGroupWithZero R] (a:R) (z:Int) : R := @ZPow.zpow R (dMon (R:=R)).toZPow z a

def unitOf {R:Type u} [CommGroupWithZero R] (a:R) (ha:a≠0) : UnitR (R:=R) :=
  ⟨a,invCF a, GroupWithZero.mul_inv_cancel a ha,(mul_comm _ _).trans (GroupWithZero.mul_inv_cancel a ha)⟩

def unitOne {R:Type u} [CommGroupWithZero R] : UnitR (R:=R) :=
  let m:= (dMon (R:=R)).toMonoid
  let o:= @One.one R m.toOne
  ⟨o,o,@one_mul R m.toMulOneClass o,@one_mul R m.toMulOneClass o⟩

def unitMul {R:Type u} [CommGroupWithZero R] (a b:UnitR (R:=R)) : UnitR (R:=R) where
  val := a.val*b.val
  inv := b.inv*a.inv
  val_inv := by rw [mul_assoc,← mul_assoc b.val b.inv a.inv,b.val_inv,one_mul,a.val_inv]
  inv_val := by rw [mul_assoc,← mul_assoc a.inv a.val b.val,a.inv_val,one_mul,b.inv_val]

def unitInv {R:Type u} [CommGroupWithZero R] (a:UnitR (R:=R)) : UnitR (R:=R) := ⟨a.inv,a.val,a.inv_val,a.val_inv⟩

def unitPow {R:Type u} [CommGroupWithZero R] (n:Nat) (a:UnitR (R:=R)) : UnitR (R:=R) :=
  Nat.rec unitOne (fun _ x=>unitMul x a) n

def unitZPow {R:Type u} [CommGroupWithZero R] (z:Int) (a:UnitR (R:=R)) : UnitR (R:=R) :=
  match z with | .ofNat n=>unitPow n a | .negSucc n=>unitInv (unitPow (n+1) a)

@[instance_reducible] def cleanUnitsGroup {R:Type u} [CommGroupWithZero R] : CommGroup (UnitR (R:=R)) where
  mul := unitMul
  mul_assoc := fun a b c=>Units.ext (mul_assoc a.val b.val c.val)
  one := unitOne
  one_mul := fun a=>Units.ext (one_mul a.val)
  mul_one := fun a=>Units.ext (mul_one a.val)
  npow := unitPow
  npow_zero := fun _=>rfl
  npow_succ := fun _ _=>rfl
  inv := unitInv
  div := fun a b=>unitMul a (unitInv b)
  div_eq_mul_inv := fun _ _=>rfl
  zpow := unitZPow
  zpow_zero' := fun _=>rfl
  zpow_succ' := fun _ _=>rfl
  zpow_neg' := fun _ _=>rfl
  inv_mul_cancel := fun a=>Units.ext a.inv_val
  mul_comm := fun a b=>Units.ext (mul_comm a.val b.val)

def liftU {R:Type u} [CommGroupWithZero R] (f:Nat→R) (hf:∀ n:Nat,0<n→f n≠0) (n:Nat) : UnitR (R:=R) :=
  if h:0<n then unitOf (f n) (hf n h) else unitOne

theorem liftVal {R:Type u} [CommGroupWithZero R] (f:Nat→R) (hf:∀ n:Nat,0<n→f n≠0) (n:Nat) (hn:0<n) : (liftU f hf n).val=f n := by
  unfold liftU;rw [dif_pos hn];rfl

theorem liftInv {R:Type u} [CommGroupWithZero R] (f:Nat→R) (hf:∀ n:Nat,0<n→f n≠0) (n:Nat) (hn:0<n) : (liftU f hf n).inv=invCF (f n) := by
  unfold liftU;rw [dif_pos hn];rfl

theorem liftPowVal {R:Type u} [CommGroupWithZero R] (f:Nat→R) (hf:∀ n:Nat,0<n→f n≠0) (n:Nat) (hn:0<n) (z:Int)
    (hz:z=0∨z=1∨z=-1) : (unitZPow z (liftU f hf n)).val=zpowCF (f n) z := by
  rcases hz with rfl|rfl|rfl
  · exact (@DivInvMonoid.zpow_zero' R dMon (f n)).symm
  · change (@One.one R (dMon (R:=R)).toMonoid.toOne)*(liftU f hf n).val=zpowCF (f n) 1
    exact (@one_mul R (dMon (R:=R)).toMonoid.toMulOneClass _).trans ((liftVal f hf n hn).trans (@zpow_one R dMon (f n)).symm)
  · change (liftU f hf n).inv*(@One.one R (dMon (R:=R)).toMonoid.toOne)=zpowCF (f n) (-1)
    exact (@mul_one R (dMon (R:=R)).toMonoid.toMulOneClass _).trans ((liftInv f hf n hn).trans (@zpow_neg_one R dMon (f n)).symm)

def prodR {R:Type u} [CommGroupWithZero R] (l:List R) : R := @List.prod R (dMon (R:=R)).toMonoid.toMul (dMon (R:=R)).toMonoid.toOne l
theorem valListProduct {A:Type u} {R:Type v} [CommGroupWithZero R] (w:A→UnitR (R:=R)) (z:A→R) (l:List A)
    (h:∀ a∈l,(w a).val=z a) : (@List.prod (UnitR (R:=R)) (cleanUnitsGroup (R:=R)).toMonoid.toMul (cleanUnitsGroup (R:=R)).toMonoid.toOne (l.map w)).val=prodR (l.map z) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (w a).val*(@List.prod (UnitR (R:=R)) (cleanUnitsGroup (R:=R)).toMonoid.toMul (cleanUnitsGroup (R:=R)).toMonoid.toOne (l.map w)).val=z a*prodR (l.map z)
    rw [h a (.head _),ih (fun b hb=>h b (.tail _ hb))]

def PZero {R:Type u} [CommGroupWithZero R] (f:Nat→R) (n:Nat) := foldP f (divList n)
def KZero {R:Type u} [CommGroupWithZero R] (f:Nat→R) (n:Nat) := antiP (fun a b=>zpowCF (f b) (mu a)) (antiList n)

theorem valP {R:Type u} [CommGroupWithZero R] (f:Nat→R) (hf:∀ n:Nat,0<n→f n≠0) (n:Nat) :
    (@P (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU f hf) n).val=PZero f n :=
  valListProduct (liftU f hf) f (divList n) (fun d hd=>liftVal f hf d ((divMem n d).mp hd).1)

theorem valK {R:Type u} [CommGroupWithZero R] (f:Nat→R) (hf:∀ n:Nat,0<n→f n≠0) (n:Nat) (hn:0<n) :
    (@K (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU f hf) n).val=KZero f n :=
  valListProduct (fun p:Nat×Nat=>unitZPow (mu p.1) (liftU f hf p.2)) (fun p:Nat×Nat=>zpowCF (f p.2) (mu p.1)) (antiList n)
    (fun p hp=>liftPowVal f hf p.2 ((antiMem n (Nat.ne_of_gt hn) p).mp hp).2.1 (mu p.1) (certMuRange p.1))

theorem exactProdInvNZ {R:Type u} [CommGroupWithZero R] {f g:Nat→R}
    (hf:∀ n:Nat,0<n→f n≠0) (hg:∀ n:Nat,0<n→g n≠0) :
    (∀ n>0,PZero f n=g n)↔∀ n>0,KZero g n=f n := by
  have equiv := @exactProdInv (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU f hf) (liftU g hg)
  constructor
  · intro h n hn
    have hu : ∀ n>0,@P (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU f hf) n=liftU g hg n := by
      intro n hn
      apply Units.ext
      exact (valP f hf n).trans ((h n hn).trans (liftVal g hg n hn).symm)
    exact (valK g hg n hn).symm.trans ((congrArg Units.val (equiv.mp hu n hn)).trans (liftVal f hf n hn))
  · intro h n hn
    have hu : ∀ n>0,@K (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU g hg) n=liftU f hf n := by
      intro n hn
      apply Units.ext
      exact (valK g hg n hn).trans ((h n hn).trans (liftVal f hf n hn).symm)
    exact (valP f hf n).symm.trans ((congrArg Units.val (equiv.mpr hu n hn)).trans (liftVal g hg n hn))

theorem exactProdInvOnNZ {R:Type u} [CommGroupWithZero R] (s:Nat→Prop) (hs:∀ m n,m∣n→s n→s m)
    {f g:Nat→R} (hf:∀ n>0,f n≠0) (hg:∀ n>0,g n≠0) :
    (∀ n>0,s n→PZero f n=g n)↔∀ n>0,s n→KZero g n=f n := by
  have equiv := @exactProdInvOn (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU f hf) (liftU g hg) s hs
  constructor
  · intro h n hn hN
    have hu : ∀ n>0,s n→@P (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU f hf) n=liftU g hg n := by
      intro n hn hN
      apply Units.ext
      exact (valP f hf n).trans ((h n hn hN).trans (liftVal g hg n hn).symm)
    exact (valK g hg n hn).symm.trans ((congrArg Units.val (equiv.mp hu n hn hN)).trans (liftVal f hf n hn))
  · intro h n hn hN
    have hu : ∀ n>0,s n→@K (UnitR (R:=R)) (cleanUnitsGroup (R:=R)) (liftU g hg) n=liftU f hf n := by
      intro n hn hN
      apply Units.ext
      exact (valK g hg n hn).trans ((h n hn hN).trans (liftVal f hf n hn).symm)
    exact (valP f hf n).symm.trans ((congrArg Units.val (equiv.mpr hu n hn hN)).trans (liftVal g hg n hn))
end Peanlib.ArithMuUnits
#print axioms Peanlib.ArithMuUnits.cleanUnitsGroup
#print axioms Peanlib.ArithMuUnits.exactProdInvNZ
#print axioms Peanlib.ArithMuUnits.exactProdInvOnNZ

#print axioms Peanlib.ArithMuUnits.valListProduct
#print axioms Peanlib.ArithMuUnits.valP
#print axioms Peanlib.ArithMuUnits.valK

