import Replay
import GraphBridge
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Data.PNat.Basic
import Lean.Elab.Command
namespace Peanlib.NatUnitPA
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev MulPair := ∀a b:Nat,a*b=1→nPair (a=1) (b=1)
abbrev AddPair := ∀a b:Nat,a+b=0→nPair (a=0) (b=0)
abbrev MulPred (a:Nat):=nEx fun b=>a*b=1
abbrev AddPred (a:Nat):=nEx fun b=>a+b=0
abbrev MulIff := ∀a:Nat,nPair (MulPred a→a=1) (a=1→MulPred a)
abbrev AddIff := ∀a:Nat,nPair (AddPred a→a=0) (a=0→AddPred a)
abbrev Bez (a b:Nat):=nEx fun x=>nEx fun y=>x*a+y*b=1
abbrev Either (a b:Prop):=(a→False)→b
abbrev BezIff := ∀a b:Nat,nPair (Bez a b→Either (a=1) (b=1)) (Either (a=1) (b=1)→Bez a b)
abbrev Bundle := nPair MulPair (nPair AddPair (nPair MulIff (nPair AddIff BezIff)))
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.NatUnitPA.Bundle
 let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "unit/Bezout PA bundle mismatch"
 addDecl (.thmDecl {name:=`Peanlib.NatUnitPA.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem mulPair : MulPair := fun a b e no=>certified (fun v _=>v a b e no)
theorem addPair : AddPair := fun a b e no=>certified (fun _ t=>t (fun v _=>v a b e no))
theorem mulLaw : MulIff := fun a no=>certified (fun _ t=>t (fun _ t=>t (fun v _=>v a no)))
theorem addLaw : AddIff := fun a no=>certified (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun v _=>v a no))))
theorem bezLaw : BezIff := fun a b no=>certified (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ v=>v a b no))))

theorem cleanMulAssoc (a b c:Nat):a*b*c=a*(b*c) := by
  induction c with
  | zero=>rfl
  | succ c ih=>rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]
theorem cleanAddMul (a b c:Nat):(a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans ((congrArg (fun x=>x+c*b) (Nat.mul_comm c a)).trans (congrArg (fun x=>a*c+x) (Nat.mul_comm c b))))
@[instance_reducible] def semiring : Semiring Nat where
  add:=Nat.add
  add_assoc:=Nat.add_assoc
  zero:=0
  zero_add:=Nat.zero_add
  add_zero:=Nat.add_zero
  nsmul:=fun n x=>Nat.mul n x
  nsmul_zero:=Nat.zero_mul
  nsmul_succ:=Nat.succ_mul
  add_comm:=Nat.add_comm
  mul:=Nat.mul
  mul_assoc:=cleanMulAssoc
  one:=1
  one_mul:=Nat.one_mul
  mul_one:=Nat.mul_one
  npow:=fun n x=>Nat.pow x n
  npow_zero:=fun _=>rfl
  npow_succ:=fun _ _=>rfl
  zero_mul:=Nat.zero_mul
  mul_zero:=Nat.mul_zero
  left_distrib:=Nat.mul_add
  right_distrib:=cleanAddMul
  natCast:=id
  natCast_zero:=rfl
  natCast_succ:=fun _=>rfl
abbrev monoid:=semiring.toMonoidWithZero.toMonoid
abbrev addMonoid:=semiring.toAddCommMonoid.toAddMonoid
abbrev U:=@Units Nat monoid
abbrev AU:=@AddUnits Nat addMonoid
abbrev UOne : U := ⟨1,1,rfl,rfl⟩
abbrev AUZero : AU := ⟨0,0,rfl,rfl⟩
abbrev isU (n:Nat):=@IsUnit Nat monoid n
abbrev isAU (n:Nat):=@IsAddUnit Nat addMonoid n
abbrev isBez (m n:Nat):=∃a b:Nat,Nat.add (Nat.mul a m) (Nat.mul b n)=1

theorem unit_iff : ∀ {n:Nat},isU n↔n=1 := by
  intro n;constructor
  · intro ⟨u,e⟩
    apply Decidable.byContradiction;intro no
    apply mulLaw n;intro forth _
    apply no;apply forth;intro bad;apply bad u.inv
    exact e ▸ u.val_inv
  · intro e;exact ⟨UOne,e.symm⟩
theorem addunit_iff : ∀ {n:Nat},isAU n↔n=0 := by
  intro n;constructor
  · intro ⟨u,e⟩
    apply Decidable.byContradiction;intro no
    apply addLaw n;intro forth _
    apply no;apply forth;intro bad;apply bad u.neg
    exact e ▸ u.val_neg
  · intro e;exact ⟨AUZero,e.symm⟩
theorem units_eq : ∀u:U,u=UOne := by
  intro u
  rcases u with ⟨a,b,h1,h2⟩
  have he : a=1∧b=1 := Decidable.byContradiction (fun no=>mulPair a b h1 (fun aa bb=>no ⟨aa,bb⟩))
  obtain ⟨rfl,rfl⟩:=he
  rfl

theorem addunits_eq : ∀u:AU,u=AUZero := by
  intro u
  rcases u with ⟨a,b,h1,h2⟩
  have he : a=0∧b=0 := Decidable.byContradiction (fun no=>addPair a b h1 (fun aa bb=>no ⟨aa,bb⟩))
  obtain ⟨rfl,rfl⟩:=he
  rfl

theorem bez_iff : ∀ {m n:Nat},isBez m n↔m=1∨n=1 := by
  intro m n;constructor
  · intro ⟨x,y,e⟩
    apply Decidable.byContradiction;intro no
    apply bezLaw m n;intro forth _
    apply no;exact Or.inr (forth (fun bad=>bad x (fun bad'=>bad' y e)) (fun hm=>no (Or.inl hm)))
  · intro h;cases h with
    | inl e=>exact ⟨1,0,by rw [e];exact congrArg (Nat.add 1) (Nat.zero_mul n)⟩
    | inr e=>exact ⟨0,1,by rw [e];exact congrArg (fun z=>Nat.add z 1) (Nat.zero_mul m)⟩

abbrev POne:PNat:=⟨1,Nat.zero_lt_succ _⟩
theorem pOne (m:PNat):m.val=1↔m=POne := ⟨fun e=>Subtype.ext e,fun e=>congrArg Subtype.val e⟩
theorem pbez_iff : ∀ {m n:PNat},isBez m.val n.val↔m=POne∨n=POne := by
  intro m n;constructor
  · intro h;cases bez_iff.mp h with
    | inl e=>exact Or.inl ((pOne m).mp e)
    | inr e=>exact Or.inr ((pOne n).mp e)
  · intro h;cases h with
    | inl e=>exact bez_iff.mpr (Or.inl ((pOne m).mpr e))
    | inr e=>exact bez_iff.mpr (Or.inr ((pOne n).mpr e))
#print axioms certified
#print axioms semiring
#print axioms unit_iff
#print axioms addunit_iff
#print axioms units_eq
#print axioms addunits_eq
#print axioms bez_iff
#print axioms pbez_iff
end Peanlib.NatUnitPA
