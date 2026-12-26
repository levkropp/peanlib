import FinXorNumGraph
import Mathlib.NumberTheory.PrimesCongruentOne
namespace Peanlib.NatPrimeProgressExact
open Peanlib.Compare
set_option linter.style.haveILetI false

-- Explicit natural-number algebra instance; all proof fields independently clean.
@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun m n => Nat.pow n m
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n
abbrev UnitCF (n:Nat) := @IsUnit Nat natMonoid n
abbrev PrimeCF (n:Nat) := @Irreducible Nat natMonoid n
 theorem unitIff (n:Nat):UnitCF n↔n=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact dvdEqual (a:=u.val) (b:=1) ⟨u.inv,u.val_inv.symm⟩ ⟨u.val,(Nat.one_mul _).symm⟩
  · intro e; subst n; exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩
 theorem primeNative {n:Nat} (h:primeNat n):PrimeCF n := by
  refine ⟨fun u=>Nat.ne_of_gt h.1 ((unitIff n).mp u),?_⟩
  intro a b e
  have e' :n=a*b:=e
  cases h.2 a ⟨b,e'⟩ with
  | inl one => exact .inl ((unitIff a).mpr one)
  | inr full =>
    have hp:0<n:=Nat.lt_trans (Nat.succ_pos 0) h.1
    subst a
    exact .inr ((unitIff b).mpr (mulCancel hp (e'.symm.trans (Nat.mul_one n).symm)))

abbrev PowTotal := ∀ a n:Nat, nEx (nTrace (fun _ x=>x*a) n)
abbrev FactTotal := ∀ n:Nat, nEx (nTrace (fun i x=>i.succ*x) n)
abbrev NMod (k a b:Nat) := nEx fun u=>nEx fun v=>a+k*u=b+k*v
abbrev Base (k f w:Nat):Nat:=k*f*(w+1)
abbrev Bound (k n U:Nat) := nEx fun p => nPair (nPrime p) (nPair (nle n.succ p) (nPair (NMod k p 1) (nle p U)))
abbrev BoundLaw := ∀ k n R W f U:Nat, nle 1 k→nTrace (fun i x=>i.succ*x) n f→nTrace (fun _ x=>x*2) k R→nTrace (fun _ x=>x*2) R W→nTrace (fun _ x=>x*Base k f W) k (U+1)→Bound k n U
abbrev Cert := nPair PowTotal (nPair FactTotal BoundLaw)
 theorem powPosCF (a n:Nat) (ha:0<a):0<Nat.pow a n := by
  induction n with
  | zero=>exact Nat.succ_pos 0
  | succ n ih=>exact Nat.mul_pos ih ha
 theorem subOneAdd {n:Nat} (h:0<n):n-1+1=n := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n=>rw [Nat.succ_sub_succ,Nat.sub_zero]
 theorem progression (c:Cert) {k:Nat} (n:Nat) (hk:k≠0):∃ p:Nat,PrimeCF p∧n<p∧p%k=1%k := by
  have hkPos : 0 < k := by
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ k => exact Nat.succ_pos _
  let f:=facNat n
  let R:=Nat.pow 2 k
  let W:=Nat.pow 2 R
  let b:=Base k f W
  let U:=Nat.pow b k-1
  have bPos:0<b:=Nat.mul_pos (Nat.mul_pos hkPos (facPos n)) (Nat.succ_pos W)
  have up:U+1=Nat.pow b k:=subOneAdd (powPosCF b k bPos)
  have hBound:Bound k n U:=by
    intro no
    apply c
    intro pt rest
    apply rest
    intro ft law
    exact law k n R W f U ((nltIff 0 k).mpr hkPos) ((nFactorialIff ft n f).mpr rfl)
      ((nPowerIff pt 2 k R).mpr rfl) ((nPowerIff pt 2 R W).mpr rfl)
      ((nPowerIff pt b k (U+1)).mpr up) no
  let Q := fun p:Nat=>primeNat p∧n<p∧p%k=1%k
  letI : ∀ p:Nat,Splits (Q p) := fun p=>by dsimp [Q]; infer_instance
  cases splitWindow Q U.succ with
  | inl h=>
    obtain ⟨p,_,hp⟩:=h
    exact ⟨p,primeNative hp.1,hp.2.1,hp.2.2⟩
  | inr no=>
    exfalso
    apply hBound
    intro p hp
    have r:= (nAndIff (nPrimeIff p) (nAndIff (nltIff n p) (nAndIff (nModEqIff k p 1) (nleIff p U)))).mp hp
    exact no ⟨p,Nat.lt_succ_of_le r.2.2.2,r.1,r.2.1,r.2.2.1⟩
end Peanlib.NatPrimeProgressExact
#print axioms Peanlib.NatPrimeProgressExact.progression
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst `Nat.Prime) (mkConst `Peanlib.NatPrimeProgressExact.PrimeCF) | throwError "kernel rejected Prime native clean identity"
 IO.println "kernel native Prime clean identity"


