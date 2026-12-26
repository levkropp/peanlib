import NormPrimeReplay
import GraphBridge
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.NatFib
import Lean.Elab.Command
-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace Peanlib.MathlibView
open Peanlib.Compare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun m n => Nat.pow n m
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n

abbrev unit (a : Nat) := @IsUnit Nat natMonoid a
abbrev prime (a : Nat) := @Irreducible Nat natMonoid a

theorem unitIff (n : Nat) : unit n ↔ n = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact dvdEqual (a := u.val) (b := 1) ⟨u.inv,u.val_inv.symm⟩ ⟨u.val,(Nat.one_mul _).symm⟩
  · intro e
    subst n
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem lower (n : Nat) (h : prime n) : 1 < n := by
  cases n with
  | zero =>
    have f : ¬unit 0 := fun u => Nat.noConfusion ((unitIff 0).mp u)
    exact False.elim ((h.isUnit_or_isUnit (a := 0) (b := 0) rfl).elim f f)
  | succ n =>
    cases n with
    | zero => exact False.elim (h.not_isUnit ((unitIff _).mpr rfl))
    | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem primeIff (n : Nat) : primeNat n ↔ prime n := by
  constructor
  · intro h
    refine ⟨fun u => Nat.ne_of_gt h.1 ((unitIff n).mp u),?_⟩
    intro a b e
    have e' : n = a*b := e
    cases h.2 a ⟨b,e'⟩ with
    | inl one => exact .inl ((unitIff a).mpr one)
    | inr full =>
      have pos : 0 < n := Nat.lt_trans (Nat.succ_pos 0) h.1
      subst a
      exact .inr ((unitIff b).mpr (mulCancel pos (e'.symm.trans (Nat.mul_one n).symm)))
  · intro h
    refine ⟨lower n h,?_⟩
    rintro d ⟨k,e⟩
    cases h.isUnit_or_isUnit (a := d) (b := k) e with
    | inl u => exact .inl ((unitIff d).mp u)
    | inr u =>
      have one := (unitIff k).mp u
      exact .inr ((Nat.mul_one d).symm.trans ((congrArg (d * ·) one.symm).trans e.symm))

theorem mapIff {A B C D : Prop} (x : A ↔ C) (y : B ↔ D) : (A ↔ B) ↔ (C ↔ D) :=
  ⟨fun h => x.symm.trans (h.trans y), fun h => x.trans (h.trans y.symm)⟩

end Peanlib.MathlibView

namespace Peanlib.NormPrimeReflect
open Peanlib.Compare
open Peanlib.ScopeListSum (MinFacGraph cleanMinFac nMinFacIff)
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev M:=MinFacGraph
abbrev H(k m:Nat):Prop:=nPair (nle 3 k) (nPair (nRem k 2 1) (nle k m))
abbrev P(n:Nat):Prop:=nPair (nle 2 n) (∀d,nDvd d n→(d=1→False)→d=n)
abbrev T0:=∀ n k m,M n m→H k m→nle 2 n
abbrev T1:=∀ n m,nle 2 n→nRem n 2 1→M n m→H 3 m
abbrev T2:=∀ n k x m,k+2=x→M n m→H k m→(m=k→False)→H x m
abbrev T3:=∀ n k x m,k+2=x→M n m→H k m→(P k→False)→H x m
abbrev T4:=∀ n k x m r,k+2=x→M n m→H k m→nRem n k r→(r=0→False)→H x m
abbrev T5:=∀ n m,n=1→M n m→m=1
abbrev T6:=∀ n a m,n=a→nRem a 2 0→M n m→m=2
abbrev T7:=∀ n a k m,n=a→M a m→H k m→nRem a k 0→m=k
abbrev T8:=∀ n k m,M n m→H k m→nle n.succ (k*k)→m=n
abbrev T9:=∀ n,n=0→(P n→False)
abbrev T10:=∀ n,n=1→(P n→False)
abbrev T11:=∀ n a m,n=a→nle 2 a→M a m→m=a→P n
abbrev T12:=∀ n a,n=a→(P a→False)→(P n→False)
abbrev T13:=∀ a b n,a*b=n→nle 2 a→nle 2 b→(P n→False)
abbrev T14:=∀ n,nEx (nFib n)
abbrev T15:=∀ n a m,n=a→nFib a m→nFib n m
abbrev Bundle:=nPair T0 (nPair T1 (nPair T2 (nPair T3 (nPair T4 (nPair T5 (nPair T6 (nPair T7 (nPair T8 (nPair T9 (nPair T10 (nPair T11 (nPair T12 (nPair T13 (nPair T14 T15))))))))))))))
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `NormPrimeReplay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.NormPrimeReflect.Bundle
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full natural prime reflection PA bundle mismatch"
 addDecl (.thmDecl {name:=`Peanlib.NormPrimeReflect.certified,levelParams:=[],type:=ty,value:=mkConst `NormPrimeReplay.exportedNegative})
instance nleStable (a b:Nat):Stable (nle a b) := ⟨fun h no=>h (fun p=>p no)⟩
instance remStable (a b c:Nat):Stable (nRem a b c) := ⟨fun h no=>h (fun p=>p no)⟩
instance exStable (p:Nat→Prop):Stable (nEx p) := ⟨fun h no=>h (fun p=>p no)⟩
theorem first {A B:Prop}[Stable A](h:nPair A B):A := Stable.take (fun no=>h (fun a _=>no a))
theorem tail {A B:Prop}[Stable B](h:nPair A B):B := Stable.take (fun no=>h (fun _ b=>no b))
theorem law0 : T0 := first (certified)
theorem law1 : T1 := first (tail (certified))
theorem law2 : T2 := first (tail (tail (certified)))
theorem law3 : T3 := first (tail (tail (tail (certified))))
theorem law4 : T4 := first (tail (tail (tail (tail (certified)))))
theorem law5 : T5 := first (tail (tail (tail (tail (tail (certified))))))
theorem law6 : T6 := first (tail (tail (tail (tail (tail (tail (certified)))))))
theorem law7 : T7 := first (tail (tail (tail (tail (tail (tail (tail (certified))))))))
theorem law8 : T8 := first (tail (tail (tail (tail (tail (tail (tail (tail (certified)))))))))
theorem law9 : T9 := first (tail (tail (tail (tail (tail (tail (tail (tail (tail (certified))))))))))
theorem law10 : T10 := first (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (certified)))))))))))
theorem law11 : T11 := first (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (certified))))))))))))
theorem law12 : T12 := first (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (certified)))))))))))))
theorem law13 : T13 := first (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (certified))))))))))))))
theorem law14 : T14 := first (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (certified)))))))))))))))
theorem law15 : T15 := tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (tail (certified)))))))))))))))
@[instance_reducible] def amo : AddMonoidWithOne Nat where
  add:=Nat.add
  add_assoc:=Nat.add_assoc
  zero:=0
  zero_add:=Nat.zero_add
  add_zero:=Nat.add_zero
  nsmul:=fun n x=>Nat.mul n x
  nsmul_zero:=Nat.zero_mul
  nsmul_succ:=Nat.succ_mul
  one:=1
  natCast:=id
  natCast_zero:=rfl
  natCast_succ:=fun _=>rfl
abbrev IsN (a n:Nat):=@Mathlib.Meta.NormNum.IsNat Nat amo a n
abbrev mf:=cleanMinFac
abbrev HF(n k:Nat):Prop:=2<k ∧ Nat.mod k 2=1 ∧ k≤mf n
theorem mfValue(n:Nat):M n (mf n) := (nMinFacIff Peanlib.Checked.scope_minfac_search.exportedNegative Peanlib.Checked.scope_minfac_unique.exportedNegative n (mf n)).mpr rfl
theorem hIff (n k:Nat):H k (mf n)↔HF n k := nAndIff (nltIff 2 k) (nAndIff ((nmodIff k 2 1).trans ⟨Eq.symm,Eq.symm⟩) (nleIff k (mf n)))
theorem bleFalse {a b:Nat}(h:Nat.ble a b=false):b<a := Nat.lt_of_not_ge (fun le=>Bool.noConfusion ((Nat.ble_eq_true_of_le le).symm.trans h))
theorem exact_one_lt : ∀{n k:Nat},HF n k→1<n := fun h=>(nltIff _ _).mp (law0 _ _ _ (mfValue _) ((hIff _ _).mpr h))
theorem exact_helper0 : ∀ n:Nat,Nat.ble 2 n=true→1=Nat.mod n 2→HF n 3 := fun n h r=>(hIff _ _).mp (law1 n _ ((nleIff _ _).mpr (Nat.le_of_ble_eq_true h)) ((nmodIff _ _ _).mpr r) (mfValue n))
theorem exact_helper1 : ∀{n k x:Nat},Nat.add k 2=x→HF n k→mf n≠k→HF n x := fun e h np=>(hIff _ _).mp (law2 _ _ _ _ e (mfValue _) ((hIff _ _).mpr h) np)
theorem primeCorrespondence (n:Nat):P n↔Peanlib.MathlibView.prime n := (nPrimeIff n).trans (Peanlib.MathlibView.primeIff n)
theorem exact_helper2 : ∀{n k x:Nat},Nat.add k 2=x→(Peanlib.MathlibView.prime k→False)→HF n k→HF n x := fun e np h=>(hIff _ _).mp (law3 _ _ _ _ e (mfValue _) ((hIff _ _).mpr h) (fun p=>np ((primeCorrespondence _).mp p)))
theorem exact_helper3 : ∀{n k x:Nat},Nat.add k 2=x→Nat.beq (Nat.mod n k) 0=false→HF n k→HF n x := fun e np h=>(hIff _ _).mp (law4 _ _ _ _ _ e (mfValue _) ((hIff _ _).mpr h) ((nmodIff _ _ _).mpr rfl) (Nat.ne_of_beq_eq_false np))
theorem exact_min1 : ∀{n:Nat},IsN n 1→IsN (mf n) 1 := fun hn=>⟨law5 _ _ hn.out (mfValue _)⟩
theorem exact_min2 : ∀{n a:Nat},IsN n a→Nat.mod a 2=0→IsN (mf n) 2 := fun hn h=>⟨law6 _ _ _ hn.out ((nmodIff _ _ _).mpr h.symm) (mfValue _)⟩
theorem exact_min3 : ∀{n a:Nat},∀ k:Nat,IsN n a→HF a k→0=Nat.mod a k→IsN (mf n) k := fun _k hn h r=>⟨(congrArg mf hn.out).trans (law7 _ _ _ _ hn.out (mfValue _) ((hIff _ _).mpr h) ((nmodIff _ _ _).mpr r))⟩
theorem exact_min4 : ∀{n a k:Nat},IsN n a→HF a k→Nat.ble (Nat.mul k k) a=false→IsN (mf n) a := fun hn h r=>⟨(congrArg mf hn.out).trans (law8 _ _ _ (mfValue _) ((hIff _ _).mpr h) ((nltIff _ _).mpr (bleFalse r)))⟩
theorem exact_prime0 : ∀{n:Nat},IsN n 0→(Peanlib.MathlibView.prime n→False) := fun h p=>law9 _ h.out ((primeCorrespondence _).mpr p)
theorem exact_prime1 : ∀{n:Nat},IsN n 1→(Peanlib.MathlibView.prime n→False) := fun h p=>law10 _ h.out ((primeCorrespondence _).mpr p)
theorem exact_prime2 : ∀{n a:Nat},IsN n a→Nat.ble 2 a=true→IsN (mf a) a→Peanlib.MathlibView.prime n := fun hn h r=>(primeCorrespondence _).mp (law11 _ _ _ hn.out ((nleIff _ _).mpr (Nat.le_of_ble_eq_true h)) (mfValue _) r.out)
theorem exact_notprime : ∀{n a:Nat},IsN n a→(Peanlib.MathlibView.prime a→False)→Peanlib.MathlibView.prime n→False := fun hn h p=>law12 _ _ hn.out (fun x=>h ((primeCorrespondence _).mp x)) ((primeCorrespondence _).mpr p)
theorem exact_composite : ∀ a b n:Nat,Nat.mul a b=n→Nat.ble a 1=false→Nat.ble b 1=false→Peanlib.MathlibView.prime n→False := fun a b n h x y p=>law13 a b n h ((nltIff _ _).mpr (bleFalse x)) ((nltIff _ _).mpr (bleFalse y)) ((primeCorrespondence _).mpr p)
theorem exact_fib : ∀{n a m:Nat},IsN n a→fibNat a=m→IsN (fibNat n) m := fun hn h=>⟨((nFibIff law14 _ _).mp (law15 _ _ _ hn.out ((nFibIff law14 _ _).mpr h.symm))).symm⟩
#print axioms certified
#print axioms exact_one_lt
#print axioms exact_helper0
#print axioms exact_helper1
#print axioms exact_helper2
#print axioms exact_helper3
#print axioms exact_min1
#print axioms exact_min2
#print axioms exact_min3
#print axioms exact_min4
#print axioms exact_prime0
#print axioms exact_prime1
#print axioms exact_prime2
#print axioms exact_notprime
#print axioms exact_composite
#print axioms exact_fib
end Peanlib.NormPrimeReflect