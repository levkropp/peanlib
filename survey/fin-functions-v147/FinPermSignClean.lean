import FinXorNumGraph
import Mathlib.GroupTheory.Perm.Fin
namespace Peanlib.FinPermSignCF
open Peanlib.Compare
set_option linter.auxLemma false
set_option linter.unusedVariables false
set_option genInjectivity false
set_option backward.match.sparseCases false
-- Independent clean signed integer monoid helpers from prior verified Peanlib
-- NNRatSignedNormalizeSupport, NNRatProductSupport and UnitMagAlias source.
theorem intMulComm (a b : Int) : Int.mul a b=Int.mul b a := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact congrArg Int.ofNat (Nat.mul_comm a b)
    | negSucc b => exact congrArg Int.negOfNat (Nat.mul_comm a b.succ)
  | negSucc a =>
    cases b with
    | ofNat b => exact congrArg Int.negOfNat (Nat.mul_comm a.succ b)
    | negSucc b => exact congrArg Int.ofNat (Nat.mul_comm a.succ b.succ)

theorem negNegOfNat (n : Nat) : Int.neg (Int.negOfNat n) = Int.ofNat n := by
  cases n <;> rfl

theorem intMulNeg (a b : Int) : Int.mul a (Int.neg b)=Int.neg (Int.mul a b) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases b with
      | zero =>
        change Int.ofNat (a*0)=Int.neg (Int.ofNat (a*0))
        rw [Nat.mul_zero]; rfl
      | succ b => rfl
    | negSucc b => exact (negNegOfNat (a*b.succ)).symm
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases b with
      | zero =>
        change Int.negOfNat (a.succ*0)=Int.neg (Int.negOfNat (a.succ*0))
        rw [Nat.mul_zero]; rfl
      | succ b => exact (negNegOfNat (a.succ*b.succ)).symm
    | negSucc b => rfl

theorem intNegMul (a b : Int) : Int.mul (Int.neg a) b=Int.neg (Int.mul a b) :=
  (intMulComm _ _).trans ((intMulNeg b a).trans (congrArg Int.neg (intMulComm b a)))

theorem intMulOne (a : Int) : Int.mul a 1 = a := by
  cases a with
  | ofNat a => exact congrArg Int.ofNat (Nat.mul_one a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.mul_one a.succ)

theorem intAssocPos (a b c : Nat) :
    Int.mul (Int.mul (Int.ofNat a) (Int.ofNat b)) (Int.ofNat c) =
    Int.mul (Int.ofNat a) (Int.mul (Int.ofNat b) (Int.ofNat c)) :=
  congrArg Int.ofNat (mulAssoc a b c)

theorem assocNegLeft {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul (Int.neg a) b) c=Int.mul (Int.neg a) (Int.mul b c) :=
  (congrArg (fun z => Int.mul z c) (intNegMul a b)).trans
    ((intNegMul (Int.mul a b) c).trans ((congrArg Int.neg h).trans (intNegMul a (Int.mul b c)).symm))

theorem assocNegMid {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a (Int.neg b)) c=Int.mul a (Int.mul (Int.neg b) c) :=
  (congrArg (fun z => Int.mul z c) (intMulNeg a b)).trans
    ((intNegMul (Int.mul a b) c).trans
      ((congrArg Int.neg h).trans
        ((intMulNeg a (Int.mul b c)).symm.trans
          (congrArg (Int.mul a) (intNegMul b c).symm))))

theorem assocNegRight {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a b) (Int.neg c)=Int.mul a (Int.mul b (Int.neg c)) :=
  (intMulNeg (Int.mul a b) c).trans
    ((congrArg Int.neg h).trans
      ((intMulNeg a (Int.mul b c)).symm.trans
        (congrArg (Int.mul a) (intMulNeg b c).symm)))

theorem intMulAssoc (a b c : Int) : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact intAssocPos a b c
      | negSucc c => exact assocNegRight (intAssocPos a b c.succ)
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (intAssocPos a b.succ c)
      | negSucc c => exact assocNegRight (assocNegMid (intAssocPos a b.succ c.succ))
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact assocNegLeft (intAssocPos a.succ b c)
      | negSucc c => exact assocNegRight (assocNegLeft (intAssocPos a.succ b c.succ))
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c))
      | negSucc c => exact assocNegRight (assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c.succ)))

theorem parityNext (k : Nat) : (k%2=0 ∧ k.succ%2=1) ∨ (k%2=1 ∧ k.succ%2=0) := by
  have hp : 0<2 := Nat.succ_pos 1
  have L := Nat.mod_lt k hp
  have E := splitNat hp k
  cases F:k%2 with
  | zero =>
    left
    refine ⟨rfl,?_⟩
    rw [F,Nat.add_zero] at E
    have T : 2*(k.succ/2)+k.succ%2=2*(k/2)+1 :=
      (splitNat hp k.succ).trans (congrArg Nat.succ E.symm)
    exact (splitUnique (Nat.mod_lt _ hp) (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) T).2
  | succ r =>
    cases r with
    | zero =>
      right
      refine ⟨rfl,?_⟩
      rw [F] at E
      have T : 2*(k.succ/2)+k.succ%2=2*(k/2).succ+0 :=
        (splitNat hp k.succ).trans ((congrArg Nat.succ E.symm).trans (by rw [Nat.mul_succ,Nat.add_zero]))
      exact (splitUnique (Nat.mod_lt _ hp) hp T).2
    | succ r =>
      rw [F] at L
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) L)

theorem negNatMulNegSucc (a b : Nat) : Int.negOfNat a * Int.negSucc b=Int.ofNat (a*b.succ) := by
  cases a with
  | zero =>
    change Int.negOfNat (0*b.succ)=Int.ofNat (0*b.succ)
    rw [Nat.zero_mul];rfl
  | succ a => rfl

theorem intPowZero (a:Int) : Int.pow a 0=1 := by cases a <;> rfl

theorem intPowSucc (a:Int) (k:Nat) : Int.pow a k.succ=Int.pow a k*a := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (if k.succ%2=0 then Int.ofNat (Nat.pow a.succ k.succ) else Int.negOfNat (Nat.pow a.succ k.succ))=(if k%2=0 then Int.ofNat (Nat.pow a.succ k) else Int.negOfNat (Nat.pow a.succ k))*Int.negSucc a
    cases parityNext k with
    | inl e =>
      have H:k.succ%2≠0:=fun h=>Nat.noConfusion (e.2.symm.trans h)
      rw [if_pos e.1,if_neg H];rfl
    | inr e =>
      have H:k%2≠0:=fun h=>Nat.noConfusion (e.1.symm.trans h)
      rw [if_neg H,if_pos e.2,negNatMulNegSucc];rfl

@[instance_reducible] def cleanMonoid : Monoid Int where
  mul := Int.mul
  one := 1
  mul_assoc := intMulAssoc
  one_mul := Int.one_mul
  mul_one := intMulOne
  npow n a := Int.pow a n
  npow_zero := intPowZero
  npow_succ n a := intPowSucc a n

abbrev UnitCF := @Units Int cleanMonoid
def unitOneCF : UnitCF := ⟨1,1,rfl,rfl⟩
def unitNegCF (a:UnitCF) : UnitCF :=
  ⟨Int.neg a.val, Int.neg a.inv,
   (intNegMul _ _).trans ((congrArg Int.neg (intMulNeg _ _)).trans ((Int.neg_neg _).trans a.val_inv)),
   (intNegMul _ _).trans ((congrArg Int.neg (intMulNeg _ _)).trans ((Int.neg_neg _).trans a.inv_val))⟩
def swapCoreCF {n:Nat} (a b r:Fin n) : Fin n := if r=a then b else if r=b then a else r
theorem swapInvCF {n:Nat} (a b r:Fin n) : swapCoreCF a b (swapCoreCF a b r)=r := by
  by_cases h:r=a
  · subst r
    unfold swapCoreCF
    rw [if_pos rfl]
    by_cases e:b=a
    · rw [if_pos e]
      exact e
    · rw [if_neg e,if_pos rfl]
  · by_cases e:r=b
    · subst r
      unfold swapCoreCF
      rw [if_neg h,if_pos rfl,if_pos rfl]
    · unfold swapCoreCF
      rw [if_neg h,if_neg e,if_neg h,if_neg e]
def swapPermCF {n:Nat} (a b:Fin n) : Equiv.Perm (Fin n) :=
  ⟨swapCoreCF a b,swapCoreCF a b,swapInvCF a b,swapInvCF a b⟩
def mulPermCF {n:Nat} (f g:Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ⟨fun x=>f.toFun (g.toFun x),fun x=>g.invFun (f.invFun x),
   fun x=>(congrArg g.invFun (f.left_inv (g.toFun x))).trans (g.left_inv x),
   fun x=>(congrArg f.toFun (g.right_inv (f.invFun x))).trans (f.right_inv x)⟩
def signAuxCF {n:Nat} : List (Fin n)→Equiv.Perm (Fin n)→UnitCF
  | [], _ => unitOneCF
  | x::xs, f =>
    if x=f.toFun x then signAuxCF xs f
    else unitNegCF (signAuxCF xs (mulPermCF (swapPermCF x (f.toFun x)) f))
def signCF {n:Nat} (f:Equiv.Perm (Fin n)) : UnitCF := signAuxCF (List.finRange n) f
def signAuxRaw {n:Nat} (l:List (Fin n)) (f:Equiv.Perm (Fin n)) : Intˣ := Equiv.Perm.signAux2 l f
def signRaw {n:Nat} (f:Equiv.Perm (Fin n)) : Intˣ := Equiv.Perm.sign f
end Peanlib.FinPermSignCF
#print axioms Peanlib.FinPermSignCF.cleanMonoid
#print axioms Peanlib.FinPermSignCF.unitNegCF
#print axioms Peanlib.FinPermSignCF.swapPermCF
#print axioms Peanlib.FinPermSignCF.mulPermCF
#print axioms Peanlib.FinPermSignCF.signAuxCF
#print axioms Peanlib.FinPermSignCF.signCF
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Int.instMonoid) (mkConst `Peanlib.FinPermSignCF.cleanMonoid) | throwError "native Int monoid mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.FinPermSignCF.signAuxRaw) (mkConst `Peanlib.FinPermSignCF.signAuxCF) | throwError "native signAux2 mismatch"
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.FinPermSignCF.signRaw) (mkConst `Peanlib.FinPermSignCF.signCF) | throwError "native full concrete sign mismatch"
  IO.println "kernel native Int Units and full finite permutation sign identities"