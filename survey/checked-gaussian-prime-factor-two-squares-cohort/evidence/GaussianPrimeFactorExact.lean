import GaussianPrimeFactorIsoGaussianPrimeFactorFormal
import GaussianUnitSupport
import IntPrimeSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianPrimeFactorExact
open Peanlib.GaussianNorm Peanlib.GaussianNormMul Peanlib.GaussianUnitSupport Peanlib.SignedEncoding Peanlib.Compare Peanlib.ZModInt Peanlib.ENatPow Peanlib.FermatFour
abbrev zz (a b:Nat) := Code.mk a b
abbrev pG (p:Nat) := ((nle 2 p → (∀ d:Nat,nDvd d p→(d=1→False)→d=p)→False)→False)
theorem natPrimeGraph (p:Nat) (hp:znatPrime p) : pG p := by
  apply (Peanlib.ENatPowCompare.nPrimeIff p).mpr
  refine ⟨znatPrimeLowerCF _ hp,?_⟩
  intro d hd
  obtain ⟨w,hw⟩ := hd
  cases hp.isUnit_or_isUnit (a:=d) (b:=w) hw with
  | inl hu=>exact Or.inl ((znatUnitOneCF d).mp hu)
  | inr hu=>exact Or.inr ((Nat.mul_one d).symm.trans ((congrArg (d*·) ((znatUnitOneCF w).mp hu)).symm.trans hw.symm))
abbrev mulRe (a b c d:Code) := rawAdd (rawMul a c) (rawNeg (rawMul b d))
abbrev mulIm (a b c d:Code) := rawAdd (rawMul a d) (rawMul b c)
abbrev nCode (a b:Code) := (a.pos+a.neg)*(a.pos+a.neg)+(b.pos+b.neg)*(b.pos+b.neg)
abbrev FactorGraph (p:Nat) := ∀ ap an bp bn cp cn dp dn:Nat,
  ap*an=0→bp*bn=0→cp*cn=0→dp*dn=0→
  Eqv (mulRe ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩ ⟨dp,dn⟩) ⟨p,0⟩→
  Eqv (mulIm ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩ ⟨dp,dn⟩) ⟨0,0⟩→
  (nCode ⟨ap,an⟩ ⟨bp,bn⟩ =1→False)→nCode ⟨cp,cn⟩ ⟨dp,dn⟩=1
abbrev IrredG (p:Nat) := nPair (p*p≠1) (FactorGraph p)
theorem castNorm (p:Nat) : (gnat p).norm.natAbs=p*p := normMagnitude (gnat p)
theorem nativeIrred (p:Nat) (H:IrredG p) : gIrred (gnat p) := by
  constructor
  · intro hu
    exact H (fun notOne _=>notOne ((castNorm p).symm.trans (gUnitNorm.mp hu)))
  · intro x y e
    let A:=reC x
    let B:=imC x
    let C:=reC y
    let D:=imC y
    have hre : Eqv (mulRe A B C D) ⟨p,0⟩ := by
      have h:=reMulGraph x y
      rw [←e] at h
      exact h
    have him : Eqv (mulIm A B C D) ⟨0,0⟩ := by
      have h:=imMulGraph x y
      rw [←e] at h
      exact h
    cases Nat.decEq (normCode x) 1 with
    | isTrue h=>exact Or.inl (gUnitNorm.mpr ((normCodeEq x).symm.trans h))
    | isFalse h=>
      have hy : normCode y=1 := Stable.take (fun deny=>H (fun _ fp=>
        deny (fp A.pos A.neg B.pos B.neg C.pos C.neg D.pos D.neg
          (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) hre him h)))
      exact Or.inr (gUnitNorm.mpr ((normCodeEq y).symm.trans hy))
def boundedDecision (P:Nat→Prop) (dec:∀i,Decidable (P i)) (n:Nat) : Decidable (∃ i:Nat,i≤n∧P i) := by
  induction n with
  | zero=>
    cases dec 0 with
    | isTrue h=>exact isTrue ⟨0,Nat.le_refl _,h⟩
    | isFalse h=>exact isFalse (fun ⟨i,hi,hp⟩=>h ((Nat.eq_zero_of_le_zero hi) ▸ hp))
  | succ n ih=>
    cases dec n.succ with
    | isTrue h=>exact isTrue ⟨n.succ,Nat.le_refl _,h⟩
    | isFalse h=>
      cases ih with
      | isTrue e=>
        exact isTrue (by
          obtain ⟨i,hi,hp⟩:=e
          exact ⟨i,Nat.le_trans hi (Nat.le_succ _),hp⟩)
      | isFalse e=>
        exact isFalse (fun ⟨i,hi,hp⟩=>
          match Nat.decEq i n.succ with
          | isTrue hh=>h (hh ▸ hp)
          | isFalse hh=>e ⟨i,Nat.le_of_succ_le_succ (Nat.lt_of_le_of_ne hi hh),hp⟩)
theorem selfLeSq (x:Nat) : x≤x*x := by
  cases x with
  | zero=>exact Nat.le_refl _
  | succ x=>exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
abbrev RepG (p:Nat) := (∀ a:Nat,((∀ b:Nat,a*a+b*b=p→False)→False)→False)→False
theorem realizeRep (p:Nat) (H:RepG p) : ∃ a b:Nat,a*a+b*b=p := by
  let P (a:Nat) := ∃ b:Nat,b≤p∧a*a+b*b=p
  let dd := boundedDecision P (fun a=>boundedDecision (fun b=>a*a+b*b=p) (fun _=>inferInstance) p) p
  have h : ∃ a:Nat,a≤p∧P a := by
    apply @Decidable.byContradiction _ dd
    intro no
    exact H (fun a ha=>ha (fun b e=>
      no ⟨a,e ▸ Nat.le_trans (selfLeSq a) (Nat.le_add_right (a*a) (b*b)),
        b,e ▸ Nat.le_trans (selfLeSq b) (Nat.le_add_left (b*b) (a*a)),e⟩))
  obtain ⟨a,_,b,_,e⟩:=h
  exact ⟨a,b,e⟩
theorem exactPrime (p:Nat) [hp:Fact (znatPrime p)] (hpi:¬gIrred (gnat p)) : ∃ a b:Nat,Nat.pow a 2+Nat.pow b 2=p := by
  have rep : RepG p := Peanlib.GaussianPrimeFactorIsoGaussianPrimeFactorFormal.exportedNegative p (natPrimeGraph p hp.out) (fun h=>hpi (nativeIrred p h))
  obtain ⟨a,b,h⟩:=realizeRep p rep
  exact ⟨a,b,(congrArg₂ (·+·) (natSquare a) (natSquare b)).trans h⟩
end Peanlib.GaussianPrimeFactorExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible
  let proof := `Peanlib.GaussianPrimeFactorExact.exactPrime
  let o ← getConstInfo source
  let p ← getConstInfo proof
  let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
  let ax ← collectAxioms proof
  unless ax.isEmpty do throwError "axioms {proof}: {ax}"
  logInfo m!"normalized exact zero-axiom {source} <- {proof}"
#print axioms Peanlib.GaussianPrimeFactorExact.natPrimeGraph
#print axioms Peanlib.GaussianPrimeFactorExact.nativeIrred
#print axioms Peanlib.GaussianPrimeFactorExact.realizeRep
