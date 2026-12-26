import PellFundGenerationNative
import PellPositiveVariantNative
namespace Peanlib.PellFullSignedGenerationNative
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport Peanlib.PellFundNative Peanlib.PellFundInverseNative Peanlib.PellFundGenerationNative Peanlib.PellPositiveVariantNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev SGen := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) →
    NX fun k => NC (NLte k (Mag ⟨up,un⟩)) (NC (PP ⟨dp,dn⟩ (st xp xn yp yn) k (magState (st up un vp vn))) (VariantsCode (st up un vp vn) (magState (st up un vp vn))))
abbrev SBundle:=NC Cert SGen
theorem naturalC (c:SBundle):Cert:=nleft c
theorem signedC (c:SBundle):SGen:=nright c
def variantsDecide {d:Int} (a b:Sol d):Decidable (Variants a b) :=
  match solDecEq a b with
  | isTrue e=>isTrue (Or.inl e)
  | isFalse e=>match solDecEq a (sinv b) with
    | isTrue e2=>isTrue (Or.inr (Or.inl e2))
    | isFalse e2=>match solDecEq a (sneg b) with
      | isTrue e3=>isTrue (Or.inr (Or.inr (Or.inl e3)))
      | isFalse e3=>match solDecEq a (sneg (sinv b)) with
        | isTrue e4=>isTrue (Or.inr (Or.inr (Or.inr e4)))
        | isFalse e4=>isFalse (fun h=>h.elim e (fun h=>h.elim e2 (fun h=>h.elim e3 e4)))
theorem genVariants (c:SBundle) {d:Int} {a₁:Sol d} (h:Fund a₁) (a:Sol d):
    ∃ n:Nat,n≤Mag (encode (sx a)) ∧ Variants a (snpow a₁ n) := by
  let D:=encode d
  let A:=stateOf a₁.val
  let B:=stateOf a.val
  let E:=magState B
  let p:Nat→Prop:=fun n=>Variants a (snpow a₁ n)
  have ng:=signedC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a₁) (realizeF h)
    (encode_normal _) (encode_normal _) (baseNorm a)
  let pd : ∀ n, Decidable (p n) := fun n=>variantsDecide a (snpow a₁ n)
  let decision : Decidable (∃ n:Nat,n≤Mag B.1 ∧ p n) := @boundedDecide p pd (Mag B.1)
  change ∃ n:Nat,n≤Mag B.1 ∧ p n
  apply @Decidable.byContradiction _ decision
  intro no
  exact ng fun n hn => by
    have hb:NLte n (Mag B.1):=nleft hn
    have hw:PP D A n E:=nleft (nright hn)
    have hv:VariantsCode B E:=nright (nright hn)
    let C:=stateOf (qpow a₁.val n)
    have hc:=realize (naturalC c) a₁.val n
    have eqc:EqState E C:=ucert (naturalC c) D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg n E.1.pos E.1.neg E.2.pos E.2.neg C.1.pos C.1.neg C.2.pos C.2.neg hw hc
    have same:C=E:=stateZero eqc
    have eqS:stateOf (snpow a₁ n).val=E:=(congrArg stateOf (valNPow a₁ n)).trans same
    have v:VariantsCode B (stateOf (snpow a₁ n).val):=eqS.symm ▸ hv
    exact no ⟨n,(negLeIff _ _).mp hb,decodeVariants v⟩
theorem invNatPow {d:Int} (a:Sol d) (n:Nat):sinv (snpow a n)=szpow a (-Int.ofNat n) := by
  cases n with
  | zero => apply Subtype.ext; rfl
  | succ n => rfl
theorem signedGenerate (c:SBundle) {d:Int} {a₁:Sol d} (h:Fund a₁) (a:Sol d):
    ∃ n:Int,a=szpow a₁ n ∨ a=sneg (szpow a₁ n) := by
  obtain ⟨n,_,hv⟩:=genVariants c h a
  rcases hv with e|e|e|e
  · exact ⟨Int.ofNat n,Or.inl e⟩
  · exact ⟨-Int.ofNat n,Or.inl (e.trans (invNatPow a₁ n))⟩
  · exact ⟨Int.ofNat n,Or.inr e⟩
  · exact ⟨-Int.ofNat n,Or.inr (e.trans (congrArg sneg (invNatPow a₁ n)))⟩
def rawZPow {d:Int} (a:Pell.Solution₁ d) (n:Int):Pell.Solution₁ d:=a^n
def rawNegZPow {d:Int} (a:Pell.Solution₁ d) (n:Int):Pell.Solution₁ d:=-(a^n)
def cleanZPow {d:Int} (a:Sol d) (n:Int):Sol d:=szpow a n
def cleanNegZPow {d:Int} (a:Sol d) (n:Int):Sol d:=sneg (szpow a n)
end Peanlib.PellFullSignedGenerationNative
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (r,s) in #[(`Peanlib.PellFullSignedGenerationNative.rawZPow,`Peanlib.PellFullSignedGenerationNative.cleanZPow),(`Peanlib.PellFullSignedGenerationNative.rawNegZPow,`Peanlib.PellFullSignedGenerationNative.cleanNegZPow)] do
    let some (.defnInfo a):=env.find? r | throwError "missing raw"
    let some (.defnInfo b):=env.find? s | throwError "missing clean"
    let .ok ok:=Kernel.isDefEq env {} a.value b.value | throwError "kernel error"
    logInfo m!"{r} {ok}"
#print axioms Peanlib.PellFullSignedGenerationNative.variantsDecide
#print axioms Peanlib.PellFullSignedGenerationNative.genVariants
#print axioms Peanlib.PellFullSignedGenerationNative.signedGenerate

#print axioms Peanlib.PellFullSignedGenerationNative.invNatPow
#print axioms Peanlib.PellFullSignedGenerationNative.naturalC
#print axioms Peanlib.PellFullSignedGenerationNative.signedC
