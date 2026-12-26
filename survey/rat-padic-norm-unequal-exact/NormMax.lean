import NormTriangle
namespace Peanlib.PadicNormAdd
open Peanlib.Compare Peanlib.RatValuation Peanlib.PadicNormExact Peanlib.PadicNormProduct
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

theorem absAddZero {x y:Int} (h:x+y=0):x.natAbs=y.natAbs := by
  have e:=NormAddPA.RatValuation.absAddRel x y
  rw [h] at e
  change x.natAbs+y.natAbs=0 ∨ x.natAbs+0=y.natAbs ∨ y.natAbs+0=x.natAbs at e
  rcases e with e|e|e
  · exact (Nat.eq_zero_of_add_eq_zero_right e).trans (Nat.eq_zero_of_add_eq_zero_left e).symm
  · rwa [Nat.add_zero] at e
  · rw [Nat.add_zero] at e;exact e.symm

theorem intMulOneCF (z:Int):Int.mul z 1=z := by
  cases z with
  | ofNat n=>exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n=>exact congrArg Int.negOfNat (Nat.mul_one n.succ)

theorem valAddZero {p:Nat} (hp:Peanlib.PadicNormExact.Prime p) {q r:Rat} (hq:q≠rzero) (hr:r≠rzero) (hz:add q r=rzero):R p q=R p r := by
  have e:=Peanlib.RatAdditionBridge.addCross addCertCF q r
  rw [←addSame,hz] at e
  change Int.mul (Int.mul 0 (Int.ofNat q.den)) (Int.ofNat r.den)=Int.mul (Peanlib.RatAdditionBridge.rawNum q r) 1 at e
  rw [Peanlib.RatSignedNormalizeBridge.intZeroMul,Peanlib.RatSignedNormalizeBridge.intZeroMul,show Int.mul (Peanlib.RatAdditionBridge.rawNum q r) 1=Peanlib.RatAdditionBridge.rawNum q r from intMulOneCF _] at e
  have e' : q.num*Int.ofNat r.den+r.num*Int.ofNat q.den=0 := e.symm
  have he:=absAddZero e'
  have hPrime:NormAddPA.Compare.primeNat p := (NormAddPA.MathlibView.primeIff p).mpr hp
  have h1:=NormAddPA.RatValuation.scaledVal p hPrime q hq r.den r.den_nz
  have h2:=NormAddPA.RatValuation.scaledVal p hPrime r hr q.den q.den_nz
  rw [Nat.mul_comm r.den q.den,←he] at h2
  exact (valSame p q).trans (h1.symm.trans (h2.trans (valSame p r).symm))

theorem normOfValEq {p:Nat} {q r:Rat} (hq:q≠rzero) (hr:r≠rzero) (h:R p q=R p r):norm p q=norm p r := by
  unfold norm;rw [if_neg hq,if_neg hr,h]

theorem exactMax : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] {q r:Rat},norm p q≠norm p r → norm p (add q r)=maxR (norm p q) (norm p r) := by
  intro p hp q r hne
  have hqP:=normPos hp.out q
  have hrP:=normPos hp.out r
  by_cases hq:q=rzero
  · subst q
    rw [show add rzero r=r from NormAddPA.RatValuation.raddZeroLeft r,zeroNorm]
    unfold maxR;rw [if_pos (exactNonneg r)]
  by_cases hr:r=rzero
  · subst r
    rw [show add q rzero=q from NormAddPA.RatValuation.raddZeroRight q,zeroNorm]
    have hn : ¬rle (norm p q) rzero := by
      intro e;apply hne;rw [zeroNorm];exact posAnti hqP rfl e (exactNonneg q)
    unfold maxR;rw [if_neg hn]
  have hz:add q r≠rzero := fun e=>hne (normOfValEq hq hr (valAddZero hp.out hq hr e))
  have hv:R p q≠R p r := fun e=>hne (normOfValEq hq hr e)
  have hv' : NormAddPA.RatValuation.R p q≠NormAddPA.RatValuation.R p r := by rw [←valSame,←valSame];exact hv
  have em:=@NormAddPA.RatValuation.addEqMinExact p hp q r hz hq hr hv'
  rw [←valSame,←valSame,←valSame] at em
  change R p (add q r)=min (R p q) (R p r) at em
  cases NormAddPA.RatValuation.signedLeTotal (R p q) (R p r) with
  | inl h=>
    rw [Int.min_def,if_pos h] at em
    have n:=normOfValEq hz hq em
    have e:=normReverse hp.out hq hr h
    have nn : ¬rle (norm p q) (norm p r) := fun t=>hne (posAnti hqP hrP t e)
    rw [n];unfold maxR;rw [if_neg nn]
  | inr h=>
    have nn : ¬R p q≤R p r := by
      intro t
      apply hv
      have h1:ip (R p q)+ineg (R p r)≤ineg (R p q)+ip (R p r) := (Peanlib.RatOrderBridge.signedLe _ _).mp t
      have h2: ip (R p r)+ineg (R p q)≤ineg (R p r)+ip (R p q) := (Peanlib.RatOrderBridge.signedLe _ _).mp h
      rw [Nat.add_comm (ip (R p r)),Nat.add_comm (ineg (R p r))] at h2
      have ee:=Nat.le_antisymm h1 h2
      exact (Peanlib.RatOrderBridge.decode _).symm.trans (((Peanis.Analysis.Difference.eq _ _ _ _).mpr ee).trans (Peanlib.RatOrderBridge.decode _))
    rw [Int.min_def,if_neg nn] at em
    have n:=normOfValEq hz hr em
    have e:=normReverse hp.out hr hq h
    rw [n];unfold maxR;rw [if_pos e]
#print axioms absAddZero
#print axioms valAddZero
#print axioms exactMax
end Peanlib.PadicNormAdd


