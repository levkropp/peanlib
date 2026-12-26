import NNRatAdditionSupport
import Arithmetic
import ADECrossReplay
import Mathlib.NumberTheory.ADEInequality
import Lean.Elab.Command
namespace Peanlib.ADEExact
open Peanlib.Compare Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatOrderBridge Peanis.Analysis.Difference
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev C : AddCert := Replay.arithmetic.1
abbrev inv (p:Nat) := rinv (rnat p)
abbrev sum3 (p q r:Nat) := radd C (inv p) (radd C (inv q) (radd C (inv r) rzero))
abbrev prod (p q r:Nat) := p*q*r
abbrev pairs (p q r:Nat) := p*q+p*r+q*r
abbrev H (p q r:Nat) := nle (prod p q r).succ (pairs p q r)
abbrev T3 := ∀ p q r:Nat,nle p q→nle q r→H p q r→nle p.succ 3
abbrev T4 := ∀ q r:Nat,nle q r→H 2 q r→nle q.succ 4
abbrev T6 := ∀ r:Nat,H 2 3 r→nle r.succ 6
abbrev Cross := ∀ p q r A B D C E F:Nat,nle 1 p→nle 1 q→nle 1 r→nle 1 D→nle 1 F→A*(q*r)=(q+r)*D+B*(q*r)→C*(p*D)+B*p*F=E*(p*D)+(D+A*p)*F→nle (F+E).succ C→H p q r
abbrev Bundle := nPair T3 (nPair T4 (nPair T6 Cross))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `ADECrossReplay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.ADEExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "ADE PA theorem mismatch"
  addDecl (.thmDecl {name:=`Peanlib.ADEExact.laws,levelParams:=[],type:=ty,value:=mkConst `ADECrossReplay.exportedNegative})
theorem invFields (n:Nat) (h:0<n) : (inv n).num=1 ∧ (inv n).den=n := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n=>
    unfold inv rinv
    have hn : ¬ (rnat (n+1)).num < 0 := intNatNotNeg _
    have hp : 0 < (rnat (n+1)).num := intNatPos _
    rw [dif_neg hn,dif_pos hp]
    exact ⟨rfl,rfl⟩
theorem addInvZero (n:Nat) (h:0<n) : radd C (inv n) rzero=inv n := by
  have G : addG (inv n) rzero=1 := gcdOne _
  unfold radd; rw [dif_pos G]
  apply ratFields
  · change rawNum (inv n) rzero=(inv n).num
    unfold rawNum
    rw [(invFields n h).1]
    change Int.ofNat (1*1+0*(inv n).den)=Int.ofNat 1
    rw [Nat.zero_mul]
  · exact Nat.mul_one _
theorem mulDecode (z:Int) (d:Nat) : value (ipos z*d) (ineg z*d)=Int.mul z (Int.ofNat d) :=
  (scale d _ _).trans (congrArg (fun t=>Int.mul t (Int.ofNat d)) (decode z))
theorem addCoord (a b:Rat) :
    let t:=radd C a b
    ipos t.num*a.den*b.den+(ineg a.num*b.den+ineg b.num*a.den)*t.den =
    ineg t.num*a.den*b.den+(ipos a.num*b.den+ipos b.num*a.den)*t.den := by
  let t:=radd C a b
  have L : value (ipos t.num*a.den*b.den) (ineg t.num*a.den*b.den)=Int.mul (Int.mul t.num (Int.ofNat a.den)) (Int.ofNat b.den) :=
    (scale b.den _ _).trans (congrArg (fun z=>Int.mul z (Int.ofNat b.den)) (mulDecode t.num a.den))
  have raw : value (ipos a.num*b.den+ipos b.num*a.den) (ineg a.num*b.den+ineg b.num*a.den)=rawNum a b :=
    (add _ _ _ _).trans (congrArg₂ Int.add (mulDecode a.num b.den) (mulDecode b.num a.den))
  have R : value ((ipos a.num*b.den+ipos b.num*a.den)*t.den) ((ineg a.num*b.den+ineg b.num*a.den)*t.den)=Int.mul (rawNum a b) (Int.ofNat t.den) :=
    (scale t.den _ _).trans (congrArg (fun z=>Int.mul z (Int.ofNat t.den)) raw)
  exact (Peanis.Analysis.Difference.eq _ _ _ _).mp (L.trans ((addCross C a b).trans R.symm))
theorem crossNumeric {p q r A B D C E F:Nat} (hp:0<p) (hq:0<q) (hr:0<r) (hD:0<D) (hF:0<F)
    (h1:A*(q*r)=(q+r)*D+B*(q*r)) (h2:C*(p*D)+B*p*F=E*(p*D)+(D+A*p)*F) (h3:F+E<C) : prod p q r<pairs p q r := by
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro _ cross
  exact deny ((nltIff _ _).mp (cross p q r A B D C E F ((nltIff _ _).mpr hp) ((nltIff _ _).mpr hq) ((nltIff _ _).mpr hr) ((nltIff _ _).mpr hD) ((nltIff _ _).mpr hF) h1 h2 ((nltIff _ _).mpr h3)))
theorem coordInner (S a b:Rat) (q r:Nat) (an:a.num=1) (ad:a.den=q) (bn:b.num=1) (bd:b.den=r)
    (H1:ipos S.num*a.den*b.den+(ineg a.num*b.den+ineg b.num*a.den)*S.den = ineg S.num*a.den*b.den+(ipos a.num*b.den+ipos b.num*a.den)*S.den) :
    ipos S.num*(q*r)=(q+r)*S.den+ineg S.num*(q*r) := by
  have an0 : ineg a.num=0:=congrArg ineg an
  have ap1 : ipos a.num=1:=congrArg ipos an
  have bn0 : ineg b.num=0:=congrArg ineg bn
  have bp1 : ipos b.num=1:=congrArg ipos bn
  have L : ipos S.num*a.den*b.den+(ineg a.num*b.den+ineg b.num*a.den)*S.den=ipos S.num*q*r+(0*r+0*q)*S.den :=
    congrArg₂ Nat.add (congrArg₂ Nat.mul (congrArg (Nat.mul (ipos S.num)) ad) bd)
      (congrArg (fun x=>x*S.den) (congrArg₂ Nat.add (congrArg₂ Nat.mul an0 bd) (congrArg₂ Nat.mul bn0 ad)))
  have R : ineg S.num*a.den*b.den+(ipos a.num*b.den+ipos b.num*a.den)*S.den=ineg S.num*q*r+(1*r+1*q)*S.den :=
    congrArg₂ Nat.add (congrArg₂ Nat.mul (congrArg (Nat.mul (ineg S.num)) ad) bd)
      (congrArg (fun x=>x*S.den) (congrArg₂ Nat.add (congrArg₂ Nat.mul ap1 bd) (congrArg₂ Nat.mul bp1 ad)))
  have H:=L.symm.trans (H1.trans R)
  have z : (0*r+0*q)*S.den=0 := (congrArg (fun x=>x*S.den) (congrArg₂ Nat.add (Nat.zero_mul r) (Nat.zero_mul q))).trans (Nat.zero_mul _)
  have leftNorm : ipos S.num*q*r+(0*r+0*q)*S.den=ipos S.num*(q*r) :=
    (congrArg (Nat.add (ipos S.num*q*r)) z).trans ((Nat.add_zero _).trans (Peanlib.Compare.mulAssoc _ _ _))
  have rightNorm : ineg S.num*q*r+(1*r+1*q)*S.den=(q+r)*S.den+ineg S.num*(q*r) :=
    (congrArg₂ Nat.add (Peanlib.Compare.mulAssoc _ _ _) (congrArg (fun x=>x*S.den) ((congrArg₂ Nat.add (Nat.one_mul r) (Nat.one_mul q)).trans (Nat.add_comm r q)))).trans (Nat.add_comm _ _)
  exact leftNorm.symm.trans (H.trans rightNorm)
theorem coordOuter (T S a:Rat) (p:Nat) (an:a.num=1) (ad:a.den=p)
    (H2:ipos T.num*a.den*S.den+(ineg a.num*S.den+ineg S.num*a.den)*T.den = ineg T.num*a.den*S.den+(ipos a.num*S.den+ipos S.num*a.den)*T.den) :
    ipos T.num*(p*S.den)+ineg S.num*p*T.den=ineg T.num*(p*S.den)+(S.den+ipos S.num*p)*T.den := by
  have an0 : ineg a.num=0:=congrArg ineg an
  have ap1 : ipos a.num=1:=congrArg ipos an
  have leftNorm : ipos T.num*a.den*S.den+(ineg a.num*S.den+ineg S.num*a.den)*T.den=ipos T.num*(p*S.den)+ineg S.num*p*T.den :=
    congrArg₂ Nat.add ((congrArg (fun x=>ipos T.num*x*S.den) ad).trans (Peanlib.Compare.mulAssoc _ _ _))
      (congrArg (fun x=>x*T.den) ((congrArg₂ Nat.add ((congrArg (fun x=>x*S.den) an0).trans (Nat.zero_mul _)) (congrArg (Nat.mul (ineg S.num)) ad)).trans (Nat.zero_add _)))
  have rightNorm : ineg T.num*a.den*S.den+(ipos a.num*S.den+ipos S.num*a.den)*T.den=ineg T.num*(p*S.den)+(S.den+ipos S.num*p)*T.den :=
    congrArg₂ Nat.add ((congrArg (fun x=>ineg T.num*x*S.den) ad).trans (Peanlib.Compare.mulAssoc _ _ _))
      (congrArg (fun x=>x*T.den) (congrArg₂ Nat.add ((congrArg (fun x=>x*S.den) ap1).trans (Nat.one_mul _)) (congrArg (Nat.mul (ipos S.num)) ad)))
  exact leftNorm.symm.trans (H2.trans rightNorm)
theorem coordOrder (T:Rat) (h:rlt rone T) : T.den+ineg T.num<ipos T.num := by
  have H3:=(ratLtCross _ _).mp h
  change 1*T.den+ineg T.num*1 < 0*T.den+ipos T.num*1 at H3
  simpa only [Nat.one_mul,Nat.mul_one,Nat.zero_mul,Nat.zero_add] using H3
theorem crossFromSum (p q r:PNat) (h:rlt rone (sum3 p.val q.val r.val)) : prod p.val q.val r.val < pairs p.val q.val r.val := by
  let a:=inv p.val
  let b:=inv q.val
  let c:=inv r.val
  let S:=radd C b c
  let T:=radd C a S
  have h' : rlt rone T := by
    change rlt rone (radd C a (radd C b (radd C c rzero))) at h
    have z:=addInvZero r.val r.2
    change radd C c rzero=c at z
    rw [z] at h
    exact h
  have hq:=invFields q.val q.2
  have hr:=invFields r.val r.2
  have hp:=invFields p.val p.2
  have h1:=coordInner S b c q.val r.val hq.1 hq.2 hr.1 hr.2 (addCoord b c)
  have h2:=coordOuter T S a p.val hp.1 hp.2 (addCoord a S)
  have h3:=coordOrder T h'
  exact crossNumeric p.2 q.2 r.2 (denPos S) (denPos T) h1 h2 h3
theorem ltThree : ∀ {p q r:PNat},p.val≤q.val→q.val≤r.val→ rlt rone (sum3 p.val q.val r.val)→p.val<3 := by
  intro p q r pq qr h
  have hp:=crossFromSum p q r h
  apply Decidable.byContradiction; intro deny; apply laws; intro t _
  exact deny ((nltIff _ _).mp (t p.val q.val r.val ((nleIff _ _).mpr pq) ((nleIff _ _).mpr qr) ((nltIff _ _).mpr hp)))
theorem ltFour : ∀ {q r:PNat},q.val≤r.val→ rlt rone (sum3 2 q.val r.val)→q.val<4 := by
  intro q r qr h; let p:PNat:=⟨2,by decide⟩; have hp:=crossFromSum p q r h
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro t _
  exact deny ((nltIff _ _).mp (t q.val r.val ((nleIff _ _).mpr qr) ((nltIff _ _).mpr hp)))
theorem ltSix : ∀ {r:PNat},rlt rone (sum3 2 3 r.val)→ r.val<6 := by
  intro r h; let p:PNat:=⟨2,by decide⟩; let q:PNat:=⟨3,by decide⟩; have hp:=crossFromSum p q r h
  apply Decidable.byContradiction; intro deny; apply laws; intro _ rest; apply rest; intro _ rest; apply rest; intro t _
  exact deny ((nltIff _ _).mp (t r.val ((nltIff _ _).mpr hp)))
end Peanlib.ADEExact
#print axioms Peanlib.ADEExact.ltThree
#print axioms Peanlib.ADEExact.ltFour
#print axioms Peanlib.ADEExact.ltSix



