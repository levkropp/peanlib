import PellFundInverseNative
namespace Peanlib.PellFundGenerationNative
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport Peanlib.PellFundNative Peanlib.PellFundInverseNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev Gen := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → PPos ⟨up,un⟩ → CNonneg ⟨vp,vn⟩ →
    NX fun k => NC (NLte k (Mag ⟨up,un⟩)) (PP ⟨dp,dn⟩ (st xp xn yp yn) k (st up un vp vn))
abbrev GBundle:=NC Cert Gen
theorem powerC (c:GBundle):Cert:=nleft c
theorem genC (c:GBundle):Gen:=nright c
def boundedDecide (p:Nat→Prop) [∀ n, Decidable (p n)] :
    (m:Nat) → Decidable (∃ n:Nat,n≤m ∧ p n)
  | 0 => match inferInstanceAs (Decidable (p 0)) with
      | isTrue h => isTrue ⟨0,Nat.le_refl _,h⟩
      | isFalse h => isFalse fun ⟨n,hn,hp⟩ => h ((Nat.eq_zero_of_le_zero hn) ▸ hp)
  | m+1 =>
      match boundedDecide p m with
      | isTrue h => isTrue (let ⟨n,hn,hp⟩:=h; ⟨n,Nat.le_trans hn (Nat.le_succ m),hp⟩)
      | isFalse h =>
        match inferInstanceAs (Decidable (p (m+1))) with
        | isTrue hh => isTrue ⟨m+1,Nat.le_refl _,hh⟩
        | isFalse hh => isFalse fun ⟨n,hn,hp⟩ =>
          match Nat.eq_or_lt_of_le hn with
          | Or.inl e => hh (e ▸ hp)
          | Or.inr l => h ⟨n,Nat.le_of_lt_succ l,hp⟩
theorem eqEncoded {a b:Int} (h:encode a=encode b):a=b :=
  (decode_encode a).symm.trans ((congrArg decode h).trans (decode_encode b))
theorem generate (c:GBundle) {d:Int} {a₁ a:Sol d} (h:Fund a₁) (hx:0<sx a) (hy:0≤sy a) :
    ∃ n:Nat,a=snpow a₁ n := by
  let D:=encode d
  let A:=stateOf a₁.val
  let B:=stateOf a.val
  let p:Nat→Prop:=fun n=> sx a=sxpow a₁ n ∧ sy a=sypow a₁ n
  have hny:CNonneg B.2 := (nonnegBridge _ (decode_encode (sy a))).mpr hy
  have ng:=genC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a₁) (realizeF h)
    (encode_normal _) (encode_normal _) (baseNorm a) ((posN _).mp hx) hny
  letI : ∀ n, Decidable (p n) := fun n=>inferInstanceAs (Decidable (sx a=sxpow a₁ n ∧ sy a=sypow a₁ n))
  letI : Decidable (∃ n:Nat,n≤Mag B.1 ∧ p n) := boundedDecide p (Mag B.1)
  have wit : ∃ n:Nat,n≤Mag B.1 ∧ p n := by
    apply Decidable.byContradiction
    intro no
    exact ng fun n hn => by
      have hb:NLte n (Mag B.1):=nleft hn
      have hw:PP D A n B:=nright hn
      let C:=stateOf (qpow a₁.val n)
      have hc:=realize (powerC c) a₁.val n
      have e:EqState B C:=ucert (powerC c) D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg n B.1.pos B.1.neg B.2.pos B.2.neg C.1.pos C.1.neg C.2.pos C.2.neg hw hc
      have same:C=B:=stateZero e
      have ex:sx a=sxpow a₁ n:=eqEncoded (congrArg Prod.fst same.symm)
      have ey:sy a=sypow a₁ n:=eqEncoded (congrArg Prod.snd same.symm)
      exact no ⟨n,(negLeIff _ _).mp hb,ex,ey⟩
  obtain ⟨n,_,ex,ey⟩:=wit
  refine ⟨n,Subtype.ext ?_⟩
  rw [valNPow]
  exact congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) ex ey
end Peanlib.PellFundGenerationNative
#print axioms Peanlib.PellFundGenerationNative.boundedDecide
#print axioms Peanlib.PellFundGenerationNative.generate
