import PellFundInverseNative
namespace Peanlib.PellPositiveVariantNative
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport Peanlib.PellFundNative Peanlib.PellFundInverseNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev magState (B:St):St:=(natCode (Mag B.1), natCode (Mag B.2))
abbrev negState (B:St):St:=(rawNeg B.1,rawNeg B.2)
abbrev Either (P Q:Prop):Prop:=(P→False)→Q
abbrev VariantsCode (B E:St):Prop:=Either (EqState B E) (Either (EqState B (invState E)) (Either (EqState B (negState E)) (EqState B (negState (invState E)))))
abbrev VP := ∀ dp dn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → PPos ⟨dp,dn⟩ →
  NC (Normal (magState (st up un vp vn)).1) (NC (Normal (magState (st up un vp vn)).2)
  (NC (NormRaw ⟨dp,dn⟩ (magState (st up un vp vn))) (NC (PPos (magState (st up un vp vn)).1)
  (NC (CNonneg (magState (st up un vp vn)).2) (VariantsCode (st up un vp vn) (magState (st up un vp vn)))))))
theorem encodeNeg (z:Int):encode (-z)=rawNeg (encode z) := by
  cases z with
  | ofNat n=>cases n <;>rfl
  | negSucc n=>rfl
theorem negSq (z:Int):(-z)*(-z)=z*z := by
  cases z with
  | ofNat n=>cases n <;>rfl
  | negSucc n=>rfl
def sneg {d:Int} (a:Sol d):Sol d :=
  ⟨qneg a.val,propertyOfRaw _ (by
    change (-sx a)*(-sx a)-d*((-sy a)*(-sy a))=1
    rw [negSq,negSq]
    exact propertyRaw a)⟩
def Variants {d:Int} (a b:Sol d):Prop := a=b ∨ a=sinv b ∨ a=sneg b ∨ a=sneg (sinv b)
theorem invCode {d:Int} (a:Sol d):stateOf (sinv a).val=invState (stateOf a.val) :=
  Prod.ext rfl (encodeNeg (sy a))
theorem negCode {d:Int} (a:Sol d):stateOf (sneg a).val=negState (stateOf a.val) :=
  Prod.ext (encodeNeg (sx a)) (encodeNeg (sy a))
theorem eqEncoded {a b:Int} (h:encode a=encode b):a=b :=
  (decode_encode a).symm.trans ((congrArg decode h).trans (decode_encode b))
theorem solEq {d:Int} {a b:Sol d} (hx:sx a=sx b) (hy:sy a=sy b):a=b :=
  Subtype.ext (congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) hx hy)
def solDecEq {d:Int} (a b:Sol d):Decidable (a=b) :=
  match (inferInstance : Decidable (sx a=sx b)) with
  | isTrue hx => match (inferInstance : Decidable (sy a=sy b)) with
    | isTrue hy=>isTrue (solEq hx hy)
    | isFalse hy=>isFalse (fun e=>hy (congrArg sy e))
  | isFalse hx=>isFalse (fun e=>hx (congrArg sx e))
theorem fromEqState {d:Int} {a b:Sol d} (h:EqState (stateOf a.val) (stateOf b.val)):a=b := by
  have e:=stateZero h
  exact solEq (eqEncoded (congrArg Prod.fst e.symm)) (eqEncoded (congrArg Prod.snd e.symm))
theorem decodeVariants {d:Int} {a b:Sol d} (h:VariantsCode (stateOf a.val) (stateOf b.val)):Variants a b := by
  match solDecEq a b with
  | isTrue e=>exact Or.inl e
  | isFalse e=>
    have h1:=h (fun p=>e (fromEqState p))
    match solDecEq a (sinv b) with
    | isTrue e2=>exact Or.inr (Or.inl e2)
    | isFalse e2=>
      have h2:=h1 (fun p=>e2 (fromEqState ((invCode b).symm ▸ p)))
      match solDecEq a (sneg b) with
      | isTrue e3=>exact Or.inr (Or.inr (Or.inl e3))
      | isFalse e3=>
        have h3:=h2 (fun p=>e3 (fromEqState ((negCode b).symm ▸ p)))
        have hs:stateOf (sneg (sinv b)).val=negState (invState (stateOf b.val)) :=
          (negCode (sinv b)).trans (congrArg negState (invCode b))
        exact Or.inr (Or.inr (Or.inr (fromEqState (hs.symm ▸ h3))))
theorem variant (c:VP) {d:Int} (hd:0<d) (a:Sol d):∃ b:Sol d,0<sx b ∧ 0≤sy b ∧ Variants a b := by
  let D:=encode d
  let B:=stateOf a.val
  let E:=magState B
  have q:=c D.pos D.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) ((posN _).mp hd)
  have hnX:Normal E.1:=nleft q
  have hnY:Normal E.2:=nleft (nright q)
  have hNorm:NormRaw D E:=nleft (nright (nright q))
  have hp:PPos E.1:=nleft (nright (nright (nright q)))
  have hy:CNonneg E.2:=nleft (nright (nright (nright (nright q))))
  have hv:VariantsCode B E:=nright (nright (nright (nright (nright q))))
  let z:Zsqrtd d:=⟨decode E.1,decode E.2⟩
  let b:Sol d:=⟨z,propertyOfRaw z (decodeNorm E hNorm)⟩
  have e:stateOf b.val=E:=Prod.ext (encode_decode E.1 hnX) (encode_decode E.2 hnY)
  have vv:VariantsCode B (stateOf b.val):=e.symm ▸ hv
  exact ⟨b,(posBridge E.1 rfl).mp hp,(nonnegBridge E.2 rfl).mp hy,decodeVariants vv⟩
end Peanlib.PellPositiveVariantNative
#print axioms Peanlib.PellPositiveVariantNative.sneg
#print axioms Peanlib.PellPositiveVariantNative.solDecEq
#print axioms Peanlib.PellPositiveVariantNative.decodeVariants
#print axioms Peanlib.PellPositiveVariantNative.variant
