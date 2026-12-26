import PellFundNative
namespace Peanlib.PellFundInverseNative
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport Peanlib.PellFundNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev invState (A:St):St:=(A.1,rawNeg A.2)
abbrev RX (D:Code) (A B:St):Code:=rawX D (invState A) B
abbrev RY (A B:St):Code:=rawY (invState A) B
abbrev CNonneg (C:Code):Prop:=NLte C.neg C.pos
abbrev CLt (C U:Code):Prop:=NL (C.pos+U.neg).succ (C.neg+U.pos)
abbrev ICross := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → GtOne ⟨up,un⟩ → PPos ⟨vp,vn⟩ →
  NLte (Mag ⟨up,un⟩*Mag ⟨yp,yn⟩) (Mag ⟨vp,vn⟩*Mag ⟨xp,xn⟩)
abbrev IY := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → GtOne ⟨up,un⟩ → PPos ⟨vp,vn⟩ →
  CNonneg (RY (st xp xn yp yn) (st up un vp vn))
abbrev IX := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → GtOne ⟨up,un⟩ → PPos ⟨vp,vn⟩ →
  PPos (RX ⟨dp,dn⟩ (st xp xn yp yn) (st up un vp vn))
abbrev IXlt := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → GtOne ⟨up,un⟩ → PPos ⟨vp,vn⟩ →
  CLt (RX ⟨dp,dn⟩ (st xp xn yp yn) (st up un vp vn)) ⟨up,un⟩
abbrev IC1:=NC ICross IY
abbrev IC2:=NC IX IXlt
theorem crossC (c:IC1):ICross:=nleft c
theorem inyC (c:IC1):IY:=nright c
theorem inxC (c:IC2):IX:=nleft c
theorem inxltC (c:IC2):IXlt:=nright c
theorem prodMag {a b:Int} (ha:0<a) (hb:0<b):a*b=Int.ofNat (Mag (encode a)*Mag (encode b)) :=
  congrArg₂ (fun p q:Int=>p*q) (magOfPos a ha) (magOfPos b hb)
theorem rawInvX {d:Int} (a b:Sol d) :
    decode (RX (encode d) (stateOf a.val) (stateOf b.val))=sx (smul b (sinv a)) := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  have h : decode (RX D A B)=sx b*sx a+d*(sy b*(-sy a)) :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
      (mul_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (neg_correct _ (decode_encode _))))
  exact h.trans (congrArg (fun t:Int=>sx b*sx a+t) (mulAssocCF d (sy b) (-sy a)).symm)
theorem rawInvY {d:Int} (a b:Sol d) :
    decode (RY (stateOf a.val) (stateOf b.val))=sy (smul b (sinv a)) :=
  add_correct _ _ (mul_correct _ _ (decode_encode _) (neg_correct _ (decode_encode _))) (mul_correct _ _ (decode_encode _) (decode_encode _))
theorem nonnegBridge (C:Code) {z:Int} (h:decode C=z):CNonneg C ↔ 0≤z := by
  have q:=le_iff (natCode 0) C
  change 0+C.neg≤0+C.pos ↔ decode (natCode 0)≤decode C at q
  rw [Nat.zero_add,Nat.zero_add,natCode_correct,h] at q
  exact (negLeIff _ _).trans q
theorem posBridge (C:Code) {z:Int} (h:decode C=z):PPos C ↔ 0<z := by
  have q:=ltBridge (natCode 0) C (natCode_correct 0) h
  change NL (0+C.neg).succ (0+C.pos) ↔ 0<z at q
  rw [Nat.zero_add,Nat.zero_add] at q
  exact q
theorem cross (c:IC1) {d:Int} {a b:Sol d} (h:Fund a) (hx:1<sx b) (hy:0<sy b):sx b*sy a≤sy b*sx a := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  have q:=crossC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (baseNorm b) ((gtoneN _).mp hx) ((posN _).mp hy)
  have z := (natIntLe _ _).mp ((negLeIff _ _).mp q)
  rw [prodMag (gtonePos hx) h.2.1,prodMag hy (gtonePos h.1)]
  exact z
theorem invY (c:IC1) {d:Int} {a b:Sol d} (h:Fund a) (hx:1<sx b) (hy:0<sy b):0≤sy (smul b (sinv a)) := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  exact (nonnegBridge _ (rawInvY a b)).mp (inyC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (baseNorm b) ((gtoneN _).mp hx) ((posN _).mp hy))
theorem invX (c:IC2) {d:Int} {a b:Sol d} (h:Fund a) (hx:1<sx b) (hy:0<sy b):0<sx (smul b (sinv a)) := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  exact (posBridge _ (rawInvX a b)).mp (inxC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (baseNorm b) ((gtoneN _).mp hx) ((posN _).mp hy))
theorem invXLt (c:IC2) {d:Int} {a b:Sol d} (h:Fund a) (hx:1<sx b) (hy:0<sy b):sx (smul b (sinv a))<sx b := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  exact (ltBridge _ _ (rawInvX a b) (decode_encode _)).mp (inxltC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (baseNorm b) ((gtoneN _).mp hx) ((posN _).mp hy))
end Peanlib.PellFundInverseNative
#print axioms Peanlib.PellFundInverseNative.cross
#print axioms Peanlib.PellFundInverseNative.invY
#print axioms Peanlib.PellFundInverseNative.invX
#print axioms Peanlib.PellFundInverseNative.invXLt
