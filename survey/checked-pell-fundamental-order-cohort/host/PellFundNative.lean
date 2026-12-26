import PellZPowerSupport
namespace Peanlib.PellFundNative
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev Mag (A:Code):Nat := A.pos+A.neg
abbrev NLte (a b:Nat):Prop := (∀ k:Nat,a+k=b→False)→False
abbrev GtOne (A:Code):Prop := NL (1+A.neg).succ A.pos
abbrev MinF (D:Code) (A:St):Prop := ∀ xp xn yp yn:Nat,
  Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw D (st xp xn yp yn) → GtOne ⟨xp,xn⟩ →
    NLte (Mag A.1) (Mag ⟨xp,xn⟩)
abbrev FF (D:Code) (A:St):Prop := NC (GtOne A.1) (NC (PPos A.2) (MinF D A))
abbrev BX := ∀ dp dn xp xn yp yn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) → PPos ⟨xp,xn⟩
abbrev BD := ∀ dp dn xp xn yp yn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) → PPos ⟨dp,dn⟩
abbrev BNS := ∀ dp dn xp xn yp yn k:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) → dp≠k*k
abbrev BXL := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → GtOne ⟨up,un⟩ → NLte (Mag ⟨xp,xn⟩) (Mag ⟨up,un⟩)
abbrev OYL := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → GtOne ⟨up,un⟩ → PPos ⟨vp,vn⟩ → NLte (Mag ⟨yp,yn⟩) (Mag ⟨vp,vn⟩)
abbrev OU := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) → FF ⟨dp,dn⟩ (st up un vp vn) →
    NC (Mag ⟨xp,xn⟩=Mag ⟨up,un⟩) (Mag ⟨yp,yn⟩=Mag ⟨vp,vn⟩)
abbrev Basic := NC BX (NC BD (NC BNS BXL))
abbrev Order := NC OYL OU
theorem nconj {P Q:Prop} (p:P) (q:Q):NC P Q := fun f=>f p q
theorem bx (c:Basic):BX:=nleft c
theorem bd (c:Basic):BD:=nleft (nright c)
theorem bns (c:Basic):BNS:=by
  intro dp dn xp xn yp yn k hd hx hy hp hf he
  exact (nright (nright c)) (fun proof _ => proof dp dn xp xn yp yn k hd hx hy hp hf he)
theorem bxl (c:Basic):BXL:=nright (nright (nright c))
theorem oyl (c:Order):OYL:=nleft c
theorem ou (c:Order):OU:=nright c
def Fund {d:Int} (a:Sol d):Prop := 1<sx a ∧ 0<sy a ∧ ∀ {b:Sol d}, 1<sx b → sx a≤sx b
def CleanSquare (d:Int):Prop := ∃ r:Int,d=r*r
theorem gtoneN (z:Int):1<z ↔ GtOne (encode z) := by
  have q:=ltBridge (natCode 1) (encode z) (natCode_correct 1) (decode_encode z)
  change NL (1+(encode z).neg).succ (0+(encode z).pos) ↔ 1<z at q
  rw [Nat.zero_add] at q
  exact q.symm
theorem noNLsucc0 (n:Nat) (h:NL n.succ 0):False :=
  h fun k e => Nat.noConfusion ((Nat.succ_add n k).symm.trans e)
theorem posOne : (0:Int)<1 := (posN 1).mpr (fun f=>f 0 rfl)
theorem gtonePos {z:Int} (h:1<z):0<z := by
  have q := (gtoneN z).mp h
  apply (posN z).mpr
  intro no
  apply q
  intro k e
  apply no (k+1)
  calc
    (encode z).neg.succ+(k+1)=(1+(encode z).neg).succ+k := by
      let m:=(encode z).neg
      have e0:1+m=m.succ := (Nat.succ_add 0 m).trans (congrArg Nat.succ (Nat.zero_add m))
      have l:m.succ+(k+1)=(m+k).succ.succ := (Nat.add_succ m.succ k).trans (congrArg Nat.succ (Nat.succ_add m k))
      have r:(1+m).succ+k=(m+k).succ.succ :=
        (congrArg (fun n:Nat=>n.succ+k) e0).trans ((Nat.succ_add m.succ k).trans (congrArg Nat.succ (Nat.succ_add m k)))
      exact l.trans r.symm
    _=(encode z).pos := e
theorem magOfPos (z:Int) (h:0<z):z=Int.ofNat (Mag (encode z)) := by
  have hp := (posN z).mp h
  cases z with
  | ofNat n => rfl
  | negSucc n => exact False.elim (noNLsucc0 n.succ hp)
theorem natIntLe (a b:Nat):a≤b ↔ Int.ofNat a≤Int.ofNat b := by
  have h:=le_iff (natCode a) (natCode b)
  change a+0≤0+b ↔ decode (natCode a)≤decode (natCode b) at h
  rw [Nat.add_zero,Nat.zero_add,natCode_correct,natCode_correct] at h
  exact h
theorem magLeIff {a b:Int} (ha:0<a) (hb:0<b):NLte (Mag (encode a)) (Mag (encode b)) ↔ a≤b := by
  have q := (negLeIff (Mag (encode a)) (Mag (encode b))).trans (natIntLe _ _)
  exact q.trans ⟨fun h=> (magOfPos a ha).symm ▸ (magOfPos b hb).symm ▸ h,
    fun h=> (magOfPos a ha) ▸ (magOfPos b hb) ▸ h⟩
theorem decodeNorm {d:Int} (B:St) (h:NormRaw (encode d) B) :
    decode B.1*decode B.1-d*(decode B.2*decode B.2)=1 := by
  exact (eqBridge _ _ (add_correct _ _ (mul_correct _ _ rfl rfl)
    (neg_correct _ (mul_correct _ _ (decode_encode _) (mul_correct _ _ rfl rfl)))) (natCode_correct 1)).mp h
theorem realizeF {d:Int} {a:Sol d} (h:Fund a) : FF (encode d) (stateOf a.val) := by
  apply nconj ((gtoneN _).mp h.1)
  apply nconj ((posN _).mp h.2.1)
  intro xp xn yp yn hx hy hn hg
  let X:Code:=⟨xp,xn⟩
  let Y:Code:=⟨yp,yn⟩
  let z:Zsqrtd d:=⟨decode X,decode Y⟩
  let b:Sol d:=⟨z,propertyOfRaw z (decodeNorm (X,Y) hn)⟩
  have Xenc:encode (sx b)=X:=encode_decode X hx
  have gt:1<sx b:=(gtoneN _).mpr (Xenc.symm ▸ hg)
  have mf : ∀ {b:Sol d}, 1<sx b → sx a≤sx b := h.2.2
  have bound:=@mf b gt
  have q:NLte (Mag (encode (sx a))) (Mag (encode (sx b))) := (magLeIff (gtonePos h.1) (gtonePos gt)).mpr bound
  rw [Xenc] at q
  exact q
theorem xPos (c:Basic) {d:Int} {a:Sol d} (h:Fund a):0<sx a := by
  let D:=encode d
  let A:=stateOf a.val
  exact (posN _).mpr (bx c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h))
theorem dPos (c:Basic) {d:Int} {a:Sol d} (h:Fund a):0<d := by
  let D:=encode d
  let A:=stateOf a.val
  exact (posN _).mpr (bd c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h))
theorem squareNat (r:Int) : r*r=Int.ofNat ((Mag (encode r))*(Mag (encode r))) := by
  cases r with
  | ofNat n => rfl
  | negSucc n =>
    change Int.ofNat ((n+1)*(n+1))=Int.ofNat ((0+(n+1))*(0+(n+1)))
    rw [Nat.zero_add]
theorem dNonSquare (c:Basic) {d:Int} {a:Sol d} (h:Fund a):¬CleanSquare d := by
  intro ⟨r,hr⟩
  let D:=encode d
  let A:=stateOf a.val
  have pp:=bns c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg (Mag (encode r)) (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h)
  have e:=hr.trans (squareNat r)
  have e' := congrArg (fun z:Int=>(encode z).pos) e
  exact pp e'
theorem xLe (c:Basic) {d:Int} {a b:Sol d} (h:Fund a) (hb:1<sx b):sx a≤sx b := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  exact (magLeIff (gtonePos h.1) (gtonePos hb)).mp (bxl c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (baseNorm b) ((gtoneN _).mp hb))
theorem yLe (c:Order) {d:Int} {a b:Sol d} (h:Fund a) (hb:1<sx b) (hy:0<sy b):sy a≤sy b := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  exact (magLeIff h.2.1 hy).mp (oyl c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (baseNorm b) ((gtoneN _).mp hb) ((posN _).mp hy))
theorem unique (c:Order) {d:Int} {a b:Sol d} (ha:Fund a) (hb:Fund b):a=b := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  have q:=ou c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF ha) (encode_normal _) (encode_normal _) (baseNorm b) (realizeF hb)
  have hx:Mag A.1=Mag B.1:=nleft q
  have hy:Mag A.2=Mag B.2:=nright q
  have ex:sx a=sx b:=(magOfPos _ (gtonePos ha.1)).trans ((congrArg Int.ofNat hx).trans (magOfPos _ (gtonePos hb.1)).symm)
  have ey:sy a=sy b:=(magOfPos _ ha.2.1).trans ((congrArg Int.ofNat hy).trans (magOfPos _ hb.2.1).symm)
  apply Subtype.ext
  exact congrArg₂ (fun x y:Int=>(⟨x,y⟩:Zsqrtd d)) ex ey
end Peanlib.PellFundNative
#print axioms Peanlib.PellFundNative.realizeF
#print axioms Peanlib.PellFundNative.xPos
#print axioms Peanlib.PellFundNative.dPos
#print axioms Peanlib.PellFundNative.dNonSquare
#print axioms Peanlib.PellFundNative.xLe
#print axioms Peanlib.PellFundNative.yLe
#print axioms Peanlib.PellFundNative.unique

#print axioms Peanlib.PellFundNative.gtonePos
#print axioms Peanlib.PellFundNative.magLeIff
#print axioms Peanlib.PellFundNative.natIntLe
