import PellPositiveVariantNative
import PellZPowerNative
namespace Peanlib.PellFundMonotonicNative
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport Peanlib.PellFundNative Peanlib.PellFundInverseNative Peanlib.PellPositiveVariantNative Peanlib.PellZPowerNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev SignedStrict := ∀ dp dn xp xn yp yn ep en fp fn up un vp vn cp cn qp qn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨ep,en⟩ → Normal ⟨fp,fn⟩ → ZP ⟨dp,dn⟩ (st xp xn yp yn) ⟨ep,en⟩ (st up un vp vn) → ZP ⟨dp,dn⟩ (st xp xn yp yn) ⟨fp,fn⟩ (st cp cn qp qn) →
  CLt ⟨ep,en⟩ ⟨fp,fn⟩ → CLt ⟨vp,vn⟩ ⟨qp,qn⟩
abbrev SignedIff := ∀ dp dn xp xn yp yn ep en fp fn up un vp vn cp cn qp qn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨ep,en⟩ → Normal ⟨fp,fn⟩ → ZP ⟨dp,dn⟩ (st xp xn yp yn) ⟨ep,en⟩ (st up un vp vn) → ZP ⟨dp,dn⟩ (st xp xn yp yn) ⟨fp,fn⟩ (st cp cn qp qn) →
  NC (CLt ⟨vp,vn⟩ ⟨qp,qn⟩ → CLt ⟨ep,en⟩ ⟨fp,fn⟩) (CLt ⟨ep,en⟩ ⟨fp,fn⟩ → CLt ⟨vp,vn⟩ ⟨qp,qn⟩)
abbrev SignedOne := ∀ dp dn xp xn yp yn ep en up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨ep,en⟩ → ZP ⟨dp,dn⟩ (st xp xn yp yn) ⟨ep,en⟩ (st up un vp vn) →
  NC (EqState (st up un vp vn) identity → Eqv ⟨ep,en⟩ (natCode 0)) (Eqv ⟨ep,en⟩ (natCode 0) → EqState (st up un vp vn) identity)
abbrev SignedNotNeg := ∀ dp dn xp xn yp yn ep en fp fn up un vp vn cp cn qp qn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨ep,en⟩ → Normal ⟨fp,fn⟩ → ZP ⟨dp,dn⟩ (st xp xn yp yn) ⟨ep,en⟩ (st up un vp vn) → ZP ⟨dp,dn⟩ (st xp xn yp yn) ⟨fp,fn⟩ (st cp cn qp qn) →
  EqState (st up un vp vn) (negState (st cp cn qp qn)) → False
abbrev MonoBundle := NC Cert (NC SignedStrict (NC SignedIff (NC SignedOne SignedNotNeg)))
theorem strictC (c:MonoBundle):SignedStrict:=nleft (nright c)
theorem iffC (c:MonoBundle):SignedIff:=nleft (nright (nright c))
theorem oneC (c:MonoBundle):SignedOne:=nleft (nright (nright (nright c)))
theorem notnegC (c:MonoBundle):SignedNotNeg:=nright (nright (nright (nright c)))
theorem ltN (a b:Int):CLt (encode a) (encode b) ↔ a<b := ltBridge _ _ (decode_encode _) (decode_encode _)
theorem mono (c:MonoBundle) {d:Int} {a:Sol d} (h:Fund a) {m n:Int} (hn:m<n):syzpow a m<syzpow a n := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode m
  let F:=encode n
  let B:=stateOf (szpow a m).val
  let C:=stateOf (szpow a n).val
  exact (ltN _ _).mp (strictC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg F.pos F.neg B.1.pos B.1.neg B.2.pos B.2.neg C.1.pos C.1.neg C.2.pos C.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (zrealize a m) (zrealize a n) ((ltN _ _).mpr hn))
theorem monoIff (c:MonoBundle) {d:Int} {a:Sol d} (h:Fund a) (m n:Int):syzpow a m<syzpow a n ↔ m<n := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode m
  let F:=encode n
  let B:=stateOf (szpow a m).val
  let C:=stateOf (szpow a n).val
  have q:=iffC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg F.pos F.neg B.1.pos B.1.neg B.2.pos B.2.neg C.1.pos C.1.neg C.2.pos C.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (zrealize a m) (zrealize a n)
  exact ⟨fun h=> (ltN _ _).mp (nleft q ((ltN _ _).mpr h)),fun h=> (ltN _ _).mp (nright q ((ltN _ _).mpr h))⟩
theorem isOne (c:MonoBundle) {d:Int} {a:Sol d} (h:Fund a) (n:Int):szpow a n=sone d ↔ n=0 := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode n
  let B:=stateOf (szpow a n).val
  have q:=oneC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg B.1.pos B.1.neg B.2.pos B.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (zrealize a n)
  constructor
  · intro e
    have s:B=identity:=congrArg (fun z:Sol d=>stateOf z.val) e
    exact (zeroN _).mpr (nleft q (eqState s))
  · intro e
    have r:EqState B identity:=nright q ((zeroN _).mp e)
    exact fromEqState r
theorem notNeg (c:MonoBundle) {d:Int} {a:Sol d} (h:Fund a) (m n:Int):szpow a m≠sneg (szpow a n) := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode m
  let F:=encode n
  let B:=stateOf (szpow a m).val
  let C:=stateOf (szpow a n).val
  intro e
  have eqB:B=negState C:=(congrArg (fun z:Sol d=>stateOf z.val) e).trans (negCode (szpow a n))
  exact notnegC c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg F.pos F.neg B.1.pos B.1.neg B.2.pos B.2.neg C.1.pos C.1.neg C.2.pos C.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (realizeF h) (encode_normal _) (encode_normal _) (zrealize a m) (zrealize a n) (eqState eqB)
end Peanlib.PellFundMonotonicNative
#print axioms Peanlib.PellFundMonotonicNative.mono
#print axioms Peanlib.PellFundMonotonicNative.monoIff
#print axioms Peanlib.PellFundMonotonicNative.isOne
#print axioms Peanlib.PellFundMonotonicNative.notNeg
