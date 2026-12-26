import PellZPowerFormal
import PellZPowerSupport
namespace Peanlib.PellZPowerNative
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev QNeg (E:Code) : Prop := NL E.pos.succ E.neg
abbrev znegState (B:St) : St := (B.1,rawNeg B.2)
abbrev ZPos (D:Code) (A:St) (E:Code) (C:St) : Prop := E.neg=0 → PP D A E.pos C
abbrev ZNeg (D:Code) (A:St) (E:Code) (C:St) : Prop :=
  E.pos=0 → NL 1 E.neg → ∀ xp xn yp yn : Nat, PP D A E.neg (st xp xn yp yn) → EqState C (znegState (st xp xn yp yn))
abbrev ZP (D:Code) (A:St) (E:Code) (C:St) : Prop := NC (ZPos D A E C) (ZNeg D A E C)
abbrev ZX := ∀ dp dn ap an bp bn ep en xp xn yp yn : Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ → NormRaw ⟨dp,dn⟩ (st ap an bp bn) →
  Normal ⟨ep,en⟩ → ZP ⟨dp,dn⟩ (st ap an bp bn) ⟨ep,en⟩ (st xp xn yp yn) →
  PPos ⟨ap,an⟩ → PPos ⟨xp,xn⟩
abbrev ZYP := ∀ dp dn ap an bp bn ep en xp xn yp yn : Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ → NormRaw ⟨dp,dn⟩ (st ap an bp bn) →
  Normal ⟨ep,en⟩ → ZP ⟨dp,dn⟩ (st ap an bp bn) ⟨ep,en⟩ (st xp xn yp yn) →
  PPos ⟨ap,an⟩ → PPos ⟨bp,bn⟩ → PPos ⟨ep,en⟩ → PPos ⟨yp,yn⟩
abbrev ZYN := ∀ dp dn ap an bp bn ep en xp xn yp yn : Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ → NormRaw ⟨dp,dn⟩ (st ap an bp bn) →
  Normal ⟨ep,en⟩ → ZP ⟨dp,dn⟩ (st ap an bp bn) ⟨ep,en⟩ (st xp xn yp yn) →
  PPos ⟨ap,an⟩ → PPos ⟨bp,bn⟩ → QNeg ⟨ep,en⟩ → QNeg ⟨yp,yn⟩
abbrev ZY0 := ∀ dp dn ap an bp bn ep en xp xn yp yn : Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ → NormRaw ⟨dp,dn⟩ (st ap an bp bn) →
  Normal ⟨ep,en⟩ → ZP ⟨dp,dn⟩ (st ap an bp bn) ⟨ep,en⟩ (st xp xn yp yn) →
  PPos ⟨ap,an⟩ → PPos ⟨bp,bn⟩ → Eqv ⟨ep,en⟩ (natCode 0) → Eqv ⟨yp,yn⟩ (natCode 0)
abbrev ZCert := NC ZX (NC ZYP (NC ZYN ZY0))
theorem checkedZ : ZCert := Peanlib.PellZPowerFormal.exportedNegative
theorem zxc (c:ZCert):ZX:=nleft c
theorem zypc (c:ZCert):ZYP:=nleft (nright c)
theorem zync (c:ZCert):ZYN:=nleft (nright (nright c))
theorem zy0c (c:ZCert):ZY0:=nright (nright (nright c))
theorem nconj {P Q:Prop} (p:P) (q:Q) : NC P Q := fun f=>f p q
theorem eqState {A B:St} (e:A=B) : EqState A B := by
  cases e
  exact nconj rfl (nconj rfl (nconj rfl rfl))
theorem encodeNeg (z:Int) : encode (-z)=rawNeg (encode z) := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl
theorem starState {d:Int} (a:Zsqrtd d) : stateOf (qstar a)=znegState (stateOf a) := by
  exact Prod.ext rfl (encodeNeg a.im)
theorem noNL10 (h:NL 1 0):False := h fun k e => Nat.noConfusion ((Nat.succ_add 0 k).symm.trans e)
theorem zrealize {d:Int} (a:Sol d) (n:Int) : ZP (encode d) (stateOf a.val) (encode n) (stateOf (szpow a n).val) := by
  cases n with
  | ofNat n =>
    apply nconj
    · intro _
      change PP (encode d) (stateOf a.val) n (stateOf (snpow a n).val)
      rw [valNPow]
      exact realize checked a.val n
    · intro _ h
      exact False.elim (noNL10 h)
  | negSucc n =>
    apply nconj
    · intro h
      exact False.elim (Nat.noConfusion h)
    · intro _ _ xp xn yp yn hp
      let D:=encode d
      let A:=stateOf a.val
      let B:=stateOf (qpow a.val n.succ)
      have hb := realize checked a.val n.succ
      have eu : EqState B (st xp xn yp yn) :=
        ucert checked D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg n.succ B.1.pos B.1.neg B.2.pos B.2.neg xp xn yp yn hb hp
      have e : st xp xn yp yn=B := stateZero eu
      change EqState (stateOf (qstar (snpow a n.succ).val)) (znegState (st xp xn yp yn))
      rw [valNPow,starState,e]
      exact eqState rfl
theorem negN (z:Int):z<0 ↔ QNeg (encode z) := by
  have h:=ltBridge (encode z) (natCode 0) (decode_encode z) (natCode_correct 0)
  change NL ((encode z).pos+0).succ ((encode z).neg+0) ↔ z<0 at h
  rw [Nat.add_zero,Nat.add_zero] at h
  exact h.symm
theorem zeroN (z:Int): z=0 ↔ Eqv (encode z) (natCode 0) :=
  (eqBridge _ _ (decode_encode _) (natCode_correct 0)).symm
theorem zxPos (c:ZCert) {d:Int} {a:Sol d} (h:0<sx a) (n:Int) : 0<sxzpow a n := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode n
  let C:=stateOf (szpow a n).val
  apply (posN _).mpr
  exact zxc c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg C.1.pos C.1.neg C.2.pos C.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (encode_normal _) (zrealize a n) ((posN _).mp h)
theorem zyPos (c:ZCert) {d:Int} {a:Sol d} (hx:0<sx a) (hy:0<sy a) {n:Int} (hn:0<n) : 0<syzpow a n := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode n
  let C:=stateOf (szpow a n).val
  apply (posN _).mpr
  exact zypc c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg C.1.pos C.1.neg C.2.pos C.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (encode_normal _) (zrealize a n) ((posN _).mp hx) ((posN _).mp hy) ((posN _).mp hn)
theorem zyNeg (c:ZCert) {d:Int} {a:Sol d} (hx:0<sx a) (hy:0<sy a) {n:Int} (hn:n<0) : syzpow a n<0 := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode n
  let C:=stateOf (szpow a n).val
  apply (negN _).mpr
  exact zync c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg C.1.pos C.1.neg C.2.pos C.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (encode_normal _) (zrealize a n) ((posN _).mp hx) ((posN _).mp hy) ((negN _).mp hn)
theorem zyZero (c:ZCert) {d:Int} {a:Sol d} (hx:0<sx a) (hy:0<sy a) {n:Int} (hn:n=0) : syzpow a n=0 := by
  let D:=encode d
  let A:=stateOf a.val
  let E:=encode n
  let C:=stateOf (szpow a n).val
  apply (zeroN _).mpr
  exact zy0c c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg E.pos E.neg C.1.pos C.1.neg C.2.pos C.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (encode_normal _) (zrealize a n) ((posN _).mp hx) ((posN _).mp hy) ((zeroN _).mp hn)
theorem noNLsucc0 (n:Nat) (h:NL n.succ 0):False :=
  h fun k e => Nat.noConfusion ((Nat.succ_add n k).symm.trans e)
theorem nlOneSucc (n:Nat):NL 1 n.succ := fun no => no n (Nat.one_add n)
theorem signPos (z:Int) (h:0<z):z.sign=1 := by
  have hn := (posN z).mp h
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (noNLsucc0 0 hn)
    | succ n => rfl
  | negSucc n => exact False.elim (noNLsucc0 n.succ hn)
theorem signNeg (z:Int) (h:z<0):z.sign=(-1) := by
  have hn := (negN z).mp h
  cases z with
  | ofNat n => exact False.elim (noNLsucc0 n hn)
  | negSucc n => rfl
theorem zsign (c:ZCert) {d:Int} {a:Sol d} (hx:0<sx a) (hy:0<sy a) (n:Int) : (syzpow a n).sign=n.sign := by
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      change (syzpow a 0).sign=(0:Int).sign
      rw [zyZero c hx hy (n:=0) rfl]
    | succ n => exact signPos _ (zyPos c hx hy ((posN (Int.ofNat n.succ)).mpr (nlOneSucc n)))
  | negSucc n => exact signNeg _ (zyNeg c hx hy ((negN (Int.negSucc n)).mpr (nlOneSucc n)))
end Peanlib.PellZPowerNative
#print axioms Peanlib.PellZPowerNative.zrealize
#print axioms Peanlib.PellZPowerNative.zxPos
#print axioms Peanlib.PellZPowerNative.zyPos
#print axioms Peanlib.PellZPowerNative.zsign
#print axioms Peanlib.PellZPowerNative.checkedZ
