import PellPowerFormal
import PellPowerAssocLinked
import QuadPort_prop
namespace Peanlib.PellPowerNativeGraph
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev St := Code × Code
abbrev st (xp xn yp yn : Nat) : St := (⟨xp,xn⟩,⟨yp,yn⟩)
abbrev NC (P Q : Prop) : Prop := (P → Q → False) → False
abbrev NX (P : Nat → Prop) : Prop := (∀ n, P n → False) → False
abbrev NL (a b : Nat) : Prop := (∀ k : Nat, a+k=b → False) → False
abbrev PPos (A : Code) : Prop := NL A.neg.succ A.pos
abbrev pr (a b : Nat) : Nat := (a+b)*(a+b)+a
abbrev record (A : St) : Nat := pr (pr A.1.pos A.1.neg) (pr A.2.pos A.2.neg)
abbrev rawX (D : Code) (A B : St) : Code :=
  rawAdd (rawMul B.1 A.1) (rawMul D (rawMul B.2 A.2))
abbrev rawY (A B : St) : Code := rawAdd (rawMul B.1 A.2) (rawMul B.2 A.1)
abbrev NormRaw (D : Code) (A : St) : Prop :=
  Eqv (rawAdd (rawMul A.1 A.1) (rawNeg (rawMul D (rawMul A.2 A.2)))) (natCode 1)
abbrev NStep (D : Code) (A B C : St) : Prop :=
  NC (Normal C.1) (NC (Eqv (rawX D A B) C.1) (NC (Normal C.2) (Eqv (rawY A B) C.2)))
abbrev NEntry (a b i x : Nat) : Prop :=
  NC (NL x.succ (Nat.succ ((Nat.succ i)*b))) (NX fun q => a=q*(Nat.succ ((Nat.succ i)*b))+x)
abbrev Edge (D : Code) (A : St) (X Y : Nat) : Prop :=
  NX fun xp => NX fun xn => NX fun yp => NX fun yn => NX fun up => NX fun un => NX fun vp => NX fun vn =>
    NC (X=record (st xp xn yp yn)) (NC (Y=record (st up un vp vn)) (NStep D A (st xp xn yp yn) (st up un vp vn)))
abbrev Rule (D : Code) (A : St) (p q n : Nat) : Prop :=
  ∀ i x y : Nat, NL i.succ n → NEntry p q i x → NEntry p q i.succ y → Edge D A x y
abbrev Trace (D : Code) (A : St) (X Y n : Nat) : Prop :=
  NX fun p => NX fun q => NC (NEntry p q 0 X) (NC (NEntry p q n Y) (Rule D A p q n))
abbrev identity : St := st 1 0 0 0
abbrev PP (D : Code) (A : St) (n : Nat) (B : St) : Prop := Trace D A (record identity) (record B) n
abbrev EqState (A B : St) : Prop := NC (A.1.pos=B.1.pos) (NC (A.1.neg=B.1.neg) (NC (A.2.pos=B.2.pos) (A.2.neg=B.2.neg)))
abbrev TZero := ∀ dp dn ap an bp bn xp xn yp yn : Nat,
  PP ⟨dp,dn⟩ (st ap an bp bn) 0 (st xp xn yp yn) → EqState identity (st xp xn yp yn)
abbrev Total := ∀ dp dn ap an bp bn n : Nat,
  NX fun xp => NX fun xn => NX fun yp => NX fun yn => PP ⟨dp,dn⟩ (st ap an bp bn) n (st xp xn yp yn)
abbrev Unique := ∀ dp dn ap an bp bn n xp xn yp yn up un vp vn : Nat,
  PP ⟨dp,dn⟩ (st ap an bp bn) n (st xp xn yp yn) →
  PP ⟨dp,dn⟩ (st ap an bp bn) n (st up un vp vn) → EqState (st xp xn yp yn) (st up un vp vn)
abbrev Succ := ∀ dp dn ap an bp bn n xp xn yp yn up un vp vn : Nat,
  PP ⟨dp,dn⟩ (st ap an bp bn) n (st xp xn yp yn) → PP ⟨dp,dn⟩ (st ap an bp bn) n.succ (st up un vp vn) →
  NStep ⟨dp,dn⟩ (st ap an bp bn) (st xp xn yp yn) (st up un vp vn)
abbrev Inv := ∀ dp dn ap an bp bn : Nat, Normal ⟨dp,dn⟩ → Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ →
  NormRaw ⟨dp,dn⟩ (st ap an bp bn) → ∀ n xp xn yp yn : Nat, PP ⟨dp,dn⟩ (st ap an bp bn) n (st xp xn yp yn) →
  NC (Normal ⟨xp,xn⟩) (NC (Normal ⟨yp,yn⟩) (NormRaw ⟨dp,dn⟩ (st xp xn yp yn)))
abbrev XP := ∀ dp dn ap an bp bn : Nat, Normal ⟨dp,dn⟩ → Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ →
  NormRaw ⟨dp,dn⟩ (st ap an bp bn) → PPos ⟨ap,an⟩ → ∀ n xp xn yp yn : Nat,
  PP ⟨dp,dn⟩ (st ap an bp bn) n (st xp xn yp yn) → PPos ⟨xp,xn⟩
abbrev YP := ∀ dp dn ap an bp bn : Nat, Normal ⟨dp,dn⟩ → Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ →
  NormRaw ⟨dp,dn⟩ (st ap an bp bn) → PPos ⟨ap,an⟩ → PPos ⟨bp,bn⟩ → ∀ n xp xn yp yn : Nat,
  PP ⟨dp,dn⟩ (st ap an bp bn) n.succ (st xp xn yp yn) → PPos ⟨yp,yn⟩
abbrev Cert := NC TZero (NC Total (NC Unique (NC Succ (NC Inv (NC XP YP)))))
theorem checked : Cert := Peanlib.PellPowerFormal.exportedNegative

class Stable (P : Prop) : Prop where
  take : ((P → False) → False) → P
instance eqStable (a b : Nat) : Stable (a=b) := ⟨Decidable.byContradiction⟩
instance falseStable : Stable False := ⟨fun h => h id⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P → Q) :=
  ⟨fun h p => Stable.take fun f => h fun k => f (k p)⟩
instance allStable {P : Nat → Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) :=
  ⟨fun h n => Stable.take fun f => h fun k => f (k n)⟩
instance nlStable (a b : Nat) : Stable (NL a b) := ⟨fun h k => h fun p => p k⟩
instance normStable (A : Code) : Stable (Normal A) := ⟨by change ((A.pos*A.neg=0 → False) → False) → A.pos*A.neg=0; exact Decidable.byContradiction⟩
instance eqvStable (A B : Code) : Stable (Eqv A B) :=
  ⟨by change ((A.pos+B.neg=A.neg+B.pos → False) → False) → A.pos+B.neg=A.neg+B.pos; exact Decidable.byContradiction⟩
theorem nleft {P Q : Prop} [Stable P] (h : NC P Q) : P := Stable.take fun k => h fun p _ => k p
theorem nright {P Q : Prop} [Stable Q] (h : NC P Q) : Q := Stable.take fun k => h fun _ q => k q
theorem zcert (c : Cert) : TZero := nleft c
theorem tcert (c : Cert) : Total := nleft (nright c)
theorem ucert (c : Cert) : Unique := nleft (nright (nright c))
theorem scert (c : Cert) : Succ := nleft (nright (nright (nright c)))
theorem icert (c : Cert) : Inv := nleft (nright (nright (nright (nright c))))
theorem xcert (c : Cert) : XP := nleft (nright (nright (nright (nright (nright c)))))
theorem ycert (c : Cert) : YP := nright (nright (nright (nright (nright (nright c)))))

theorem mulAssocCF (a b c : Int) : (a*b)*c=a*(b*c) := by
  let A:=encode a
  let B:=encode b
  let C:=encode c
  have h : Eqv (rawMul (rawMul A B) C) (rawMul A (rawMul B C)) :=
    PellPowerAssocLinked.exportedNegative A.pos A.neg B.pos B.neg C.pos C.neg
  exact (eqBridge _ _
    (mul_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _)) (decode_encode _))
    (mul_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _)))).mp h

def qpow {d : Int} (a : Zsqrtd d) (n : Nat) : Zsqrtd d := @npowRec (Zsqrtd d) ⟨qone d⟩ ⟨qmul⟩ n a
def sxpow {d : Int} (a : Sol d) (n : Nat) : Int := (qpow a.val n).re
def sypow {d : Int} (a : Sol d) (n : Nat) : Int := (qpow a.val n).im
def stateOf {d : Int} (a : Zsqrtd d) : St := (encode a.re, encode a.im)
theorem stepSound {d : Int} (a b : Zsqrtd d) (C : St)
    (h : NStep (encode d) (stateOf a) (stateOf b) C) : C = stateOf (qmul b a) := by
  let D := encode d
  let A := stateOf a
  let B := stateOf b
  have hx : Normal C.1 := nleft h
  have he : Eqv (rawX D A B) C.1 := nleft (nright h)
  have hy : Normal C.2 := nleft (nright (nright h))
  have hf : Eqv (rawY A B) C.2 := nright (nright (nright h))
  have dx : decode (rawX D A B) = b.re*a.re+d*(b.im*a.im) :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
      (mul_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _)))
  have dx' : decode (rawX D A B) = (qmul b a).re :=
    dx.trans (congrArg (fun z : Int => b.re*a.re+z) (mulAssocCF d b.im a.im).symm)
  have dy : decode (rawY A B)=(qmul b a).im :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
      (mul_correct _ _ (decode_encode _) (decode_encode _))
  have ex : C.1=encode (qmul b a).re :=
    (encode_decode C.1 hx).symm.trans (congrArg encode (((eqv_iff _ _).mp he).symm.trans dx'))
  have ey : C.2=encode (qmul b a).im :=
    (encode_decode C.2 hy).symm.trans (congrArg encode (((eqv_iff _ _).mp hf).symm.trans dy))
  exact Prod.ext ex ey
theorem stateZero {A B : St} (h : EqState A B) : B=A := by
  have h1 : A.1.pos=B.1.pos := nleft h
  have h2 : A.1.neg=B.1.neg := nleft (nright h)
  have h3 : A.2.pos=B.2.pos := nleft (nright (nright h))
  have h4 : A.2.neg=B.2.neg := nright (nright (nright h))
  cases A with
  | mk a b =>
    cases B with
    | mk c d =>
      cases a; cases b; cases c; cases d
      cases h1; cases h2; cases h3; cases h4
      rfl
theorem realize (c : Cert) {d : Int} (a : Zsqrtd d) (n : Nat) : PP (encode d) (stateOf a) n (stateOf (qpow a n)) := by
  let D := encode d
  let A := stateOf a
  induction n with
  | zero =>
    apply Stable.take
    intro bad
    exact tcert c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg 0
      (fun xp hp => hp fun xn hn => hn fun yp hq => hq fun yn hv => by
        have h := zcert c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg xp xn yp yn hv
        have e : st xp xn yp yn=stateOf (qpow a 0) := stateZero h
        exact bad (e ▸ hv))
  | succ n ih =>
    let B := stateOf (qpow a n)
    apply Stable.take
    intro bad
    exact tcert c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg n.succ
      (fun xp hp => hp fun xn hn => hn fun yp hq => hq fun yn hv => by
        have h := scert c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg n B.1.pos B.1.neg B.2.pos B.2.neg xp xn yp yn ih hv
        have e : st xp xn yp yn=stateOf (qpow a n.succ) := stepSound a (qpow a n) _ h
        exact bad (e ▸ hv))
theorem intSq (z : Int) : Int.pow z 2=z*z := by
  cases z with
  | ofNat n => change Int.ofNat ((1*n)*n)=Int.ofNat (n*n);rw [Nat.one_mul]
  | negSucc n => change Int.ofNat ((1*(n+1))*(n+1))=Int.ofNat ((n+1)*(n+1));rw [Nat.one_mul]
theorem propertyRaw {d : Int} (a : Sol d) : sx a*sx a-d*(sy a*sy a)=1 := by
  have h := Peanlib.CheckedQuadPort.prop a
  rw [intSq (sx a),intSq (sy a)] at h
  exact h
theorem baseNorm {d : Int} (a : Sol d) : NormRaw (encode d) (stateOf a.val) := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have v : decode (rawAdd (rawMul X X) (rawNeg (rawMul D (rawMul Y Y)))) =
      sx a*sx a-d*(sy a*sy a) :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
      (neg_correct _ (mul_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _))))
  exact (eqBridge _ _ v (natCode_correct 1)).mpr (propertyRaw a)
theorem posN (z : Int) : 0<z ↔ PPos (encode z) := by
  have h := ltBridge (natCode 0) (encode z) (natCode_correct 0) (decode_encode z)
  change NL (Nat.succ (0+(encode z).neg)) (0+(encode z).pos) ↔ 0<z at h
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h.symm
theorem powXPos {d : Int} {a : Sol d} (hx : 0<sx a) (n : Nat) : 0<sxpow a n := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf (qpow a.val n)
  have h := xcert checked D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) ((posN _).mp hx)
    n B.1.pos B.1.neg B.2.pos B.2.neg (realize checked a.val n)
  exact (posN _).mpr h
theorem powYPos {d : Int} {a : Sol d} (hx : 0<sx a) (hy : 0<sy a) (n : Nat) : 0<sypow a n.succ := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf (qpow a.val n.succ)
  have h := ycert checked D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) ((posN _).mp hx) ((posN _).mp hy)
    n B.1.pos B.1.neg B.2.pos B.2.neg (realize checked a.val n.succ)
  exact (posN _).mpr h
end Peanlib.PellPowerNativeGraph
#print axioms Peanlib.PellPowerNativeGraph.checked
#print axioms Peanlib.PellPowerNativeGraph.mulAssocCF
#print axioms Peanlib.PellPowerNativeGraph.realize
#print axioms Peanlib.PellPowerNativeGraph.powXPos
#print axioms Peanlib.PellPowerNativeGraph.powYPos
