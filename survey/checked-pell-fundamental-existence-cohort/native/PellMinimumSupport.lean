import PellNonsquareSupport
import PellSupport
import Lean.Util.CollectAxioms
namespace Peanlib.PellMinimum
open Peanlib.PellNonsquare Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option linter.style.haveILetI false
abbrev GSol (d x y:Nat) := NC (NL 1 y) (x*x=d*(y*y)+1)
abbrev W (d x:Nat) := NX fun y => GSol d x y
abbrev Least (d x:Nat) := ∀ z:Nat, W d z → NL x z
abbrev MinTarget := ∀ d t:Nat, NL 1 d → NS d → B d (count d) t →
  NX fun x => NX fun y => NC (NL x (Limit d t)) (NC (NL y (Limit d t))
    (NC (NL 2 x) (NC (GSol d x y) (Least d x))))
abbrev RawR1 (D X Y:Code) := rawAdd (rawMul X X) (rawMul (rawMul D (rawNeg Y)) Y)
abbrev RawR2 (D X Y:Code) := rawAdd (rawMul X X) (rawMul (rawMul D Y) (rawNeg Y))
abbrev RawI1 (X Y:Code) := rawAdd (rawMul X Y) (rawMul (rawNeg Y) X)
abbrev RawI2 (X Y:Code) := rawAdd (rawMul X (rawNeg Y)) (rawMul Y X)
abbrev UnitLaw := ∀ d x y:Nat, x*x=d*(y*y)+1 →
  NC (Eqv (RawR1 (natCode d) (natCode x) (natCode y)) (natCode 1))
    (NC (Eqv (RawI1 (natCode x) (natCode y)) (natCode 0))
    (NC (Eqv (RawR2 (natCode d) (natCode x) (natCode y)) (natCode 1))
      (Eqv (RawI2 (natCode x) (natCode y)) (natCode 0))))
abbrev Mag (A:Code):Nat:=A.pos+A.neg
abbrev DecodeLaw := ∀ d ap an bp bn:Nat,
  Normal ⟨ap,an⟩ → Normal ⟨bp,bn⟩ → Eqv (RawR1 (natCode d) ⟨ap,an⟩ ⟨bp,bn⟩) (natCode 1) →
  Mag ⟨ap,an⟩*Mag ⟨ap,an⟩=d*(Mag ⟨bp,bn⟩*Mag ⟨bp,bn⟩)+1
abbrev NonzeroLaw := ∀ d x y:Nat, NL 2 x → x*x=d*(y*y)+1 → NL 1 y
abbrev Cert := NC PowCert (NC MinTarget (NC UnitLaw (NC DecodeLaw NonzeroLaw)))
theorem powerCert (c:Cert):PowCert:=nleft c
theorem minCert (c:Cert):MinTarget:=nleft (nright c)
instance eqvStable (A B:Code):Stable (Eqv A B) :=
 ⟨by change ((A.pos+B.neg=A.neg+B.pos→False)→False)→A.pos+B.neg=A.neg+B.pos;exact Decidable.byContradiction⟩
theorem unitCert (c:Cert):UnitLaw:=nleft (nright (nright c))
theorem decodeCert (c:Cert):DecodeLaw:=nleft (nright (nright (nright c)))
theorem nonzeroCert (c:Cert):NonzeroLaw:=nright (nright (nright (nright c)))
theorem intNatLt (a b:Nat): a<b ↔ Int.lt (Int.ofNat a) (Int.ofNat b) := by
  have h := ltBridge (natCode a) (natCode b) (natCode_correct a) (natCode_correct b)
  change (¬∀ w:Nat,(a+0).succ+w=0+b→False) ↔ Int.ofNat a<Int.ofNat b at h
  rw [Nat.add_zero,Nat.zero_add] at h
  exact ⟨fun e=>h.mp (nlOfLe e),fun e=>leOfNL (h.mpr e)⟩
theorem intNatLe (a b:Nat): a≤b ↔ Int.le (Int.ofNat a) (Int.ofNat b) := by
  have h:=le_iff (natCode a) (natCode b)
  change a+0≤0+b ↔ decode (natCode a)≤decode (natCode b) at h
  rw [Nat.add_zero,Nat.zero_add,natCode_correct,natCode_correct] at h
  exact h
theorem posMag (a:Int) (h:1<a) : a=Int.ofNat (Mag (encode a)) := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    change (Int.negSucc (n+2)).NonNeg at h
    cases h
theorem boundedMin (P:Nat→Prop) [∀ n,Decidable (P n)] (m:Nat)
    (h:∃ x:Nat,x≤m ∧ P x) : ∃ x:Nat,x≤m ∧ P x ∧ ∀ z:Nat,z≤m → P z → x≤z := by
  induction m with
  | zero =>
    obtain ⟨x,hx,hp⟩:=h
    refine ⟨x,hx,hp,?_⟩
    intro z hz _
    rw [Nat.eq_zero_of_le_zero hx]
    exact Nat.zero_le z
  | succ m ih =>
    match boundedDecide P m with
    | isTrue good =>
      obtain ⟨x,hx,hp,hmin⟩:=ih good
      refine ⟨x,Nat.le_trans hx (Nat.le_succ m),hp,?_⟩
      intro z hz hpz
      cases Nat.eq_or_lt_of_le hz with
      | inl e => exact e.symm ▸ Nat.le_trans hx (Nat.le_succ m)
      | inr hz => exact hmin z (Nat.le_of_lt_succ hz) hpz
    | isFalse bad =>
      obtain ⟨x,hx,hp⟩:=h
      have e:x=m.succ := by
        cases Nat.eq_or_lt_of_le hx with
        | inl e => exact e
        | inr l => exact False.elim (bad ⟨x,Nat.le_of_lt_succ l,hp⟩)
      refine ⟨x,hx,hp,?_⟩
      intro z hz hpz
      cases Nat.eq_or_lt_of_le hz with
      | inl e' => exact e.symm ▸ e'.symm ▸ Nat.le_refl m.succ
      | inr l => exact False.elim (bad ⟨z,Nat.le_of_lt_succ l,hpz⟩)
theorem minimum (c:Cert) (d:Nat) (hd:0<d) (hn:NS d) :
    ∃ x y:Nat,1<x ∧ Peanlib.PellNonsquare.Sol d x y ∧ ∀ z w:Nat, Peanlib.PellNonsquare.Sol d z w → x≤z := by
  let bound:=np (K d) (np 3 (count d))
  let m:=Limit d bound
  have ng:=minCert c d bound (nlOfLe hd) hn (realizeBound (powerCert c) d)
  let P:=fun x:Nat => 1<x ∧ ∃ y:Nat,y≤m ∧ Peanlib.PellNonsquare.Sol d x y
  letI decidableSol (x y:Nat):Decidable (Peanlib.PellNonsquare.Sol d x y):=inferInstanceAs (Decidable (0<y ∧ x*x=d*(y*y)+1))
  letI decidableP (x:Nat):Decidable (P x) := haveI := boundedDecide (fun y=>Peanlib.PellNonsquare.Sol d x y) m; inferInstanceAs (Decidable (1<x ∧ ∃ y:Nat,y≤m ∧ Peanlib.PellNonsquare.Sol d x y))
  have witness : ∃ x:Nat,x≤m ∧ P x := by
    letI : Decidable (∃ x:Nat,x≤m ∧ P x):=boundedDecide P m
    apply Decidable.byContradiction
    intro no
    apply ng
    intro x hx
    apply hx
    intro y hy
    apply hy
    intro hxb tail
    apply tail
    intro hyb tail
    apply tail
    intro hxp tail
    apply tail
    intro hsol _
    apply hsol
    intro hp he
    exact no ⟨x,leOfNL hxb,leOfNL hxp,y,leOfNL hyb,leOfNL hp,he⟩
  obtain ⟨x,hxb,hp,hmin⟩:=boundedMin P m witness
  obtain ⟨hxp,y,hyb,hsol⟩:=hp
  refine ⟨x,y,hxp,hsol,?_⟩
  intro z w hzw
  apply Decidable.byContradiction
  intro no
  apply ng
  intro u hu
  apply hu
  intro v hv
  apply hv
  intro hub tail
  apply tail
  intro hvb tail
  apply tail
  intro hup tail
  apply tail
  intro hsol hleast
  apply hsol
  intro hvp he
  have hu : P u:=⟨leOfNL hup,v,leOfNL hvb,leOfNL hvp,he⟩
  have ux:=hmin u (leOfNL hub) hu
  have uz:=leOfNL (hleast z (fun bad=>bad w (fun bad'=>bad' (nlOfLe hzw.1) hzw.2)))
  exact no (Nat.le_trans ux uz)
def Fund {d:Int} (a:Peanlib.CheckedPell.Sol d):Prop:= 1<sx a ∧ 0<sy a ∧ ∀ {b:Peanlib.CheckedPell.Sol d},1<sx b→sx a≤sx b
def make (c:Cert) {d x y:Nat} (h:x*x=d*(y*y)+1):Peanlib.CheckedPell.Sol (Int.ofNat d) := by
  let D:=natCode d
  let X:=natCode x
  let Y:=natCode y
  let z:Zsqrtd (Int.ofNat d):=⟨Int.ofNat x,Int.ofNat y⟩
  have u:=unitCert c d x y h
  have r1:Eqv (RawR1 D X Y) (natCode 1):=nleft u
  have i1:Eqv (RawI1 X Y) (natCode 0):=nleft (nright u)
  have r2:Eqv (RawR2 D X Y) (natCode 1):=nleft (nright (nright u))
  have i2:Eqv (RawI2 X Y) (natCode 0):=nright (nright (nright u))
  have dx1:decode (RawR1 D X Y)=(qmul (qstar z) z).re :=
    add_correct _ _ (mul_correct _ _ (natCode_correct _) (natCode_correct _))
    (mul_correct _ _ (mul_correct _ _ (natCode_correct _) (neg_correct _ (natCode_correct _))) (natCode_correct _))
  have dy1:decode (RawI1 X Y)=(qmul (qstar z) z).im :=
    add_correct _ _ (mul_correct _ _ (natCode_correct _) (natCode_correct _))
    (mul_correct _ _ (neg_correct _ (natCode_correct _)) (natCode_correct _))
  have dx2:decode (RawR2 D X Y)=(qmul z (qstar z)).re :=
    add_correct _ _ (mul_correct _ _ (natCode_correct _) (natCode_correct _))
    (mul_correct _ _ (mul_correct _ _ (natCode_correct _) (natCode_correct _)) (neg_correct _ (natCode_correct _)))
  have dy2:decode (RawI2 X Y)=(qmul z (qstar z)).im :=
    add_correct _ _ (mul_correct _ _ (natCode_correct _) (neg_correct _ (natCode_correct _)))
    (mul_correct _ _ (natCode_correct _) (natCode_correct _))
  exact ⟨z,congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd (Int.ofNat d))) ((eqBridge _ _ dx1 (natCode_correct 1)).mp r1) ((eqBridge _ _ dy1 (natCode_correct 0)).mp i1),
    congrArg₂ (fun a b:Int=>(⟨a,b⟩:Zsqrtd (Int.ofNat d))) ((eqBridge _ _ dx2 (natCode_correct 1)).mp r2) ((eqBridge _ _ dy2 (natCode_correct 0)).mp i2)⟩
theorem decodeSol (c:Cert) {d:Nat} (z:Peanlib.CheckedPell.Sol (Int.ofNat d)) :
    Mag (encode (sx z))*Mag (encode (sx z))=d*(Mag (encode (sy z))*Mag (encode (sy z)))+1 := by
  let X:=encode (sx z)
  let Y:=encode (sy z)
  let D:=natCode d
  have dx:decode (RawR1 D X Y)=(qmul (qstar z.val) z.val).re :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
    (mul_correct _ _ (mul_correct _ _ (natCode_correct _) (neg_correct _ (decode_encode _))) (decode_encode _))
  have h:Eqv (RawR1 D X Y) (natCode 1):=(eqBridge _ _ dx (natCode_correct 1)).mpr (congrArg (fun z:Zsqrtd (Int.ofNat d)=>z.re) z.property.1)
  exact decodeCert c d X.pos X.neg Y.pos Y.neg (encode_normal _) (encode_normal _) h
theorem fundamentalNat (c:Cert) (d:Nat) (hd:0<d) (hn:NS d) :
    ∃ a:Peanlib.CheckedPell.Sol (Int.ofNat d),Fund a := by
  obtain ⟨x,y,hx,hy,hmin⟩:=minimum c d hd hn
  let a:=make c hy.2
  refine ⟨a, (intNatLt 1 x).mp hx,(intNatLt 0 y).mp hy.1,?_⟩
  intro b hb
  let u:=Mag (encode (sx b))
  let v:=Mag (encode (sy b))
  have bx : sx b=Int.ofNat u:=posMag _ hb
  have hu:1<u:=(intNatLt 1 u).mpr (bx ▸ hb)
  have hn:=decodeSol c b
  have hv:0<v:=leOfNL (nonzeroCert c d u v (nlOfLe hu) hn)
  have hxu:=hmin u v ⟨hv,hn⟩
  change Int.ofNat x ≤ sx b
  exact bx.symm ▸ (intNatLe x u).mp hxu
theorem fundamental (c:Cert) {d:Int} (hd:Int.lt 0 d) (hn:¬CleanSquare d) :
    ∃ a:Peanlib.CheckedPell.Sol d,Fund a := by
  cases d with
  | ofNat n =>
    cases n with
    | zero => change (Int.negSucc 0).NonNeg at hd; cases hd
    | succ n =>
      apply fundamentalNat c n.succ (Nat.succ_pos n)
      intro k h
      exact hn ⟨Int.ofNat k,congrArg Int.ofNat h⟩
  | negSucc n => change (Int.negSucc n.succ).NonNeg at hd; cases hd
def trivial (d:Int):Peanlib.CheckedPell.Sol d := ⟨qone d,by
  cases d with
  | ofNat n => exact ⟨rfl,rfl⟩
  | negSucc n => exact ⟨rfl,rfl⟩⟩
def negTrivial (d:Int):Peanlib.CheckedPell.Sol d := ⟨qneg (qone d),by
  cases d with
  | ofNat n => exact ⟨rfl,rfl⟩
  | negSucc n => exact ⟨rfl,rfl⟩⟩
theorem positive (c:Cert) {d:Int} (hd:Int.lt 0 d) (hn:¬CleanSquare d) :
    ∃ a:Peanlib.CheckedPell.Sol d,Int.lt 1 (sx a) ∧ Int.lt 0 (sy a) := by
  obtain ⟨a,hx,hy,_⟩:=fundamental c hd hn
  exact ⟨a,hx,hy⟩
theorem nontrivial (c:Cert) {d:Int} (hd:Int.lt 0 d) (hn:¬CleanSquare d) :
    ∃ a:Peanlib.CheckedPell.Sol d,a≠trivial d ∧ a≠negTrivial d := by
  obtain ⟨a,_,hy⟩:=positive c hd hn
  refine ⟨a,?_,?_⟩
  · intro h
    have y:sy a=0:=congrArg sy h
    rw [y] at hy
    change (Int.negSucc 0).NonNeg at hy
    cases hy
  · intro h
    have y:sy a=0:=congrArg sy h
    rw [y] at hy
    change (Int.negSucc 0).NonNeg at hy
    cases hy
end Peanlib.PellMinimum
#print axioms Peanlib.PellMinimum.minimum
#print axioms Peanlib.PellMinimum.make
#print axioms Peanlib.PellMinimum.decodeSol
#print axioms Peanlib.PellMinimum.fundamental
#print axioms Peanlib.PellMinimum.positive
#print axioms Peanlib.PellMinimum.nontrivial
