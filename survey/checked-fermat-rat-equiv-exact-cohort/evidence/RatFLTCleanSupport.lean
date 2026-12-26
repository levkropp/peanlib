import RatPowerCrossSupport
import RatSignedFractionAddSupport
import RatFLTPowReplay
import RatFLTAddArithmetic
import Mathlib.NumberTheory.FLT.Basic
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.RatFLTClean
open Peanlib.RatPowerSupport Peanlib.RatPowerCrossSupport Peanlib.RatPowerCompare
open Peanlib.RatCoreBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open Peanlib.RatAdditionBridge Peanlib.RatSignedFractionAddSupport Peanlib.RatProductBridge Peanlib.SignedEncoding
abbrev certPow : ExtraCert := RatFLTPowReplay.exportedNegative
abbrev certAdd : AddCert := RatFLTAddReplay.arithmetic.1
abbrev certCross : CrossEqCert := RatFLTAddReplay.arithmetic.2.1
abbrev certDist : DistribCert := RatFLTAddReplay.arithmetic.2.2
abbrev certPower : PowCert := powSide certPow
theorem powGraph (a n x:Nat) : PowG a n x↔x=Nat.pow a n := nPowerIff (graphTotal certPower) a n x
theorem powReal (a n:Nat) : PowG a n (Nat.pow a n) := (powGraph a n _).mpr rfl
theorem absNonzero (x:Int) (h:x≠0) : x.natAbs≠0 := by
  cases x with
  | ofNat n => exact fun e=>h (congrArg Int.ofNat e)
  | negSucc n => exact Nat.noConfusion
abbrev GF (n:Nat) : Prop := ∀ a b c x y z:Nat,a≠0→b≠0→c≠0→PowG a n x→PowG b n y→PowG c n z→x+y=z→False
abbrev NF (n:Nat) : Prop := ∀ a b c:Nat,a≠0→b≠0→c≠0→Nat.pow a n+Nat.pow b n≠Nat.pow c n
theorem toNative {n:Nat} (h:GF n) : NF n :=
  fun a b c ha hb hc e=>h a b c _ _ _ ha hb hc (powReal _ _) (powReal _ _) (powReal _ _) e
theorem toGraph {n:Nat} (h:NF n) : GF n := by
  intro a b c x y z ha hb hc hx hy hz e
  let xeq := (powGraph a n x).mp hx
  let yeq := (powGraph b n y).mp hy
  let zeq := (powGraph c n z).mp hz
  have E : x+y=Nat.pow a n+Nat.pow b n := (congrArg (·+y) xeq).trans (congrArg (Nat.pow a n+·) yeq)
  exact h a b c ha hb hc (E.symm.trans (e.trans zeq))
abbrev GP (r X p q:Nat) : Prop := nPair (p+q=X) (nPair (p*q=0) (r=0→q=0))
abbrev SG (r X p q:Nat) : Prop := p+q=X ∧ p*q=0 ∧ (r=0→q=0)
theorem gpIff (r X p q:Nat) : GP r X p q↔SG r X p q := nAndIff Iff.rfl (nAndIff Iff.rfl Iff.rfl)
theorem encodePositive (r A:Nat) : GP r A (encode (Int.ofNat A)).pos (encode (Int.ofNat A)).neg :=
  (gpIff _ _ _ _).mpr ⟨Nat.add_zero _,Nat.mul_zero _,fun _=>rfl⟩
theorem encodeNegOfNat (A:Nat) : encode (-Int.ofNat A)=⟨0,A⟩ := by
  cases A <;> rfl
theorem decodeNegOfNat (A:Nat) : decode ⟨0,A⟩ = -Int.ofNat A := by
  cases A with
  | zero => rfl
  | succ a => exact Peanis.Analysis.Difference.neg a
theorem powerView (a:Int) (n r:Nat) (hr:nRem n 2 r) :
    GP r (Nat.pow a.natAbs n) (encode (Int.pow a n)).pos (encode (Int.pow a n)).neg := by
  cases a with
  | ofNat a => exact encodePositive r (Nat.pow a n)
  | negSucc a =>
    let A := Nat.pow a.succ n
    have hrem := (nmodIff n 2 r).mp hr
    cases Nat.decEq (n%2) 0 with
    | isTrue h =>
      have e : Int.pow (Int.negSucc a) n=Int.ofNat A := if_pos h
      rw [e]
      exact encodePositive r A
    | isFalse h =>
      have e : Int.pow (Int.negSucc a) n= -Int.ofNat A := if_neg h
      rw [e,encodeNegOfNat]
      exact (gpIff _ _ _ _).mpr ⟨Nat.zero_add _,Nat.zero_mul _,fun hr0=>False.elim (h (hrem.symm.trans hr0))⟩
theorem signedPowerWitness (a n r X p q:Nat) (ha:a≠0) (hr:nRem n 2 r)
    (hx:PowG a n X) (hp:GP r X p q) :
    ∃ w:Int,w≠0∧w.natAbs=a∧decode ⟨p,q⟩=Int.pow w n := by
  have H := (gpIff r X p q).mp hp
  have xeq := (powGraph a n X).mp hx
  cases Nat.decEq q 0 with
  | isTrue hq =>
    have pe : p=X := (Nat.add_zero p).symm.trans ((congrArg (p+·) hq).symm.trans H.1)
    refine ⟨Int.ofNat a,fun e=>ha (Int.ofNat.inj e),rfl,?_⟩
    subst q
    exact (Peanis.Analysis.Difference.pos p).trans (congrArg Int.ofNat (pe.trans xeq))
  | isFalse hq =>
    have hp0 : p=0 := (normal_split p q H.2.1).elim id (fun r=>False.elim (hq r))
    have qe : q=X := (Nat.zero_add q).symm.trans ((congrArg (·+q) hp0).symm.trans H.1)
    have rne : r≠0 := fun e=>hq (H.2.2 e)
    have hne : n%2≠0 := fun e=>rne (((nmodIff n 2 r).mp hr).trans e)
    subst p
    cases a with
    | zero => exact False.elim (ha rfl)
    | succ a =>
      have powE : Int.pow (Int.negSucc a) n= -Int.ofNat (Nat.pow a.succ n) := if_neg hne
      have ne : Int.negSucc a ≠ 0 := by intro h; cases h
      exact ⟨Int.negSucc a,ne,rfl,(decodeNegOfNat q).trans ((congrArg (fun t:Nat=> -Int.ofNat t) (qe.trans xeq)).trans powE.symm)⟩

abbrev triple (a b c:Nat) := a*(b*c)
abbrev QF (n:Nat) : Prop := ∀ a b c da db dc x y z DX DY DZ r ap an bp bn cp cn:Nat,
  a≠0→b≠0→c≠0→da≠0→db≠0→dc≠0→PowG a n x→PowG b n y→PowG c n z→PowG da n DX→PowG db n DY→PowG dc n DZ→
  nRem n 2 r→GP r x ap an→GP r y bp bn→GP r z cp cn→
  (triple ap DY DZ+triple bp DX DZ)+triple cn DX DY=(triple an DY DZ+triple bn DX DZ)+triple cp DX DY→False
abbrev RF (n:Nat) : Prop := ∀ a b c:Rat,a ≠ rzero → b ≠ rzero → c ≠ rzero → radd certAdd (rpow certPower a n) (rpow certPower b n) ≠ rpow certPower c n
abbrev Cross (a b c:Code) (D E F:Nat) : Prop := Eqv (rawAdd (scaleRaw a (E*F)) (scaleRaw b (D*F))) (scaleRaw c (D*E))
theorem crossDecode (a b c:Code) (D E F:Nat) :
    Cross a b c D E F ↔ Int.add (Int.mul (decode a) (Int.ofNat (E*F))) (Int.mul (decode b) (Int.ofNat (D*F)))=Int.mul (decode c) (Int.ofNat (D*E)) := by
  let A:=scaleRaw a (E*F)
  let B:=scaleRaw b (D*F)
  let C:=scaleRaw c (D*E)
  have l : decode (rawAdd A B) = Int.add (Int.mul (decode a) (Int.ofNat (E*F))) (Int.mul (decode b) (Int.ofNat (D*F))) :=
    (rawAdd_correct A B).trans ((congrArg (fun x=>Int.add x (decode B)) (scaleRaw_correct a (E*F))).trans
      (congrArg (Int.add (Int.mul (decode a) (Int.ofNat (E*F)))) (scaleRaw_correct b (D*F))))
  have r := scaleRaw_correct c (D*E)
  exact (eqv_iff _ _).trans ⟨fun h=>l.symm.trans (h.trans r),fun h=>l.trans (h.trans r.symm)⟩
theorem divCrossIff {a d b e:Int} (hd:d≠0) (he:e≠0) :
    divSigned a d=divSigned b e ↔ Int.mul a e=Int.mul b d := by
  constructor
  · intro h
    let x:=divSigned a d
    let y:=divSigned b e
    obtain ⟨g,ga,gd⟩ := divScale a d hd
    obtain ⟨k,kb,ke⟩ := divScale b e he
    have hn : x.num=y.num := congrArg Rat.num h
    have hd' : x.den=y.den := congrArg Rat.den h
    calc
      Int.mul a e = Int.mul (Int.mul g x.num) (Int.mul k (Int.ofNat y.den)) := congrArg₂ Int.mul ga ke
      _ = Int.mul (Int.mul g k) (Int.mul x.num (Int.ofNat y.den)) := intMulInterchange _ _ _ _
      _ = Int.mul (Int.mul k g) (Int.mul y.num (Int.ofNat x.den)) :=
        congrArg₂ Int.mul (intMulComm g k) (congrArg₂ Int.mul hn (congrArg Int.ofNat hd'.symm))
      _ = Int.mul (Int.mul k y.num) (Int.mul g (Int.ofNat x.den)) := (intMulInterchange _ _ _ _).symm
      _ = Int.mul b d := congrArg₂ Int.mul kb.symm gd.symm
  · exact divEqCross certCross hd he
theorem divRepr (q:Rat) : divSigned q.num (Int.ofNat q.den)=q :=
  normSignedCoprime q.num q.den q.den_nz q.reduced
theorem divNonzero {a d:Int} (ha:a≠0) (hd:d≠0) : divSigned a d≠rzero := by
  intro h
  obtain ⟨g,ga,_⟩ := divScale a d hd
  have num : (divSigned a d).num=0 := congrArg Rat.num h
  exact ha (ga.trans ((congrArg (Int.mul g) num).trans (Int.mul_zero g)))
theorem numNonzero (q:Rat) (h:q≠rzero) : q.num≠0 := by
  intro e
  exact h ((divRepr q).symm.trans ((congrArg (fun z=>divSigned z (Int.ofNat q.den)) e).trans (zeroNum _)))
theorem divAddGeneral (a b d e:Int) (hd:d≠0) (he:e≠0) :
    radd certAdd (divSigned a d) (divSigned b e)=divSigned (Int.add (Int.mul a e) (Int.mul b d)) (Int.mul d e) := by
  let w := Int.mul d e
  have hw : w≠0 := intMulNe hd he
  have h1 : divSigned a d=divSigned (Int.mul a e) w :=
    (divCrossIff hd hw).mpr ((congrArg (Int.mul a) (intMulComm d e)).trans (intMulAssoc a e d).symm)
  have h2 : divSigned b e=divSigned (Int.mul b d) w :=
    (divCrossIff he hw).mpr (intMulAssoc b d e).symm
  exact (congrArg₂ (radd certAdd) h1 h2).trans (addRawSame certAdd certCross certDist _ _ w)
theorem ratioPow (a:Int) (d n:Nat) :
    rpow certPower (divSigned a (Int.ofNat d)) n=divSigned (Int.pow a n) (Int.ofNat (Nat.pow d n)) :=
  fractionPow certPow a (Int.ofNat d) n
theorem ratioCross (a b c:Int) (D E F:Nat) (hd:D≠0) (he:E≠0) (hf:F≠0) :
    radd certAdd (divSigned a (Int.ofNat D)) (divSigned b (Int.ofNat E))=divSigned c (Int.ofNat F) ↔
    Int.add (Int.mul a (Int.ofNat (E*F))) (Int.mul b (Int.ofNat (D*F)))=Int.mul c (Int.ofNat (D*E)) := by
  have hA:=divAddGeneral a b (Int.ofNat D) (Int.ofNat E) (ofNatNe hd) (ofNatNe he)
  have hB:=divCrossIff (intMulNe (ofNatNe hd) (ofNatNe he)) (ofNatNe hf)
    (a:=Int.add (Int.mul a (Int.ofNat E)) (Int.mul b (Int.ofNat D))) (b:=c)
  have lhs : Int.mul (Int.add (Int.mul a (Int.ofNat E)) (Int.mul b (Int.ofNat D))) (Int.ofNat F) =
      Int.add (Int.mul a (Int.ofNat (E*F))) (Int.mul b (Int.ofNat (D*F))) :=
    (intAddMul certDist _ _ _).trans (congrArg₂ Int.add (intMulAssoc _ _ _) (intMulAssoc _ _ _))
  exact ⟨fun h=>lhs.symm.trans (hB.mp (hA.symm.trans h)),fun h=>hA.trans (hB.mpr (lhs.trans h))⟩
theorem powNZ (d n:Nat) (h:d≠0) : Nat.pow d n≠0 := fun e=>Nat.not_lt_zero 0 (e ▸ denPowPos d n (Nat.pos_of_ne_zero h))
theorem nativeToRatGraph {n:Nat} (H:RF n) : QF n := by
  intro a b c da db dc x y z DX DY DZ r ap an bp bn cp cn ha hb hc hda hdb hdc hx hy hz hDX hDY hDZ hr hA hB hC eq
  obtain ⟨A,ha0,_,eA⟩ := signedPowerWitness a n r x ap an ha hr hx hA
  obtain ⟨B,hb0,_,eB⟩ := signedPowerWitness b n r y bp bn hb hr hy hB
  obtain ⟨C,hc0,_,eC⟩ := signedPowerWitness c n r z cp cn hc hr hz hC
  have e : Cross ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩ DX DY DZ := eq
  have E := (crossDecode _ _ _ _ _ _).mp e
  have dx := (powGraph da n DX).mp hDX
  have dy := (powGraph db n DY).mp hDY
  have dz := (powGraph dc n DZ).mp hDZ
  rw [eA,eB,eC,dx,dy,dz] at E
  have ratEq := (ratioCross (Int.pow A n) (Int.pow B n) (Int.pow C n) (Nat.pow da n) (Nat.pow db n) (Nat.pow dc n)
    (powNZ da n hda) (powNZ db n hdb) (powNZ dc n hdc)).mpr E
  apply H (divSigned A (Int.ofNat da)) (divSigned B (Int.ofNat db)) (divSigned C (Int.ofNat dc)) (divNonzero ha0 (ofNatNe hda)) (divNonzero hb0 (ofNatNe hdb)) (divNonzero hc0 (ofNatNe hdc))
  rw [ratioPow,ratioPow,ratioPow]
  exact ratEq
theorem ratGraphToNative {n:Nat} (H:QF n) : RF n := by
  intro a b c ha hb hc eq
  let A:=a.num
  let B:=b.num
  let C:=c.num
  let da:=a.den
  let db:=b.den
  let dc:=c.den
  have ha0:A≠0 := numNonzero a ha
  have hb0:B≠0 := numNonzero b hb
  have hc0:C≠0 := numNonzero c hc
  let x := Nat.pow A.natAbs n
  let y := Nat.pow B.natAbs n
  let z := Nat.pow C.natAbs n
  let DX := Nat.pow da n
  let DY := Nat.pow db n
  let DZ := Nat.pow dc n
  let r := n%2
  let p:=encode (Int.pow A n)
  let q:=encode (Int.pow B n)
  let t:=encode (Int.pow C n)
  have eA : rpow certPower a n=divSigned (Int.pow A n) (Int.ofNat DX) := (congrArg (fun q:Rat=>rpow certPower q n) (divRepr a).symm).trans (ratioPow A da n)
  have eB : rpow certPower b n=divSigned (Int.pow B n) (Int.ofNat DY) := (congrArg (fun q:Rat=>rpow certPower q n) (divRepr b).symm).trans (ratioPow B db n)
  have eC : rpow certPower c n=divSigned (Int.pow C n) (Int.ofNat DZ) := (congrArg (fun q:Rat=>rpow certPower q n) (divRepr c).symm).trans (ratioPow C dc n)
  rw [eA,eB,eC] at eq
  have E := (ratioCross (Int.pow A n) (Int.pow B n) (Int.pow C n) DX DY DZ (powNZ da n a.den_nz) (powNZ db n b.den_nz) (powNZ dc n c.den_nz)).mp eq
  have E2 : Cross p q t DX DY DZ := (crossDecode _ _ _ _ _ _).mpr (by rw [decode_encode,decode_encode,decode_encode]; exact E)
  have hr : nRem n 2 r := (nmodIff _ _ _).mpr rfl
  exact H A.natAbs B.natAbs C.natAbs da db dc x y z DX DY DZ r p.pos p.neg q.pos q.neg t.pos t.neg
    (absNonzero A ha0) (absNonzero B hb0) (absNonzero C hc0) a.den_nz b.den_nz c.den_nz (powReal _ _) (powReal _ _) (powReal _ _)
    (powReal _ _) (powReal _ _) (powReal _ _) hr (powerView A n r hr) (powerView B n r hr) (powerView C n r hr) E2
end Peanlib.RatFLTClean
#print axioms Peanlib.RatFLTClean.powerView
#print axioms Peanlib.RatFLTClean.signedPowerWitness
#print axioms Peanlib.RatFLTClean.crossDecode
#print axioms Peanlib.RatFLTClean.divCrossIff
#print axioms Peanlib.RatFLTClean.divRepr
#print axioms Peanlib.RatFLTClean.divNonzero
#print axioms Peanlib.RatFLTClean.numNonzero
#print axioms Peanlib.RatFLTClean.divAddGeneral
#print axioms Peanlib.RatFLTClean.ratioPow
#print axioms Peanlib.RatFLTClean.ratioCross
#print axioms Peanlib.RatFLTClean.nativeToRatGraph
#print axioms Peanlib.RatFLTClean.ratGraphToNative
