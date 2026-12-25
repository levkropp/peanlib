import IntervalRatNNRatProductSupport
import IntervalRatNNRatSignedNormalizeSupport
import IntervalRatNNRatNormalizeSupport
import IntervalRatNNRatOrderSupport
import IntervalRatGraphSupport
import IntervalRatNNRatIntegerSupport
import Lean.Util.CollectAxioms
set_option linter.deprecated false
set_option linter.auxLemma false
namespace Peanlib.RatAdditionBridge
open Peanlib.IntervalRatCompare Peanlib.RatCoreBridge Peanlib.RatOrderBridge
open Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatProductBridge

abbrev AddCert := ∀ ap an bp bn rp rn A B g ad bd k : Nat,
  ap*an=0 → bp*bn=0 → rp*rn=0 →
  ap*bd+bp*ad+rn=an*bd+bn*ad+rp →
  coprimeR (ap+an) A → coprimeR (bp+bn) B →
  gcdR A B g → 0<g → g*ad=A → g*bd=B →
  gcdR (rp+rn) g k →
  gcdR (rp+rn) (ad*B) k ∧ gcdR (g*(rp+rn)) (g*(ad*B)) (g*k)

def addG (a b : Rat) : Nat := Nat.gcd a.den b.den
def addAD (a b : Rat) : Nat := a.den/addG a b
def addBD (a b : Rat) : Nat := b.den/addG a b
def addNum (a b : Rat) : Int :=
  Int.add (Int.mul a.num (Int.ofNat (addBD a b))) (Int.mul b.num (Int.ofNat (addAD a b)))
def addDen (a b : Rat) : Nat := addAD a b*b.den
def addK (a b : Rat) : Nat := Nat.gcd (addNum a b).natAbs (addG a b)
def rawNum (a b : Rat) : Int :=
  Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den))
def rawDen (a b : Rat) : Nat := a.den*b.den

theorem normalCoord (z : Int) : ipos z*ineg z=0 := by
  cases z with
  | ofNat n => exact Nat.mul_zero _
  | negSucc n => exact Nat.zero_mul _
theorem absCoord (z : Int) : z.natAbs=ipos z+ineg z := by
  cases z with
  | ofNat n => exact (Nat.add_zero _).symm
  | negSucc n => exact (Nat.zero_add _).symm

theorem addGPos (a b : Rat) : 0<addG a b := gcdPos _ _ b.den_nz
theorem addADPos (a b : Rat) : 0<addAD a b :=
  quotPos _ _ (gcdGreatest a.den b.den).1 a.den_nz
theorem addBDPos (a b : Rat) : 0<addBD a b :=
  quotPos _ _ (gcdGreatest a.den b.den).2.1 b.den_nz
theorem addDenPos (a b : Rat) : 0<addDen a b := Nat.mul_pos (addADPos a b) (denPos b)
theorem addDenNe (a b : Rat) : addDen a b≠0 :=
  fun e => Nat.not_lt_zero _ (e ▸ addDenPos a b)

theorem addBalance (a b : Rat) :
    ipos a.num*addBD a b + ipos b.num*addAD a b + ineg (addNum a b) =
    ineg a.num*addBD a b + ineg b.num*addAD a b + ipos (addNum a b) := by
  open Peanis.Analysis.IntervalRatDifference in
  have e1 := (scale (addBD a b) (ipos a.num) (ineg a.num)).trans
    (congrArg (fun z => Int.mul z (Int.ofNat (addBD a b))) (decode a.num))
  open Peanis.Analysis.IntervalRatDifference in
  have e2 := (scale (addAD a b) (ipos b.num) (ineg b.num)).trans
    (congrArg (fun z => Int.mul z (Int.ofNat (addAD a b))) (decode b.num))
  open Peanis.Analysis.IntervalRatDifference in
  have e := (add (ipos a.num*addBD a b) (ineg a.num*addBD a b)
    (ipos b.num*addAD a b) (ineg b.num*addAD a b)).trans (congrArg₂ Int.add e1 e2)
  exact (Peanis.Analysis.IntervalRatDifference.eq _ _ _ _).mp (e.trans (decode (addNum a b)).symm)

theorem addGraph (cert : AddCert) (a b : Rat) :
    gcdR (addNum a b).natAbs (addDen a b) (addK a b) ∧
    gcdR (addG a b*(addNum a b).natAbs) (addG a b*addDen a b) (addG a b*addK a b) := by
  let z := addNum a b
  have h1 := Eq.mp (congrArg (fun n => coprimeR n a.den) (absCoord a.num)) (reducedRealize _ _ a.reduced)
  have h2 := Eq.mp (congrArg (fun n => coprimeR n b.den) (absCoord b.num)) (reducedRealize _ _ b.reduced)
  have hz := Eq.mp (congrArg (fun n => gcdR n (addG a b) (addK a b)) (absCoord z)) (gcdGraph _ _)
  have h := cert (ipos a.num) (ineg a.num) (ipos b.num) (ineg b.num) (ipos z) (ineg z)
    a.den b.den (addG a b) (addAD a b) (addBD a b) (addK a b)
    (normalCoord _) (normalCoord _) (normalCoord _) (addBalance a b)
    h1 h2 (gcdGraph _ _) (addGPos a b)
    (mulQuot (gcdGreatest a.den b.den).1) (mulQuot (gcdGreatest a.den b.den).2.1) hz
  rw [← absCoord z] at h
  exact h

theorem addGcd (cert : AddCert) (a b : Rat) :
    addK a b=Nat.gcd (addNum a b).natAbs (addDen a b) :=
  gcdFromGraph (addGraph cert a b).1

def maybeNorm (z : Int) (d g : Nat) (hd : d≠0) (e : g=Nat.gcd z.natAbs d) : Rat :=
  if h : g=1 then
    ⟨z,d,hd,e.symm.trans h⟩
  else
    ⟨zquot z g,d/g,
      fun h => Nat.not_lt_zero _ (h ▸ (Eq.mpr (congrArg (fun g => 0<d/g) e) (quotPos _ _ (gcdGreatest z.natAbs d).2.1 hd))),
      by rw [e]; exact Eq.mpr (congrArg (fun x => Nat.Coprime x (d/Nat.gcd z.natAbs d))
        (zquotAbs z _ (gcdPos _ _ hd) (gcdGreatest z.natAbs d).1)) (gcdQuotCoprime _ _ hd)⟩

theorem maybeNormEq (z : Int) (d g : Nat) (hd : d≠0) (e : g=Nat.gcd z.natAbs d) :
  maybeNorm z d g hd e=normSigned z d := by
  cases e
  unfold normSigned maybeNorm
  rw [dif_neg hd]

theorem adOne (a b : Rat) (h : addG a b=1) : addAD a b=a.den :=
  (congrArg (a.den / ·) h).trans (divOne _)
theorem bdOne (a b : Rat) (h : addG a b=1) : addBD a b=b.den :=
  (congrArg (b.den / ·) h).trans (divOne _)
theorem numOne (a b : Rat) (h : addG a b=1) : addNum a b=rawNum a b :=
  congrArg₂ Int.add (congrArg (fun t => Int.mul a.num (Int.ofNat t)) (bdOne a b h))
    (congrArg (fun t => Int.mul b.num (Int.ofNat t)) (adOne a b h))
theorem denOne (a b : Rat) (h : addG a b=1) : addDen a b=rawDen a b :=
  congrArg (· * b.den) (adOne a b h)
theorem rawGcdOne (cert : AddCert) (a b : Rat) (h : addG a b=1) :
    Nat.Coprime (rawNum a b).natAbs (rawDen a b) := by
  have e := addGcd cert a b
  have k : addK a b=1 := (congrArg (Nat.gcd (addNum a b).natAbs) h).trans (gcdOne _)
  exact ((congrArg₂ Nat.gcd (congrArg Int.natAbs (numOne a b h).symm) (denOne a b h).symm).trans e.symm).trans k

def radd (cert : AddCert) (a b : Rat) : Rat :=
  if h : addG a b=1 then
    ⟨rawNum a b,rawDen a b,productDenNe a b,rawGcdOne cert a b h⟩
  else
    maybeNorm (addNum a b) (addDen a b) (addK a b) (addDenNe a b) (addGcd cert a b)

theorem addReducedNorm (cert : AddCert) (a b : Rat) :
    radd cert a b=normSigned (addNum a b) (addDen a b) := by
  unfold radd
  split
  · rename_i h
    exact (normSignedCoprime _ _ (productDenNe a b) (rawGcdOne cert a b h)).symm.trans
      (congrArg₂ normSigned (numOne a b h).symm (denOne a b h).symm)
  · exact maybeNormEq _ _ _ _ _

theorem natAddMul (a b k : Nat) : (a+b)*k=a*k+b*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (a+b)*k+(a+b)=(a*k+a)+(b*k+b)
    rw [ih]
    exact (Nat.add_assoc _ _ _).trans ((congrArg (a*k + ·) (Nat.add_left_comm (b*k) a b)).trans (Nat.add_assoc _ _ _).symm)

theorem intAddScale (a b : Int) (g : Nat) :
  Int.mul (Int.add a b) (Int.ofNat g)=Int.add (Int.mul a (Int.ofNat g)) (Int.mul b (Int.ofNat g)) := by
  open Peanis.Analysis.IntervalRatDifference in
  have e : value (ipos a+ipos b) (ineg a+ineg b)=Int.add a b :=
    (add _ _ _ _).trans (congrArg₂ Int.add (decode a) (decode b))
  open Peanis.Analysis.IntervalRatDifference in
  calc
    Int.mul (Int.add a b) (Int.ofNat g) = value ((ipos a+ipos b)*g) ((ineg a+ineg b)*g) :=
      ((congrArg (fun z => Int.mul z (Int.ofNat g)) e).symm).trans (scale g _ _).symm
    _ = value (ipos a*g+ipos b*g) (ineg a*g+ineg b*g) :=
      congrArg₂ value (natAddMul _ _ _) (natAddMul _ _ _)
    _ = Int.add (value (ipos a*g) (ineg a*g)) (value (ipos b*g) (ineg b*g)) := add _ _ _ _
    _ = Int.add (Int.mul a (Int.ofNat g)) (Int.mul b (Int.ofNat g)) :=
      congrArg₂ Int.add ((scale g _ _).trans (congrArg (fun z => Int.mul z (Int.ofNat g)) (decode a)))
        ((scale g _ _).trans (congrArg (fun z => Int.mul z (Int.ofNat g)) (decode b)))

theorem rawScaleNum (a b : Rat) :
    Int.mul (addNum a b) (Int.ofNat (addG a b))=rawNum a b := by
  unfold addNum rawNum
  rw [intAddScale]
  have e1 : addBD a b*addG a b=b.den :=
    (Nat.mul_comm _ _).trans (mulQuot (gcdGreatest a.den b.den).2.1)
  have e2 : addAD a b*addG a b=a.den :=
    (Nat.mul_comm _ _).trans (mulQuot (gcdGreatest a.den b.den).1)
  exact congrArg₂ Int.add
    ((intMulAssoc _ _ _).trans (congrArg (fun z => Int.mul a.num (Int.ofNat z)) e1))
    ((intMulAssoc _ _ _).trans (congrArg (fun z => Int.mul b.num (Int.ofNat z)) e2))

theorem rawScaleDen (a b : Rat) : addG a b*addDen a b=rawDen a b :=
  (mulAssoc (addG a b) (addAD a b) b.den).symm.trans
    (congrArg (· * b.den) (mulQuot (gcdGreatest a.den b.den).1))

theorem rawGcdScale (cert : AddCert) (a b : Rat) :
    addG a b*addK a b = Nat.gcd (rawNum a b).natAbs (rawDen a b) := by
  have e := gcdFromGraph (addGraph cert a b).2
  have ne : addG a b*(addNum a b).natAbs=(rawNum a b).natAbs :=
    (Nat.mul_comm _ _).trans ((Peanlib.RatSignedNormalizeBridge.absMul _ _).symm.trans (congrArg Int.natAbs (rawScaleNum a b)))
  exact e.trans (congrArg₂ Nat.gcd ne (rawScaleDen a b))

theorem addFullNorm (cert : AddCert) (a b : Rat) :
    radd cert a b=normSigned (rawNum a b) (rawDen a b) := by
  let z := addNum a b
  let d := addDen a b
  let g := addG a b
  let k := addK a b
  let q := normSigned z d
  let r := normSigned (rawNum a b) (rawDen a b)
  have hq := normScale z d (addDenNe a b)
  change 0<Nat.gcd z.natAbs d ∧ Int.mul q.num (Int.ofNat (Nat.gcd z.natAbs d))=z ∧ Nat.gcd z.natAbs d*q.den=d at hq
  rw [← addGcd cert a b] at hq
  have hr := normScale (rawNum a b) (rawDen a b) (productDenNe a b)
  change 0<Nat.gcd (rawNum a b).natAbs (rawDen a b) ∧ Int.mul r.num (Int.ofNat (Nat.gcd (rawNum a b).natAbs (rawDen a b)))=rawNum a b ∧ Nat.gcd (rawNum a b).natAbs (rawDen a b)*r.den=rawDen a b at hr
  rw [← rawGcdScale cert a b] at hr
  have e : Int.mul (Int.mul r.num (Int.ofNat k)) (Int.ofNat g) =
      Int.mul z (Int.ofNat g) :=
    (intMulAssoc _ _ _).trans ((congrArg (fun t => Int.mul r.num (Int.ofNat t)) (Nat.mul_comm k g)).trans
      (hr.2.1.trans (rawScaleNum a b).symm))
  have en := intCancelPos _ _ g (addGPos a b) e
  have ed : g*(k*r.den)=g*d :=
    (mulAssoc _ _ _).symm.trans (hr.2.2.trans (rawScaleDen a b).symm)
  exact (addReducedNorm cert a b).trans (ratFields (intCancelPos _ _ k hq.1 (hq.2.1.trans en.symm))
    (mulCancel hq.1 (hq.2.2.trans (mulCancel (addGPos a b) ed).symm)))

theorem addFormula (cert : AddCert) (a b : Rat) :
    radd cert a b = divSigned (Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul (Int.ofNat a.den) b.num)) (Int.mul (Int.ofNat a.den) (Int.ofNat b.den)) :=
  (addFullNorm cert a b).trans (congrArg (fun z=>normSigned z (rawDen a b)) (congrArg (Int.add (Int.mul a.num (Int.ofNat b.den))) (intMulComm b.num (Int.ofNat a.den))))

theorem addCross (cert : AddCert) (a b : Rat) :
    Int.mul (Int.mul (radd cert a b).num (Int.ofNat a.den)) (Int.ofNat b.den) =
      Int.mul (rawNum a b) (Int.ofNat (radd cert a b).den) := by
  have h := addFullNorm cert a b
  let z := rawNum a b
  let d := rawDen a b
  let k := Nat.gcd z.natAbs d
  have scale := normScale z d (productDenNe a b)
  have s : Int.mul (radd cert a b).num (Int.ofNat k)=z :=
    (congrArg (fun p : Rat => Int.mul p.num (Int.ofNat k)) h).trans scale.2.1
  have t : k*(radd cert a b).den=d := (congrArg (fun p : Rat => k*p.den) h).trans scale.2.2
  exact (intMulAssoc _ _ _).trans
    ((congrArg (Int.mul (radd cert a b).num) (congrArg Int.ofNat t.symm)).trans
      ((intMulAssoc _ _ _).symm.trans (congrArg (fun v => Int.mul v (Int.ofNat (radd cert a b).den)) s)))

theorem addDenDvdRaw (cert : AddCert) (a b : Rat) : (radd cert a b).den ∣ a.den*b.den := by
  have h := addFullNorm cert a b
  have s := normScale (rawNum a b) (rawDen a b) (productDenNe a b)
  exact ⟨Nat.gcd (rawNum a b).natAbs (rawDen a b),
    s.2.2.symm.trans ((Nat.mul_comm _ _).trans (congrArg (· * Nat.gcd (rawNum a b).natAbs (rawDen a b)) (congrArg Rat.den h).symm))⟩

theorem addDenDvdLcm (cert : AddCert) (a b : Rat) : (radd cert a b).den ∣ Nat.lcm a.den b.den := by
  have h := addReducedNorm cert a b
  have s := normScale (addNum a b) (addDen a b) (addDenNe a b)
  have e : addDen a b=Nat.lcm a.den b.den := mulCancel (addGPos a b)
    ((rawScaleDen a b).trans (lcmIdentity a.den b.den).symm)
  exact ⟨Nat.gcd (addNum a b).natAbs (addDen a b),
    e.symm.trans (s.2.2.symm.trans ((Nat.mul_comm _ _).trans (congrArg (· * Nat.gcd (addNum a b).natAbs (addDen a b)) (congrArg Rat.den h).symm)))⟩

theorem addIntDen (cert : AddCert) (a : Rat) (n : Int) :
    (radd cert a (rint n)).den=a.den := by
  unfold radd
  have h : addG a (rint n)=1 := gcdOne a.den
  rw [dif_pos h]
  exact Nat.mul_one _
theorem intAddDen (cert : AddCert) (n : Int) (a : Rat) :
    (radd cert (rint n) a).den=a.den := by
  unfold radd
  have h : addG (rint n) a=1 := coprimeSwap (gcdOne a.den)
  rw [dif_pos h]
  exact Nat.one_mul _

def nnadd (cert : AddCert) (a b : NNQ) : NNQ :=
  ⟨radd cert a.val b.val, by
    rw [addFullNorm cert a.val b.val]
    unfold rawNum rawDen
    rw [← nnNumInt a,← nnNumInt b]
    exact normNonneg _ _⟩

theorem nnAddNorm (cert : AddCert) (a b : NNQ) :
    nnadd cert a b=nnDivNat (nnnum a*nnden b+nnnum b*nnden a) (nnden a*nnden b) := by
  apply Subtype.ext
  change radd cert a.val b.val = normNat (nnnum a*nnden b+nnnum b*nnden a) (nnden a*nnden b)
  have h := addFullNorm cert a.val b.val
  unfold rawNum rawDen at h
  rw [← nnNumInt a,← nnNumInt b] at h
  exact h

def subNum (a b : Rat) : Int :=
  Int.sub (Int.mul a.num (Int.ofNat (addBD a b))) (Int.mul b.num (Int.ofNat (addAD a b)))
def rawSubNum (a b : Rat) : Int :=
  Int.sub (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den))
def subK (a b : Rat) : Nat := Nat.gcd (subNum a b).natAbs (addG a b)

theorem subNumEq (a b : Rat) : subNum a b=addNum a (rneg b) := by
  unfold subNum addNum
  change Int.add (Int.mul a.num (Int.ofNat (addBD a b))) (Int.neg (Int.mul b.num (Int.ofNat (addAD a b)))) =
    Int.add (Int.mul a.num (Int.ofNat (addBD a b))) (Int.mul (Int.neg b.num) (Int.ofNat (addAD a b)))
  exact congrArg (Int.add (Int.mul a.num (Int.ofNat (addBD a b)))) (intNegMul _ _).symm

theorem rawSubEq (a b : Rat) : rawSubNum a b=rawNum a (rneg b) :=
  congrArg (Int.add (Int.mul a.num (Int.ofNat b.den))) (intNegMul _ _).symm

theorem subGcd (cert : AddCert) (a b : Rat) :
    subK a b=Nat.gcd (subNum a b).natAbs (addDen a b) := by
  have h := addGcd cert a (rneg b)
  unfold subK
  rw [subNumEq]
  exact h

theorem rawSubGcdOne (cert : AddCert) (a b : Rat) (h : addG a b=1) :
    Nat.Coprime (rawSubNum a b).natAbs (rawDen a b) := by
  change Nat.gcd (rawSubNum a b).natAbs (rawDen a b)=1
  rw [rawSubEq]
  exact rawGcdOne cert a (rneg b) h

def rsub (cert : AddCert) (a b : Rat) : Rat :=
  if h : addG a b=1 then
    ⟨rawSubNum a b,rawDen a b,productDenNe a b,rawSubGcdOne cert a b h⟩
  else
    maybeNorm (subNum a b) (addDen a b) (subK a b) (addDenNe a b) (subGcd cert a b)

theorem subReducedNorm (cert : AddCert) (a b : Rat) :
    rsub cert a b=normSigned (subNum a b) (addDen a b) := by
  unfold rsub
  split
  · rename_i h
    have e : subNum a b=rawSubNum a b :=
      (subNumEq a b).trans ((numOne a (rneg b) h).trans (rawSubEq a b).symm)
    exact (normSignedCoprime _ _ (productDenNe a b) (rawSubGcdOne cert a b h)).symm.trans
      (congrArg₂ normSigned e.symm (denOne a b h).symm)
  · exact maybeNormEq _ _ _ _ _

theorem subEqAddNeg (cert : AddCert) (a b : Rat) :
    rsub cert a b=radd cert a (rneg b) :=
  (subReducedNorm cert a b).trans
    ((congrArg (fun n => normSigned n (addDen a b)) (subNumEq a b)).trans (addReducedNorm cert a (rneg b)).symm)

theorem subDenDvdRaw (cert : AddCert) (a b : Rat) : (rsub cert a b).den ∣ a.den*b.den :=
  Eq.mpr (congrArg (fun z : Rat => z.den ∣ a.den*b.den) (subEqAddNeg cert a b)) (addDenDvdRaw cert a (rneg b))
theorem subDenDvdLcm (cert : AddCert) (a b : Rat) : (rsub cert a b).den ∣ Nat.lcm a.den b.den :=
  Eq.mpr (congrArg (fun z : Rat => z.den ∣ Nat.lcm a.den b.den) (subEqAddNeg cert a b)) (addDenDvdLcm cert a (rneg b))

theorem subIntDen (cert : AddCert) (a : Rat) (n : Int) : (rsub cert a (rint n)).den=a.den := by
  unfold rsub
  have h : addG a (rint n)=1 := gcdOne a.den
  rw [dif_pos h]
  exact Nat.mul_one _
theorem intSubDen (cert : AddCert) (n : Int) (a : Rat) : (rsub cert (rint n) a).den=a.den := by
  unfold rsub
  have h : addG (rint n) a=1 := coprimeSwap (gcdOne a.den)
  rw [dif_pos h]
  exact Nat.one_mul _

theorem subCross (cert : AddCert) (a b : Rat) :
    Int.mul (Int.mul (rsub cert a b).num (Int.ofNat a.den)) (Int.ofNat b.den) =
      Int.mul (rawSubNum a b) (Int.ofNat (rsub cert a b).den) := by
  have e := subEqAddNeg cert a b
  rw [e,rawSubEq]
  exact addCross cert a (rneg b)

end Peanlib.RatAdditionBridge
#print axioms Peanlib.RatAdditionBridge.radd
#print axioms Peanlib.RatAdditionBridge.nnadd


