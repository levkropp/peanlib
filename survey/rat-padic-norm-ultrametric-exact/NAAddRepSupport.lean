import NAMulSupport
namespace NormAddPA.RatValuation
open NormAddPA.Compare
open NormAddKernel.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem mulDvdScale (g a b : Nat) (h : a ∣ b) : g*a ∣ g*b := by
  obtain ⟨q,e⟩ := h
  exact ⟨q,(congrArg (g * ·) e).trans (mulAssoc _ _ _).symm⟩

theorem gcdQuotCoprime (n d : Nat) (hd : d≠0) :
    Nat.Coprime (n / Nat.gcd n d) (d / Nat.gcd n d) := by
  let g := Nat.gcd n d
  let a := n/g
  let b := d/g
  let c := Nat.gcd a b
  have hg : 0<g := gcdPos n d hd
  have h1 : g*a=n := mulQuot (gcdGreatest n d).1
  have h2 : g*b=d := mulQuot (gcdGreatest n d).2.1
  have v1 : g*c ∣ n := h1 ▸ mulDvdScale g c a (gcdGreatest a b).1
  have v2 : g*c ∣ d := h2 ▸ mulDvdScale g c b (gcdGreatest a b).2.1
  have h3 : g*c ∣ g := (gcdGreatest n d).2.2 (g*c) v1 v2
  have h4 : c ∣ 1 := cancelDvd hg (Eq.mpr (congrArg (fun z => g*c ∣ z) (Nat.mul_one g)) h3)
  exact dvdEqual h4 ⟨c,(Nat.one_mul _).symm⟩

def normSigned (z : Int) (d : Nat) : Rat :=
  if hd : d=0 then rint 0
  else if hg : Nat.gcd z.natAbs d=1 then ⟨z,d,hd,hg⟩
  else
    let g := Nat.gcd z.natAbs d
    ⟨zquot z g,d/g,
      fun e => Nat.not_lt_zero _ (e ▸ quotPos _ _ (gcdGreatest z.natAbs d).2.1 hd),
      Eq.mpr (congrArg (fun t => Nat.Coprime t (d/g))
        (zquotAbs z g (gcdPos z.natAbs d hd) (gcdGreatest z.natAbs d).1))
        (gcdQuotCoprime z.natAbs d hd)⟩

theorem normAbsScale (z : Int) (d : Nat) (hd : d≠0) :
  let g := Nat.gcd z.natAbs d
  0<g ∧ g*(normSigned z d).num.natAbs=z.natAbs ∧ g*(normSigned z d).den=d := by
  dsimp only
  refine ⟨gcdPos z.natAbs d hd,?_⟩
  unfold normSigned
  rw [dif_neg hd]
  split
  · rename_i hg
    change Nat.gcd z.natAbs d*z.natAbs=z.natAbs ∧ Nat.gcd z.natAbs d*d=d
    rw [hg]
    exact ⟨Nat.one_mul _,Nat.one_mul _⟩
  · change Nat.gcd z.natAbs d * (zquot z (Nat.gcd z.natAbs d)).natAbs=z.natAbs ∧ Nat.gcd z.natAbs d*(d/Nat.gcd z.natAbs d)=d
    rw [zquotAbs z _ (gcdPos z.natAbs d hd) (gcdGreatest z.natAbs d).1]
    exact ⟨mulQuot (gcdGreatest z.natAbs d).1,mulQuot (gcdGreatest z.natAbs d).2.1⟩
abbrev gcdR (a b g : Nat) : Prop :=
    dvdR g a ∧ dvdR g b ∧ ∀ f : Nat,dvdR f a→dvdR f b→dvdR f g

theorem gcdGraph (a b : Nat) : gcdR a b (Nat.gcd a b) := by
  have h := gcdGreatest a b
  exact ⟨(dvdIff _ _).mpr h.1,(dvdIff _ _).mpr h.2.1,fun d a b =>
    (dvdIff _ _).mpr (h.2.2 d ((dvdIff _ _).mp a) ((dvdIff _ _).mp b))⟩

theorem gcdFromGraph {a b d : Nat} (h : gcdR a b d) : d=Nat.gcd a b :=
  let g := gcdGreatest a b
  dvdEqual (g.2.2 d ((dvdIff _ _).mp h.1) ((dvdIff _ _).mp h.2.1))
    ((dvdIff _ _).mp (h.2.2 _ ((dvdIff _ _).mpr g.1) ((dvdIff _ _).mpr g.2.1)))

def ipos : Int → Nat | .ofNat n => n | .negSucc _ => 0
def ineg : Int → Nat | .ofNat _ => 0 | .negSucc n => n+1

theorem decode (z : Int) : value (ipos z) (ineg z) = z := by
  cases z with
  | ofNat n => exact pos n
  | negSucc n => exact neg n


theorem denPos (a : Rat) : 0<a.den := Nat.pos_of_ne_zero a.den_nz
theorem productDenNe (a b : Rat) : a.den*b.den≠0 := nonzeroOfPos (Nat.mul_pos (denPos a) (denPos b))
theorem normSignedCoprime (z : Int) (d : Nat) (hd : d≠0) (h : Nat.Coprime z.natAbs d) : normSigned z d=⟨z,d,hd,h⟩ := by
  unfold normSigned
  rw [dif_neg hd,dif_pos h]
theorem divOne (d : Nat) : d/1=d :=
  (Nat.one_mul _).symm.trans (mulQuot ⟨d,(Nat.one_mul _).symm⟩)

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
  open NormAddKernel.Analysis.Difference in
  have e1 := (scale (addBD a b) (ipos a.num) (ineg a.num)).trans
    (congrArg (fun z => Int.mul z (Int.ofNat (addBD a b))) (decode a.num))
  open NormAddKernel.Analysis.Difference in
  have e2 := (scale (addAD a b) (ipos b.num) (ineg b.num)).trans
    (congrArg (fun z => Int.mul z (Int.ofNat (addAD a b))) (decode b.num))
  open NormAddKernel.Analysis.Difference in
  have e := (add (ipos a.num*addBD a b) (ineg a.num*addBD a b)
    (ipos b.num*addAD a b) (ineg b.num*addAD a b)).trans (congrArg₂ Int.add e1 e2)
  exact (NormAddKernel.Analysis.Difference.eq _ _ _ _).mp (e.trans (decode (addNum a b)).symm)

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


end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.addGraph
#print axioms NormAddPA.RatValuation.radd
#print axioms NormAddPA.RatValuation.addReducedNorm
