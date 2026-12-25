import IntervalRatNNRatSignedNormalizeSupport
import IntervalRatNNRatNormalizeSupport
import IntervalRatNNRatOrderSupport
import IntervalRatGraphSupport
import IntervalRatNNRatIntegerSupport
import Lean.Util.CollectAxioms
set_option linter.deprecated false
set_option linter.auxLemma false
namespace Peanlib.RatProductBridge
open Peanlib.IntervalRatCompare Peanlib.RatCoreBridge Peanlib.RatOrderBridge
open Peanlib.RatNormalizeBridge Peanlib.RatSignedNormalizeBridge

abbrev ProductCert := ∀ a b c d g h p q s t : Nat,
    coprimeR a c → coprimeR b d → gcdR a d g → gcdR b c h →
    0<g → 0<h → g*p=a → h*q=b → h*s=c → g*t=d →
    coprimeR (p*q) (s*t) ∧ gcdR (a*b) (c*d) (g*h)

def g1 (a b : Rat) : Nat := Nat.gcd a.num.natAbs b.den
def g2 (a b : Rat) : Nat := Nat.gcd b.num.natAbs a.den
def p1 (a b : Rat) : Nat := a.num.natAbs / g1 a b
def p2 (a b : Rat) : Nat := b.num.natAbs / g2 a b
def d1 (a b : Rat) : Nat := a.den / g2 a b
def d2 (a b : Rat) : Nat := b.den / g1 a b

theorem g1Pos (a b : Rat) : 0<g1 a b := gcdPos _ _ b.den_nz
theorem g2Pos (a b : Rat) : 0<g2 a b := gcdPos _ _ a.den_nz
theorem d1Pos (a b : Rat) : 0<d1 a b := quotPos _ _ (gcdGreatest b.num.natAbs a.den).2.1 a.den_nz
theorem d2Pos (a b : Rat) : 0<d2 a b := quotPos _ _ (gcdGreatest a.num.natAbs b.den).2.1 b.den_nz

theorem productGraph (cert : ProductCert) (a b : Rat) :
    coprimeR (p1 a b*p2 a b) (d1 a b*d2 a b) ∧
    gcdR (a.num.natAbs*b.num.natAbs) (a.den*b.den) (g1 a b*g2 a b) :=
  cert a.num.natAbs b.num.natAbs a.den b.den (g1 a b) (g2 a b) (p1 a b) (p2 a b) (d1 a b) (d2 a b)
    (reducedRealize _ _ a.reduced) (reducedRealize _ _ b.reduced)
    (gcdGraph _ _) (gcdGraph _ _) (g1Pos a b) (g2Pos a b)
    (mulQuot (gcdGreatest _ _).1) (mulQuot (gcdGreatest _ _).1)
    (mulQuot (gcdGreatest _ _).2.1) (mulQuot (gcdGreatest _ _).2.1)

theorem coprimeFromGraph {a b : Nat} (h : coprimeR a b) : Nat.Coprime a b :=
  let d := gcdGreatest a b
  h _ ((dvdIff _ _).mpr d.1) ((dvdIff _ _).mpr d.2.1)

theorem gcdFromGraph {a b d : Nat} (h : gcdR a b d) : d=Nat.gcd a b :=
  let g := gcdGreatest a b
  dvdEqual (g.2.2 d ((dvdIff _ _).mp h.1) ((dvdIff _ _).mp h.2.1))
    ((dvdIff _ _).mp (h.2.2 _ ((dvdIff _ _).mpr g.1) ((dvdIff _ _).mpr g.2.1)))

theorem productAbs (a b : Rat) :
    (Int.mul (zquot a.num (g1 a b)) (zquot b.num (g2 a b))).natAbs = p1 a b*p2 a b := by
  exact (Peanlib.RatSignedNormalizeBridge.absMul _ _).trans
    (congrArg₂ Nat.mul
      (zquotAbs a.num (g1 a b) (g1Pos a b) (gcdGreatest _ _).1)
      (zquotAbs b.num (g2 a b) (g2Pos a b) (gcdGreatest _ _).1))

def rmul (cert : ProductCert) (a b : Rat) : Rat :=
  ⟨Int.mul (zquot a.num (g1 a b)) (zquot b.num (g2 a b)),d1 a b*d2 a b,
   fun e => Nat.not_lt_zero _ (e ▸ Nat.mul_pos (d1Pos a b) (d2Pos a b)),
   Eq.mpr (congrArg (fun x => Nat.Coprime x (d1 a b*d2 a b)) (productAbs a b))
    (coprimeFromGraph (productGraph cert a b).1)⟩

theorem productGcd (cert : ProductCert) (a b : Rat) :
    g1 a b*g2 a b = Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den) :=
  (gcdFromGraph (productGraph cert a b).2).trans
    (congrArg (fun n => Nat.gcd n (a.den*b.den)) (Peanlib.RatSignedNormalizeBridge.absMul _ _).symm)

theorem intAssocPos (a b c : Nat) :
    Int.mul (Int.mul (Int.ofNat a) (Int.ofNat b)) (Int.ofNat c) =
    Int.mul (Int.ofNat a) (Int.mul (Int.ofNat b) (Int.ofNat c)) :=
  congrArg Int.ofNat (mulAssoc a b c)

theorem assocNegLeft {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul (Int.neg a) b) c=Int.mul (Int.neg a) (Int.mul b c) :=
  (congrArg (fun z => Int.mul z c) (intNegMul a b)).trans
    ((intNegMul (Int.mul a b) c).trans ((congrArg Int.neg h).trans (intNegMul a (Int.mul b c)).symm))

theorem assocNegMid {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a (Int.neg b)) c=Int.mul a (Int.mul (Int.neg b) c) :=
  (congrArg (fun z => Int.mul z c) (intMulNeg a b)).trans
    ((intNegMul (Int.mul a b) c).trans
      ((congrArg Int.neg h).trans
        ((intMulNeg a (Int.mul b c)).symm.trans
          (congrArg (Int.mul a) (intNegMul b c).symm))))

theorem assocNegRight {a b c : Int}
    (h : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c)) :
    Int.mul (Int.mul a b) (Int.neg c)=Int.mul a (Int.mul b (Int.neg c)) :=
  (intMulNeg (Int.mul a b) c).trans
    ((congrArg Int.neg h).trans
      ((intMulNeg a (Int.mul b c)).symm.trans
        (congrArg (Int.mul a) (intMulNeg b c).symm)))

theorem intMulAssoc (a b c : Int) : Int.mul (Int.mul a b) c=Int.mul a (Int.mul b c) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact intAssocPos a b c
      | negSucc c => exact assocNegRight (intAssocPos a b c.succ)
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (intAssocPos a b.succ c)
      | negSucc c => exact assocNegRight (assocNegMid (intAssocPos a b.succ c.succ))
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c => exact assocNegLeft (intAssocPos a.succ b c)
      | negSucc c => exact assocNegRight (assocNegLeft (intAssocPos a.succ b c.succ))
    | negSucc b =>
      cases c with
      | ofNat c => exact assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c))
      | negSucc c => exact assocNegRight (assocNegMid (assocNegLeft (intAssocPos a.succ b.succ c.succ)))

theorem intMulInterchange (a b c d : Int) :
    Int.mul (Int.mul a b) (Int.mul c d)=Int.mul (Int.mul a c) (Int.mul b d) :=
  (intMulAssoc a b (Int.mul c d)).trans
    ((congrArg (Int.mul a) (intMulAssoc b c d).symm).trans
      ((congrArg (fun z => Int.mul a (Int.mul z d)) (intMulComm b c)).trans
        ((congrArg (Int.mul a) (intMulAssoc c b d)).trans
          (intMulAssoc a c (Int.mul b d)).symm)))

theorem natMulInterchange (a b c d : Nat) :
    (a*b)*(c*d)=(a*c)*(b*d) :=
  (mulAssoc a b (c*d)).trans
    ((congrArg (a * ·) (mulAssoc b c d).symm).trans
      ((congrArg (fun z => a*(z*d)) (Nat.mul_comm b c)).trans
        ((congrArg (a * ·) (mulAssoc c b d)).trans (mulAssoc a c (b*d)).symm)))

theorem intCancelPos (a b : Int) (g : Nat) (hg : 0<g)
    (h : Int.mul a (Int.ofNat g)=Int.mul b (Int.ofNat g)) : a=b := by
  have ea := scaleCoords a g hg
  have eb := scaleCoords b g hg
  have p : g*ipos a=g*ipos b :=
    (Nat.mul_comm _ _).trans (ea.1.symm.trans ((congrArg ipos h).trans (eb.1.trans (Nat.mul_comm _ _))))
  have n : g*ineg a=g*ineg b :=
    (Nat.mul_comm _ _).trans (ea.2.symm.trans ((congrArg ineg h).trans (eb.2.trans (Nat.mul_comm _ _))))
  exact (decode a).symm.trans ((congrArg₂ Peanis.Analysis.IntervalRatDifference.value (mulCancel hg p) (mulCancel hg n)).trans (decode b))

theorem productScale (cert : ProductCert) (a b : Rat) :
    Int.mul (rmul cert a b).num (Int.ofNat (g1 a b*g2 a b))=Int.mul a.num b.num ∧
    (g1 a b*g2 a b)*(rmul cert a b).den=a.den*b.den := by
  constructor
  · exact (intMulInterchange _ _ _ _).trans
      (congrArg₂ Int.mul
        (zquotRestore a.num _ (g1Pos a b) (gcdGreatest _ _).1)
        (zquotRestore b.num _ (g2Pos a b) (gcdGreatest _ _).1))
  · change (g1 a b*g2 a b)*(d1 a b*d2 a b)=a.den*b.den
    exact (congrArg (· * (d1 a b*d2 a b)) (Nat.mul_comm _ _)).trans
      ((natMulInterchange _ _ _ _).trans
        (congrArg₂ Nat.mul (mulQuot (gcdGreatest b.num.natAbs a.den).2.1)
          (mulQuot (gcdGreatest a.num.natAbs b.den).2.1)))

theorem productNorm (cert : ProductCert) (a b : Rat) :
    rmul cert a b=normSigned (Int.mul a.num b.num) (a.den*b.den) := by
  let z := Int.mul a.num b.num
  let d := a.den*b.den
  let g := g1 a b*g2 a b
  have hp : 0<d := Nat.mul_pos (denPos a) (denPos b)
  have hd : d≠0 := fun e => Nat.not_lt_zero _ (Eq.mp (congrArg (fun x : Nat => 0<x) e) hp)
  have hg : 0<g := Nat.mul_pos (g1Pos a b) (g2Pos a b)
  have e := productGcd cert a b
  have h := normScale z d hd
  change 0<Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den) ∧
    Int.mul (normSigned z d).num (Int.ofNat (Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den)))=z ∧
    Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den)*(normSigned z d).den=d at h
  rw [← e] at h
  have k := productScale cert a b
  exact ratFields
    (intCancelPos _ _ g hg (k.1.trans h.2.1.symm))
    (mulCancel hg (k.2.trans h.2.2.symm))

theorem zquotOne (z : Int) : zquot z 1=z :=
  (intMulOne _).symm.trans (zquotRestore z 1 (Nat.succ_pos 0) ⟨z.natAbs,(Nat.one_mul _).symm⟩)

theorem divOne (d : Nat) : d/1=d :=
  (Nat.one_mul _).symm.trans (mulQuot ⟨d,(Nat.one_mul _).symm⟩)

theorem normNumQuot (z : Int) (d : Nat) (hd : d≠0) :
    (normSigned z d).num=zquot z (Nat.gcd z.natAbs d) := by
  unfold normSigned
  rw [dif_neg hd]
  split
  · rename_i h
    change z=zquot z (Nat.gcd z.natAbs d)
    rw [h]
    exact (zquotOne z).symm
  · rfl

theorem normDenQuot (z : Int) (d : Nat) (hd : d≠0) :
    (normSigned z d).den=d/Nat.gcd z.natAbs d := by
  unfold normSigned
  rw [dif_neg hd]
  split
  · rename_i h
    change d=d/Nat.gcd z.natAbs d
    rw [h]
    exact (divOne d).symm
  · rfl

def nnmul (cert : ProductCert) (a b : NNQ) : NNQ :=
  ⟨rmul cert a.val b.val, by
    apply (ratNonnegSign (rmul cert a.val b.val)).mpr
    change ineg (Int.mul (zquot a.val.num (g1 a.val b.val)) (zquot b.val.num (g2 a.val b.val))) ≤
      ipos (Int.mul (zquot a.val.num (g1 a.val b.val)) (zquot b.val.num (g2 a.val b.val)))
    have h := nnNumInt a
    have k := nnNumInt b
    rw [← h,← k]
    exact Nat.zero_le _⟩

theorem productDenNe (a b : Rat) : a.den*b.den ≠ 0 :=
  fun e => Nat.not_lt_zero _ (e ▸ Nat.mul_pos (denPos a) (denPos b))

theorem productNumQuot (cert : ProductCert) (a b : Rat) :
    (rmul cert a b).num = zquot (Int.mul a.num b.num) (Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den)) :=
  (congrArg Rat.num (productNorm cert a b)).trans (normNumQuot _ _ (productDenNe a b))

theorem productDenQuot (cert : ProductCert) (a b : Rat) :
    (rmul cert a b).den = (a.den*b.den)/Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den) :=
  (congrArg Rat.den (productNorm cert a b)).trans (normDenQuot _ _ (productDenNe a b))

theorem productNumScale (cert : ProductCert) (a b : Rat) :
    Int.mul a.num b.num = Int.mul (rmul cert a b).num (Int.ofNat (Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den))) :=
  ((productScale cert a b).1).symm.trans (congrArg (fun k => Int.mul (rmul cert a b).num (Int.ofNat k)) (productGcd cert a b))

theorem productDenScale (cert : ProductCert) (a b : Rat) :
    a.den*b.den = (rmul cert a b).den*Nat.gcd (Int.mul a.num b.num).natAbs (a.den*b.den) :=
  ((productScale cert a b).2).symm.trans ((Nat.mul_comm _ _).trans (congrArg ((rmul cert a b).den * ·) (productGcd cert a b)))

theorem productCross (cert : ProductCert) (a b : Rat) :
    Int.mul (Int.mul (rmul cert a b).num (Int.ofNat a.den)) (Int.ofNat b.den) =
      Int.mul (Int.mul a.num b.num) (Int.ofNat (rmul cert a b).den) := by
  let p := (rmul cert a b).num
  let d := (rmul cert a b).den
  let g := g1 a b*g2 a b
  have h := productScale cert a b
  have e : Int.mul (Int.ofNat a.den) (Int.ofNat b.den) = Int.mul (Int.ofNat g) (Int.ofNat d) :=
    congrArg Int.ofNat h.2.symm
  exact (intMulAssoc _ _ _).trans ((congrArg (Int.mul p) e).trans ((intMulAssoc _ _ _).symm.trans (congrArg (fun z => Int.mul z (Int.ofNat d)) h.1)))

theorem nnProductNorm (cert : ProductCert) (a b : NNQ) :
    nnmul cert a b=nnDivNat (nnnum a*nnnum b) (nnden a*nnden b) := by
  apply Subtype.ext
  change rmul cert a.val b.val = normNat (nnnum a*nnnum b) (nnden a*nnden b)
  have h := productNorm cert a.val b.val
  rw [← nnNumInt a,← nnNumInt b] at h
  exact h

theorem nnProductNumQuot (cert : ProductCert) (a b : NNQ) :
    nnnum (nnmul cert a b)=(nnnum a*nnnum b)/Nat.gcd (nnnum a*nnnum b) (nnden a*nnden b) := by
  have h := productNumQuot cert a.val b.val
  rw [← nnNumInt a,← nnNumInt b] at h
  exact congrArg Int.natAbs h

theorem nnProductDenQuot (cert : ProductCert) (a b : NNQ) :
    nnden (nnmul cert a b)=(nnden a*nnden b)/Nat.gcd (nnnum a*nnnum b) (nnden a*nnden b) := by
  have h := productDenQuot cert a.val b.val
  rw [← nnNumInt a,← nnNumInt b] at h
  exact h

theorem nnProductNumScale (cert : ProductCert) (a b : NNQ) :
    nnnum a*nnnum b = nnnum (nnmul cert a b)*Nat.gcd (nnnum a*nnnum b) (nnden a*nnden b) := by
  have h := productNumScale cert a.val b.val
  rw [← nnNumInt a,← nnNumInt b] at h
  exact (congrArg Int.natAbs h).trans (Peanlib.RatSignedNormalizeBridge.absMul _ _)

theorem nnProductDenScale (cert : ProductCert) (a b : NNQ) :
    nnden a*nnden b = nnden (nnmul cert a b)*Nat.gcd (nnnum a*nnnum b) (nnden a*nnden b) := by
  have h := productDenScale cert a.val b.val
  rw [← nnNumInt a,← nnNumInt b] at h
  exact h

end Peanlib.RatProductBridge
#print axioms Peanlib.RatProductBridge.rmul
#print axioms Peanlib.RatProductBridge.nnmul


