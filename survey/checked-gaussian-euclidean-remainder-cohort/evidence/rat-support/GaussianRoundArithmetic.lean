import GaussianRoundDef
import FibAddSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace GaussianRat.RoundBridge
open GaussianRat.RatCoreBridge GaussianRat.RatOrderBridge GaussianRat.RatProductBridge GaussianRat.RatDivisionBridge GaussianRat.RatAdditionBridge GaussianRat.GRNNRatCeilSupport GaussianRat.GRRatFractSupport GaussianRat.GRRatFloorSupport GaussianRat.RatSignedNormalizeBridge
open Peanlib.IntFibRecPort Peanlib.IntFibRec Peanlib.IntXgcd Peanlib.ZModInt Peanlib.SignedBits Peanlib.SignedDiv
abbrev ratio (n:Int) (d:Nat) := rdiv pc (rint n) (rnat d)
theorem ratioNorm (n:Int) (d:Nat) : ratio n d=normSigned n d := rdivInt pc n (Int.ofNat d)
theorem negAddClean (a b:Int) : -(a+b)=(-a)+(-b) := by
  open Peanlib.SignedEncoding in
  let A:=encode a
  open Peanlib.SignedEncoding in
  let B:=encode b
  open Peanlib.SignedEncoding in
  have L : decode (rawNeg (rawAdd A B))= -(a+b) :=
    (rawNeg_correct _).trans (congrArg Int.neg ((rawAdd_correct _ _).trans (congrArg₂ Int.add (decode_encode a) (decode_encode b))))
  open Peanlib.SignedEncoding in
  have R : decode (rawAdd (rawNeg A) (rawNeg B))=(-a)+(-b) :=
    (rawAdd_correct _ _).trans (congrArg₂ Int.add ((rawNeg_correct _).trans (congrArg Int.neg (decode_encode a))) ((rawNeg_correct _).trans (congrArg Int.neg (decode_encode b))))
  exact L.symm.trans R
theorem zeroAdd (a:Int) : 0+a=a := (intAddCommCF 0 a).trans (Peanlib.SignedDiv.addZeroCF a)
theorem addNegSelf (a:Int) : a+(-a)=0 :=
  (congrArg (fun x:Int=>x-a) (zeroAdd a).symm).trans (signedSubSumRightCF 0 a)
theorem mulNegRight (a b:Int) : a*(-b)=-(a*b) :=
  (intMulCommXCF a (-b)).trans ((intNegMulXCF b a).trans (congrArg Int.neg (intMulCommXCF b a)))
theorem ratioDecomp (n:Int) (d t:Nat) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t) :
    n=Int.ofNat t+Int.ofNat d*Int.ediv n (Int.ofNat d) :=
  (GaussianRat.SignedDiv.edivDecompose n (Int.ofNat d)).trans (congrArg (fun x:Int=>x+Int.ofNat d*Int.ediv n (Int.ofNat d)) ht)
theorem fractScale (n:Int) (d t:Nat) (hd:0<d) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t) :
    let g:=Nat.gcd n.natAbs d
    0<g ∧ (rfract ac (ratio n d)).num * Int.ofNat g=Int.ofNat t ∧ (rfract ac (ratio n d)).den*g=d := by
  let q:=ratio n d
  let g:=Nat.gcd n.natAbs d
  have hd0: d≠0:=fun e=>Nat.not_lt_zero _ (e ▸ hd)
  have hg : 0<g := (normScale n d hd0).1
  have hq : q=normSigned n d := ratioNorm n d
  have hn : Int.mul q.num (Int.ofNat g)=n := (congrArg (fun x:Rat=>Int.mul x.num (Int.ofNat g)) hq).trans (normScale n d hd0).2.1
  have hden : q.den*g=d := (Nat.mul_comm _ _).trans ((congrArg (fun x:Rat=>g*x.den) hq).trans (normScale n d hd0).2.2)
  have hfloor : Rat.floor q=Int.ediv n (Int.ofNat d) := floorDiv pc fc sc n d
  refine ⟨hg,?_,(congrArg (·*g) (fractDen ac q)).trans hden⟩
  calc
    Int.mul (rfract ac q).num (Int.ofNat g)
        = Int.mul (Int.add q.num (Int.neg (Int.mul (Rat.floor q) (Int.ofNat q.den)))) (Int.ofNat g) := congrArg (fun x:Int=>Int.mul x (Int.ofNat g)) (fractNum ac q)
    _ = Int.add (Int.mul q.num (Int.ofNat g)) (Int.mul (Int.neg (Int.mul (Rat.floor q) (Int.ofNat q.den))) (Int.ofNat g)) := intAddScale _ _ _
    _ = Int.add n (Int.neg (Int.mul (Int.ediv n (Int.ofNat d)) (Int.ofNat d))) := by
      rw [hn,intNegMul,intMulAssoc,show Int.mul (Int.ofNat q.den) (Int.ofNat g)=Int.ofNat d from congrArg Int.ofNat hden,hfloor]
    _ = Int.ofNat t := by
      rw [intMulComm _ _]
      exact (congrArg (fun x:Int=>x-Int.ofNat d*Int.ediv n (Int.ofNat d)) (ratioDecomp n d t ht)).trans (signedSubSumRightCF _ _)
theorem threshold (n:Int) (d t:Nat) (hd:0<d) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t) :
    rlt (rmul pc (rnat 2) (rfract ac (ratio n d))) (rnat 1) ↔ 2*t<d := by
  let f:=rfract ac (ratio n d)
  let z:=rmul pc (rnat 2) f
  let g:=Nat.gcd n.natAbs d
  let k:=g1 (rnat 2) f*g2 (rnat 2) f
  let H:=k*g
  have fs := fractScale n d t hd ht
  have hk:0<k := Nat.mul_pos (g1Pos _ _) (g2Pos _ _)
  have hH : 0<H := Nat.mul_pos hk fs.1
  have ns : Int.mul z.num (Int.ofNat H)=Int.ofNat (2*t) := by
    have ps := productScale pc (rnat 2) f
    calc
      _ = Int.mul (Int.mul z.num (Int.ofNat k)) (Int.ofNat g) := (intMulAssoc _ _ _).symm
      _ = Int.mul (Int.mul (Int.ofNat 2) f.num) (Int.ofNat g) := congrArg (fun x:Int=>Int.mul x (Int.ofNat g)) ps.1
      _ = Int.mul (Int.ofNat 2) (Int.mul f.num (Int.ofNat g)) := intMulAssoc _ _ _
      _ = Int.ofNat (2*t) := congrArg (Int.mul (Int.ofNat 2)) fs.2.1
  have ds : z.den*H=d := by
    have ps : k*z.den=1*f.den := (productScale pc (rnat 2) f).2
    calc
      z.den*H = (z.den*k)*g := (GaussianRat.Compare.mulAssoc _ _ _).symm
      _ = (k*z.den)*g := congrArg (·*g) (Nat.mul_comm _ _)
      _ = (1*f.den)*g := congrArg (·*g) ps
      _ = f.den*g := congrArg (·*g) (Nat.one_mul _)
      _ = d := fs.2.2
  have coords := scaleCoords z.num H hH
  have zp : ipos z.num*H=2*t := coords.1.symm.trans (congrArg ipos ns)
  have zn : ineg z.num*H=0 := coords.2.symm.trans (congrArg ineg ns)
  have z0: ineg z.num=0 := by
    cases hz:z.num with
    | ofNat k=>rfl
    | negSucc k=>
      have h : k.succ*H=0 := (congrArg (fun x:Int=>ineg x*H) hz).symm.trans zn
      exact False.elim (Nat.not_lt_zero _ (h ▸ Nat.mul_pos (Nat.succ_pos k) hH))
  have ltIff : rlt z (rnat 1)↔ipos z.num < z.den :=
    (ratLtCross z (rnat 1)).trans (by
      change ipos z.num*1+0*z.den < ineg z.num*1+1*z.den ↔ _
      rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero,z0,Nat.zero_mul,Nat.one_mul,Nat.zero_add])
  refine ltIff.trans ⟨?_,?_⟩
  · intro h
    exact zp ▸ ds ▸ sc _ _ _ h hH
  · intro h
    by_cases e:ipos z.num < z.den
    · exact e
    · have hle : z.den ≤ ipos z.num := Nat.le_of_not_gt e
      have hmul : z.den*H ≤ ipos z.num*H := Nat.mul_le_mul_right H hle
      have contra : d≤2*t := ds ▸ zp ▸ hmul
      exact False.elim (Nat.not_lt_of_ge contra h)
theorem negDecomp (n:Int) (d t:Nat) (hd:0<d) (htd:t<d) (ht0:0<t) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t) :
    Int.neg n=Int.ofNat (d-t)+Int.ofNat d * Int.neg (Int.ediv n (Int.ofNat d)+1) := by
  let q:=Int.ediv n (Int.ofNat d)
  let s:=d-t
  have sum : t+s=d := GaussianRat.Compare.addSub (Nat.le_of_lt htd)
  have sumI : Int.ofNat t+Int.ofNat s=Int.ofNat d := congrArg Int.ofNat sum
  have diff : Int.ofNat s+ -(Int.ofNat d)= -(Int.ofNat t) := by
    rw [←sumI,negAddClean,intAddCommCF (-(Int.ofNat t)) (-(Int.ofNat s))]
    rw [←intAddAssocClean,addNegSelf,zeroAdd]
  calc
    Int.neg n = Int.neg (Int.ofNat t+Int.ofNat d*q) := congrArg Int.neg (ratioDecomp n d t ht)
    _ = -(Int.ofNat t)+ -(Int.ofNat d*q) := negAddClean _ _
    _ = (Int.ofNat s+ -(Int.ofNat d))+ -(Int.ofNat d*q) := congrArg (·+ -(Int.ofNat d*q)) diff.symm
    _ = Int.ofNat s+ (-(Int.ofNat d)+ -(Int.ofNat d*q)) := intAddAssocClean _ _ _
    _ = Int.ofNat s+ (-(Int.ofNat d*q)+ -(Int.ofNat d)) := congrArg (Int.ofNat s+·) (intAddCommCF _ _)
    _ = Int.ofNat s+ -(Int.ofNat d*q+Int.ofNat d) := congrArg (Int.ofNat s+·) (negAddClean _ _).symm
    _ = Int.ofNat s+ -(Int.ofNat d*(q+1)) := by rw [intMulAddClean,intMulOneCF]
    _ = Int.ofNat s+Int.ofNat d* -(q+1) := congrArg (Int.ofNat s+·) (mulNegRight _ _).symm
theorem ceilNext (n:Int) (d t:Nat) (hd:0<d) (htd:t<d) (ht0:0<t) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t) :
    rceil (ratio n d)=Int.ediv n (Int.ofNat d)+1 := by
  have hd0 : (Int.ofNat d:Int)≠0 := fun e=>Nat.not_lt_zero _ ((Int.ofNat.inj e) ▸ hd)
  have hs : d-t<d:=Nat.sub_lt hd ht0
  have hlt : (Int.ofNat (d-t):Int)<(Int.ofNat d) := (GaussianRat.SignedDiv.intNatLt).mpr hs
  have qr := GaussianRat.SignedDiv.quotientRemainderUnique hd0 (negDecomp n d t hd htd ht0 ht) (Int.ofNat_nonneg _) hlt
  exact (ceilDiv pc fc sc n d).trans ((congrArg Int.neg qr.1.symm).trans (Int.neg_neg _))
theorem errorSmall (n:Int) (d t:Nat) (hd:0<d) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t) (h:2*t<d) :
    n-Int.ofNat d*rnd (ratio n d)=Int.ofNat t := by
  have hlt := (threshold n d t hd ht).mpr h
  unfold rnd
  rw [if_pos hlt,floorDiv pc fc sc]
  exact (congrArg (fun x:Int=>x-Int.ofNat d*Int.ediv n (Int.ofNat d)) (ratioDecomp n d t ht)).trans (signedSubSumRightCF _ _)
theorem errorLarge (n:Int) (d t:Nat) (hd:0<d) (htd:t<d) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t) (h:d≤2*t) :
    n-Int.ofNat d*rnd (ratio n d)= -(Int.ofNat (d-t)) := by
  have hlt : ¬ rlt (rmul pc (rnat 2) (rfract ac (ratio n d))) (rnat 1) := fun e=>Nat.not_lt_of_ge h ((threshold n d t hd ht).mp e)
  have ht0 : 0<t := Nat.pos_of_ne_zero (fun e=>by
    have hzero:d≤0 := by rw [e] at h; exact h
    exact Nat.not_lt_of_ge hzero hd)
  unfold rnd
  rw [if_neg hlt,ceilNext n d t hd htd ht0 ht]
  let q:=Int.ediv n (Int.ofNat d)
  have decomp := ratioDecomp n d t ht
  have sum : t+(d-t)=d := GaussianRat.Compare.addSub (Nat.le_of_lt htd)
  have sumI : Int.ofNat t+Int.ofNat (d-t)=Int.ofNat d := congrArg Int.ofNat sum
  calc
    n-Int.ofNat d*(q+1) = (Int.ofNat t+Int.ofNat d*q)-Int.ofNat d*(q+1) := congrArg (fun x:Int=>x-Int.ofNat d*(q+1)) decomp
    _ = (Int.ofNat t+Int.ofNat d*q)-(Int.ofNat d*q+Int.ofNat d) := by rw [intMulAddClean,intMulOneCF]
    _ = (Int.ofNat t+Int.ofNat d*q)+ (-(Int.ofNat d*q)+ -(Int.ofNat d)) := by
      rw [Int.sub_eq_add_neg,negAddClean]
    _ = (Int.ofNat t+ (Int.ofNat d*q+ -(Int.ofNat d*q))) + -(Int.ofNat d) := by
      rw [intAddAssocClean (Int.ofNat t) (Int.ofNat d*q) (-(Int.ofNat d*q)+ -(Int.ofNat d)),←intAddAssocClean (Int.ofNat d*q) (-(Int.ofNat d*q)) (-(Int.ofNat d)),←intAddAssocClean]
    _ = Int.ofNat t+ -(Int.ofNat d) := by rw [addNegSelf,Peanlib.SignedDiv.addZeroCF]
    _ = -(Int.ofNat (d-t)) := by rw [←sumI,negAddClean,←intAddAssocClean,addNegSelf,zeroAdd]
end GaussianRat.RoundBridge
#print axioms GaussianRat.RoundBridge.fractScale
#print axioms GaussianRat.RoundBridge.threshold
#print axioms GaussianRat.RoundBridge.negDecomp
#print axioms GaussianRat.RoundBridge.ceilNext
#print axioms GaussianRat.RoundBridge.errorSmall
#print axioms GaussianRat.RoundBridge.errorLarge
