import GaussianEuclidIsoGaussianEuclidFormal
import GaussianEuclidCoordinate
import GaussianRoundArithmetic
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianEuclidExact
open Peanlib.GaussianNorm Peanlib.GaussianNormMul Peanlib.GaussianEuclidCoordinate Peanlib.Compare Peanlib.SignedEncoding Peanlib.IntXgcd Peanlib.ZModInt
open GaussianRat.RoundBridge
abbrev RR (d t p q:Nat) : Prop :=
  nPair (nle (2*t+1) d → nPair (p=t) (q=0)) (nle d (2*t) → nPair (p=0) (t+q=d))
theorem negEncodeNat (n:Nat) : encode (-Int.ofNat n)=⟨0,n⟩ := by cases n <;> rfl
theorem negEncode (n:Int) : encode (-n)=rawNeg (encode n) := by
  cases n with
  | ofNat n=>exact negEncodeNat n
  | negSucc n=>rfl
theorem roundGraph (n:Int) (d t:Nat) (z:Int) (hd:0<d) (htd:t<d) (ht:Int.emod n (Int.ofNat d)=Int.ofNat t)
    (he:z=n-Int.ofNat d*rnd (ratio n d)) : RR d t (encode z).pos (encode z).neg := by
  intro k
  apply k
  · intro h
    have e : z=Int.ofNat t := he.trans (errorSmall n d t hd ht ((nltIff _ _).mp h))
    intro k
    exact k (congrArg (fun z:Int=>(encode z).pos) e) (congrArg (fun z:Int=>(encode z).neg) e)
  · intro h
    have e : z=-(Int.ofNat (d-t)) := he.trans (errorLarge n d t hd htd ht ((nleIff _ _).mp h))
    have enc : encode z=⟨0,d-t⟩ := (congrArg encode e).trans (negEncodeNat _)
    intro k
    exact k (congrArg Code.pos enc) ((congrArg (t+·) (congrArg Code.neg enc)).trans (GaussianRat.Compare.addSub (Nat.le_of_lt htd)))
theorem normOfCode (x:G) : x.norm=Int.ofNat (normCode x) :=
  (normOfNat x).trans (congrArg Int.ofNat (((normCodeEq x).trans (normMagnitude x)).symm))
theorem reStarCode (x:G) : reC (star x)=reC x := rfl
theorem imStarCode (x:G) : imC (star x)=rawNeg (imC x) := negEncode x.im
theorem reErrGraph (r y:G) : Eqv
    (rawAdd (rawMul (reC r) (reC y)) (rawNeg (rawMul (imC r) (rawNeg (imC y)))))
    (reC (r*star y)) := by
  have h:=reMulGraph r (star y)
  change Eqv (rawAdd (rawMul (reC r) (reC (star y))) (rawNeg (rawMul (imC r) (imC (star y))))) _ at h
  rw [reStarCode,imStarCode] at h
  exact h
theorem imErrGraph (r y:G) : Eqv
    (rawAdd (rawMul (reC r) (rawNeg (imC y))) (rawMul (imC r) (reC y)))
    (imC (r*star y)) := by
  have h:=imMulGraph r (star y)
  change Eqv (rawAdd (rawMul (reC r) (imC (star y))) (rawMul (imC r) (reC (star y)))) _ at h
  rw [reStarCode,imStarCode] at h
  exact h
theorem reDivRatio (x y:G) : (gdiv x y).re=rnd (ratio (x*star y).re (normCode y)) := by
  unfold gdiv ratio
  rw [normOfCode y]
  rfl
theorem imDivRatio (x y:G) : (gdiv x y).im=rnd (ratio (x*star y).im (normCode y)) := by
  unfold gdiv ratio
  rw [normOfCode y]
  rfl
theorem reError (x y:G) : (gmod x y*star y).re=(x*star y).re - Int.ofNat (normCode y)*rnd (ratio (x*star y).re (normCode y)) := by
  have e : gmod x y = Peanlib.GaussianEuclidCoordinate.gsub x (y*gdiv x y) := rfl
  rw [e,reRemainderProduct,normOfCode,reDivRatio]
theorem imError (x y:G) : (gmod x y*star y).im=(x*star y).im - Int.ofNat (normCode y)*rnd (ratio (x*star y).im (normCode y)) := by
  have e : gmod x y = Peanlib.GaussianEuclidCoordinate.gsub x (y*gdiv x y) := rfl
  rw [e,imRemainderProduct,normOfCode,imDivRatio]
theorem codeBound (x y:G) (hy:y≠0) : normCode (gmod x y)<normCode y := by
  let R:=gmod x y
  let E:=R*star y
  let U:=x*star y
  let den:=normCode y
  have hd:0<den := normCodePositive y hy
  obtain ⟨t1,ht1,ht1d,_⟩ := GaussianRat.SignedCongr.remRep U.re (Int.ofNat den) hd
  obtain ⟨t2,ht2,ht2d,_⟩ := GaussianRat.SignedCongr.remRep U.im (Int.ofNat den) hd
  have r1 : RR den t1 (reC E).pos (reC E).neg := roundGraph U.re den t1 E.re hd ht1d ht1 (reError x y)
  have r2 : RR den t2 (imC E).pos (imC E).neg := roundGraph U.im den t2 E.im hd ht2d ht2 (imError x y)
  have yn : (imC y).neg*(imC y).pos=0 := (Nat.mul_comm _ _).trans (encode_normal y.im)
  apply (nltIff _ _).mp
  exact Peanlib.GaussianEuclidIsoGaussianEuclidFormal.exportedNegative
    (reC R).pos (reC R).neg (imC R).pos (imC R).neg
    (reC y).pos (reC y).neg (imC y).pos (imC y).neg
    (reC E).pos (reC E).neg (imC E).pos (imC E).neg t1 t2
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _)
    ((nltIff 0 _).mpr hd) (reErrGraph R y) (imErrGraph R y)
    ((nltIff _ _).mpr ht1d) ((nltIff _ _).mpr ht2d) r1 r2
theorem natAbsModLt (x:G) {y:G} (hy:y≠0) : (gmod x y).norm.natAbs<y.norm.natAbs :=
  (normCodeEq (gmod x y)) ▸ (normCodeEq y) ▸ codeBound x y hy
theorem normModLt (x:G) {y:G} (hy:y≠0) : (gmod x y).norm<y.norm := by
  rw [normOfCode (gmod x y),normOfCode y]
  exact (GaussianRat.SignedDiv.intNatLt).mpr (codeBound x y hy)
end Peanlib.GaussianEuclidExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`GaussianInt.norm_mod_lt,`Peanlib.GaussianEuclidExact.normModLt),(`GaussianInt.natAbs_norm_mod_lt,`Peanlib.GaussianEuclidExact.natAbsModLt)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
#print axioms Peanlib.GaussianEuclidExact.roundGraph
#print axioms Peanlib.GaussianEuclidExact.reError
#print axioms Peanlib.GaussianEuclidExact.imError
#print axioms Peanlib.GaussianEuclidExact.codeBound
