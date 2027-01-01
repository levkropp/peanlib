import BoundProbe
import BoxProbe
import RatSignedEncoding
import RatFLTAddArithmetic
import GosperProdArithmetic
import RatFLTPowReplay
import RatPowerCrossSupport
import Lean.Util.CollectAxioms
namespace RatApproxExact
open Peanlib.RatCoreBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatAdditionBridge Peanlib.RatPowerSupport Peanlib.SignedEncoding RatFiniteGap RatApproxBound RatApproxBox RatFiniteFilter
set_option maxHeartbeats 2000000
abbrev B (a : Rat) := a.num.natAbs+a.den
def coordCode {m : Nat} (x : BoxCoords m) : Code := ⟨x.1.1.val,x.1.2.val⟩
def coordGap {m : Nat} (a : Rat) (x : BoxCoords m) : Nat :=
  (Int.sub (Int.mul a.num (Int.ofNat x.2.val)) (Int.mul (decode (coordCode x)) (Int.ofNat a.den))).natAbs
def goodCoord {m : Nat} (a : Rat) (x : BoxCoords m) : Prop :=
  Normal (coordCode x) ∧ x.2.val ≠ 0 ∧
    Nat.Coprime ((coordCode x).pos+(coordCode x).neg) x.2.val ∧ coordGap a x*x.2.val < a.den
def coordDec {m : Nat} (a : Rat) (x : BoxCoords m) : Decidable (goodCoord a x) := by
  unfold goodCoord Normal
  letI : Decidable ((coordCode x).pos*(coordCode x).neg=0) := Nat.decEq _ _
  letI : Decidable (x.2.val=0) := Nat.decEq _ _
  letI : Decidable (Nat.Coprime ((coordCode x).pos+(coordCode x).neg) x.2.val) :=
    Nat.decEq (Nat.gcd _ _) 1
  letI : Decidable (coordGap a x*x.2.val<a.den) := Nat.decLt _ _
  infer_instance
def coordRat {m : Nat} {a : Rat} (x : BoxCoords m) (h : goodCoord a x) : Rat :=
  ⟨decode (coordCode x),x.2.val,h.2.1,
    Eq.mpr (congrArg (fun n => Nat.Coprime n x.2.val) (natAbs_correct (coordCode x) h.1)) h.2.2.1⟩
theorem coordRatGood {m : Nat} (ac : AddCert) (pc : ProductCert) (pw : PowCert)
    (a : Rat) (x : BoxCoords m) (h : goodCoord a x) : cleanPred ac pc pw a (coordRat x h) :=
  (cleanGap ac pc pw a (coordRat x h)).mpr h.2.2.2
theorem encodeAbs (q : Rat) : (encode q.num).pos+(encode q.num).neg=q.num.natAbs :=
  (natAbs_correct (encode q.num) (encode_normal q.num)).symm.trans (congrArg Int.natAbs (decode_encode q.num))
def coordsOf (a q : Rat) (h : q.num.natAbs+q.den ≤ B a) : BoxCoords (B a) :=
  let c := encode q.num
  have hb : q.num.natAbs ≤ B a := Nat.le_trans (Nat.le_add_right _ _) h
  have hp : c.pos ≤ B a := Nat.le_trans (Nat.le_add_right c.pos c.neg) ((Nat.le_of_eq (encodeAbs q)).trans hb)
  have hn : c.neg ≤ B a := Nat.le_trans (Nat.le_add_left c.neg c.pos) ((Nat.le_of_eq (encodeAbs q)).trans hb)
  have hd : q.den ≤ B a := Nat.le_trans (Nat.le_add_left q.den q.num.natAbs) h
  ((⟨c.pos,Nat.lt_succ_of_le hp⟩,⟨c.neg,Nat.lt_succ_of_le hn⟩),⟨q.den,Nat.lt_succ_of_le hd⟩)
theorem coordsOfGood (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a q : Rat)
    (h : cleanPred ac pc pw a q) (hb : q.num.natAbs+q.den ≤ B a) : goodCoord a (coordsOf a q hb) := by
  refine ⟨encode_normal q.num,q.den_nz,?_,?_⟩
  · change Nat.Coprime ((encode q.num).pos+(encode q.num).neg) q.den
    rw [encodeAbs]
    exact q.reduced
  · change (Int.sub (Int.mul a.num (Int.ofNat q.den)) (Int.mul (decode (encode q.num)) (Int.ofNat a.den))).natAbs*q.den<a.den
    rw [decode_encode]
    exact (cleanGap ac pc pw a q).mp h
abbrev GoodBox (a : Rat) := { z : Box (B a) // goodCoord a (splitBox z)}
abbrev Native (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a : Rat) :=
  {q : Rat // cleanPred ac pc pw a q}
def rawToCode (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a : Rat)
    (q : Native ac pc pw a) : GoodBox a :=
  let bound := fixedBound ac pc pw a q.val q.property
  let x := coordsOf a q.val bound
  ⟨joinBox x,Eq.mpr (congrArg (goodCoord a) (splitJoinBox x)) (coordsOfGood ac pc pw a q.val q.property bound)⟩
def codeToRaw (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a : Rat)
    (z : GoodBox a) : Native ac pc pw a :=
  ⟨coordRat (splitBox z.val) z.property,coordRatGood ac pc pw a (splitBox z.val) z.property⟩
theorem prodEq {A C : Type*} {x y : A × C} (h1 : x.1=y.1) (h2 : x.2=y.2) : x=y := by
  cases x; cases y; cases h1; cases h2; rfl
theorem subEq {A : Type*} {P : A → Prop} {x y : {a : A // P a}} (h : x.val=y.val) : x=y := by
  cases x; cases y; cases h; rfl
theorem coordsRound (a : Rat) (x : BoxCoords (B a)) (h : goodCoord a x)
    (hb : (coordRat x h).num.natAbs+(coordRat x h).den ≤ B a) :
    coordsOf a (coordRat x h) hb = x := by
  have H : encode (coordRat x h).num = coordCode x := encode_decode (coordCode x) h.1
  exact prodEq (prodEq (finEq (congrArg Code.pos H)) (finEq (congrArg Code.neg H))) (finEq rfl)
theorem leftInv (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a : Rat)
    (q : Native ac pc pw a) :
    codeToRaw ac pc pw a (rawToCode ac pc pw a q)=q := by
  apply subEq
  apply ratFields
  · change decode (coordCode (splitBox (joinBox (coordsOf a q.val (fixedBound ac pc pw a q.val q.property)))))=q.val.num
    rw [splitJoinBox]
    exact decode_encode q.val.num
  · change (splitBox (joinBox (coordsOf a q.val (fixedBound ac pc pw a q.val q.property)))).2.val=q.val.den
    rw [splitJoinBox]
    rfl
theorem rightInv (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a : Rat)
    (z : GoodBox a) :
    rawToCode ac pc pw a (codeToRaw ac pc pw a z)=z := by
  apply subEq
  change joinBox (coordsOf a (coordRat (splitBox z.val) z.property)
    (fixedBound ac pc pw a (coordRat (splitBox z.val) z.property)
      (coordRatGood ac pc pw a (splitBox z.val) z.property)))=z.val
  rw [coordsRound]
  exact joinSplitBox z.val
theorem finiteClean (ac : AddCert) (pc : ProductCert) (pw : PowCert) (a : Rat) : Finite (Native ac pc pw a) := by
  have H : Finite (GoodBox a) := finiteFilter _ (fun z => goodCoord a (splitBox z)) (fun z => coordDec a (splitBox z))
  cases H with
  | @intro k e =>
    refine Finite.intro ⟨fun q => e.toFun (rawToCode ac pc pw a q),
      fun i => codeToRaw ac pc pw a (e.invFun i),?_,?_⟩
    · intro q
      exact (congrArg (codeToRaw ac pc pw a) (e.left_inv (rawToCode ac pc pw a q))).trans (leftInv ac pc pw a q)
    · intro i
      exact (congrArg e.toFun (rightInv ac pc pw a (e.invFun i))).trans (e.right_inv i)
abbrev certAdd : AddCert := RatFLTAddReplay.arithmetic.1
abbrev certProd : ProductCert := GosperProdReplay.arithmetic
abbrev certPow : PowCert := Peanlib.RatPowerCrossSupport.powSide RatFLTPowReplay.exportedNegative
theorem exact : ∀ a : Rat, Finite (Native certAdd certProd certPow a) := finiteClean certAdd certProd certPow
#print axioms coordDec
#print axioms coordRat
#print axioms coordsOf
#print axioms coordsRound
#print axioms leftInv
#print axioms rightInv
#print axioms finiteClean
#print axioms exact
end RatApproxExact

