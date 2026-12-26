import Arithmetic
import QuadPort_prop
namespace Peanlib.PellGeneralSupport
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev mag (c : Code) : Nat := c.pos+c.neg
abbrev sq (n : Nat) : Nat := n*n
abbrev N (d x y : Code) : Prop := sq (mag x) + d.neg * sq (mag y) = 1 + d.pos * sq (mag y)
theorem intSq (z : Int) : Int.pow z 2=z*z := by
  cases z with
  | ofNat n =>
    change Int.ofNat ((1*n)*n)=Int.ofNat (n*n)
    rw [Nat.one_mul]
  | negSucc n =>
    change Int.ofNat ((1*(n+1))*(n+1))=Int.ofNat ((n+1)*(n+1))
    rw [Nat.one_mul]
theorem propertyRaw {d : Int} (a : Sol d) : sx a*sx a-d*(sy a*sy a)=1 := by
  have h := Peanlib.CheckedQuadPort.prop a
  rw [intSq (sx a),intSq (sy a)] at h
  exact h
theorem norm {d : Int} (a : Sol d) : N (encode d) (encode (sx a)) (encode (sy a)) := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have v : decode (rawAdd (rawMul X X) (rawNeg (rawMul D (rawMul Y Y)))) =
      sx a*sx a-d*(sy a*sy a) :=
    add_correct _ _ (mul_correct _ _ (decode_encode _) (decode_encode _))
      (neg_correct _ (mul_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _))))
  have h : Eqv (rawAdd (rawMul X X) (rawNeg (rawMul D (rawMul Y Y)))) (natCode 1) :=
    (eqBridge _ _ v (natCode_correct 1)).mpr (propertyRaw a)
  exact Replay.arithmetic.1 D.pos D.neg X.pos X.neg Y.pos Y.neg (encode_normal _) (encode_normal _) h
theorem magZero (z : Int) (h : mag (encode z)=0) : z=0 := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat h
  | negSucc n =>
    change 0+(n+1)=0 at h
    rw [Nat.zero_add] at h
    exact False.elim (Nat.noConfusion h)
theorem magOne (z : Int) (h : mag (encode z)=1) : z=1 ∨ z = -1 := by
  cases z with
  | ofNat n => exact Or.inl (congrArg Int.ofNat h)
  | negSucc n =>
    change 0+(n+1)=1 at h
    rw [Nat.zero_add] at h
    have hn : n=0 := Nat.succ.inj h
    exact Or.inr (congrArg Int.negSucc hn)
theorem sqCoord (z : Int) : z*z=Int.ofNat (sq (mag (encode z))) := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    change Int.ofNat ((n+1)*(n+1))=Int.ofNat ((0+(n+1))*(0+(n+1)))
    rw [Nat.zero_add]
theorem posCode (z : Int) : 0<z ↔ (encode z).neg < (encode z).pos := by
  have h := rawLtIff (natCode 0) (encode z)
  rw [natCode_correct,decode_encode] at h
  change (0+(encode z).neg < 0+(encode z).pos) ↔ 0<z at h
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h.symm
theorem negCode (z : Int) : z<0 ↔ (encode z).pos < (encode z).neg := by
  have h := rawLtIff (encode z) (natCode 0)
  rw [natCode_correct,decode_encode] at h
  change ((encode z).pos+0 < (encode z).neg+0) ↔ z<0 at h
  exact h.symm
theorem nonnegCode (z : Int) : 0≤z ↔ (encode z).neg ≤ (encode z).pos := by
  have h := le_iff (natCode 0) (encode z)
  rw [natCode_correct,decode_encode] at h
  change (0+(encode z).neg ≤ 0+(encode z).pos) ↔ 0≤z at h
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h.symm
theorem gtOneCode (z : Int) : 1<z ↔ 1+(encode z).neg < (encode z).pos := by
  have h := rawLtIff (natCode 1) (encode z)
  rw [natCode_correct,decode_encode] at h
  change (1+(encode z).neg < 0+(encode z).pos) ↔ 1<z at h
  rw [Nat.zero_add] at h
  exact h.symm

def solOne (d : Int) : Sol d := ⟨qone d, by cases d <;> exact ⟨rfl,rfl⟩⟩
def solNegOne (d : Int) : Sol d := ⟨qneg (qone d), by cases d <;> exact ⟨rfl,rfl⟩⟩
theorem solExt {d : Int} {a b : Sol d} (hx : sx a=sx b) (hy : sy a=sy b) : a=b := by
  apply Subtype.ext
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      cases a with
      | mk x y =>
        cases b with
        | mk u v =>
          change x=u at hx
          change y=v at hy
          cases hx
          cases hy
          rfl
theorem negativeZero {d : Int} (hd : d<0) (a : Sol d) : sx a=0 ∨ sy a=0 := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have h := Replay.arithmetic.2.1 D.pos D.neg X.pos X.neg Y.pos Y.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (norm a) ((negCode d).mp hd)
  by_cases hx : mag X=0
  · exact Or.inl (magZero (sx a) hx)
  · exact Or.inr (magZero (sy a) (h hx))
theorem xNonzero {d : Int} (hd : 0≤d) (a : Sol d) : sx a≠0 := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have h := Replay.arithmetic.2.2.1 D.pos D.neg X.pos X.neg Y.pos Y.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (norm a) ((nonnegCode d).mp hd)
  intro e
  exact h (congrArg (fun z : Int => mag (encode z)) e)
theorem yNonzero {d : Int} {a : Sol d} (hx : 1<sx a) : sy a≠0 := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have h := Replay.arithmetic.2.2.2.1 D.pos D.neg X.pos X.neg Y.pos Y.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (norm a) ((gtOneCode (sx a)).mp hx)
  intro e
  exact h (congrArg (fun z : Int => mag (encode z)) e)
theorem dPositive {d : Int} {a : Sol d} (hx : 1<sx a) : 0<d := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have h := Replay.arithmetic.2.2.2.2.1 D.pos D.neg X.pos X.neg Y.pos Y.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (norm a) ((gtOneCode (sx a)).mp hx)
  exact (posCode d).mpr h
theorem dNonsquare {d : Int} {a : Sol d} (hx : 1<sx a) : ¬∃ b : Int, d=b*b := by
  intro ⟨b,e⟩
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have h := Replay.arithmetic.2.2.2.2.2.1 D.pos D.neg X.pos X.neg Y.pos Y.neg (mag (encode b))
    (encode_normal _) (encode_normal _) (encode_normal _) (norm a) ((gtOneCode (sx a)).mp hx)
  have eqp : D.pos=sq (mag (encode b)) :=
    congrArg (fun z : Int => (encode z).pos) (e.trans (sqCoord b))
  exact h eqp
theorem xOneYZero {d : Int} (hd : d≠0) {a : Sol d} (hx : sx a=1) : sy a=0 := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have hdmag : mag D≠0 := fun h => hd (magZero d h)
  have hxmag : mag X=1 := congrArg (fun z : Int => mag (encode z)) hx
  have h := Replay.arithmetic.2.2.2.2.2.2.1 D.pos D.neg X.pos X.neg Y.pos Y.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (norm a) hdmag hxmag
  exact magZero (sy a) h
theorem yZeroXOne {d : Int} {a : Sol d} (hy : sy a=0) : sx a=1 ∨ sx a = -1 := by
  let D := encode d
  let X := encode (sx a)
  let Y := encode (sy a)
  have hymag : mag Y=0 := congrArg (fun z : Int => mag (encode z)) hy
  have h := Replay.arithmetic.2.2.2.2.2.2.2 D.pos D.neg X.pos X.neg Y.pos Y.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (norm a) hymag
  exact magOne (sx a) h
end Peanlib.PellGeneralSupport
#print axioms Peanlib.PellGeneralSupport.propertyRaw
#print axioms Peanlib.PellGeneralSupport.norm
#print axioms Peanlib.PellGeneralSupport.solOne
#print axioms Peanlib.PellGeneralSupport.solNegOne
#print axioms Peanlib.PellGeneralSupport.negativeZero
#print axioms Peanlib.PellGeneralSupport.xNonzero
#print axioms Peanlib.PellGeneralSupport.yNonzero
#print axioms Peanlib.PellGeneralSupport.dPositive
#print axioms Peanlib.PellGeneralSupport.dNonsquare
#print axioms Peanlib.PellGeneralSupport.xOneYZero
#print axioms Peanlib.PellGeneralSupport.yZeroXOne
