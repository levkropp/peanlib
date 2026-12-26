import NormOrder
namespace Peanlib.PadicNormAdd
open Peanlib.Compare Peanlib.RatValuation Peanlib.PadicNormExact Peanlib.PadicNormProduct
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev add := NormAddPA.RatValuation.radd NormAddPA.RatValuation.addCert
abbrev maxR (a b:Rat) : Rat := if rle a b then b else a

theorem normPos {p:Nat} (hp:Peanlib.PadicNormExact.Prime p) (q:Rat) : Pos (norm p q) := by
  unfold norm
  split
  · rfl
  · exact zpowPos p (Nat.lt_trans (Nat.zero_lt_succ 0) (primeLower p hp)) _

theorem posRefl {a:Rat} (ha:Pos a):rle a a := (posLe ha ha).mpr (Nat.le_refl _)
theorem posTotal {a b:Rat} (ha:Pos a) (hb:Pos b):rle a b ∨ rle b a := by
  cases Nat.le_total (a.num.natAbs*b.den) (b.num.natAbs*a.den) with
  | inl h=>exact Or.inl ((posLe ha hb).mpr h)
  | inr h=>exact Or.inr ((posLe hb ha).mpr h)
theorem posAnti {a b:Rat} (ha:Pos a) (hb:Pos b) (h:rle a b) (g:rle b a) : a=b :=
  ratEqPosCross ha hb (Nat.le_antisymm ((posLe ha hb).mp h) ((posLe hb ha).mp g))
theorem posTrans {a b c:Rat} (ha:Pos a) (hb:Pos b) (hc:Pos c) (h:rle a b) (g:rle b c) : rle a c := by
  apply (posLe ha hc).mpr
  apply mulLeCancelCF (Nat.pos_of_ne_zero b.den_nz)
  have h1: a.num.natAbs*b.den≤b.num.natAbs*a.den := (posLe ha hb).mp h
  have h2: b.num.natAbs*c.den≤c.num.natAbs*b.den := (posLe hb hc).mp g
  calc
    b.den*(a.num.natAbs*c.den) = c.den*(a.num.natAbs*b.den) := (Nat.mul_comm _ _).trans ((rotateMul _ _ _).trans (Nat.mul_comm _ _))
    _ ≤ c.den*(b.num.natAbs*a.den) := mulLeCF _ h1
    _ = a.den*(b.num.natAbs*c.den) := (Nat.mul_comm _ _).trans ((rotateMul _ _ _).trans (Nat.mul_comm _ _))
    _ ≤ a.den*(c.num.natAbs*b.den) := mulLeCF _ h2
    _ = b.den*(c.num.natAbs*a.den) := (Nat.mul_comm _ _).trans ((rotateMul _ _ _).trans (Nat.mul_comm _ _))

theorem maxPos {a b:Rat} (ha:Pos a) (hb:Pos b):Pos (maxR a b) := by
  unfold maxR;split <;> assumption

theorem maxLeft {a b:Rat} (ha:Pos a) (_hb:Pos b):rle a (maxR a b) := by
  unfold maxR;split
  · assumption
  · exact posRefl ha

theorem maxRight {a b:Rat} (ha:Pos a) (hb:Pos b):rle b (maxR a b) := by
  unfold maxR;split
  · exact posRefl hb
  · rename_i hn
    cases posTotal ha hb with
    | inl h=>exact False.elim (hn h)
    | inr h=>exact h

theorem maxComm {a b:Rat} (ha:Pos a) (hb:Pos b):maxR a b=maxR b a := by
  unfold maxR
  by_cases h:rle a b
  · rw [if_pos h]
    by_cases g:rle b a
    · rw [if_pos g];exact (posAnti ha hb h g).symm
    · rw [if_neg g]
  · rw [if_neg h]
    cases posTotal ha hb with
    | inl t=>exact False.elim (h t)
    | inr t=>rw [if_pos t]
theorem normReverse {p:Nat} (hp:Peanlib.PadicNormExact.Prime p) {q r:Rat} (hq:q≠rzero) (hr:r≠rzero) (h:R p q≤R p r):rle (norm p r) (norm p q) := by
  unfold norm;rw [if_neg hr,if_neg hq]
  exact zpowMono p (Nat.lt_trans (Nat.zero_lt_succ 0) (primeLower p hp)) _ _ (negLeCF h)

theorem valSame (p:Nat) (q:Rat):R p q=NormAddPA.RatValuation.R p q := by with_unfolding_all rfl

theorem exactAux : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] {q r:Rat},R p q≤R p r → rle (norm p (add q r)) (maxR (norm p q) (norm p r)) := by
  intro p hp q r h
  have hqP:=normPos hp.out q
  have hrP:=normPos hp.out r
  have hmaxP:=maxPos hqP hrP
  by_cases hq:q=rzero
  · subst q
    rw [show add rzero r=r from NormAddPA.RatValuation.raddZeroLeft r]
    exact maxRight hqP hrP
  by_cases hr:r=rzero
  · subst r
    rw [show add q rzero=q from NormAddPA.RatValuation.raddZeroRight q]
    exact maxLeft hqP hrP
  by_cases hz:add q r=rzero
  · rw [hz,zeroNorm]
    exact posTrans (rfl:Pos rzero) hqP hmaxP (exactNonneg q) (maxLeft hqP hrP)
  · have hnew: NormAddPA.RatValuation.R p q ≤ NormAddPA.RatValuation.R p r := by rw [←valSame,←valSame];exact h
    have hval:R p q≤R p (add q r) := by rw [valSame,valSame];exact @NormAddPA.RatValuation.addLEExact p hp q r hz hnew
    exact posTrans (normPos hp.out _) hqP hmaxP (normReverse hp.out hq hz hval) (maxLeft hqP hrP)

theorem exactNonarch : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] {q r:Rat},rle (norm p (add q r)) (maxR (norm p q) (norm p r)) := by
  intro p hp q r
  cases NormAddPA.RatValuation.signedLeTotal (R p q) (R p r) with
  | inl h=>exact exactAux h
  | inr h=>
    rw [show add q r=add r q from NormAddPA.RatValuation.addCommRep q r,maxComm (normPos hp.out q) (normPos hp.out r)]
    exact exactAux h

theorem exactSub : ∀ {p:Nat} [_hp:Fact (Peanlib.PadicNormExact.Prime p)] {q r:Rat},rle (norm p (add q (rneg r))) (maxR (norm p q) (norm p r)) := by
  intro p hp q r
  have h:=@exactNonarch p hp q (rneg r)
  rw [exactNeg] at h
  exact h
#print axioms normPos
#print axioms posTrans
#print axioms maxComm
#print axioms normReverse
#print axioms exactAux
#print axioms exactNonarch
#print axioms exactSub
end Peanlib.PadicNormAdd




