import JacobiFormalLinks
import JacobiNativeGraphs

namespace Peanlib.JacobiNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev JacobiLaw := ∀ b c d e f m:Nat, GoodGraph e f m→FGraph e f m b→
  ∀ n a x y z:Nat, GoodGraph c d n→FGraph c d n a→JGraph a e f m x→JGraph b c d n y→EGraph a b z→CongPA 3 x (z*y)
theorem checkedJacobi : JacobiLaw := Peanlib.JacobiLinks.exportedNegative
theorem digitThree (x : Nat) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by
  have lt := Nat.mod_lt x (by decide : 0<3)
  cases h:x%3 with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k =>
      cases k with
      | zero => exact Or.inr (Or.inr rfl)
      | succ k => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))) (h ▸ lt))
theorem modProductThree (x y : Nat) : (x*y)%3=((x%3)*(y%3))%3 := by
  have hx : zcast 3 (x%3)=zcast 3 x := castEq.mpr (smallMod (by decide) (Nat.mod_lt x (by decide)))
  have hy : zcast 3 (y%3)=zcast 3 y := castEq.mpr (smallMod (by decide) (Nat.mod_lt y (by decide)))
  apply castEq.mp
  rw [zcastProduct 3 x y (by decide), zcastProduct 3 (x%3) (y%3) (by decide), hx, hy]
theorem decodeMul (x y : Nat) : decode3 (x*y)=Int.mul (decode3 x) (decode3 y) := by
  unfold decode3
  rw [modProductThree]
  rcases digitThree x with e|e|e <;> rcases digitThree y with f|f|f <;> rw [e,f] <;> rfl

theorem decodeEps (a b : Nat) : decode3 (epsCode a b)=Int.pow (-1) (a/2*(b/2)) := by
  unfold epsCode
  by_cases h : (a/2*(b/2))%2=0
  · rw [if_pos h, Peanlib.QRLegendre.negOneEven _ ((evenDvd _).mpr ((Peanlib.Compare.dvdMod _ _).mpr h))]
    rfl
  · rw [if_neg h, Peanlib.QRLegendre.negOneOdd _ (fun ev=>h ((Peanlib.Compare.dvdMod _ _).mp ((evenDvd _).mp ev)))]
    rfl

theorem decodeSign (a p : Nat) (hp : factorPrime p) :
    decode3 (signCode a p)=cleanLegendre p hp (Int.ofNat a) := by
  have pp : 0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
  unfold cleanLegendre signCode
  rw [dif_pos pp, Peanlib.QRLegendre.zintNat]
  by_cases h : a%p=0
  · rw [if_pos h, if_pos (castZero.mpr h)]
    rfl
  · rw [if_neg h, if_neg (fun e=>h (castZero.mp e))]
    letI : Decidable (cleanSquare p (zcast p a)) := squareDecision p pp _
    by_cases s : cleanSquare p (zcast p a)
    · rw [if_pos s,if_pos s]
      rfl
    · rw [if_neg s,if_neg s]
      rfl

theorem residueDecode {x y : Nat} (h : CongPA 3 x y) : decode3 x=decode3 y := by
  unfold decode3
  rw [(nModEqIff _ _ _).mp h]

theorem codedReciprocity (a b : Nat) (ha : OddN a) (hb : OddN b) :
    decode3 (jacobiCode a b)=Int.mul (Int.pow (-1) (a/2*(b/2))) (decode3 (jacobiCode b a)) := by
  apply Decidable.byContradiction
  intro bad
  let la := cleanPrimeFactorsList a
  let lb := cleanPrimeFactorsList b
  have ea : prodNat la=a := factorProduct (oddNonzero ha)
  have eb : prodNat lb=b := factorProduct (oddNonzero hb)
  apply tableExists appendLaw (readNat la) la.length
  intro c hc;apply hc
  intro d ta
  apply tableExists appendLaw (readNat lb) lb.length
  intro e he;apply he
  intro f tb
  have fa : FGraph c d la.length a := ea ▸ listProductFromTable la c d ta
  have fb : FGraph e f lb.length b := eb ▸ listProductFromTable lb e f tb
  have goodA := goodFromTable a c d ha ta
  have goodB := goodFromTable b e f hb tb
  have h := checkedJacobi b c d e f lb.length goodB fb la.length a
    (jacobiCode a b) (jacobiCode b a) (epsCode a b) goodA fa
    (jacobiFromTable a b e f tb) (jacobiFromTable b a c d ta) (epsGraph a b)
  apply bad
  exact (residueDecode h).trans ((decodeMul _ _).trans (congrArg (fun s=>Int.mul s (decode3 (jacobiCode b a))) (decodeEps a b)))

def codedTarget : Prop := ∀ a b:Nat, OddN a→OddN b→
  decode3 (jacobiCode a b)=Int.mul (Int.pow (-1) (a/2*(b/2))) (decode3 (jacobiCode b a))
theorem codedProof : codedTarget := codedReciprocity

end Peanlib.JacobiNative
#print axioms Peanlib.JacobiNative.checkedJacobi
#print axioms Peanlib.JacobiNative.digitThree
#print axioms Peanlib.JacobiNative.modProductThree
#print axioms Peanlib.JacobiNative.decodeMul
#print axioms Peanlib.JacobiNative.decodeEps
#print axioms Peanlib.JacobiNative.decodeSign
#print axioms Peanlib.JacobiNative.residueDecode
#print axioms Peanlib.JacobiNative.codedReciprocity
#print axioms Peanlib.JacobiNative.codedTarget
#print axioms Peanlib.JacobiNative.codedProof
