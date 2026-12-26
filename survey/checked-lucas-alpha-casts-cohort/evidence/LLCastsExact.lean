import LLClosedPower
import LLCastsReplay
namespace Peanlib.LLCastsExact
open LLClosedBase.ScopeListSum
open Peanlib.LLClosedPower Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.ZModInt Peanlib.ZModBridge
private abbrev S : NatSplitCert := Replay_divext_auto_8023228f2c6e6f69.exportedNegative
abbrev R (a b:Code) := Eqv (rawMul a b) (rawAdd (rawMul a b) (rawMul (rawMul (pcode 3) (pcode 0)) (pcode 0)))
abbrev I (a b:Code) := Eqv (pcode 0) (rawAdd (rawMul a (pcode 0)) (rawMul (pcode 0) b))
theorem rawReal (a b:Code) : R a b := by
 let : Decidable (R a b) := Nat.decEq _ _
 apply Decidable.byContradiction;intro bad
 apply LLCastsReplay.exportedNegative
 intro ringLaw _
 exact ringLaw a.pos a.neg b.pos b.neg (fun real _=>bad real)
theorem rawImag (a b:Code) : I a b := by
 let : Decidable (I a b) := Nat.decEq _ _
 apply Decidable.byContradiction;intro bad
 apply LLCastsReplay.exportedNegative
 intro ringLaw _
 exact ringLaw a.pos a.neg b.pos b.neg (fun _ imag=>bad imag)
theorem intReal (a b:Int) : a*b=a*b+(3*0)*0 := by
 have H:=(eqv_iff _ _).mp (rawReal (encode a) (encode b))
 simp only [rawAdd_correct,rawMul_correct,decode_encode,pcodeValue] at H
 exact H
theorem intImag (a b:Int) : (0:Int)=a*0+0*b := by
 have H:=(eqv_iff _ _).mp (rawImag (encode a) (encode b))
 simp only [rawAdd_correct,rawMul_correct,decode_encode,pcodeValue] at H
 exact H
theorem remUnique (n m a b:Nat) (h:RGraphPA n m a) (k:RGraphPA n m b) : a=b := by
 apply Decidable.byContradiction; intro bad
 exact LLCastsReplay.exportedNegative (fun _ rem=>bad (rem n m a b h k))
theorem coeMul : ∀ {q:Nat} (a b:Int),llXIntCast q (Int.mul a b)=llXMul q (llXIntCast q a) (llXIntCast q b) := by
 intro q a b
 apply llXProdEq
 · change zint q (Int.mul a b)=zadd q (zmul q (zint q a) (zint q b)) (zmul q (zmul q (llZCast q 3) (llZZero q)) (llZZero q))
   rw [←castN q 3,←castZero q,←zintMulCF S,←zintMulCF S,←zintMulCF S,←zintAddCF S]
   exact congrArg (zint q) (intReal a b)
 · change llZZero q=zadd q (zmul q (zint q a) (llZZero q)) (zmul q (llZZero q) (zint q b))
   rw [←castZero q,←zintMulCF S,←zintMulCF S,←zintAddCF S]
   exact congrArg (zint q) (intImag a b)
theorem coeNatCast : ∀ {q:Nat} (n:Nat),llXIntCast q (Int.ofNat n)=llXNatCast q n := by
 intro q n
 apply llXProdEq
 · cases q with
   | zero=>rfl
   | succ q =>
     apply llFinExt
     have val : (llZInt (q+1) (Int.ofNat n)).val=n%(q+1) := by
       change ((if 0≤Int.ofNat n then (⟨n%(q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin (q+1)) else ⟨(q+1-n%(q+1))%(q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)).val=_
       have hnon : 0≤Int.ofNat n := Int.natCast_nonneg n
       rw [if_pos hnon]
     have h : RGraphPA n (q+1) (llZInt (q+1) (Int.ofNat n)).val :=
       Eq.mpr (congrArg (RGraphPA n (q+1)) val) (remGraphPA n (q+1))
     exact remUnique n (q+1) _ _ h (remGraphPA n (q+1))
 · rfl
#print axioms rawReal
#print axioms rawImag
#print axioms intReal
#print axioms intImag
#print axioms remUnique
#print axioms coeMul
#print axioms coeNatCast
end Peanlib.LLCastsExact
