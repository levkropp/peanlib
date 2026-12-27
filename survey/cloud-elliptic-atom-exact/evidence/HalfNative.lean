import HalfReplay
import SignedEncoding
import GraphHost
import QuadIntMulPA
namespace Peanlib.EDSAtomIndex
open Peanlib.SignedEncoding Peanlib.Compare
open Peanlib.QuadClassRing
set_option maxHeartbeats 0
abbrev HalfDoubleLaw := ∀ n:Nat,nQuot (2*n) 2 n
abbrev HalfSwapLaw := ∀ p n u v up vn:Nat,nQuot p 2 u→nQuot n 2 v→nQuot n 2 up→nQuot p 2 vn→nPair (up=v) (vn=u)
abbrev HalfCert := nPair HalfDoubleLaw HalfSwapLaw
theorem checkedHalf : HalfCert := HalfReplay.exportedNegative
theorem halfLft {P Q:Prop}[Stable P](h:nPair P Q):P:=Stable.take (fun no=>h (fun p _=>no p))
theorem halfRgt {P Q:Prop}[Stable Q](h:nPair P Q):Q:=Stable.take (fun no=>h (fun _ q=>no q))
theorem stableDouble : Stable HalfDoubleLaw := ⟨fun h n => (ndivIff _ _ _).mpr (Decidable.byContradiction (fun no => h (fun z => no ((ndivIff _ _ _).mp (z n)))))⟩
theorem halfDoubleNat (n:Nat):(2*n)/2=n := ((ndivIff _ _ _).mp ((@halfLft HalfDoubleLaw HalfSwapLaw stableDouble checkedHalf) n)).symm
theorem halfEncodeNeg (a:Int):encode (Int.neg a)=rawNeg (encode a) := by
 cases a with
 | ofNat n => cases n <;> rfl
 | negSucc n => rfl
theorem halfDecode (a:Int):decode ⟨(encode a).pos/2,(encode a).neg/2⟩=Int.tdiv a 2 := by
 cases a with
 | ofNat n => change decode ⟨n/2,0/2⟩=Int.ofNat (n/2); exact Peanis.Analysis.Difference.pos _
 | negSucc n => change decode ⟨0/2,(n+1)/2⟩=Int.neg (Int.ofNat ((n+1)/2)); exact Peanis.Analysis.Difference.negative _
theorem halfNeg (a:Int):Int.tdiv (Int.neg a) 2=Int.neg (Int.tdiv a 2) := by
 let C:=encode a
 let D:=encode (Int.neg a)
 have hd:D=rawNeg C:=halfEncodeNeg a
 have h1:nQuot C.pos 2 (C.pos/2):=(ndivIff _ _ _).mpr rfl
 have h2:nQuot C.neg 2 (C.neg/2):=(ndivIff _ _ _).mpr rfl
 have h3:nQuot C.neg 2 (D.pos/2):=by rw [hd]; exact h2
 have h4:nQuot C.pos 2 (D.neg/2):=by rw [hd]; exact h1
 have H:=halfRgt checkedHalf C.pos C.neg (C.pos/2) (C.neg/2) (D.pos/2) (D.neg/2) h1 h2 h3 h4
 have h: (D.pos/2=C.neg/2) ∧ (D.neg/2=C.pos/2) := (nAndIff Iff.rfl Iff.rfl).mp H
 calc
  Int.tdiv (Int.neg a) 2 = decode ⟨D.pos/2,D.neg/2⟩ := (halfDecode _).symm
  _ = decode (rawNeg ⟨C.pos/2,C.neg/2⟩) := congrArg decode (congrArg₂ Code.mk h.1 h.2)
  _ = Int.neg (decode ⟨C.pos/2,C.neg/2⟩) := rawNeg_correct _
  _ = Int.neg (Int.tdiv a 2) := congrArg Int.neg (halfDecode _)
theorem halfDouble (a:Int):Int.tdiv (Int.mul 2 a) 2=a := by
 cases a with
 | ofNat n => exact congrArg Int.ofNat (halfDoubleNat n)
 | negSucc n =>
   change Int.tdiv (Int.mul 2 (Int.neg (Int.ofNat (n+1)))) 2=Int.neg (Int.ofNat (n+1))
   rw [q_int_mul_neg,halfNeg]
   exact congrArg Int.neg (congrArg Int.ofNat (halfDoubleNat (n+1)))
#print axioms checkedHalf
#print axioms halfDoubleNat
#print axioms halfDecode
#print axioms halfNeg
#print axioms halfDouble
end Peanlib.EDSAtomIndex
