import FibDetPolyReplay
import SignedEncoding
import Lean.Util.CollectAxioms
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
namespace Peanlib.FibDetPoly
open Peanlib.SignedEncoding
abbrev A := rawAdd
abbrev M := rawMul
abbrev S (a b : Code) := rawAdd a (rawNeg b)
abbrev N (a:Nat) : Code := ⟨a,0⟩
abbrev L (a b:Code) (c d:Nat) : Code := S (M (A (M a (N c)) (M b (N d))) (N d)) (M (A (M a (N d)) (M b (A (N c) (N d)))) (N c))
abbrev R (b:Code) (c d:Nat) : Code := M b (S (M (N d) (N d)) (M (N c) (A (N c) (N d))))
theorem case0 (a b c d:Nat) : Eqv (L ⟨a,0⟩ ⟨b,0⟩ c d) (R ⟨b,0⟩ c d) := by
  simp only [Eqv,L,R,A,M,S,N,rawMul,rawAdd,rawNeg,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  apply Decidable.byContradiction
  intro no
  exact FibDetPolyPA.Replay.exportedNegative a b c d (fun h _ => no h)
theorem case1 (a b c d:Nat) : Eqv (L ⟨0,a⟩ ⟨b,0⟩ c d) (R ⟨b,0⟩ c d) := by
  simp only [Eqv,L,R,A,M,S,N,rawMul,rawAdd,rawNeg,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  apply Decidable.byContradiction
  intro no
  exact FibDetPolyPA.Replay.exportedNegative a b c d (fun _ r => r (fun h _ => no h))
theorem case2 (a b c d:Nat) : Eqv (L ⟨a,0⟩ ⟨0,b⟩ c d) (R ⟨0,b⟩ c d) := by
  simp only [Eqv,L,R,A,M,S,N,rawMul,rawAdd,rawNeg,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  apply Decidable.byContradiction
  intro no
  exact FibDetPolyPA.Replay.exportedNegative a b c d (fun _ r => r (fun _ s => s (fun h _ => no h)))
theorem case3 (a b c d:Nat) : Eqv (L ⟨0,a⟩ ⟨0,b⟩ c d) (R ⟨0,b⟩ c d) := by
  simp only [Eqv,L,R,A,M,S,N,rawMul,rawAdd,rawNeg,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  apply Decidable.byContradiction
  intro no
  exact FibDetPolyPA.Replay.exportedNegative a b c d (fun _ r => r (fun _ s => s (fun _ h=>no h)))
theorem allCases (a b:Int) (c d:Nat) : Eqv (L (encode a) (encode b) c d) (R (encode b) c d) := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact case0 a b c d
    | negSucc b => exact case2 a (b+1) c d
  | negSucc a =>
    cases b with
    | ofNat b => exact case1 (a+1) b c d
    | negSucc b => exact case3 (a+1) (b+1) c d
theorem evalN (n:Nat) : decode (N n)=Int.ofNat n := Peanis.Analysis.Difference.pos n
theorem poly (a b:Int) (c d:Nat) : (a*Int.ofNat c+b*Int.ofNat d)*Int.ofNat d - (a*Int.ofNat d+b*(Int.ofNat c+Int.ofNat d))*Int.ofNat c = b*(Int.ofNat d*Int.ofNat d-Int.ofNat c*(Int.ofNat c+Int.ofNat d)) := by
  have e:decode (L (encode a) (encode b) c d)=decode (R (encode b) c d):=(eqv_iff _ _).mp (allCases a b c d)
  simp only [L,R,A,M,S,rawAdd_correct,rawMul_correct,rawNeg_correct,decode_encode,evalN] at e
  exact e
end Peanlib.FibDetPoly
#print axioms Peanlib.FibDetPoly.poly
