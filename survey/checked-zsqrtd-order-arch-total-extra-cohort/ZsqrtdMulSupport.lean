import SignedEncoding
import GraphHost
import Mathlib.NumberTheory.Zsqrtd.Basic
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdMulSupport
open Peanlib.SignedEncoding Peanlib.Compare
abbrev S (a c b d:Nat) := c*a*a≤d*b*b
abbrev SG (a c b d:Nat) := nle (c*a*a) (d*b*b)
abbrev NG (c d:Nat) (a b:Code) := nPair (a.neg≠0→b.neg=0) (nPair (a.neg≠0→SG a.neg d b.pos c) (b.neg≠0→SG b.neg c a.pos d))
abbrev NP (c d:Nat) (a b:Code) := (a.neg≠0→b.neg=0)∧(a.neg≠0→S a.neg d b.pos c)∧(b.neg≠0→S b.neg c a.pos d)
abbrev pc (a:Nat):Code := ⟨a,0⟩
theorem graphParts (c d:Nat) (a b:Code) : NG c d a b↔NP c d a b :=
  nAndIff Iff.rfl (nAndIff (imp_congr Iff.rfl (nleIff _ _)) (imp_congr Iff.rfl (nleIff _ _)))
theorem rawParts (c d:Nat) (a b:Int) : NP c d (encode a) (encode b) ↔ Zsqrtd.Nonnegg c d a b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      exact ⟨fun _=>True.intro,fun _=>⟨fun h=>False.elim (h rfl),fun h=>False.elim (h rfl),fun h=>False.elim (h rfl)⟩⟩
    | negSucc b =>
      exact ⟨fun h=>h.2.2 (fun h=>Nat.noConfusion h),fun h=>⟨fun h=>False.elim (h rfl),fun h=>False.elim (h rfl),fun _=>h⟩⟩
  | negSucc a =>
    cases b with
    | ofNat b =>
      exact ⟨fun h=>h.2.1 (fun h=>Nat.noConfusion h),fun h=>⟨fun _=>rfl,fun _=>h,fun h=>False.elim (h rfl)⟩⟩
    | negSucc b =>
      exact ⟨fun h=>Nat.noConfusion (h.1 (fun h=>Nat.noConfusion h)),fun h=>False.elim h⟩
theorem graphIff (c d:Nat) (a b:Int) : NG c d (encode a) (encode b)↔Zsqrtd.Nonnegg c d a b :=
  (graphParts c d _ _).trans (rawParts c d a b)
theorem ext {d:Int} {x y:Zsqrtd d} (hr:x.re=y.re) (hi:x.im=y.im) : x=y := by
  cases x
  cases y
  exact congrArg₂ Zsqrtd.mk hr hi
abbrev qRe {d:Int} (x:Zsqrtd d) := encode x.re
abbrev qIm {d:Int} (x:Zsqrtd d) := encode x.im
abbrev qReRaw (d:Code) (a b c e:Code) := rawAdd (rawMul a c) (rawMul (rawMul d b) e)
abbrev qImRaw (a b c e:Code) := rawAdd (rawMul a e) (rawMul b c)
theorem reMulGraph {d:Int} (a b:Zsqrtd d) : Eqv (qReRaw (encode d) (qRe a) (qIm a) (qRe b) (qIm b)) (qRe (a*b)) := by
  apply (eqv_iff _ _).mpr
  rw [rawAdd_correct,rawMul_correct,rawMul_correct,rawMul_correct,decode_encode,decode_encode,decode_encode,decode_encode,decode_encode,decode_encode]
  rfl
theorem imMulGraph {d:Int} (a b:Zsqrtd d) : Eqv (qImRaw (qRe a) (qIm a) (qRe b) (qIm b)) (qIm (a*b)) := by
  apply (eqv_iff _ _).mpr
  rw [rawAdd_correct,rawMul_correct,rawMul_correct,decode_encode,decode_encode,decode_encode,decode_encode,decode_encode]
  rfl
end Peanlib.ZsqrtdMulSupport
#print axioms Peanlib.ZsqrtdMulSupport.graphIff
#print axioms Peanlib.ZsqrtdMulSupport.ext
#print axioms Peanlib.ZsqrtdMulSupport.reMulGraph
#print axioms Peanlib.ZsqrtdMulSupport.imMulGraph
