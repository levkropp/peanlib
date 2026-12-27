import SignedEncoding
import IntSemantic
import GraphHost
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Int
namespace Peanlib.SignedClassHost
open Peanlib.SignedEncoding Peanlib.Compare
theorem addCommCF (a b:Int) : a+b=b+a := by
 let x:=encode a; let y:=encode b
 have e:rawAdd x y=rawAdd y x := by
  exact (congrArg (fun q=>Code.mk q (x.neg+y.neg)) (Nat.add_comm x.pos y.pos)).trans (congrArg (fun q=>Code.mk (y.pos+x.pos) q) (Nat.add_comm x.neg y.neg))
 have h := congrArg decode e
 rw [rawAdd_correct,rawAdd_correct] at h
 exact (show decode x=a from decode_encode a) ▸ (show decode y=b from decode_encode b) ▸ h
theorem mulCommCF (a b:Int) : a*b=b*a := by
 let x:=encode a; let y:=encode b
 have e:rawMul x y=rawMul y x := by
  have hp : x.pos*y.pos+x.neg*y.neg=y.pos*x.pos+y.neg*x.neg :=
    (congrArg (fun q=>q+x.neg*y.neg) (Nat.mul_comm x.pos y.pos)).trans (congrArg (fun q=>y.pos*x.pos+q) (Nat.mul_comm x.neg y.neg))
  have hn : x.neg*y.pos+x.pos*y.neg=y.neg*x.pos+y.pos*x.neg :=
    (Nat.add_comm _ _).trans ((congrArg (fun q=>q+x.neg*y.pos) (Nat.mul_comm x.pos y.neg)).trans (congrArg (fun q=>y.neg*x.pos+q) (Nat.mul_comm x.neg y.pos)))
  exact (congrArg (fun q=>Code.mk q (x.neg*y.pos+x.pos*y.neg)) hp).trans (congrArg (fun q=>Code.mk (y.pos*x.pos+y.neg*x.neg) q) hn)
 have h := congrArg decode e
 rw [rawMul_correct,rawMul_correct] at h
 exact (show decode x=a from decode_encode a) ▸ (show decode y=b from decode_encode b) ▸ h
theorem sLeIff (x y:Code) : nle (x.pos+y.neg) (x.neg+y.pos) ↔ decode x≤decode y := (nleIff _ _).trans (le_iff _ _)
#print axioms addCommCF
#print axioms mulCommCF
#print axioms sLeIff
end Peanlib.SignedClassHost
