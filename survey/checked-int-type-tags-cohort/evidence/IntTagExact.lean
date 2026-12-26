import IntTagReplay
import NNRatIntegerSupport
import Mathlib.Algebra.Group.Int.TypeTags
import Lean.Util.CollectAxioms
namespace Peanlib.IntTagExact
open Peanis.Analysis.Difference
def coords : Int→Nat×Nat
 | .ofNat n=>(n,0)
 | .negSucc n=>(0,n+1)
theorem decodeCoords (a:Int) : value (coords a).1 (coords a).2=a := by
 cases a with
 | ofNat n=>exact pos n
 | negSucc n=>exact neg n
theorem signedComm (a b:Int) : Int.mul a b=Int.mul b a := by
 let p:=(coords a).1;let n:=(coords a).2
 let q:=(coords b).1;let m:=(coords b).2
 have e : value (p*q+n*m) (n*q+p*m)=value (q*p+m*n) (m*p+q*n) :=
   (Peanis.Analysis.Difference.eq _ _ _ _).mpr (IntTagReplay.exportedNegative p n q m)
 have l:=Peanis.Analysis.Difference.mul p n q m
 have r:=Peanis.Analysis.Difference.mul q m p n
 have h:= l.symm.trans (e.trans r)
 exact (congrArg (fun z=>Int.mul z b) (decodeCoords a)).symm.trans ((congrArg (Int.mul (value p n)) (decodeCoords b)).symm.trans (h.trans ((congrArg (Int.mul (value q m)) (decodeCoords a)).trans (congrArg (fun z=>Int.mul z a) (decodeCoords b)))))
theorem toAddPow : ∀ (a:Int) (b:Nat),Int.mul (Int.ofNat b) a=Int.mul a (Int.ofNat b) := fun a b=>signedComm (Int.ofNat b) a
theorem toAddZPow : ∀ (a b:Int),Int.mul b a=Int.mul a b := fun a b=>signedComm b a
theorem ofAddMul : ∀ (a b:Int),Int.mul a b=Int.mul b a := signedComm
#print axioms signedComm
#print axioms toAddPow
#print axioms toAddZPow
#print axioms ofAddMul
end Peanlib.IntTagExact
