import BinaryCleanLand
import Mathlib.Data.Num.ZNum
namespace Peanlib.CheckedBinaryCompare
open Peanlib.ScopeListSum
def cleanHasNotBit (m n:Nat) : Prop := cleanLand 1 (Nat.shiftRight m n) ≠ 1
theorem notBit11 : cleanHasNotBit 1 1 := by intro h; change 0=1 at h; exact Nat.noConfusion h
theorem notBit12 : cleanHasNotBit 1 2 := by intro h; change 0=1 at h; exact Nat.noConfusion h
theorem notBit60 : cleanHasNotBit 6 0 := by intro h; change 0=1 at h; exact Nat.noConfusion h
noncomputable def pSparse {motive : PosNum→Sort u} (x:PosNum) (one:motive .one) :
 ((h:cleanHasNotBit 1 (PosNum.ctorIdx x))→motive x)→motive x :=
 PosNum.rec (motive := fun t=>((h:cleanHasNotBit 1 (PosNum.ctorIdx t))→motive t)→motive t)
   (fun _=>one) (fun a _ e=>e notBit11) (fun a _ e=>e notBit12) x
noncomputable def nSparse {motive:Num→Sort u} (x:Num) (zero:motive .zero) :
 ((h:cleanHasNotBit 1 (Num.ctorIdx x))→motive x)→motive x :=
 Num.rec (motive := fun t=>((h:cleanHasNotBit 1 (Num.ctorIdx t))→motive t)→motive t)
   (fun _=>zero) (fun a e=>e notBit11) x
noncomputable def zSparse {motive:ZNum→Sort u} (x:ZNum) (pos:∀ a,motive (.pos a)) (neg:∀ a,motive (.neg a)) :
 ((h:cleanHasNotBit 6 (ZNum.ctorIdx x))→motive x)→motive x :=
 ZNum.rec (motive := fun t=>((h:cleanHasNotBit 6 (ZNum.ctorIdx t))→motive t)→motive t)
   (fun e=>e notBit60) (fun a _=>pos a) (fun a _=>neg a) x
abbrev PB (x:PosNum) := @PosNum.below.{1} (fun _=>PosNum→Ordering) x
noncomputable def pStep (x:PosNum) (f:PB x) (y:PosNum) : Ordering :=
 (PosNum.casesOn (motive := fun x=>PB x→Ordering) x
   (pSparse (motive:=fun _=>PB .one→Ordering) y (fun _=>Ordering.eq) (fun _ _=>Ordering.lt))
   (fun a=>PosNum.casesOn (motive:=fun _=>PB (.bit1 a)→Ordering) y
     (fun _=>Ordering.gt) (fun b h=>h.1 b) (fun b h=>Ordering.casesOn (h.1 b) .lt .gt .gt))
   (fun a=>PosNum.casesOn (motive:=fun _=>PB (.bit0 a)→Ordering) y
     (fun _=>Ordering.gt) (fun b h=>Ordering.casesOn (h.1 b) .lt .lt .gt) (fun b h=>h.1 b))) f
noncomputable def pCmpClean (x y:PosNum) : Ordering :=
 @PosNum.brecOn.{1} (fun _=>PosNum→Ordering) x pStep y
noncomputable def nCmpClean (x y:Num) : Ordering :=
 Num.casesOn (motive:=fun _=>Ordering) x (nSparse (motive:=fun _=>Ordering) y Ordering.eq (fun _=>Ordering.lt))
   (fun a=>Num.casesOn (motive:=fun _=>Ordering) y Ordering.gt (fun b=>pCmpClean a b))
noncomputable def zCmpClean (x y:ZNum) : Ordering :=
 ZNum.casesOn (motive:=fun _=>Ordering) x (ZNum.casesOn (motive:=fun _=>Ordering) y Ordering.eq (fun _=>Ordering.lt) (fun _=>Ordering.gt))
   (fun a=>zSparse (motive:=fun _=>Ordering) y (fun b=>pCmpClean a b) (fun _=>Ordering.gt) (fun _=>Ordering.gt))
   (fun a=>zSparse (motive:=fun _=>Ordering) y (fun _=>Ordering.lt) (fun b=>pCmpClean b a) (fun _=>Ordering.lt))
abbrev pLt (a b:PosNum) := pCmpClean a b=.lt
abbrev pLe (a b:PosNum) := ¬pLt b a
abbrev nLt (a b:Num) := nCmpClean a b=.lt
abbrev nLe (a b:Num) := ¬nLt b a
abbrev zLt (a b:ZNum) := zCmpClean a b=.lt
abbrev zLe (a b:ZNum) := ¬zLt b a
end Peanlib.CheckedBinaryCompare
#print axioms Peanlib.CheckedBinaryCompare.pCmpClean
#print axioms Peanlib.CheckedBinaryCompare.nCmpClean
#print axioms Peanlib.CheckedBinaryCompare.zCmpClean
open Lean Meta Elab Command
run_cmd liftTermElabM do
 let env ← getEnv
 for (r,c) in [(``PosNum.cmp,``Peanlib.CheckedBinaryCompare.pCmpClean),(``Num.cmp,``Peanlib.CheckedBinaryCompare.nCmpClean), (``ZNum.cmp,``Peanlib.CheckedBinaryCompare.zCmpClean)] do
  let .ok true := Kernel.isDefEq env {} (mkConst r) (mkConst c) | throwError "comparator mismatch {r}"
  logInfo m!"exact clean comparator: {r}"
