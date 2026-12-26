import FactorView
import Mathlib.NumberTheory.Chebyshev
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
namespace Peanlib.LcmUptoView
open Peanlib.ScopeListSum Peanlib.Compare
def cleanLcmUpto (n:Nat) := ((List.range' 1 (n+1-1)).map id).foldr Nat.lcm 1
theorem oneLcm (n:Nat) : Nat.lcm n 1=n := by
  have h:=lcmLeast n 1
  apply dvdEqual (h.2.2 n ⟨1,(Nat.mul_one n).symm⟩ ⟨n,(Nat.one_mul n).symm⟩) h.1
theorem lcmSwap (a b c:Nat) : Nat.lcm a (Nat.lcm b c)=Nat.lcm b (Nat.lcm a c) := by
  have h:=lcmLeast a (Nat.lcm b c)
  have k:=lcmLeast b (Nat.lcm a c)
  have h1:=lcmLeast b c
  have k1:=lcmLeast a c
  apply dvdEqual
  · exact h.2.2 _ (dvdComposes k1.1 k.2.1) (h1.2.2 _ k.1 (dvdComposes k1.2.1 k.2.1))
  · exact k.2.2 _ (dvdComposes h1.1 h.2.1) (k1.2.2 _ h.1 (dvdComposes h1.2.1 h.2.1))
theorem foldSnoc (l:List Nat) (k:Nat) : (l++[k]).foldr Nat.lcm 1 = Nat.lcm k (l.foldr Nat.lcm 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Nat.lcm a ((l++[k]).foldr Nat.lcm 1)=Nat.lcm k (Nat.lcm a (l.foldr Nat.lcm 1))
    rw [ih]
    exact lcmSwap _ _ _
theorem mapId (l:List Nat) : l.map id=l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih
theorem rangeSnoc (a k:Nat) : List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    have h:(a+1)+k=a+(k+1) := (Nat.succ_add a k).trans (Nat.add_succ a k).symm
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) h))
theorem valueStep (j:Nat) : cleanLcmUpto (j+1)=Nat.lcm (j+1) (cleanLcmUpto j) := by
  change ((List.range' 1 (j+1)).map id).foldr Nat.lcm 1=Nat.lcm (j+1) (((List.range' 1 j).map id).foldr Nat.lcm 1)
  rw [mapId,mapId,rangeSnoc,foldSnoc,Nat.add_comm 1 j]
abbrev LcmGraph (x y z:Nat) := NPair (DvdGraphPA x z) (NPair (DvdGraphPA y z) (∀ d, DvdGraphPA x d→DvdGraphPA y d→DvdGraphPA z d))
abbrev Steps (a b n:Nat) := ∀ j x y, NLt j n→Cell a b j x→Cell a b (j+1) y→LcmGraph (j+1) x y
theorem stepsValue {a b n:Nat} (tf:Table a b (n+1) cleanLcmUpto) : Steps a b n := by
  intro j x y hj cx cy
  have h: j<n := (nLtIff _ _).mp hj
  rw [cellUnique cx (tf j ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h))),cellUnique cy (tf (j+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h)))]
  exact (nLcmIff _ _ _).mpr (valueStep j)
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Nat.lcmUpto) (mkConst `Peanlib.LcmUptoView.cleanLcmUpto) | throwError "lcmUpto defeq failed"
  IO.println "actual full-function kernel defeq passed"
end Peanlib.LcmUptoView
#print axioms Peanlib.LcmUptoView.cleanLcmUpto

#print axioms Peanlib.LcmUptoView.stepsValue
