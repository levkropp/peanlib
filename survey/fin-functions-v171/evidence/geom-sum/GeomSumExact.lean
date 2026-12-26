import Mathlib.Algebra.Ring.GeomSum
import FactorView
import PowerView
import Replay
namespace Peanlib.GeomSumExact
open Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev SubPA (n m z:Nat) := NPair (NLe m n→m+z=n) (NLe n m→z=0)
abbrev GeoStep (m a b n:Nat) := ∀ i,NLt i n→NEx fun x=>NEx fun y=>NPair (Cell a b i x) (NPair (PowPA m i y) (Cell a b (i+1) (x+y)))
abbrev GeoSumPA (m n z:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 0) (NPair (Cell a b n z) (GeoStep m a b n))
def geoAcc (m:Nat) : Nat→Nat | 0=>0 | n+1=>geoAcc m n+Nat.pow m n
theorem geoWitness (app:AppendLaw)(m n:Nat) : GeoSumPA m n (geoAcc m n) := by
  intro no
  apply tableExists app (geoAcc m) (n+1)
  intro a ha;apply ha;intro b tab
  apply no a;intro nb;apply nb b
  intro reject;apply reject (firstCell tab)
  intro rest;apply rest (lastCell tab)
  intro i hi hx;apply hx (geoAcc m i)
  intro hy;apply hy (Nat.pow m i)
  intro steps;apply steps (tab i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))))
  intro more;apply more (powerWitness app m i)
  exact tab (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hi)))
theorem subWitness (n m:Nat) : SubPA n m (n-m) := by
  intro no;apply no
  · intro h;exact addSub ((nLeIff _ _).mp h)
  · intro h;exact subZero ((nLeIff _ _).mp h)
theorem predSuccCF (m:Nat)(hm:0<m) : (m-1)+1=m := by cases m with | zero=>exact False.elim (Nat.not_lt_zero _ hm) | succ m=>rfl
theorem predPosCF (m:Nat)(hm:2≤m) : 0<m-1 := by cases m with | zero=>exact False.elim (Nat.not_succ_le_zero _ hm) | succ m=>exact Nat.le_of_succ_le_succ hm

theorem geoQuot (m n:Nat)(hm:2≤m) : geoAcc m n=(Nat.pow m n-1)/(m-1) := by
  apply Decidable.byContradiction
  intro bad;apply Replay.exportedNegative
  intro app law
  exact bad (law m (m-1) n (geoAcc m n) (Nat.pow m n) (Nat.pow m n-1) ((Nat.pow m n-1)/(m-1)) (predSuccCF m (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm)).symm ((nLtIff _ _).mpr (predPosCF m hm)) (geoWitness app m n) (powerWitness app m n) (subWitness (Nat.pow m n) 1) (quotGraphPA (Nat.pow m n-1) (m-1)))

theorem appendAssocCF {A:Type}(l r t:List A) : (l++r)++t=l++(r++t) := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih
theorem rangeLoopAppend (n:Nat)(acc:List Nat) : List.range.loop n acc=List.range.loop n []++acc := by
  induction n generalizing acc with
  | zero=>rfl
  | succ n ih=>
    change List.range.loop n (n::acc)=List.range.loop n [n]++acc
    exact (ih (n::acc)).trans ((appendAssocCF (List.range.loop n []) [n] acc).symm.trans (congrArg (·++acc) (ih [n])).symm)
theorem rangeSuccCF (n:Nat) : List.range (n+1)=List.range n++[n] := rangeLoopAppend n [n]
theorem mapAppendCF {A:Type}{B:Type}(f:A→B)(l r:List A) : (l++r).map f=l.map f++r.map f := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (f a::·) ih
theorem foldSnocNat (l:List Nat)(x:Nat) : (l++[x]).foldr Nat.add 0=l.foldr Nat.add 0+x := by
  induction l with | nil=>exact (Nat.add_zero _).trans (Nat.zero_add _).symm | cons a l ih=>exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm

def geoList (m n:Nat) : Nat := ((List.range n).map (Nat.pow m)).foldr Nat.add 0
theorem geoListEq (m n:Nat) : geoList m n=geoAcc m n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold geoList
    rw [rangeSuccCF,mapAppendCF]
    exact (foldSnocNat _ _).trans (congrArg (·+Nat.pow m n) ih)
theorem exact_geomSum_eq {m:Nat}(hm:2≤m)(n:Nat) : geoList m n=(Nat.pow m n-1)/(m-1) := (geoListEq m n).trans (geoQuot m n hm)
end Peanlib.GeomSumExact