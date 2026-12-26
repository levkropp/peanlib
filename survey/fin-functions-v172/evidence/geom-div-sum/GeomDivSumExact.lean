import Mathlib.Algebra.Order.Ring.GeomSum
import FactorView
import PowerView
import Replay
namespace Peanlib.GeomDivSumExact
open Peanlib.ScopeListSum Peanlib.FermatPowerView
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev SubPA (n m z:Nat) := NPair (NLe m n→m+z=n) (NLe n m→z=0)
abbrev DivTermPA (a b i q:Nat) := NEx fun p=>NPair (PowPA b i p) (QGraphPA a p q)
abbrev DivStep (a b off c d n:Nat) := ∀ i,NLt i n→NEx fun x=>NEx fun y=>NPair (Cell c d i x) (NPair (DivTermPA a b (i+off) y) (Cell c d (i+1) (x+y)))
abbrev DivSumPA (a b off n z:Nat) := NEx fun c=>NEx fun d=>NPair (Cell c d 0 0) (NPair (Cell c d n z) (DivStep a b off c d n))
def divTerm (a b i:Nat) : Nat := a / Nat.pow b i
def divAcc (a b off:Nat) : Nat→Nat | 0=>0 | n+1=>divAcc a b off n+divTerm a b (n+off)
theorem divTermWitness (app:AppendLaw)(a b i:Nat) : DivTermPA a b i (divTerm a b i) := by
  intro no;apply no (Nat.pow b i);intro reject;exact reject (powerWitness app b i) (quotGraphPA a (Nat.pow b i))
theorem divSumWitness (app:AppendLaw)(a b off n:Nat) : DivSumPA a b off n (divAcc a b off n) := by
  intro no;apply tableExists app (divAcc a b off) (n+1)
  intro c hc;apply hc;intro d tab
  apply no c;intro nd;apply nd d
  intro reject;apply reject (firstCell tab)
  intro rest;apply rest (lastCell tab)
  intro i hi hx;apply hx (divAcc a b off i)
  intro hy;apply hy (divTerm a b (i+off))
  intro steps;apply steps (tab i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))))
  intro more;apply more (divTermWitness app a b (i+off))
  exact tab (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hi)))
theorem subWitness (n m:Nat) : SubPA n m (n-m) := by
  intro no;apply no
  · intro h;exact addSub ((nLeIff _ _).mp h)
  · intro h;exact subZero ((nLeIff _ _).mp h)
theorem predSuccCF (m:Nat)(hm:0<m) : (m-1)+1=m := by cases m with | zero=>exact False.elim (Nat.not_lt_zero _ hm) | succ m=>rfl
theorem predPosCF (m:Nat)(hm:2≤m) : 0<m-1 := by cases m with | zero=>exact False.elim (Nat.not_succ_le_zero _ hm) | succ m=>exact Nat.le_of_succ_le_succ hm


theorem predBound (a b n:Nat) : (b-1)*divAcc a b 0 (n+1)≤a*b-divTerm a b n := by
  apply Decidable.byContradiction
  intro bad;apply Replay.exportedNegative
  intro app rest;apply rest
  intro pred more
  exact bad ((nLeIff _ _).mp (pred a b (b-1) n (divAcc a b 0 (n+1)) (divTerm a b n) (a*b-divTerm a b n) (subWitness b 1) (divSumWitness app a b 0 (n+1)) (divTermWitness app a b n) (subWitness (a*b) (divTerm a b n))))
theorem fullBound (a b n:Nat)(hb:2≤b) : divAcc a b 0 n≤a*b/(b-1) := by
  apply Decidable.byContradiction
  intro bad;apply Replay.exportedNegative
  intro app rest;apply rest
  intro pred more;apply more
  intro full shift
  exact bad ((nLeIff _ _).mp (full a b (b-1) (predSuccCF b (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb)).symm ((nLtIff _ _).mpr (predPosCF b hb)) n (divAcc a b 0 n) (a*b/(b-1)) (divSumWitness app a b 0 n) (quotGraphPA (a*b) (b-1))))
theorem shiftBound (a b n:Nat)(hb:2≤b) : divAcc a b 1 n≤a/(b-1) := by
  apply Decidable.byContradiction
  intro bad;apply Replay.exportedNegative
  intro app rest;apply rest
  intro pred more;apply more
  intro full shift
  exact bad ((nLeIff _ _).mp (shift a b (b-1) n (divAcc a b 1 n) (a/(b-1)) (predSuccCF b (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb)).symm ((nLtIff _ _).mpr (predPosCF b hb)) (divSumWitness app a b 1 n) (quotGraphPA a (b-1))))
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


def divList (a b n:Nat) : Nat := ((List.range n).map (divTerm a b)).foldr Nat.add 0
theorem divListEq (a b n:Nat) : divList a b n=divAcc a b 0 n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold divList
    rw [rangeSuccCF,mapAppendCF]
    exact (foldSnocNat _ _).trans (congrArg (·+divTerm a b n) ih)
theorem rangeSuccAppend (a n:Nat) : List.range' a (n+1)=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    change a::List.range' (a+1) (n+1)=a::(List.range' (a+1) n++[a+(n+1)])
    exact congrArg (a::·) ((ih (a+1)).trans (congrArg (fun z=>List.range' (a+1) n++[z]) ((Nat.add_assoc a 1 n).trans (congrArg (a+·) (Nat.one_add n)))))
def divIcoList (a b n:Nat) : Nat := ((List.range' 1 n).map (divTerm a b)).foldr Nat.add 0
theorem divIcoEq (a b n:Nat) : divIcoList a b n=divAcc a b 1 n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold divIcoList
    rw [rangeSuccAppend,mapAppendCF]
    exact (foldSnocNat _ _).trans ((congrArg (·+divTerm a b (1+n)) ih).trans (congrArg (fun z=>divAcc a b 1 n+divTerm a b z) (Nat.one_add n)))
theorem exact_pred_mul_geom_sum_le (a b n:Nat) : (b-1)*divList a b (n+1)≤a*b-divTerm a b n := (congrArg (fun z=>(b-1)*z≤a*b-divTerm a b n) (divListEq a b (n+1))).symm ▸ predBound a b n
theorem exact_geom_sum_le {b:Nat}(hb:2≤b)(a n:Nat) : divList a b n≤a*b/(b-1) := (divListEq a b n).symm ▸ fullBound a b n hb
theorem exact_geom_sum_Ico_le {b:Nat}(hb:2≤b)(a n:Nat) : divIcoList a b (n-1)≤a/(b-1) := (divIcoEq a b (n-1)).symm ▸ shiftBound a b (n-1) hb
end Peanlib.GeomDivSumExact