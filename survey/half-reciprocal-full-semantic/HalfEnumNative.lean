import HalfReciprocalFullGraph
import RoughReciprocalFullNative
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace Peanlib.HalfEnumNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.RoughReciprocalFullGraph
open Peanlib.HalfReciprocalFullGraph
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
noncomputable section

def primeNative (k:Nat) : List Nat := (Nat.primesBelow k).sort (·≤·)
def smoothNative (N k:Nat) : List Nat := (Nat.smoothNumbersUpTo N k).sort (·≤·)

theorem primeNativeLen (k:Nat) : (primeNative k).length=(Nat.primesBelow k).card := Finset.length_sort _
theorem smoothNativeLen (N k:Nat) : (smoothNative N k).length=(Nat.smoothNumbersUpTo N k).card := Finset.length_sort _
theorem primeNativeMem (k p:Nat) : p∈primeNative k ↔ p∈Nat.primesBelow k := Finset.mem_sort _
theorem smoothNativeMem (N k n:Nat) : n∈smoothNative N k ↔ n∈Nat.smoothNumbersUpTo N k := Finset.mem_sort _
theorem primeNativeNodup (k:Nat) : (primeNative k).Nodup := Finset.sort_nodup _ _
theorem smoothNativeNodup (N k:Nat) : (smoothNative N k).Nodup := Finset.sort_nodup _ _

theorem smoothIff (k n:Nat) : SmoothPA k n ↔ n∈Nat.smoothNumbers k := by
  constructor
  · intro h
    have all : ∀ p:Nat,PrimePA p→DvdGraphPA p n→NLt p k := pRight h
    apply Nat.mem_smoothNumbers'.mpr
    intro p pr pd
    exact (nLtIff _ _).mp (all p (primePAFromValue p pr) ((nDvdIff _ _).mpr pd))
  · intro h
    apply pBoth (Nat.ne_zero_of_mem_smoothNumbers h)
    intro p pr pd
    exact (nLtIff _ _).mpr ((Nat.mem_smoothNumbers'.mp h) p (primePAValue p pr) ((nDvdIff _ _).mp pd))

theorem readInj (l:List Nat) (hn:l.Nodup) (i j:Nat) (hi:i<l.length) (hj:j<l.length)
    (eq:readNat l i=readNat l j) : i=j := by
  induction l generalizing i j with
  | nil=>exact (Nat.not_lt_zero _ hi).elim
  | cons a l ih=>
    cases hn with
    | cons h ht=>
      cases i with
      | zero=>
        cases j with
        | zero=>rfl
        | succ j=>exact (h _ (readNatMem l j (Nat.lt_of_succ_lt_succ hj)) eq).elim
      | succ i=>
        cases j with
        | zero=>exact (h _ (readNatMem l i (Nat.lt_of_succ_lt_succ hi)) eq.symm).elim
        | succ j=>exact congrArg Nat.succ (ih ht i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) eq)

theorem enumInjTable (l:List Nat) (nd:l.Nodup) (a b:Nat) (t:Table a b l.length (readNat l)) :
    EnumInj a b l.length := by
  intro i j x hi hj hx hy
  exact readInj l nd i j ((nLtIff _ _).mp hi) ((nLtIff _ _).mp hj)
    ((cellUnique hx (t i hi)).symm.trans (cellUnique hy (t j hj)))

theorem primeEnumTable (k a b:Nat) (t:Table a b (primeNative k).length (readNat (primeNative k))) :
    PrimeEnum k (primeNative k).length a b := by
  apply pBoth
  · intro i p hi hp
    have eq:=cellUnique hp (t i hi)
    subst p
    have native := (Nat.mem_primesBelow.mp ((primeNativeMem k _).mp (readNatMem _ _ ((nLtIff _ _).mp hi))))
    exact pBoth (primePAFromValue _ native.2) ((nLtIff _ _).mpr native.1)
  · apply pBoth
    · intro p hp ht no
      have hmem := (primeNativeMem k p).mpr (Nat.mem_primesBelow.mpr ⟨(nLtIff _ _).mp ht,primePAValue p hp⟩)
      obtain ⟨i,hi,eq⟩:=indexOfMem hmem
      exact no i (pBoth ((nLtIff _ _).mpr hi) (Eq.mp (congrArg (Cell a b i) eq) (t i ((nLtIff _ _).mpr hi))))
    · exact enumInjTable _ (primeNativeNodup k) a b t

theorem smoothEnumTable (k N a b:Nat) (t:Table a b (smoothNative N k).length (readNat (smoothNative N k))) :
    SmoothEnum k N (smoothNative N k).length a b := by
  apply pBoth
  · intro i n hi hn
    have eq:=cellUnique hn (t i hi)
    subst n
    have native := Nat.mem_smoothNumbersUpTo.mp ((smoothNativeMem N k _).mp (readNatMem _ _ ((nLtIff _ _).mp hi)))
    exact pBoth ((nLtIff _ _).mpr (Nat.zero_lt_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers native.2)))
      (pBoth ((nLeIff _ _).mpr native.1) ((smoothIff k _).mpr native.2))
  · apply pBoth
    · intro n hn hl hs no
      have mem := (smoothNativeMem N k n).mpr (Nat.mem_smoothNumbersUpTo.mpr ⟨(nLeIff _ _).mp hl,(smoothIff k n).mp hs⟩)
      obtain ⟨i,hi,eq⟩:=indexOfMem mem
      exact no i (pBoth ((nLtIff _ _).mpr hi) (Eq.mp (congrArg (Cell a b i) eq) (t i ((nLtIff _ _).mpr hi))))
    · exact enumInjTable _ (smoothNativeNodup N k) a b t

-- Arbitrary valid prime-table enumeration has exactly the original raw
-- prime-below cardinality, not merely an arbitrary possibly duplicate list length.
theorem primeEnumCorrect {k c a b:Nat} (g:PrimeEnum k c a b) : c=(Nat.primesBelow k).card := by
  classical
  let l:List Nat := (List.range c).map (readAt a b)
  have range : PrimeRange k c a b := pLeft g
  have rest : NPair (PrimeCover k c a b) (EnumInj a b c) := pRight g
  have cover : PrimeCover k c a b := pLeft rest
  have inj : EnumInj a b c := pRight rest
  have nd : l.Nodup := List.Nodup.map_on (fun i hi j hj e=>
    inj i j _ ((nLtIff _ _).mpr (List.mem_range.mp hi)) ((nLtIff _ _).mpr (List.mem_range.mp hj))
      (readAtCell a b i) (Eq.mpr (congrArg (Cell a b j) e) (readAtCell a b j))) List.nodup_range
  have feq : l.toFinset=Nat.primesBelow k := by
    ext p
    rw [List.mem_toFinset]
    constructor
    · intro hp
      obtain ⟨i,hi,e⟩:=List.mem_map.mp hp
      have data := range i _ ((nLtIff _ _).mpr (List.mem_range.mp hi)) (readAtCell a b i)
      subst p
      exact Nat.mem_primesBelow.mpr ⟨(nLtIff _ _).mp (pRight data),primePAValue _ (pLeft data)⟩
    · intro hp
      have h:=Nat.mem_primesBelow.mp hp
      apply Classical.byContradiction
      intro no
      apply cover p (primePAFromValue p h.2) ((nLtIff _ _).mpr h.1)
      intro i hi
      apply hi
      intro bnd cell
      exact no (List.mem_map.mpr ⟨i,List.mem_range.mpr ((nLtIff _ _).mp bnd),cellUnique (readAtCell a b i) cell⟩)
  calc
    c=l.length := by simp [l]
    _=l.toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _=(Nat.primesBelow k).card := congrArg Finset.card feq

def smoothNext (k n x:Nat) : Nat := if n∈Nat.smoothNumbers k then x+1 else x
def smoothTrace (k:Nat) : Nat→Nat
  | 0=>0
  | i+1=>smoothNext k (i+1) (smoothTrace k i)
theorem smoothStepRealize (k i x:Nat) : SmoothCountStep k i x (smoothNext k (i+1) x) := by
  apply pBoth
  · intro h; exact if_pos ((smoothIff k (i+1)).mp h)
  · intro h; exact if_neg (fun s=>h ((smoothIff k (i+1)).mpr s))
theorem smoothCountTable (k N a b:Nat) (t:Table a b (N+1) (smoothTrace k)) :
    SmoothCountGraph k N a b (smoothTrace k N) := by
  apply pBoth (firstCell t); apply pBoth (lastCell t)
  intro i x y hi hx hy
  have hi' := (nLtIff _ _).mp hi
  have ex := cellUnique hx (t i ((nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))))
  have ey := cellUnique hy (t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi')))
  subst x; subst y
  exact smoothStepRealize k i _

theorem smoothTraceActual (k n:Nat) : smoothTrace k n=(Nat.smoothNumbersUpTo n k).card := by
  induction n with
  | zero=>
    have no:0∉Nat.smoothNumbers k:=fun h=>(Nat.ne_zero_of_mem_smoothNumbers h) rfl
    simp [smoothTrace,Nat.smoothNumbersUpTo,Finset.filter_singleton,no]
  | succ n ih=>
    have ih' : smoothTrace k n=((Finset.range (n+1)).filter (fun n=>n∈Nat.smoothNumbers k)).card := ih
    have notMem : n+1∉(Finset.range (n+1)).filter (fun n=>n∈Nat.smoothNumbers k) :=
      fun h=>Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    change smoothNext k (n+1) (smoothTrace k n)=((Finset.range (n+1+1)).filter (fun n=>n∈Nat.smoothNumbers k)).card
    rw [Finset.range_add_one,Finset.filter_insert]
    by_cases h:n+1∈Nat.smoothNumbers k
    · rw [if_pos h,Finset.card_insert_of_notMem notMem]
      unfold smoothNext; rw [if_pos h,ih']
    · rw [if_neg h]
      unfold smoothNext; rw [if_neg h,ih']

theorem smoothTraceLength (k N:Nat) : smoothTrace k N=(smoothNative N k).length :=
  (smoothTraceActual k N).trans (smoothNativeLen N k).symm
end
end Peanlib.HalfEnumNative
#print axioms Peanlib.HalfEnumNative.primeEnumCorrect
#print axioms Peanlib.HalfEnumNative.primeEnumTable
#print axioms Peanlib.HalfEnumNative.smoothEnumTable
#print axioms Peanlib.HalfEnumNative.smoothTraceLength

