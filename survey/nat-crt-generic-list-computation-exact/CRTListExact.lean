import CRTListReplay
import CRTListSupport
import Mathlib.Data.Nat.ChineseRemainder
namespace CRTListPA.CRTListExact
open CRTListPA.ScopeListSum CRTListPA.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
abbrev ListTotal (a b n : Nat) := ∀ k, NLt k n → NEx (fun z=>Cell a b k z)
abbrev ProdTotal (c d n : Nat) := ∀ k, NLe k n → NEx (fun z=>Cell c d k z)
abbrev ProdStep (a b c d n : Nat) := ∀ k p x, NLt k n → Cell c d k p → Cell a b k x → Cell c d (k+1) (p*x)
abbrev Cop (x y : Nat) := ∀ z, nDvd z x → nDvd z y → z=1
abbrev Mod (m a b : Nat) := NEx (fun u=>NEx (fun v=>a+m*u=b+m*v))
abbrev PairwiseCode (a b n : Nat) := ∀ i j x y, NLt i j → NLt j n → Cell a b i x → Cell a b j y → Cop x y
abbrev AllCode (a b n A B : Nat) := ∀ j y, NLt j n → Cell a b j y → Mod y A B
abbrev CRTLaw := ∀ a b c d n A B p, ListTotal a b n → ProdTotal c d n → Cell c d 0 1 → ProdStep a b c d n → PairwiseCode a b n → Cell c d n p → NPair (AllCode a b n A B → Mod p A B) (Mod p A B → AllCode a b n A B)
theorem readGet (l:List Nat) (i:Nat) (h:i<l.length) : readNat l i = l.get ⟨i,h⟩ := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)
theorem pairAt (l:List Nat) (co:l.Pairwise Nat.Coprime) (i j:Nat) (hij:i<j) (hj:j<l.length) : Nat.Coprime (readNat l i) (readNat l j) := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons a l ih =>
    cases co with
    | cons h tail =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ hij)
      | succ j =>
        cases i with
        | zero => exact h (readNat l j) (readNatMem l j (Nat.lt_of_succ_lt_succ hj))
        | succ i => exact ih tail i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
theorem withCRTTable (append:AppendLaw) (l:List Nat) (co:l.Pairwise Nat.Coprime)
    (k:∀ a b c d, ListTotal a b l.length → ProdTotal c d l.length → Cell c d 0 1 → ProdStep a b c d l.length → PairwiseCode a b l.length → Cell c d l.length (prodNat l) → Table a b l.length (readNat l) → False) : False := by
  apply tableExists append (readNat l) l.length
  intro a na
  apply na
  intro b tab
  apply tableExists append (foldScan Nat.mul l 1) (l.length+1)
  intro c nc
  apply nc
  intro d pt
  have lt : ListTotal a b l.length := by
    intro i hi deny
    exact deny (readNat l i) (tab i hi)
  have tot : ProdTotal c d l.length := by
    intro i hi deny
    exact deny (foldScan Nat.mul l 1 i) (pt i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp hi))))
  have first : Cell c d 0 1 := pt 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have ps : ProdStep a b c d l.length := by
    intro i p x h hp hx
    have live := (nLtIff _ _).mp h
    have ep := cellUnique hp (pt i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    have ex := cellUnique hx (tab i h)
    cases ep
    cases ex
    exact pt (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
  have pw : PairwiseCode a b l.length := by
    intro i j x y hi hj hx hy
    have I := (nLtIff _ _).mp hi
    have J := (nLtIff _ _).mp hj
    have ex := cellUnique hx (tab i ((nLtIff _ _).mpr (Nat.lt_trans I J)))
    have ey := cellUnique hy (tab j hj)
    rw [ex,ey]
    exact (nCoprimeIff _ _).mpr (pairAt l co i j I J)
  have last := pt l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have endEq := (foldEndMul l 1).trans (Nat.one_mul (prodNat l))
  rw [endEq] at last
  exact k a b c d lt tot first ps pw last tab
theorem modEqListProd : ∀ {A B:Nat} {l:List Nat}, l.Pairwise Nat.Coprime → (A%prodNat l=B%prodNat l ↔ ∀ i:Fin l.length, A%(l.get i)=B%(l.get i)) := by
  intro A B l co
  constructor
  · intro h i
    apply (nModEqIff _ _ _).mp
    intro deny
    apply CRTListReplay.exportedNegative
    intro append law
    apply withCRTTable append l co
    intro a b c d ht pt st ps pw en tab
    have R := law a b c d l.length A B (prodNat l) ht pt st ps pw en
    apply R
    intro forward reverse
    have live := (nLtIff _ _).mpr i.isLt
    have cell := tab i.val live
    have e := readGet l i.val i.isLt
    rw [e] at cell
    exact reverse ((nModEqIff _ _ _).mpr h) i.val (l.get i) live cell deny
  · intro h
    apply (nModEqIff _ _ _).mp
    intro deny
    apply CRTListReplay.exportedNegative
    intro append law
    apply withCRTTable append l co
    intro a b c d ht pt st ps pw en tab
    have R := law a b c d l.length A B (prodNat l) ht pt st ps pw en
    apply R
    intro forward reverse
    refine forward ?_ deny
    intro j y hj cell
    have live := (nLtIff _ _).mp hj
    have e := cellUnique cell (tab j hj)
    rw [e,readGet l j live]
    exact (nModEqIff _ _ _).mpr (h ⟨j,live⟩)
end CRTListPA.CRTListExact
#print axioms CRTListPA.CRTListExact.readGet
#print axioms CRTListPA.CRTListExact.pairAt
#print axioms CRTListPA.CRTListExact.withCRTTable
#print axioms CRTListPA.CRTListExact.modEqListProd
