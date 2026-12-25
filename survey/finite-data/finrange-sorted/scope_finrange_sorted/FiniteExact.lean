import Mathlib.Data.List.Sort
import Replay
namespace Peanlib.ScopeListSum

abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat → Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)

def readNat : List Nat → Nat → Nat
  | [], _ => 0
  | x::_, 0 => x
  | _::l, i+1 => readNat l i

theorem readNatMem (l : List Nat) (i : Nat) (h : i<l.length) : readNat l i ∈ l := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => exact .head l
    | succ i => exact .tail a (ih i (Nat.lt_of_succ_lt_succ h))

def scan (l : List Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => scan l v i + readNat l i

theorem scanCons (a : Nat) (l : List Nat) (v i : Nat) : scan (a::l) v (i+1) = scan l (v+a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t+readNat l i) ih

def sumNat (l : List Nat) : Nat := l.foldr Nat.add 0

theorem scanEnd (l : List Nat) (v : Nat) : scan l v l.length = v+sumNat l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact (scanCons a l v l.length).trans ((ih (v+a)).trans (Nat.add_assoc v a (sumNat l)))

def constScan (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => constScan a i+a

theorem constScanEnd (a n : Nat) : constScan a n=sumNat (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun t => t+a) ih).trans (Nat.add_comm _ _)
end Peanlib.ScopeListSum



namespace Peanlib.ScopeListSum

theorem finLoopMapVal (n k : Nat) (h : k≤n) (acc : List (Fin n)) :
    (Fin.foldr.loop n (fun x l=>x::l) k h acc).map Fin.val = List.range.loop k (acc.map Fin.val) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    change (Fin.foldr.loop n (fun x l=>x::l) k _ (⟨k,h⟩::acc)).map Fin.val = List.range.loop k (k::acc.map Fin.val)
    exact ih (Nat.le_of_lt h) (⟨k,h⟩::acc)

theorem finRangeMapVal (n : Nat) : (List.finRange n).map Fin.val=List.range n :=
  finLoopMapVal n n (Nat.le_refl n) []

theorem rangeLoopLenClean (k : Nat) (acc : List Nat) : (List.range.loop k acc).length=k+acc.length := by
  induction k generalizing acc with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change (List.range.loop k (k::acc)).length=(k+1)+acc.length
    exact (ih (k::acc)).trans ((Nat.add_succ k acc.length).trans (Nat.succ_add k acc.length).symm)

theorem rangeLoopTail (k : Nat) (acc : List Nat) (j : Nat) :
    readNat (List.range.loop k acc) (k+j)=readNat acc j := by
  induction k generalizing acc j with
  | zero => exact congrArg (readNat acc) (Nat.zero_add j)
  | succ k ih =>
    change readNat (List.range.loop k (k::acc)) (k+1+j)=readNat acc j
    exact (congrArg (readNat (List.range.loop k (k::acc))) ((Nat.succ_add k j).trans (Nat.add_succ k j).symm)).trans (ih (k::acc) (j+1))

theorem rangeLoopRead (k : Nat) (acc : List Nat) (i : Nat) (h : i<k) :
    readNat (List.range.loop k acc) i=i := by
  induction k generalizing acc i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    change readNat (List.range.loop k (k::acc)) i=i
    by_cases hi : i<k
    · exact ih (k::acc) i hi
    · have e : i=k := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_gt hi)
      cases e
      exact rangeLoopTail k (k::acc) 0

theorem finRangeValLen (n : Nat) : ((List.finRange n).map Fin.val).length=n := by
  rw [finRangeMapVal]
  exact rangeLoopLenClean n []

theorem finRangeValRead (n i : Nat) (h : i<n) : readNat ((List.finRange n).map Fin.val) i=i := by
  rw [finRangeMapVal]
  exact rangeLoopRead n [] i h

theorem indexNatMem {l : List Nat} {x : Nat} (hx:x∈l) : ∃ i,i<l.length ∧ readNat l i=x := by
  induction hx with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail y hx ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem pairwiseNatIndexed (l : List Nat) (h : ∀ i j, i<j → j<l.length → readNat l i<readNat l j) :
    l.Pairwise (fun a b=>a<b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    constructor
    · intro b hb
      obtain ⟨i,hi,e⟩ := indexNatMem hb
      exact Eq.mp (congrArg (Nat.lt a) e) (h 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi))
    · exact ih (fun i j hij hj=>h (i+1) (j+1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))

theorem valMemMap {n : Nat} {l : List (Fin n)} {x : Fin n} (h:x∈l) :
    x.val∈l.map Fin.val := by
  induction h with
  | head l => exact List.Mem.head _
  | tail y h ih => exact List.Mem.tail y.val ih

theorem pairwiseValLift {n : Nat} (l : List (Fin n)) (h : (l.map Fin.val).Pairwise (fun a b=>a<b)) :
    l.Pairwise (fun a b=>a<b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    cases h with
    | cons h1 h2 => exact List.Pairwise.cons (fun y hy=>h1 y.val (valMemMap hy)) (ih h2)

def finRangeTrace (n i : Nat) : Nat := if i<n then readNat ((List.finRange n).map Fin.val) i else i

theorem finRangeTraceEq (n i : Nat) : finRangeTrace n i=i := by
  unfold finRangeTrace
  by_cases h : i<n
  · rw [if_pos h,finRangeValRead n i h]
  · rw [if_neg h]

abbrev FinEnumStep (a b n : Nat) :=
    ∀ i x, NLt i n → Cell a b i x → Cell a b (i+1) (x+1)

theorem finEnumStepLaw {a b n : Nat} (tf : Table a b (n+1) (finRangeTrace n)) : FinEnumStep a b n := by
  intro i x hi hx
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have e := cellUnique hx (tf i old)
  have ex := e.trans (finRangeTraceEq n i)
  have ey : finRangeTrace n (i+1)=x+1 := (finRangeTraceEq n (i+1)).trans (congrArg Nat.succ ex).symm
  exact Eq.mp (congrArg (Cell a b (i+1)) ey) (tf (i+1) fresh)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem readMapFinGet {n : Nat} (l : List (Fin n)) (i : Fin l.length) :
    readNat (l.map Fin.val) i.val=(l.get i).val := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨j,hj⟩ := i
    cases j with
    | zero => rfl
    | succ j => exact ih ⟨j,Nat.lt_of_succ_lt_succ hj⟩

theorem finiteMapLen {α β : Type} (f : α→β) (l : List α) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg Nat.succ ih

theorem finRangeLenClean (n : Nat) : (List.finRange n).length=n :=
  (finiteMapLen Fin.val (List.finRange n)).symm.trans (finRangeValLen n)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem finrange_exact_sorted : ∀ (n : Nat) {i j : Fin (List.finRange n).length}, i.val<j.val → ((List.finRange n).get i).val<((List.finRange n).get j).val := by

  intro n i j hij
  have hi' : i.val<n := Eq.mp (congrArg (Nat.lt i.val) (finRangeLenClean n)) i.isLt
  have hj' : j.val<n := Eq.mp (congrArg (Nat.lt j.val) (finRangeLenClean n)) j.isLt
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  apply tableExists app (finRangeTrace n) (n+1)
  intro a no
  apply no
  intro b tf
  have ilive := (nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))
  have jlive := (nLtIff _ _).mpr (Nat.lt_trans hj' (Nat.lt_succ_self _))
  have e0 : finRangeTrace n 0=0 := finRangeTraceEq n 0
  have ei := (finRangeTraceEq n i.val).trans ((finRangeValRead n i.val hi').symm.trans (readMapFinGet (List.finRange n) i))
  have ej := (finRangeTraceEq n j.val).trans ((finRangeValRead n j.val hj').symm.trans (readMapFinGet (List.finRange n) j))
  exact bad ((nLtIff _ _).mp (claim a b n i.val j.val _ _ ((nLtIff _ _).mpr hij) ((nLtIff _ _).mpr hj')
    (Eq.mp (congrArg (Cell a b 0) e0) (tf 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))))
    (Eq.mp (congrArg (Cell a b i.val) ei) (tf i.val ilive))
    (Eq.mp (congrArg (Cell a b j.val) ej) (tf j.val jlive))
    (finEnumStepLaw tf)))
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.finrange_exact_sorted
