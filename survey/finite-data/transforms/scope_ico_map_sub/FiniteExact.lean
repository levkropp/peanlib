import Mathlib.Data.List.Intervals
import Mathlib.Data.List.Range
import Arithmetic
namespace Peanlib.ScopeIco
set_option genInjectivity false

theorem subZero {x y : Nat} (h : x ≤ y) : x-y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem subGraph (a b : Nat) : ((a ≤ b → a + (b-a) = b) ∧ (b ≤ a → b-a = 0)) := by
  refine ⟨?_, subZero⟩
  intro h
  obtain ⟨z, e⟩ := Nat.le.dest h
  have hz : z = b-a := (undo a z).symm.trans (congrArg (fun n => n-a) e)
  exact (congrArg (fun n => a+n) hz).symm.trans e

theorem rangeIndex (a d i : Nat) (h : i < (List.range' a d).length) : (List.range' a d)[i] = a+i := by
  induction d generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    change i < (a :: List.range' (a+1) d).length at h
    change (a :: List.range' (a+1) d)[i] = a+i
    cases i with
    | zero => rfl
    | succ i =>
      have h' : i < (List.range' (a+1) d).length := Nat.lt_of_succ_lt_succ h
      exact (ih (a+1) i h').trans ((Nat.succ_add a i).trans (Nat.add_succ a i).symm)

theorem icoIndex (a b i : Nat) (h : i < (List.Ico a b).length) : (List.Ico a b)[i] = a+i := rangeIndex a (b-a) i h

theorem icoLength (a b : Nat) : (List.Ico a b).length = b-a := List.length_range'

theorem icoMemIndex (a b x : Nat) : x ∈ List.Ico a b ↔ ∃ i : Nat, i < b-a ∧ x = a+i := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    exact ⟨i, (icoLength a b) ▸ hi, he.symm.trans (icoIndex a b i hi)⟩
  · intro h
    obtain ⟨i, hi, he⟩ := h
    have hi' : i < (List.Ico a b).length := (icoLength a b).symm ▸ hi
    exact List.mem_iff_getElem.mpr ⟨i, hi', (icoIndex a b i hi').trans he.symm⟩

theorem pairwiseFromIndex {α : Type u} {R : α → α → Prop} (l : List α)
    (h : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → R l[i] l[j]) : l.Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    apply List.Pairwise.cons
    · intro x hx
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
      have g : R a l[i] := h 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi) (Nat.zero_lt_succ _)
      exact he ▸ g
    · apply ih
      intro i j hi hj hij
      exact h (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
end Peanlib.ScopeIco
namespace Peanlib.ScopeIco

theorem rangeStrideIndex (a d k i : Nat) (h : i < (List.range' a d k).length) :
    (List.range' a d k)[i] = a+k*i := by
  induction d generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    change i < (a :: List.range' (a+k) d k).length at h
    change (a :: List.range' (a+k) d k)[i] = a+k*i
    cases i with
    | zero => rfl
    | succ i =>
      have h' : i < (List.range' (a+k) d k).length := Nat.lt_of_succ_lt_succ h
      exact (ih (a+k) i h').trans <| (Nat.add_assoc a k (k*i)).trans <|
        (congrArg (fun n => a+n) (Nat.add_comm k (k*i))).trans <|
        congrArg (fun n => a+n) (Nat.mul_succ k i).symm

theorem listExt {α : Type u} (l r : List α) (hLen : l.length = r.length)
    (h : ∀ i (hi : i < l.length) (hj : i < r.length), l[i] = r[i]) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (Nat.noConfusion hLen)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion hLen)
    | cons b r =>
      have he : a = b := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have ht : l = r := ih r (Nat.succ.inj hLen) (fun i hi hj =>
        h (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))
      cases he
      cases ht
      rfl

theorem replicateLen {α : Type u} (a : α) (d : Nat) : (List.replicate d a).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ ih

theorem replicateIndex {α : Type u} (a : α) (d i : Nat) (h : i < (List.replicate d a).length) :
    (List.replicate d a)[i] = a := by
  induction d generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem mapLen {α : Type u} {β : Type v} (f : α → β) (l : List α) : (l.map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem mapIndex {α : Type u} {β : Type v} (f : α → β) (l : List α) (i : Nat)
    (h : i < (l.map f).length) (hi : i < l.length) : (l.map f)[i] = f l[i] := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hi)

theorem rangeAppend (a d e : Nat) : List.range' a d ++ List.range' (a+d) e = List.range' a (d+e) := by
  induction d generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih =>
    have he : a+d.succ = a.succ+d := (Nat.add_succ a d).trans (Nat.succ_add a d).symm
    rw [he, Nat.succ_add d e]
    change a :: (List.range' a.succ d ++ List.range' (a.succ+d) e) = a :: List.range' a.succ (d+e)
    exact congrArg (List.cons a) (ih a.succ)

theorem chainFromIndex {α : Type u} {R : α → α → Prop} (l : List α)
    (h : ∀ i (hi : i < l.length) (hj : i+1 < l.length), R l[i] l[i+1]) : l.IsChain R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      apply List.IsChain.cons_cons
      · exact h 0 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      · apply ih
        intro i hi hj
        exact h (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
end Peanlib.ScopeIco

namespace Peanlib.ScopeIco

theorem exact_map_sub (n m k : Nat) (h : k ≤ n) : ((List.Ico n m).map fun x => x-k) = List.Ico (n-k) (m-k) := by
  let f := fun x : Nat => x-k
  have p := Replay.arithmetic n m k (m-n) ((m-k)-(n-k)) (n-k) (m-k) (subGraph n m) (subGraph k n) (subGraph k m) (subGraph (n-k) (m-k)) h
  apply listExt
  · exact (mapLen f (List.Ico n m)).trans ((icoLength n m).trans (p.1.trans (icoLength (n-k) (m-k)).symm))
  · intro i hi hj
    have hi' : i < (List.Ico n m).length := (mapLen f (List.Ico n m)) ▸ hi
    rw [mapIndex f (List.Ico n m) i hi hi', icoIndex n m i hi', icoIndex (n-k) (m-k) i hj]
    exact p.2 i ((icoLength n m) ▸ hi') ((n+i)-k) (subGraph k (n+i))
end Peanlib.ScopeIco
#print axioms Peanlib.ScopeIco.exact_map_sub
