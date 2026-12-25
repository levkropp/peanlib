import Mathlib.Data.List.Intervals
import Mathlib.Data.List.NatAntidiagonal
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

theorem rangeNatLen (n : Nat) : (List.range n).length = n :=
  (congrArg List.length (List.range_eq_range' : List.range n = List.range' 0 n)).trans List.length_range'

theorem rangeNatIndex (n i : Nat) (h : i < (List.range n).length) : (List.range n)[i] = i := by
  have e : List.range n = List.range' 0 n := List.range_eq_range'
  have p : ∀ h' : i < (List.range' 0 n).length, (List.range' 0 n)[i] = i := fun h' =>
    (rangeIndex 0 n i h').trans (Nat.zero_add i)
  exact (e.symm ▸ p) h

theorem antiLen (n : Nat) : (List.Nat.antidiagonal n).length = n+1 :=
  (mapLen (fun i => (i,n-i)) (List.range (n+1))).trans (rangeNatLen (n+1))

theorem antiIndex (n i : Nat) (h : i < (List.Nat.antidiagonal n).length) :
    (List.Nat.antidiagonal n)[i] = (i,n-i) := by
  let f := fun i : Nat => (i,n-i)
  have h' : i < (List.range (n+1)).length := (mapLen f (List.range (n+1))) ▸ h
  exact (mapIndex f (List.range (n+1)) i h h').trans (congrArg f (rangeNatIndex (n+1) i h'))

theorem antiMemIndex (n x y : Nat) : (x,y) ∈ List.Nat.antidiagonal n ↔ x<n+1 ∧ y=n-x := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    have g : (i,n-i) = (x,y) := (antiIndex n i hi).symm.trans he
    have gx : i = x := congrArg Prod.fst g
    have gy : n-i = y := congrArg Prod.snd g
    exact ⟨gx ▸ ((antiLen n) ▸ hi), gy.symm.trans (congrArg (fun k => n-k) gx)⟩
  · intro h
    have hi : x < (List.Nat.antidiagonal n).length := (antiLen n).symm ▸ h.1
    exact List.mem_iff_getElem.mpr ⟨x,hi,(antiIndex n x hi).trans (congrArg (Prod.mk x) h.2.symm)⟩

theorem subGraphIff (n i y : Nat) : ((i≤n → i+y=n) ∧ (n≤i → y=0)) ↔ y=n-i := by
  constructor
  · intro h
    cases Nat.le_total i n with
    | inl hi => exact (undo i y).symm.trans (congrArg (fun t => t-i) (h.1 hi))
    | inr hi => exact (h.2 hi).trans (subZero hi).symm
  · intro e; cases e; exact subGraph i n

theorem appendLen {α : Type u} (l r : List α) : (l++r).length = l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendLast {α : Type u} (l : List α) (a : α) (h : l.length < (l++[a]).length) :
    (l++[a])[l.length] = a := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih (Nat.lt_of_succ_lt_succ h)

theorem appendSingletonIndex {α : Type u} (l : List α) (a : α) (i : Nat)
    (h : i < (l++[a]).length) (e : i = l.length) : (l++[a])[i] = a := by
  cases e
  exact appendLast l a h

theorem antiLive (n i : Nat) (h : i < (List.Nat.antidiagonal n).length) : i < n.succ := by
  change i < n+1
  exact (antiLen n) ▸ h

end Peanlib.ScopeIco


namespace Peanlib.ScopeIco

theorem appendAssoc {α : Type u} (l r s : List α) : (l++r)++s = l++(r++s) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem reverseAuxAppend {α : Type u} (l r : List α) : l.reverseAux r = l.reverseAux [] ++ r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change l.reverseAux (a::r) = l.reverseAux [a] ++ r
    exact (ih (a::r)).trans ((appendAssoc (l.reverseAux []) [a] r).symm.trans
      (congrArg (fun t => t++r) (ih [a]).symm))

theorem reverseCons {α : Type u} (a : α) (l : List α) : (a::l).reverse = l.reverse ++ [a] := reverseAuxAppend l [a]

theorem reverseLen {α : Type u} (l : List α) : l.reverse.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reverseCons, appendLen]
    exact congrArg Nat.succ ih

theorem indexTransport {α : Type u} {l r : List α} (e : l=r) (i : Nat)
    (hl : i<l.length) (hr : i<r.length) : l[i] = r[i] := by
  cases e
  rfl

theorem reverseIndexSum {α : Type u} (l : List α) (i j : Nat)
    (hi : i<l.reverse.length) (hj : j<l.length) (hs : i+j+1=l.length) : l.reverse[i] = l[j] := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons a l ih =>
    let r := l.reverse ++ [a]
    have e : (a::l).reverse = r := reverseCons a l
    have hi' : i<r.length := e ▸ hi
    have p := indexTransport e i hi hi'
    cases j with
    | zero =>
      have eqi : i = l.length := Nat.succ.inj hs
      exact p.trans (appendSingletonIndex l.reverse a i hi' (eqi.trans (reverseLen l).symm))
    | succ j =>
      have hs' : i+j+1=l.length := Nat.succ.inj hs
      have j' : j<l.length := Nat.lt_of_succ_lt_succ hj
      have i' : i<l.length := hs' ▸ Nat.lt_succ_of_le (Nat.le_add_right i j)
      have hir : i<l.reverse.length := (reverseLen l).symm ▸ i'
      exact p.trans ((List.getElem_append_left hir).trans (ih i j hir j' hs'))
end Peanlib.ScopeIco

namespace Peanlib.ScopeIco

theorem anti_exact_swap {n : Nat} : (List.Nat.antidiagonal n).map Prod.swap = (List.Nat.antidiagonal n).reverse := by
  let f := @Prod.swap Nat Nat
  apply listExt
  · exact (mapLen f (List.Nat.antidiagonal n)).trans (reverseLen (List.Nat.antidiagonal n)).symm
  · intro i hi hj
    have ho : i < (List.Nat.antidiagonal n).length := (mapLen f (List.Nat.antidiagonal n)) ▸ hi
    let j := n-i
    have h0 : i ≤ n := Nat.le_of_lt_succ (antiLive n i ho)
    have hs : i+j=n := (subGraph i n).1 h0
    have hjn : j≤n := Nat.le.intro ((Nat.add_comm j i).trans hs)
    have hj' : j<n+1 := Nat.lt_succ_of_le hjn
    have hjo : j < (List.Nat.antidiagonal n).length := (antiLen n).symm ▸ hj'
    have hsum : i+j+1=(List.Nat.antidiagonal n).length := (congrArg Nat.succ hs).trans (antiLen n).symm
    rw [mapIndex f (List.Nat.antidiagonal n) i hi ho, antiIndex n i ho, reverseIndexSum (List.Nat.antidiagonal n) i j hj hjo hsum, antiIndex n j hjo]
    exact congrArg (Prod.mk j) ((Replay.arithmetic n i j (n-j) (antiLive n i ho) (subGraph i n) (subGraph j n)).symm)
end Peanlib.ScopeIco
#print axioms Peanlib.ScopeIco.anti_exact_swap
