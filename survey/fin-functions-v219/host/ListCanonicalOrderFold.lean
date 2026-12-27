import ListOrderSublistExtrema
import ListPermRotateFold
open Peanlib.ListAntiFold Peanlib.ListFinitePredPower Peanlib.ListRelFold Peanlib.ListOrderFold Peanlib.ListOrderSublistExtrema Peanlib.ListPermRotateFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListCanonicalOrderFold
universe u v
set_option maxHeartbeats 0

-- Extract a selected factor by its certified bounded PA coordinate, then
-- transfer its lower bound through the full product with nonnegative factors.
section OrderedMul
variable {M:Type u}[CommMonoid M][Preorder M][IsOrderedMonoid M]
theorem singleProdIndexedPA (l:List M)(h:∀ x∈l,(1:M)≤x)(i:Nat)(hi:i<l.length):l.get ⟨i,hi⟩≤l.prod := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    have ht:∀ x∈l,(1:M)≤x:=fun x hx=>h x (.tail _ hx)
    cases i with
    | zero=>
      have hz:=IsOrderedMonoid.mul_le_mul_right 1 l.prod (exact_one_le_prod_of_one_le ht) a
      rw [mul_one] at hz
      exact hz
    | succ i=>
      have hj:i<l.length:=(nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr hi))
      have hz:=IsOrderedMonoid.mul_le_mul_left 1 a (h a (.head _)) l.prod
      rw [one_mul] at hz
      exact le_trans (ih ht i hj) hz

theorem exact_single_le_prod {l:List M}(hl₁:∀ x∈l,(1:M)≤x):∀ x∈l,x≤l.prod := by
  intro x hx
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC C) (zeroC C) hx
  exact e ▸ singleProdIndexedPA l hl₁ i.val i.isLt

theorem exact_one_lt_prod_of_one_lt : ∀ l:List M,(∀ x∈l,(1:M)<x)→l≠[]→1<l.prod := by
  intro l h hn
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>
    let iz:Fin (a::l).length:=⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩
    exact one_lt_mul_of_lt_of_le' (h _ (basicGetMemPA (unshiftC C) (a::l) iz)) (exact_one_le_prod_of_one_le (fun x hx=>(h x (.tail _ hx)).le))
end OrderedMul

section OrderedAdd
variable {M:Type u}[AddCommMonoid M][Preorder M][IsOrderedAddMonoid M]
theorem sumNonnegativePA (l:List M)(h:∀ x∈l,(0:M)≤x):0≤l.sum :=
  foldPredIndexedPA (·+·) 0 (fun x=>(0:M)≤x) (fun a b ha hb=>Left.add_nonneg ha hb) (le_refl _) l (fun i=>h _ (basicGetMemPA (unshiftC C) l i))

theorem singleSumIndexedPA (l:List M)(h:∀ x∈l,(0:M)≤x)(i:Nat)(hi:i<l.length):l.get ⟨i,hi⟩≤l.sum := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    have ht:∀ x∈l,(0:M)≤x:=fun x hx=>h x (.tail _ hx)
    cases i with
    | zero=>
      have hz:=IsOrderedAddMonoid.add_le_add_right 0 l.sum (sumNonnegativePA l ht) a
      rw [add_zero] at hz
      exact hz
    | succ i=>
      have hj:i<l.length:=(nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr hi))
      have hz:=IsOrderedAddMonoid.add_le_add_left 0 a (h a (.head _)) l.sum
      rw [zero_add] at hz
      exact le_trans (ih ht i hj) hz

theorem exact_single_le_sum {l:List M}(hl₁:∀ x∈l,(0:M)≤x):∀ x∈l,x≤l.sum := by
  intro x hx
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC C) (zeroC C) hx
  exact e ▸ singleSumIndexedPA l hl₁ i.val i.isLt
end OrderedAdd

section OneZero
variable {M:Type u}[CommMonoid M][PartialOrder M][IsOrderedMonoid M]
theorem exact_all_one_of_le_one_le_of_prod_eq_one {l:List M}(hl₁:∀ x∈l,(1:M)≤x)(hl₂:l.prod=1){x:M}(hx:x∈l):x=1 :=
  le_antisymm (hl₂ ▸ exact_single_le_prod hl₁ x hx) (hl₁ x hx)

theorem onePowCF (n:Nat):(1:M)^n=1 := by
  induction n with | zero=>exact pow_zero _ | succ n ih=>exact (pow_succ _ _).trans ((congrArg (·*1) ih).trans (mul_one 1))

theorem exact_prod_eq_one_iff [CanonicallyOrderedMul M]{l:List M}:l.prod=1↔∀ x∈l,x=(1:M) := by
  constructor
  · intro h x hx
    exact exact_all_one_of_le_one_le_of_prod_eq_one (fun y _=>(one_mul y) ▸ (CanonicallyOrderedMul.le_self_mul 1 y)) h hx
  · intro h
    exact (exact_prod_eq_pow_card l 1 h).trans (onePowCF l.length)
end OneZero

section ZeroSum
variable {M:Type u}[AddCommMonoid M][PartialOrder M][IsOrderedAddMonoid M][CanonicallyOrderedAdd M]
theorem nsmulZeroCF (n:Nat):n•(0:M)=0 := by
  induction n with | zero=>exact zero_nsmul _ | succ n ih=>exact (succ_nsmul _ _).trans ((congrArg (·+0) ih).trans (add_zero 0))

theorem exact_sum_eq_zero_iff {l:List M}:l.sum=0↔∀ x∈l,x=(0:M) := by
  constructor
  · intro h x hx
    have all:∀ y∈l,(0:M)≤y:=fun y _=>(zero_add y) ▸ (CanonicallyOrderedAdd.le_self_add 0 y)
    exact le_antisymm (h ▸ exact_single_le_sum all x hx) (all x hx)
  · intro h
    have e:(List.ofFn l.get)=List.ofFn (fun _:Fin l.length=>(0:M)):=ofFnPointwisePA (shiftC C) (unshiftC C) (zeroC C) l.length l.get _ (fun i=>h _ (basicGetMemPA (unshiftC C) l i))
    exact (congrArg List.sum ((ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l).symm.trans e)).trans ((constantFoldNsmulPA 0 l.length).trans (nsmulZeroCF l.length))
end ZeroSum

section CanonicalMul
variable {M:Type u}[Monoid M][Preorder M][CanonicallyOrderedMul M]
theorem canonicalProdIndexedPA (l:List M)(i:Nat)(hi:i<l.length):l.get ⟨i,hi⟩≤l.prod := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with
    | zero=>exact CanonicallyOrderedMul.le_self_mul _ _
    | succ i=>exact le_trans (ih i ((nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr hi)))) (CanonicallyOrderedMul.le_mul_self _ _)

theorem exact_le_prod_of_mem {xs:List M}{x:M}(h₁:x∈xs):x≤xs.prod := by
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC C) (zeroC C) h₁
  exact e ▸ canonicalProdIndexedPA xs i.val i.isLt

theorem takeProdStepPA (L:List M)(n:Nat):(L.take n).prod≤(L.take (n+1)).prod := by
  cases Nat.lt_or_ge n L.length with
  | inl h=>
    rw [takeStepPA L n h]
    change (L.take n).foldr (·*·) 1≤(L.take n++[L.get ⟨n,h⟩]).foldr (·*·) 1
    rw [foldSnocCF (·*·) 1 one_mul mul_one mul_assoc]
    exact CanonicallyOrderedMul.le_self_mul _ _
  | inr h=>rw [takeGECF L n h,takeGECF L (n+1) (Nat.le_trans h (Nat.le_succ n))]

theorem takeProdGapPA (L:List M)(i k:Nat):(L.take i).prod≤(L.take (i+k)).prod := by
  induction k with
  | zero=>exact le_refl _
  | succ k ih=>exact le_trans ih (takeProdStepPA L (i+k))

theorem exact_monotone_prod_take (L:List M):Monotone (fun i:Nat=>(L.take i).prod) := by
  intro i j hij
  obtain ⟨k,e⟩:=Nat.le.dest hij
  exact e ▸ takeProdGapPA L i k

end CanonicalMul

section CanonicalAdd
variable {M:Type u}[AddMonoid M][Preorder M][CanonicallyOrderedAdd M]
theorem canonicalSumIndexedPA (l:List M)(i:Nat)(hi:i<l.length):l.get ⟨i,hi⟩≤l.sum := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with
    | zero=>exact CanonicallyOrderedAdd.le_self_add _ _
    | succ i=>exact le_trans (ih i ((nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr hi)))) (CanonicallyOrderedAdd.le_add_self _ _)

theorem exact_le_sum_of_mem {xs:List M}{x:M}(h₁:x∈xs):x≤xs.sum := by
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC C) (zeroC C) h₁
  exact e ▸ canonicalSumIndexedPA xs i.val i.isLt

theorem takeSumStepPA (L:List M)(n:Nat):(L.take n).sum≤(L.take (n+1)).sum := by
  cases Nat.lt_or_ge n L.length with
  | inl h=>
    rw [takeStepPA L n h]
    change (L.take n).foldr (·+·) 0≤(L.take n++[L.get ⟨n,h⟩]).foldr (·+·) 0
    rw [foldSnocCF (·+·) 0 zero_add add_zero add_assoc]
    exact CanonicallyOrderedAdd.le_self_add _ _
  | inr h=>rw [takeGECF L n h,takeGECF L (n+1) (Nat.le_trans h (Nat.le_succ n))]

theorem takeSumGapPA (L:List M)(i k:Nat):(L.take i).sum≤(L.take (i+k)).sum := by
  induction k with
  | zero=>exact le_refl _
  | succ k ih=>exact le_trans ih (takeSumStepPA L (i+k))

theorem exact_monotone_sum_take (L:List M):Monotone (fun i:Nat=>(L.take i).sum) := by
  intro i j hij
  obtain ⟨k,e⟩:=Nat.le.dest hij
  exact e ▸ takeSumGapPA L i k

end CanonicalAdd
#print axioms exact_single_le_prod
#print axioms exact_single_le_sum
#print axioms exact_one_lt_prod_of_one_lt
#print axioms exact_all_one_of_le_one_le_of_prod_eq_one
#print axioms exact_prod_eq_one_iff
#print axioms exact_sum_eq_zero_iff
#print axioms exact_le_prod_of_mem
#print axioms exact_le_sum_of_mem
#print axioms exact_monotone_prod_take
#print axioms exact_monotone_sum_take
end Peanlib.ListCanonicalOrderFold
