import ListFinitePredPower
import Mathlib.Algebra.BigOperators.Ring.List
open Peanlib.ListAntiFold Peanlib.ListFinitePredPower Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListRingFold
universe u v w
set_option maxHeartbeats 0

section Commute
variable {R:Type u}[NonUnitalNonAssocSemiring R]
theorem commuteAddNative (a b c:R)(h:a*b=b*a)(k:a*c=c*a):a*(b+c)=(b+c)*a := by
  rw [mul_add,add_mul,h,k]

theorem exact_Commute_list_sum_right (a:R)(l:List R)(h:∀ b∈l,Commute a b):Commute a l.sum :=
  foldPredIndexedPA (·+·) 0 (fun b=>a*b=b*a) (commuteAddNative a) ((mul_zero a).trans (zero_mul a).symm) l (fun i=>h _ (basicGetMemPA (unshiftC C) l i))

theorem exact_Commute_list_sum_left (b:R)(l:List R)(h:∀ a∈l,Commute a b):Commute l.sum b :=
  (exact_Commute_list_sum_right b l (fun a ha=>(h a ha).symm)).symm
end Commute

section ZeroFactor
variable {M:Type u}[MonoidWithZero M]
theorem zeroFactorIndexedPA (l:List M)(i:Nat)(hi:i<l.length)(h:l.get ⟨i,hi⟩=0):l.prod=0 := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>change a=0 at h;change a*l.prod=0;rw [h,zero_mul]
    | succ i=>
      have hz:=ih i ((nLtIff _ _).mp (unshiftC C l.length i ((nLtIff _ _).mpr hi))) h
      change a*l.prod=0;rw [hz,mul_zero]

theorem exact_prod_eq_zero : ∀ {l:List M},(0:M)∈l→l.prod=0 := by
  intro l h
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC C) (zeroC C) h
  exact zeroFactorIndexedPA l i.val i.isLt e

variable [Nontrivial M][NoZeroDivisors M]
theorem noZeroFactorPA (l:List M)(h:∀ i:Fin l.length,l.get i≠0):l.prod≠0 :=
  foldPredIndexedPA (·*·) 1 (fun x=>x≠0) (fun a b ha hb hz=>(NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero hz).elim ha hb) one_ne_zero l h

theorem zeroFactorExtractIndexedPA (l:List M)(h:l.prod=0):∃ i:Fin l.length,l.get i=0 := by
  induction l with
  | nil=>exact False.elim (one_ne_zero h)
  | cons a l ih=>
    cases NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero h with
    | inl ha=>exact ⟨⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩,ha⟩
    | inr hl=>
      obtain ⟨i,hi⟩:=ih hl
      exact ⟨⟨i.val+1,(nLtIff _ _).mp (shiftC C l.length i.val ((nLtIff _ _).mpr i.isLt))⟩,hi⟩

theorem exact_prod_eq_zero_iff : ∀ {l:List M},l.prod=0↔(0:M)∈l := by
  intro l
  constructor
  · intro h
    obtain ⟨i,e⟩:=zeroFactorExtractIndexedPA l h
    exact e ▸ basicGetMemPA (unshiftC C) l i
  · exact exact_prod_eq_zero


end ZeroFactor

theorem exact_prod_ne_zero {M:Type u}[MonoidWithZero M]{l:List M}[Nontrivial M][NoZeroDivisors M](hL:(0:M)∉l):l.prod≠0 :=
  noZeroFactorPA l (fun i e=>hL (e ▸ basicGetMemPA (unshiftC C) l i))

section RingDistribute
variable {I:Type u}{R:Type v}[NonUnitalNonAssocSemiring R]
theorem exact_sum_map_mul_left (l:List I)(f:I→R)(r:R):(l.map (fun b=>r*f b)).sum=r*(l.map f).sum := by
  have e:=basicMapComposePA (shiftC C) (unshiftC C) (zeroC C) (fun b:R=>r*b) f l
  exact (congrArg List.sum e).trans ((mapFoldPA (·+·) (·+·) 0 0 (fun b:R=>r*b) zero_add add_zero add_assoc zero_add add_zero add_assoc (mul_zero r) (mul_add r) (l.map f)).symm)

theorem exact_sum_map_mul_right (l:List I)(f:I→R)(r:R):(l.map (fun b=>f b*r)).sum=(l.map f).sum*r := by
  have e:=basicMapComposePA (shiftC C) (unshiftC C) (zeroC C) (fun b:R=>b*r) f l
  exact (congrArg List.sum e).trans ((mapFoldPA (·+·) (·+·) 0 0 (fun b:R=>b*r) zero_add add_zero add_assoc zero_add add_zero add_assoc (zero_mul r) (fun a b=>add_mul a b r) (l.map f)).symm)
end RingDistribute

section RingDivisibility
variable {R:Type u}[NonUnitalSemiring R]
theorem dvdAddNative (a b c:R)(hb:a∣b)(hc:a∣c):a∣b+c := by
  obtain ⟨x,ex⟩:=hb
  obtain ⟨y,ey⟩:=hc
  exact ⟨x+y,by rw [ex,ey,mul_add]⟩

theorem exact_dvd_sum {a:R}{l:List R}(h:∀ x∈l,a∣x):a∣l.sum :=
  foldPredIndexedPA (·+·) 0 (fun x=>a∣x) (dvdAddNative a) ⟨0,(mul_zero a).symm⟩ l (fun i=>h _ (basicGetMemPA (unshiftC C) l i))
end RingDivisibility

section NegProduct
variable {M:Type u}[Monoid M][HasDistribNeg M]
theorem negOneMulCF (a:M):(-1:M)*a=-a := (neg_mul 1 a).trans (congrArg Neg.neg (one_mul a))
theorem mulNegOneCF (a:M):a*(-1:M)=-a := (mul_neg a 1).trans (congrArg Neg.neg (mul_one a))
theorem powNegOneCommCF (a:M)(n:Nat):a*((-1:M)^n)=((-1:M)^n)*a := by
  induction n with
  | zero=>rw [pow_zero,mul_one,one_mul]
  | succ n ih=>
    calc
      a*((-1:M)^(n+1))=a*(((-1:M)^n)*(-1:M)):=congrArg (a*·) (pow_succ _ _)
      _=(a*((-1:M)^n))*(-1:M):=(mul_assoc _ _ _).symm
      _=(((-1:M)^n)*a)*(-1:M):=congrArg (·*(-1:M)) ih
      _=((-1:M)^n)*(a*(-1:M)):=mul_assoc _ _ _
      _=((-1:M)^n)*((-1:M)*a):=congrArg (((-1:M)^n)*·) ((mulNegOneCF a).trans (negOneMulCF a).symm)
      _=(((-1:M)^n)*(-1:M))*a:=(mul_assoc _ _ _).symm
      _=((-1:M)^(n+1))*a:=congrArg (·*a) (pow_succ _ _).symm

theorem powNegOneStepCF (n:Nat):(-1:M)*((-1:M)^n)=(-1:M)^(n+1) :=
  (powNegOneCommCF (-1:M) n).trans (pow_succ _ _).symm

theorem negProductOfFnPA (n:Nat)(l:Fin n→M):((List.ofFn l).map Neg.neg).prod=((-1:M)^n)*(List.ofFn l).prod := by
  induction n with
  | zero=>change 1=(-1:M)^0*1;rw [pow_zero,mul_one]
  | succ n ih=>
    rw [Peanlib.ListAlternatingFold.ofFnHeadPA n l]
    let x:=l (zeroAt n)
    let r:=List.ofFn (fun i:Fin n=>l i.succ)
    change (-x)*((r.map Neg.neg).prod)=((-1:M)^(n+1))*(x*r.prod)
    rw [ih (fun i:Fin n=>l i.succ)]
    exact (congrArg (·*(((-1:M)^n)*r.prod)) (negOneMulCF x).symm).trans ((mul_assoc _ _ _).trans ((congrArg ((-1:M)*·) ((mul_assoc _ _ _).symm.trans ((congrArg (·*r.prod) (powNegOneCommCF x n)).trans (mul_assoc _ _ _)))).trans ((mul_assoc _ _ _).symm.trans (congrArg (·*(x*r.prod)) (powNegOneStepCF n)))))

theorem exact_prod_map_neg (l:List M):(l.map Neg.neg).prod=((-1:M)^l.length)*l.prod :=
by
  have h:=negProductOfFnPA l.length l.get
  rw [ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l] at h
  exact h
end NegProduct
#print axioms exact_Commute_list_sum_right
#print axioms exact_Commute_list_sum_left
#print axioms exact_prod_eq_zero
#print axioms exact_prod_eq_zero_iff
#print axioms exact_prod_ne_zero
#print axioms exact_sum_map_mul_left
#print axioms exact_sum_map_mul_right
#print axioms exact_dvd_sum
#print axioms exact_prod_map_neg
end Peanlib.ListRingFold
