import ArithExpansion
import MuNativeExact
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
namespace Peanlib.ArithMu
open Peanlib.ScopeListSum Peanlib.ArithFactorization Peanlib.ArithLcm Peanlib.ArithExpansion
universe u
abbrev mu := MuNative.ScopeListSum.cleanMoebius

theorem certMuPrime (p:Nat) (hp:factorPrime p) : mu p=-1 := by
  apply Decidable.byContradiction
  intro bad
  apply MuProjection.exportedNegative
  intro square factorAndParity
  apply square
  intro base extras
  apply base
  intro candidate rest
  apply rest
  intro start rest
  apply rest
  intro transfer rest
  apply rest
  intro promote rest
  apply rest
  intro strip rest
  apply rest
  intro stop rest
  apply rest
  intro nonunit rest
  apply rest
  intro quot rest
  apply rest
  intro two primeDvd
  let laws : MuNative.ScopeListSum.SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
  apply extras
  intro primeLaw rest
  exact bad (MuNative.ScopeListSum.moebiusPrimeValue laws primeLaw p hp)

theorem certMuRange (n:Nat) : mu n=0 ∨ mu n=1 ∨ mu n=-1 := by
  apply Decidable.byContradiction
  intro bad
  apply MuProjection.exportedNegative
  intro square factorAndParity
  apply square
  intro base extras
  apply base
  intro candidate rest
  apply rest
  intro start rest
  apply rest
  intro transfer rest
  apply rest
  intro promote rest
  apply rest
  intro strip rest
  apply rest
  intro stop rest
  apply rest
  intro nonunit rest
  apply rest
  intro quot rest
  apply rest
  intro two primeDvd
  exact bad (MuNative.ScopeListSum.moebiusEqOr ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩ n)

theorem castZeroCF {R:Type u} [CommRing R] : ((0:Int):R)=0 :=
  (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero

theorem castNegOneCF {R:Type u} [CommRing R] : ((-1:Int):R)= @Neg.neg R (AddGroupWithOne.toNeg (self:=inferInstance)) (1:R) :=
  (AddGroupWithOne.intCast_negSucc 0).trans (congrArg Neg.neg Nat.cast_one)

theorem smallMulCast {R:Type u} [CommRing R] (a b:Int)
    (ha:a=0∨a=1∨a=-1) (hb:b=0∨b=1∨b=-1) : ((a*b:Int):R)=(a:R)*(b:R) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | change ((0:Int):R)=_ ; rw [castZeroCF] ; first | rfl | rw [zero_mul] | rw [mul_zero]
    | change ((1:Int):R)=_ ; rw [Int.cast_one] ; first | rw [one_mul] | rw [castNegOneCF,neg_mul,mul_neg,neg_neg,one_mul]
    | change ((-1:Int):R)=_ ; rw [castNegOneCF] ; first | rw [Int.cast_one,one_mul] | rw [Int.cast_one,mul_one]

def muWeighted {R:Type u} [CommRing R] (f:@ZeroHom Nat R ⟨0⟩ inferInstance) : @ZeroHom Nat R ⟨0⟩ inferInstance :=
  ⟨fun n=>(mu n:R)*f.toFun n,by rw [f.map_zero',mul_zero]⟩

theorem muWeightedMult {R:Type u} [CommRing R] {f:@ZeroHom Nat R ⟨0⟩ inferInstance} (hf:MultCF f) : MultCF (muWeighted f) := by
  have hm := MuNative.ScopeListSum.digits_exact_mult
  constructor
  · change (mu 1:R)*f.toFun 1=1
    have hm1 : mu 1=1 := hm.1
    rw [hm1,Int.cast_one,hf.1,one_mul]
  · intro a b cop
    change (mu (a*b):R)*f.toFun (a*b)=((mu a:R)*f.toFun a)*((mu b:R)*f.toFun b)
    have hmul : mu (a*b)=mu a*mu b := hm.2 cop
    rw [hmul,smallMulCast _ _ (certMuRange a) (certMuRange b),hf.2 cop]
    exact (mul_assoc _ _ _).trans ((congrArg ((mu a:R)*·) ((mul_assoc _ _ _).symm.trans ((congrArg (·*f.toFun b) (mul_comm _ _)).trans (mul_assoc _ _ _)))).trans (mul_assoc _ _ _).symm)

theorem exactOneSub {R:Type u} [CommRing R] (f:@ZeroHom Nat R ⟨0⟩ inferInstance) (hf:MultCF f) {n:Nat} (hn:cleanSquarefree n) :
    foldCF (fun p=>1-f.toFun p) (cleanPrimeFactorsList n).dedup=
    foldS (fun d=>(mu d:R)*f.toFun d) (divList n) := by
  have h := exactSquarefreeOneAdd (muWeightedMult hf) hn
  have eq := foldCongr (fun p=>1-f.toFun p) (fun p=>1+(muWeighted f).toFun p) (cleanPrimeFactorsList n).dedup (fun p hp=>by
    change 1-f.toFun p=1+(mu p:R)*f.toFun p
    rw [certMuPrime p (certPrimeMem ((factorDedupMem _ _).mp hp)),castNegOneCF,neg_mul,one_mul,sub_eq_add_neg])
  exact eq.trans h
end Peanlib.ArithMu
#print axioms Peanlib.ArithMu.exactOneSub


