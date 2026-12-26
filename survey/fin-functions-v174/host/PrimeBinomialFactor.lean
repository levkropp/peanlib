import GenericBinomial
import Exact
namespace Peanlib.PrimeBinomialFactor
open Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.PowerChooseExact Peanlib.PrimeBinomialExact
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem predSuccCF (m:Nat)(hm:0<m) : m-1+1=m := by cases m with | zero=>exact False.elim (Nat.not_lt_zero _ hm) | succ m=>rfl
theorem subPosCF {m k:Nat}(h:k<m) : 0<m-k := by
  apply Nat.pos_of_ne_zero
  intro e
  exact Nat.ne_of_lt h ((Nat.add_zero k).symm.trans ((congrArg (k+·) e).symm.trans (addSub (Nat.le_of_lt h))))
theorem BSplit {R:Type u}[CommSemiring R](m:Nat)(hm:0<m)(x y:R) : B m x y=x^m+y^m+sr (m-1) (fun i=>term m (i+1) x y) := by
  cases m with
  | zero=>exact False.elim (Nat.not_lt_zero _ hm)
  | succ m=>
    rw [BHead,srLast,termLast]
    exact (add_assoc _ _ _).symm.trans ((add_comm _ _).trans (add_assoc _ _ _).symm)

theorem chooseQuotIdentity (p m k:Nat)(hpp:0<p)(h:p∣chooseNat m k) : p*(chooseNat m k/p)=chooseNat m k :=
  (congrArg (p*(chooseNat m k/p)+·) ((dvdModClean p _).mp h)).symm.trans (splitNat hpp _)

def redTerm {R:Type u}[CommSemiring R](m p k:Nat)(x y:R) : R := x^(k-1)*y^(m-k-1)*(chooseNat m k/p:R)
def redTermSimple {R:Type u}[CommSemiring R](m p k:Nat)(x y:R) : R := x^k*y^(m-k)*(chooseNat m k/p:R)

theorem swapPairMul {R:Type u}[CommSemiring R](a b c d:R) : (a*b)*(c*d)=(a*c)*(b*d) :=
  (mul_assoc _ _ _).trans ((congrArg (a*·) ((mul_assoc _ _ _).symm.trans ((congrArg (·*d) (mul_comm b c)).trans (mul_assoc _ _ _)))).trans (mul_assoc _ _ _).symm)
theorem moveFirstMul {R:Type u}[CommSemiring R](a b c:R) : (a*b)*c=(b*c)*a := (mul_assoc _ _ _).trans (mul_comm _ _)
theorem coefficientFactor {R:Type u}[CommSemiring R](p e i:Nat)(hp:factorPrime p)(hi:i<Nat.pow p e-1)(x y:R) : term (Nat.pow p e) (i+1) x y=((p:R)*x*y)*redTerm (Nat.pow p e) p (i+1) x y := by
  let m:=Nat.pow p e
  have hpp:0<p:=Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp)
  have hmp:0<m:=Nat.pow_pos hpp
  have hik:i+1<m:=(predSuccCF m hmp) ▸ Nat.succ_lt_succ hi
  have hd:p∣chooseNat m (i+1):=dvdChoose hp (fun hz=>Nat.noConfusion hz) (Nat.ne_of_lt hik)
  have hcast:(chooseNat m (i+1):R)=(p:R)*(chooseNat m (i+1)/p:R):=(congrArg (fun k:Nat=>(k:R)) (chooseQuotIdentity p m (i+1) hpp hd).symm).trans (castMulCF _ _)
  have he:m-(i+1)>0:=subPosCF hik
  have hpY:y^(m-(i+1))=y^(m-(i+1)-1)*y:=(congrArg (y^·) (predSuccCF (m-(i+1)) he).symm).trans (pow_succ _ _)
  change term m (i+1) x y=((p:R)*x*y)*redTerm m p (i+1) x y
  unfold term redTerm
  rw [hcast,pow_succ x i,hpY]
  change _=((p:R)*x*y)*(x^i*y^(m-(i+1)-1)*(chooseNat m (i+1)/p:R))
  let c:R := (chooseNat m (i+1)/p:R)
  let X:R := x^i
  let Y:R := y^(m-(i+1)-1)
  calc
    _=((p:R)*x)*(c*X)*(Y*y) := congrArg (·*(Y*y)) ((congrArg (((p:R)*c)*·) (mul_comm X x)).trans (swapPairMul _ _ _ _))
    _=((p:R)*x*y)*((c*X)*Y) := (congrArg (((p:R)*x)*(c*X)*·) (mul_comm Y y)).trans (swapPairMul _ _ _ _)
    _=_ := congrArg (((p:R)*x*y)*·) (moveFirstMul c X Y)
theorem coefficientFactorSimple {R:Type u}[CommSemiring R](p e i:Nat)(hp:factorPrime p)(hi:i<Nat.pow p e-1)(x y:R) : term (Nat.pow p e) (i+1) x y=(p:R)*redTermSimple (Nat.pow p e) p (i+1) x y := by
  let m:=Nat.pow p e
  have hpp:0<p:=Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp)
  have hmp:0<m:=Nat.pow_pos hpp
  have hik:i+1<m:=(predSuccCF m hmp) ▸ Nat.succ_lt_succ hi
  have hd:p∣chooseNat m (i+1):=dvdChoose hp (fun hz=>Nat.noConfusion hz) (Nat.ne_of_lt hik)
  have hcast:(chooseNat m (i+1):R)=(p:R)*(chooseNat m (i+1)/p:R):=(congrArg (fun k:Nat=>(k:R)) (chooseQuotIdentity p m (i+1) hpp hd).symm).trans (castMulCF _ _)
  change term m (i+1) x y=(p:R)*redTermSimple m p (i+1) x y
  unfold term redTermSimple
  rw [hcast]
  exact (congrArg (·*y^(m-(i+1))) (mul_assoc _ _ _)).trans ((mul_assoc _ _ _).trans (congrArg ((p:R)*·) (moveFirstMul _ _ _)))

theorem rangeSuccAppend (a n:Nat) : List.range' a (n+1)=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    change a::List.range' (a+1) (n+1)=a::(List.range' (a+1) n++[a+(n+1)])
    exact congrArg (a::·) ((ih (a+1)).trans (congrArg (fun z=>List.range' (a+1) n++[z]) ((Nat.add_assoc a 1 n).trans (congrArg (a+·) (Nat.one_add n)))))
def sIoo {R:Type u}[AddMonoid R](m:Nat)(f:Nat→R) : R := ((List.range' 1 (m-1)).map f).foldr (·+·) 0
theorem srShift {R:Type u}[AddMonoid R](n:Nat)(f:Nat→R) : sr n (fun i=>f (i+1))=((List.range' 1 n).map f).foldr (·+·) 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [srLast,rangeSuccAppend,mapAppendCF]
    exact (congr2 (·+·) ih (congrArg f (Nat.one_add n).symm)).trans (foldSnocCF _ _).symm

theorem exact_add_pow_prime_pow_eq {R:Type u}[CommSemiring R]{p:Nat}(hp:factorPrime p)(x y:R)(e:Nat) : (x+y)^Nat.pow p e=x^Nat.pow p e+y^Nat.pow p e+(p:R)*x*y*sIoo (Nat.pow p e) (fun k=>redTerm (Nat.pow p e) p k x y) := by
  let m:=Nat.pow p e
  have hmp:0<m:=Nat.pow_pos (Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp))
  have hs:sr (m-1) (fun i=>term m (i+1) x y)=((p:R)*x*y)*sIoo m (fun k=>redTerm m p k x y) :=
    (srCongr _ _ _ (fun i hi=>coefficientFactor p e i hp hi x y)).trans ((srMul _ _ _).trans (congrArg (((p:R)*x*y)*·) (srShift (m-1) (fun k=>redTerm m p k x y))))
  exact (BValue m x y).symm.trans ((BSplit m hmp x y).trans (congrArg (x^m+y^m+·) hs))
theorem exact_add_pow_prime_pow_eq' {R:Type u}[CommSemiring R]{p:Nat}(hp:factorPrime p)(x y:R)(e:Nat) : (x+y)^Nat.pow p e=x^Nat.pow p e+y^Nat.pow p e+(p:R)*sIoo (Nat.pow p e) (fun k=>redTermSimple (Nat.pow p e) p k x y) := by
  let m:=Nat.pow p e
  have hmp:0<m:=Nat.pow_pos (Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp))
  have hs:sr (m-1) (fun i=>term m (i+1) x y)=(p:R)*sIoo m (fun k=>redTermSimple m p k x y) :=
    (srCongr _ _ _ (fun i hi=>coefficientFactorSimple p e i hp hi x y)).trans ((srMul _ _ _).trans (congrArg ((p:R)*·) (srShift (m-1) (fun k=>redTermSimple m p k x y))))
  exact (BValue m x y).symm.trans ((BSplit m hmp x y).trans (congrArg (x^m+y^m+·) hs))

theorem natPowOneCF (p:Nat) : Nat.pow p 1=p := Nat.one_mul _
theorem exact_add_pow_prime_eq {R:Type u}[CommSemiring R]{p:Nat}(hp:factorPrime p)(x y:R) : (x+y)^p=x^p+y^p+(p:R)*x*y*sIoo p (fun k=>redTerm p p k x y) :=
  by have h:=exact_add_pow_prime_pow_eq hp x y 1;rw [natPowOneCF] at h;exact h
theorem exact_add_pow_prime_eq' {R:Type u}[CommSemiring R]{p:Nat}(hp:factorPrime p)(x y:R) : (x+y)^p=x^p+y^p+(p:R)*sIoo p (fun k=>redTermSimple p p k x y) :=
  by have h:=exact_add_pow_prime_pow_eq' hp x y 1;rw [natPowOneCF] at h;exact h
theorem exact_exists_add_pow_prime_pow_eq {R:Type u}[CommSemiring R]{p:Nat}(hp:factorPrime p)(x y:R)(e:Nat) : ∃ r:R,(x+y)^Nat.pow p e=x^Nat.pow p e+y^Nat.pow p e+(p:R)*x*y*r :=
  ⟨sIoo (Nat.pow p e) (fun k=>redTerm (Nat.pow p e) p k x y),exact_add_pow_prime_pow_eq hp x y e⟩
theorem exact_exists_add_pow_prime_eq {R:Type u}[CommSemiring R]{p:Nat}(hp:factorPrime p)(x y:R) : ∃ r:R,(x+y)^p=x^p+y^p+(p:R)*x*y*r :=
  ⟨sIoo p (fun k=>redTerm p p k x y),exact_add_pow_prime_eq hp x y⟩

def rsub {R:Type u}[r:Ring R](x y:R) : R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub.sub x y
theorem rsubAddCancel {R:Type u}[r:Ring R](x y:R) : rsub (x+y) y=x := by
  letI : Sub R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub
  letI : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
  change (x+y)-y=x
  exact add_sub_cancel_right x y
theorem rsubThree {R:Type u}[Ring R](x y z:R) : rsub (x+y+z) y=x+z :=
  (congrArg (fun q=>rsub q y) ((add_assoc _ _ _).trans ((congrArg (x+·) (add_comm y z)).trans (add_assoc _ _ _).symm))).trans (rsubAddCancel _ _)
theorem exact_dvd_add_pow_sub_pow_of_dvd {R:Type u}[CommRing R](x y:R){p:Nat}(hp:factorPrime p){r:R}(h1:∃ a:R,x^p=r*a)(h2:∃ b:R,(p:R)*x=r*b) : ∃ c:R,rsub ((x+y)^p) (y^p)=r*c := by
  obtain ⟨u,hu⟩:=h1
  obtain ⟨v,hv⟩:=h2
  let w:=sIoo p (fun k=>redTerm p p k x y)
  have e0:(x+y)^p=x^p+y^p+(p:R)*x*y*w:=exact_add_pow_prime_eq hp x y
  refine ⟨u+v*y*w,?_⟩
  calc
    _=x^p+((p:R)*x*y)*w := (congrArg (fun q=>rsub q (y^p)) e0).trans (rsubThree _ _ _)
    _=r*u+(r*v*y)*w := congr2 (·+·) hu (congrArg (fun q=>q*y*w) hv)
    _=r*u+r*(v*y*w) := congrArg (r*u+·) ((congrArg (·*w) (mul_assoc r v y)).trans (mul_assoc _ _ _))
    _=_ := (mul_add r u _).symm
end Peanlib.PrimeBinomialFactor
#print axioms Peanlib.PrimeBinomialFactor.exact_add_pow_prime_pow_eq
#print axioms Peanlib.PrimeBinomialFactor.exact_add_pow_prime_pow_eq'