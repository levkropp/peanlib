import CharBinomial
namespace Peanlib.CharSubBinomial
open Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.PowerChooseExact Peanlib.NoncommBinomial Peanlib.NoncommBinomialFactor Peanlib.CharBinomial
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rsub {R:Type u}[r:Ring R](x y:R) : R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub.sub x y
def rneg {R:Type u}[r:Ring R](x:R) : R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg.neg x

theorem rsubAddCancel {R:Type u}[r:Ring R](x y:R) : rsub (x+y) y=x := by
  letI : Sub R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub
  letI : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
  change (x+y)-y=x
  exact add_sub_cancel_right x y

theorem rsubAddCancel' {R:Type u}[r:Ring R](x y:R) : rsub x y+y=x := by
  letI : Sub R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub
  letI : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
  change x-y+y=x
  exact sub_add_cancel x y

theorem subCommute {R:Type u}[r:Ring R]{x y:R}(h:Commute x y) : Commute (rsub x y) y := by
  letI : Sub R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toSub
  letI : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
  change (x-y)*y=y*(x-y)
  rw [sub_mul,mul_sub,h.eq]

theorem exact_sub_pow_char_of_commute {R:Type u}[Ring R]{x y:R}(p:Nat)[Fact (factorPrime p)][CharP R p](h:Commute x y) : (rsub x y)^p=rsub (x^p) (y^p) := by
  have he:((rsub x y)^p)+(y^p)=x^p:=(exact_add_pow_char_of_commute p (subCommute h)).symm.trans (congrArg (·^p) (rsubAddCancel' x y))
  exact (rsubAddCancel ((rsub x y)^p) (y^p)).symm.trans (congrArg (fun z=>rsub z (y^p)) he)
theorem exact_sub_pow_char_pow_of_commute {R:Type u}[Ring R]{x y:R}(p n:Nat)[Fact (factorPrime p)][CharP R p](h:Commute x y) : (rsub x y)^Nat.pow p n=rsub (x^Nat.pow p n) (y^Nat.pow p n) := by
  have he:((rsub x y)^Nat.pow p n)+(y^Nat.pow p n)=x^Nat.pow p n:=(exact_add_pow_char_pow_of_commute p n (subCommute h)).symm.trans (congrArg (·^Nat.pow p n) (rsubAddCancel' x y))
  exact (rsubAddCancel ((rsub x y)^Nat.pow p n) (y^Nat.pow p n)).symm.trans (congrArg (fun z=>rsub z (y^Nat.pow p n)) he)
theorem exact_sub_pow_eq_mul_pow_sub_pow_div_char_of_commute (R:Type u)[Ring R]{x y:R}(p n:Nat)[hp:Fact (factorPrime p)][CharP R p](h:Commute x y) : (rsub x y)^n=(rsub x y)^(n%p)*(rsub (x^p) (y^p))^(n/p) :=
  (splitPower (rsub x y) p n (Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp.out))).trans (congrArg ((rsub x y)^(n%p)*·) (congrArg (·^(n/p)) (exact_sub_pow_char_of_commute p h)))

theorem exact_sub_pow_char {R:Type u}[CommRing R](x y:R){p:Nat}[Fact (factorPrime p)][CharP R p] : (rsub x y)^p=rsub (x^p) (y^p) := exact_sub_pow_char_of_commute p (Commute.all x y)
theorem exact_sub_pow_char_pow {R:Type u}[CommRing R](x y:R)(n:Nat){p:Nat}[Fact (factorPrime p)][CharP R p] : (rsub x y)^Nat.pow p n=rsub (x^Nat.pow p n) (y^Nat.pow p n) := exact_sub_pow_char_pow_of_commute p n (Commute.all x y)
theorem exact_sub_pow_eq_mul_pow_sub_pow_div_char {R:Type u}[CommRing R](x y:R)(n:Nat){p:Nat}[Fact (factorPrime p)][CharP R p] : (rsub x y)^n=(rsub x y)^(n%p)*(rsub (x^p) (y^p))^(n/p) := exact_sub_pow_eq_mul_pow_sub_pow_div_char_of_commute R p n (Commute.all x y)

theorem negAdd {R:Type u}[r:Ring R](x:R) : rneg x+x=0 := by
  letI : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
  change -x+x=0
  exact neg_add_cancel x

theorem negFromSum {R:Type u}[r:Ring R]{x y:R}(h:x+y=0) : x=rneg y := by
  have e:x+y=rneg y+y:=h.trans (negAdd y).symm
  exact (rsubAddCancel x y).symm.trans ((congrArg (fun z=>rsub z y) e).trans (rsubAddCancel _ _))
theorem exact_neg_one_pow_char (R:Type u)[Ring R](p:Nat)[hp:Fact (factorPrime p)][CharP R p] : (rneg (1:R))^p=rneg (1:R) := by
  have hz:0<p:=Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp.out)
  apply negFromSum
  calc
    _=(rneg (1:R))^p+(1:R)^p:=congrArg ((rneg (1:R))^p+·) (one_pow p).symm
    _=(rneg (1:R)+1)^p:=(exact_add_pow_char_of_commute p (Commute.one_right _)).symm
    _=(0:R)^p:=congrArg (·^p) (negAdd (1:R))
    _=0:=zero_pow (Nat.ne_of_gt hz)
theorem exact_neg_one_pow_char_pow (R:Type u)[Ring R](p n:Nat)[hp:Fact (factorPrime p)][CharP R p] : (rneg (1:R))^Nat.pow p n=rneg (1:R) := by
  have hz:0<Nat.pow p n:=Nat.pow_pos (Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp.out))
  apply negFromSum
  calc
    _=(rneg (1:R))^Nat.pow p n+(1:R)^Nat.pow p n:=congrArg ((rneg (1:R))^Nat.pow p n+·) (one_pow _).symm
    _=(rneg (1:R)+1)^Nat.pow p n:=(exact_add_pow_char_pow_of_commute p n (Commute.one_right _)).symm
    _=(0:R)^Nat.pow p n:=congrArg (·^Nat.pow p n) (negAdd (1:R))
    _=0:=zero_pow (Nat.ne_of_gt hz)
end Peanlib.CharSubBinomial
#print axioms Peanlib.CharSubBinomial.exact_sub_pow_char_of_commute
#print axioms Peanlib.CharSubBinomial.exact_sub_pow_char_pow_of_commute
#print axioms Peanlib.CharSubBinomial.exact_sub_pow_eq_mul_pow_sub_pow_div_char_of_commute
#print axioms Peanlib.CharSubBinomial.exact_sub_pow_char
#print axioms Peanlib.CharSubBinomial.exact_sub_pow_char_pow
#print axioms Peanlib.CharSubBinomial.exact_sub_pow_eq_mul_pow_sub_pow_div_char
#print axioms Peanlib.CharSubBinomial.exact_neg_one_pow_char
#print axioms Peanlib.CharSubBinomial.exact_neg_one_pow_char_pow
