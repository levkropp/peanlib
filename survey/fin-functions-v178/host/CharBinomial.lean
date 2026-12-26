import NoncommBinomialFactor
namespace Peanlib.CharBinomial
open Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.PowerChooseExact Peanlib.NoncommBinomial Peanlib.NoncommBinomialFactor
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem primeCastZero {R:Type u}[Semiring R](p:Nat)[CharP R p] : (p:R)=0 := (CharP.cast_eq_zero_iff R p p).mpr ⟨1,(Nat.mul_one p).symm⟩

theorem exact_add_pow_char_of_commute {R:Type u}[Semiring R]{x y:R}(p:Nat)[hp:Fact (factorPrime p)][CharP R p](h:Commute x y) : (x+y)^p=x^p+y^p := by
  obtain ⟨r,hr⟩:=exact_exists_add_pow_prime_eq hp.out h
  rw [hr,primeCastZero p,zero_mul,zero_mul,zero_mul,add_zero]
theorem exact_add_pow_char_pow_of_commute {R:Type u}[Semiring R]{x y:R}(p n:Nat)[hp:Fact (factorPrime p)][CharP R p](h:Commute x y) : (x+y)^Nat.pow p n=x^Nat.pow p n+y^Nat.pow p n := by
  obtain ⟨r,hr⟩:=exact_exists_add_pow_prime_pow_eq hp.out h n
  rw [hr,primeCastZero p,zero_mul,zero_mul,zero_mul,add_zero]
theorem splitPower {R:Type u}[Monoid R](x:R)(p n:Nat)(hp:0<p) : x^n=x^(n%p)*(x^p)^(n/p) := by
  have he:n=n%p+p*(n/p):=(splitNat hp n).symm.trans (Nat.add_comm _ _)
  exact (congrArg (x^·) he).trans ((pow_add _ _ _).trans (congrArg (x^(n%p)*·) (pow_mul _ _ _)))
theorem exact_add_pow_eq_mul_pow_add_pow_div_char_of_commute {R:Type u}[Semiring R]{x y:R}(p n:Nat)[hp:Fact (factorPrime p)][CharP R p](h:Commute x y) : (x+y)^n=(x+y)^(n%p)*(x^p+y^p)^(n/p) :=
  (splitPower (x+y) p n (Nat.lt_trans (Nat.zero_lt_succ 0) (factorPrimeLower p hp.out))).trans (congrArg ((x+y)^(n%p)*·) (congrArg (·^(n/p)) (exact_add_pow_char_of_commute p h)))

theorem exact_add_pow_char {R:Type u}[CommSemiring R](x y:R)(p:Nat)[Fact (factorPrime p)][CharP R p] : (x+y)^p=x^p+y^p := exact_add_pow_char_of_commute p (Commute.all x y)
theorem exact_add_pow_char_pow {R:Type u}[CommSemiring R](x y:R)(p n:Nat)[Fact (factorPrime p)][CharP R p] : (x+y)^Nat.pow p n=x^Nat.pow p n+y^Nat.pow p n := exact_add_pow_char_pow_of_commute p n (Commute.all x y)
theorem exact_add_pow_eq_mul_pow_add_pow_div_char {R:Type u}[CommSemiring R](x y:R)(p n:Nat)[Fact (factorPrime p)][CharP R p] : (x+y)^n=(x+y)^(n%p)*(x^p+y^p)^(n/p) := exact_add_pow_eq_mul_pow_add_pow_div_char_of_commute p n (Commute.all x y)
end Peanlib.CharBinomial
#print axioms Peanlib.CharBinomial.exact_add_pow_char_of_commute
#print axioms Peanlib.CharBinomial.exact_add_pow_char_pow_of_commute
#print axioms Peanlib.CharBinomial.exact_add_pow_eq_mul_pow_add_pow_div_char_of_commute
#print axioms Peanlib.CharBinomial.exact_add_pow_char
#print axioms Peanlib.CharBinomial.exact_add_pow_char_pow
#print axioms Peanlib.CharBinomial.exact_add_pow_eq_mul_pow_add_pow_div_char
