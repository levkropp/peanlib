import NatFindPA
import Mathlib.Order.Nat
namespace Peanlib.NatLeastFind
theorem least (cert:Peanlib.FinPredicate.Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) :
    p (Peanlib.NatFindClean.find p h) ∧ ∀ i,p i→Peanlib.NatFindClean.find p h≤i :=
  ⟨Peanlib.NatFindPA.spec cert p h,Peanlib.NatFindPA.leOfPos cert p h⟩
end Peanlib.NatLeastFind
#print axioms Peanlib.NatLeastFind.least
