import FiniteExact
import Mathlib.Data.Multiset.NatAntidiagonal
namespace Peanlib.MultiAntiExact
theorem exactZero : ((List.Nat.antidiagonal 0):Multiset (Nat×Nat))=([(0,0)]:List (Nat×Nat)) := congrArg (fun l:List (Nat×Nat)=>(l:Multiset (Nat×Nat))) Peanlib.ScopeIco.anti_exact_zero
end Peanlib.MultiAntiExact
#print axioms Peanlib.MultiAntiExact.exactZero