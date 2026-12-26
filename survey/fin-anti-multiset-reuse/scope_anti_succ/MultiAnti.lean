import FiniteExact
import Mathlib.Data.Multiset.NatAntidiagonal
namespace Peanlib.MultiAntiExact
theorem exactSucc : ∀ {n:Nat}, ((List.Nat.antidiagonal (n+1)):Multiset (Nat×Nat))=((0,n+1)::(List.Nat.antidiagonal n).map (Prod.map Nat.succ id):List (Nat×Nat)) := by
 intro n
 exact congrArg (fun l:List (Nat×Nat)=>(l:Multiset (Nat×Nat))) (@Peanlib.ScopeIco.anti_exact_succ n)
end Peanlib.MultiAntiExact
#print axioms Peanlib.MultiAntiExact.exactSucc