import Mathlib.Logic.Godel.GodelBetaFunction
namespace Peanlib.CloudGodel
def supCF {m:Nat} (a:Fin m→Nat) := Nat.max m (((List.finRange m).map a).foldr Nat.max 0)+1
def coprimesCF {m:Nat} (a:Fin m→Nat) (i:Fin m) := (i.val+1)*Nat.factorial (supCF a)+1
abbrev CopTarget := ∀ {m:Nat}(a:Fin m→Nat)(i:Fin m), a i<coprimesCF a i
#print axioms supCF
#print axioms coprimesCF
end Peanlib.CloudGodel
