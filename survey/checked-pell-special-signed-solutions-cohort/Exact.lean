import SignedPellSupport
namespace Peanlib.SpecialSignedPellExact
open Peanlib.SpecialSignedPell Peanlib.CheckedPellRecurrence
theorem exactZd {a:Nat}(a1:1<a)(b:Zsqrtd (Int.ofNat (a*a-1)))(h:qLe qOne b)(hp:Pell.IsPell b) : ∃ n,b=pellZdClean a a1 n := exactSigned a a1 b h hp
theorem exactLem {a:Nat}(a1:1<a)(n:Nat)(b:Zsqrtd (Int.ofNat (a*a-1)))(h:qLe qOne b)(hp:Pell.IsPell b)(_bound:qLe b (pellZdClean a a1 n)) : ∃ n,b=pellZdClean a a1 n := exactSigned a a1 b h hp
end Peanlib.SpecialSignedPellExact
#print axioms Peanlib.SpecialSignedPellExact.exactZd
#print axioms Peanlib.SpecialSignedPellExact.exactLem
