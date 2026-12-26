import ListFactory
namespace Peanlib.CRTEmptyExact
open Peanlib.CRTListFactory CRTListPA.CRTGenericList CRTListPA.ScopeListSum CRTArithPA
theorem exact {ι : Type u} (a s : ι → Nat) : (cleanListCRT a s [] List.Pairwise.nil).val=0 := by
  have hm := listUnique a s [] List.Pairwise.nil (z:=0) (fun i hi=>nomatch hi)
  have ht := listBound a s [] List.Pairwise.nil (fun i hi=>nomatch hi)
  have h0 : 0<prodMap s [] := Nat.succ_pos 0
  exact (eqBound hm h0 ht).symm
end Peanlib.CRTEmptyExact
#print axioms Peanlib.CRTEmptyExact.exact
