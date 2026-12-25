import GraphSupport
namespace Peanlib.FinSubCastBound
theorem bound {m n a b : Nat} (ham : a<m) (hbm : b<m) (han : a<n) (h : b≤a) : (m-b+a)%m<n := by
  have he : m + (a-b) = m-b+a := calc
    m + (a-b) = (b+(m-b))+(a-b) := congrArg (·+(a-b)) (Peanlib.SubgraphSupport.addSub (Nat.le_of_lt hbm)).symm
    _ = (m-b)+(b+(a-b)) := (congrArg (·+(a-b)) (Nat.add_comm b (m-b))).trans (Nat.add_assoc _ _ _)
    _ = m-b+a := congrArg ((m-b)+·) (Peanlib.SubgraphSupport.addSub h)
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le a) ham
  have rem : (m-b+a)%m = a-b := (Peanlib.Compare.splitUnique (Nat.mod_lt _ hm) (Nat.lt_of_le_of_lt (Nat.sub_le a b) ham) ((Peanlib.SubgraphSupport.splitNat hm (m-b+a)).trans (he.symm.trans (congrArg (·+(a-b)) (Nat.mul_one m).symm)))).2
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq rem) (Nat.lt_of_le_of_lt (Nat.sub_le a b) han)
end Peanlib.FinSubCastBound
#print axioms Peanlib.FinSubCastBound.bound
