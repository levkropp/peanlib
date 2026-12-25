import GraphSupport
namespace Peanlib.FinCastSubSupport
set_option autoImplicit false
theorem subModBound {n i j : Nat} (hij : i < j) (hjn : j < n) : (n-i+j)%n < n-i := by
  have hin := Nat.lt_trans hij hjn
  have hi : i + (n-i) = n := Peanlib.SubgraphSupport.addSub (Nat.le_of_lt hin)
  have hj : i + (j-i) = j := Peanlib.SubgraphSupport.addSub (Nat.le_of_lt hij)
  have e : n + (j-i) = n-i+j := calc
    n + (j-i) = (i+(n-i))+(j-i) := congrArg (·+(j-i)) hi.symm
    _ = (n-i)+(i+(j-i)) := (congrArg (·+(j-i)) (Nat.add_comm i (n-i))).trans (Nat.add_assoc _ _ _)
    _ = n-i+j := congrArg ((n-i)+·) hj
  have hq : j-i < n-i := by
    apply Nat.lt_of_add_lt_add_left
    rw [hj, hi]
    exact hjn
  have hlt : j-i < n := Nat.lt_of_le_of_lt (Nat.sub_le j i) hjn
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j) hjn
  have em : n * ((n-i+j)/n) + (n-i+j)%n = n*1+(j-i) :=
    (Peanlib.SubgraphSupport.splitNat hn (n-i+j)).trans (e.symm.trans (congrArg (·+(j-i)) (Nat.mul_one n).symm))
  have rem := (Peanlib.Compare.splitUnique (Nat.mod_lt (n-i+j) hn) hlt em).2
  rw [rem]
  exact hq
end Peanlib.FinCastSubSupport
#print axioms Peanlib.FinCastSubSupport.subModBound
