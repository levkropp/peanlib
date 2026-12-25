namespace Peanlib.ScopeListSum

theorem multiSumPerm {l r : List Nat} (h : l.Perm r) : sumNat l=sumNat r := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (a+·) ih
  | swap a b l => exact (Nat.add_assoc b a (sumNat l)).symm.trans ((congrArg (·+sumNat l) (Nat.add_comm b a)).trans (Nat.add_assoc _ _ _))
  | trans h g ih jh => exact ih.trans jh

theorem multiProdFacPerm {l r : List Nat} (h : l.Perm r) : prodNat (l.map MultiFac)=prodNat (r.map MultiFac) := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (MultiFac a*·) ih
  | swap a b l => exact (mulAssoc (MultiFac b) (MultiFac a) (prodNat (l.map MultiFac))).symm.trans ((congrArg (·*prodNat (l.map MultiFac)) (Nat.mul_comm (MultiFac b) (MultiFac a))).trans (mulAssoc _ _ _))
  | trans h g ih jh => exact ih.trans jh

theorem multiListPerm {l r : List Nat} (h : l.Perm r) : cleanListMulti l=cleanListMulti r :=
  (multiClosedForm l).trans ((congrArg₂ Nat.div (congrArg MultiFac (multiSumPerm h)) (multiProdFacPerm h)).trans (multiClosedForm r).symm)

def cleanSetMulti (m : Multiset Nat) : Nat := Quot.liftOn m cleanListMulti (fun _ _ h=>multiListPerm h)
def cleanSetSum (m : Multiset Nat) : Nat := Quot.liftOn m sumNat (fun _ _ h=>multiSumPerm h)
def cleanSetMultiCons (x : Nat) (m : Multiset Nat) : Nat := Quot.liftOn m (fun l=>cleanListMulti (x::l)) (fun _ _ h=>multiListPerm (List.Perm.cons x h))

theorem multiListPositive (app : AppendLaw) (facTotal : MultiFactTotal) (balance : MultiBalanceLaw) (l : List Nat) : 0<cleanListMulti l := by
  have e := multiListRecValue app facTotal balance l
  apply Nat.pos_of_ne_zero
  intro hz
  have z := e.symm.trans hz
  have eq := multiTraceValue app facTotal balance l
  have eq' := (congrArg (prodNat (l.map MultiFac)*·) z).symm.trans eq
  exact (Nat.ne_of_gt (Peanlib.Compare.facPos (sumNat l))) ((Nat.mul_zero _).symm.trans eq').symm

theorem multiSetPositive (app : AppendLaw) (facTotal : MultiFactTotal) (balance : MultiBalanceLaw) (m : Multiset Nat) : 0<cleanSetMulti m := by
  induction m using Quot.ind
  rename_i l
  exact multiListPositive app facTotal balance l

theorem multiListSingleton (app : AppendLaw) (facTotal : MultiFactTotal) (balance : MultiBalanceLaw) (n : Nat) : cleanListMulti [n]=1 := by
  apply (multiListRecValue app facTotal balance [n]).trans
  change MultiChoose (0+n) n*1=1
  rw [Nat.zero_add]
  exact congrArg (·*1) (Peanlib.Compare.chooseSelf n)

theorem multiSetConsValue (app : AppendLaw) (facTotal : MultiFactTotal) (balance : MultiBalanceLaw) (x : Nat) (m : Multiset Nat) :
    cleanSetMultiCons x m=MultiChoose (x+cleanSetSum m) x*cleanSetMulti m := by
  induction m using Quot.ind
  rename_i l
  exact multiListConsValue app facTotal balance x l
end Peanlib.ScopeListSum
