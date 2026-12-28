import DivisorPairExact
import AntiListExact
namespace Peanlib.PowerAnti
set_option maxHeartbeats 0
theorem mapMem {α β:Type} (f:α→β) (l:List α) (x:β) : x∈l.map f → ∃ a∈l,f a=x := by
  induction l with
  | nil => intro h;cases h
  | cons a l ih =>
    intro h
    cases h with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ h => obtain ⟨b,h,e⟩ := ih h; exact ⟨b,.tail _ h,e⟩
theorem mulAssocCF (a b c:Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]
theorem powAddCF (q a:Nat) : ∀ b:Nat, Nat.pow q (a+b)=Nat.pow q a*Nat.pow q b := by
  intro b; induction b with
  | zero => rw [Nat.add_zero]; exact (Nat.mul_one _).symm
  | succ b ih => change Nat.pow q (a+b)*q=Nat.pow q a*(Nat.pow q b*q); rw [ih,mulAssocCF]
theorem powAntiSubset {q:Nat} (hq:1<q) (k:Nat) :
    ∀ ⦃x:Nat×Nat⦄,
    x∈(List.Nat.antidiagonal k).map (fun v=>(Nat.pow q v.1,Nat.pow q v.2)) →
    x∈Peanlib.ScopeListSum.divisorPairList (Nat.pow q k) := by
  intro x hx
  obtain ⟨v,hv,e⟩:=mapMem _ _ _ hx
  rw [←e]
  have sum := Peanlib.ScopeIco.anti_exact_mem.mp hv
  apply Peanlib.ScopeListSum.digits_exact_mem.mpr
  exact ⟨(powAddCF q v.1 v.2).symm.trans (congrArg (Nat.pow q) sum),Nat.ne_of_gt (Nat.pow_pos (Nat.lt_trans (Nat.succ_pos 0) hq))⟩
end Peanlib.PowerAnti
#print axioms Peanlib.PowerAnti.powAntiSubset
