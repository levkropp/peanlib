import ListBagClean
import Mathlib.Data.List.Intervals
namespace Peanlib.ListIcoBag
open Peanlib.FinTableBase
abbrev SubGraph (a b d:Nat) := NPair (NLe a b→a+d=b) (NLe b a→d=0)
abbrev MemGraph (a d x:Nat) := NEx fun i=>NPair (NLt i d) (x=a+i)
abbrev Cert := ∀ n m l d e x:Nat,SubGraph n m d→SubGraph m l e→MemGraph n d x→MemGraph m e x→False
theorem subZero {x y:Nat} (h:x≤y) : x-y=0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))
theorem subCode (a b:Nat) : SubGraph a b (b-a) := by
  intro no
  apply no
  · intro h
    obtain ⟨z,e⟩ := Nat.le.dest ((nLeIff _ _).mp h)
    exact (congrArg (Nat.add a) (readSub e)).symm.trans e
  · intro h
    exact subZero ((nLeIff _ _).mp h)
theorem rangeOrigin (a d x:Nat) (h:x∈List.range' a d) : ∃ i:Nat,i<d ∧ x=a+i := by
  induction d generalizing a with
  | zero => cases h
  | succ d ih =>
    change x∈a::List.range' (a+1) d at h
    cases h with
    | head => exact ⟨0,Nat.succ_pos _,rfl⟩
    | tail _ h =>
      obtain ⟨i,hi,e⟩ := ih (a+1) h
      exact ⟨i+1,Nat.succ_lt_succ hi,e.trans (Nat.succ_add a i)⟩
theorem memCode (a b x:Nat) (h:x∈List.Ico a b) : MemGraph a (b-a) x := by
  obtain ⟨i,hi,e⟩ := rangeOrigin a (b-a) x h
  exact fun no=>no i (fun both=>both ((nLtIff _ _).mpr hi) e)
theorem elemFalse (x:Nat) (l:List Nat) (h:x∉l) : @List.elem Nat instBEqOfDecidableEq x l=false := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.elem.eq_2]
    change (bif @BEq.beq Nat instBEqOfDecidableEq x y then true else @List.elem Nat instBEqOfDecidableEq x l)=false
    cases e:(@BEq.beq Nat instBEqOfDecidableEq x y) with
    | false => exact ih (fun hm=>h (.tail _ hm))
    | true =>
      have eq : x=y := of_decide_eq_true e
      subst y
      exact False.elim (h (.head _))
theorem bagEmpty (l r:List Nat) (h:∀ a∈l,a∉r) : @Peanlib.ListBagClean.bagCF Nat instBEqOfDecidableEq l r=[] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      change (if @List.elem Nat instBEqOfDecidableEq a (b::r) then a::(@Peanlib.ListBagClean.bagCF Nat instBEqOfDecidableEq l (@List.erase Nat instBEqOfDecidableEq (b::r) a)) else @Peanlib.ListBagClean.bagCF Nat instBEqOfDecidableEq l (b::r))=[]
      have e := elemFalse a (b::r) (h a (.head _))
      rw [if_neg (fun hp=>Bool.noConfusion (e.symm.trans hp))]
      exact ih (fun a ha=>h a (.tail _ ha))
theorem bagConsecutive (cert:Cert) (n m l:Nat) :
    @Peanlib.ListBagClean.bagCF Nat instBEqOfDecidableEq (List.Ico n m) (List.Ico m l)=[] := by
  apply bagEmpty
  intro x h hx
  exact cert n m l (m-n) (l-m) x (subCode n m) (subCode m l) (memCode n m x h) (memCode m l x hx)
end Peanlib.ListIcoBag
#print axioms Peanlib.ListIcoBag.subZero
#print axioms Peanlib.ListIcoBag.subCode
#print axioms Peanlib.ListIcoBag.rangeOrigin
#print axioms Peanlib.ListIcoBag.memCode
#print axioms Peanlib.ListIcoBag.elemFalse
#print axioms Peanlib.ListIcoBag.bagEmpty
#print axioms Peanlib.ListIcoBag.bagConsecutive

