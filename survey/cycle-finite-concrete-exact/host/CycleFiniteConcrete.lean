-- DRAFT: complete original list-cycle and two-point swap consequences.
-- Existing PA finite-cycle proof + actual membership witness, not arbitrary
-- permutation extensionality. No new source credit until full stock gates.
import CycleDomainCore
import ListFormPermPower
open Peanlib.SameCycleCore Peanlib.CycleDomainCore
namespace Peanlib.CycleFiniteConcrete
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {A:Type u}
abbrev IC := Replay.exportedNegative

-- Finite two-point case is the complete original swap theorem, not a
-- specialization of a differently quantified source.
section Swap
variable [DecidableEq A]

theorem nodupPairCF (a b:A)(h:a≠b):([a,b]:List A).Nodup := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)
  · intro q hq
    obtain ⟨i,eq⟩:=Peanlib.ScopeListSum.basicMemGetPA (Peanlib.MatrixDotFinite.shiftC IC) (Peanlib.MatrixDotFinite.zeroC IC) hq
    have hv:i.val=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    have hi:i=(⟨0,Nat.zero_lt_succ 0⟩:Fin [b].length):=Fin.eq_of_val_eq hv
    rw [hi] at eq
    exact fun e=>h (e.trans eq.symm)
  · intro q hq;exact False.elim (List.not_mem_nil hq)

theorem swapPairCF (a b:A):
    Peanlib.ListFormPermNative.formCF [a,b]=Peanlib.ListFormPermNative.swapEquivCF a b := rfl

end Swap

theorem exact_isCycle_swap {x y:A}[DecidableEq A](hxy:x≠y):isCycleCF (Peanlib.ListFormPermNative.swapEquivCF x y) := by
  have h:=Peanlib.ListFormPermPower.exact_isCycle_formPerm (nodupPairCF x y hxy) (Nat.le_refl 2)
  exact (swapPairCF x y) ▸ h

def isSwapCF [DecidableEq A](p:Equiv.Perm A):Prop :=
  ∃ x y:A,x≠y∧p=Peanlib.ListFormPermNative.swapEquivCF x y

theorem exact_IsSwap_isCycle {f:Equiv.Perm A}[DecidableEq A]:isSwapCF f→isCycleCF f := by
  intro h
  obtain ⟨x,y,hxy,eq⟩:=h
  exact eq.symm ▸ exact_isCycle_swap hxy

section Swap
variable [DecidableEq A]

theorem swapSelfPointCF (a x:A):(Peanlib.ListFormPermNative.swapEquivCF a a).toFun x=x := by
  change Peanlib.ListFormPermNative.swapValCF a a x=x
  by_cases h:x=a
  · exact (congrArg (Peanlib.ListFormPermNative.swapValCF a a) h).trans ((Peanlib.ListFormPermNative.swapLeftCF a a).trans h.symm)
  · exact Peanlib.ListFormPermNative.swapOutsideCF h h

theorem exact_swap_isSwap_iff {a b:A}:isSwapCF (Peanlib.ListFormPermNative.swapEquivCF a b)↔a≠b := by
  constructor
  · intro h e
    cases e
    obtain ⟨x,hx,_⟩:=exact_IsSwap_isCycle h
    exact hx (swapSelfPointCF a x)
  · intro h;exact ⟨a,b,h,rfl⟩

theorem exact_Nodup_isCycleOn_formPerm {l:List A}(h:l.Nodup):
    cycleOnCF (Peanlib.ListFormPermNative.formCF l) (fun a=>a∈l) :=
  ⟨bijInvariantCF _ (fun _=>Peanlib.ListFormPermNative.exact_formPerm_mem_iff_mem),
    fun _ hx _ hy=>Peanlib.ListFormPermPower.orbitWitnessPA h hx hy⟩

end Swap

-- Complete generic pairwise disjoint *cycles* force no repeated member.
-- The nontrivial moved-point witness is supplied by the original cycle
-- hypothesis; the actual PA finite index witness locates an offending member.
def disjointCF (f g:Equiv.Perm A):Prop :=
  ∀ x:A,f.toFun x=x∨g.toFun x=x

theorem exact_nodup_of_pairwise_disjoint_cycles {l:List (Equiv.Perm A)}
    (h1:∀ f∈l,isCycleCF f)(h2:l.Pairwise disjointCF):l.Nodup := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    obtain ⟨hpair,ht⟩:=List.pairwise_cons.mp h2
    refine List.Pairwise.cons ?_ (ih (fun f hf=>h1 f (.tail _ hf)) ht)
    intro q hq eq
    obtain ⟨i,e⟩:=Peanlib.ScopeListSum.basicMemGetPA
      (Peanlib.MatrixDotFinite.shiftC IC) (Peanlib.MatrixDotFinite.zeroC IC) hq
    have hm:=Peanlib.ScopeListSum.basicGetMemPA (Peanlib.MatrixDotFinite.unshiftC IC) l i
    have he:l.get i=a:=e.trans eq.symm
    have hself:disjointCF a a:=Eq.mp
      (congrArg (disjointCF a) he) (hpair (l.get i) hm)
    obtain ⟨x,hx,_⟩:=h1 a (Peanlib.ListFormPermNative.headMemPA a l)
    exact (hself x).elim hx hx

end Peanlib.CycleFiniteConcrete
