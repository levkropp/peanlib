-- Source-only DRAFT: complete native finite permutation powers and cycles.
-- No exact credit until actual stock raw type gates and zero saved proof.
import RemainderSupport
import Mathlib.GroupTheory.Perm.Cycle.Basic
open Peanlib.ListFormPermNative Peanlib.ListFormPermModulo Peanlib.FormPermModuloSupport Peanlib.FormPermRemainder Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.ListFormPermPower
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev IC0:=Replay.exportedNegative
abbrev MC0:=ReplayModulo.exportedNegative
variable {A:Type u}[DecidableEq A]

-- Native original Perm.instPowNat uses Nat.iterate and its inverse.
-- No equality of arbitrary maps or funext is used to build the inverse proof.
theorem iterEndStep (f:A→A)(n:Nat)(x:A):Nat.iterate f (n+1) x=f (Nat.iterate f n x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)

theorem iterLeftCF (p:Equiv.Perm A)(n:Nat)(x:A):
    Nat.iterate p.invFun n (Nat.iterate p.toFun n x)=x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [iterEndStep p.toFun n x]
    change Nat.iterate p.invFun n (p.invFun (p.toFun (Nat.iterate p.toFun n x)))=x
    rw [p.left_inv]
    exact ih x

theorem iterRightCF (p:Equiv.Perm A)(n:Nat)(x:A):
    Nat.iterate p.toFun n (Nat.iterate p.invFun n x)=x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [iterEndStep p.invFun n x]
    change Nat.iterate p.toFun n (p.toFun (p.invFun (Nat.iterate p.invFun n x)))=x
    rw [p.right_inv]
    exact ih x

def powPermCF (p:Equiv.Perm A)(n:Nat):Equiv.Perm A :=
  ⟨Nat.iterate p.toFun n,Nat.iterate p.invFun n,iterLeftCF p n,iterRightCF p n⟩
def invPermCF (p:Equiv.Perm A):Equiv.Perm A :=
  ⟨p.invFun,p.toFun,p.right_inv,p.left_inv⟩
def zpowPermCF (p:Equiv.Perm A):Int→Equiv.Perm A
  | Int.ofNat n=>powPermCF p n
  | Int.negSucc n=>invPermCF (powPermCF p (n+1))

theorem powEndStepCF (p:Equiv.Perm A)(n:Nat)(x:A):
    (powPermCF p (n+1)).toFun x=p.toFun ((powPermCF p n).toFun x) := iterEndStep p.toFun n x

theorem exact_formPerm_pow_apply_getElem (l:List A)(w:l.Nodup)(n i:Nat)(h:i<l.length):
    (powPermCF (formCF l) n).toFun (l.get ⟨i,h⟩)=
      l.get ⟨(i+n)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) h)⟩ := by
  have hp:0<l.length:=Nat.lt_of_le_of_lt (Nat.zero_le i) h
  induction n with
  | zero=>exact getEqOfIndex h _ (fmSmallPA MC0 h).symm
  | succ n ih=>
    have hr:(i+n)%l.length<l.length:=Nat.mod_lt _ hp
    calc
      _=(formCF l).toFun ((powPermCF (formCF l) n).toFun (l.get ⟨i,h⟩)) := powEndStepCF _ _ _
      _=(formCF l).toFun (l.get ⟨(i+n)%l.length,hr⟩) := congrArg (formCF l).toFun ih
      _=l.get ⟨(((i+n)%l.length)+1)%l.length,Nat.mod_lt _ hp⟩ := exact_formPerm_apply_getElem l w _ hr
      _=l.get ⟨(i+(n+1))%l.length,Nat.mod_lt _ hp⟩ :=
        getEqOfIndex _ _ ((modSuccPA hp (i+n)).trans (congrArg (·%l.length) (Nat.add_assoc i n 1)))

theorem exact_formPerm_pow_apply_head (x:A)(l:List A)(h:(x::l).Nodup)(n:Nat):
    (powPermCF (formCF (x::l)) n).toFun x=
      (x::l).get ⟨n%(x::l).length,Nat.mod_lt _ (Nat.succ_pos l.length)⟩ :=
  (exact_formPerm_pow_apply_getElem (x::l) h n 0 ((nLtIff _ _).mp (zeroC IC0 l.length))).trans
    (getEqOfIndex _ _ (congrArg (·%(x::l).length) (Nat.zero_add n)))

theorem powMemCF (l:List A)(n:Nat){x:A}(hx:x∈l):(powPermCF (formCF l) n).toFun x∈l := by
  induction n with
  | zero=>exact hx
  | succ n ih=>rw [powEndStepCF];exact exact_formPerm_apply_mem_of_mem ih

theorem powMemOfCF (l:List A)(n:Nat){x:A}(hx:(powPermCF (formCF l) n).toFun x∈l):x∈l := by
  induction n with
  | zero=>exact hx
  | succ n ih=>apply ih;rw [powEndStepCF] at hx;exact exact_mem_of_formPerm_apply_mem hx

theorem exact_form_perm_zpow_apply_mem_imp_mem (l:List A)(x:A)(hx:x∈l)(n:Int):
    (zpowPermCF (formCF l) n).toFun x∈l := by
  cases n with
  | ofNat n=>exact powMemCF l n hx
  | negSucc n=>
    have h : (powPermCF (formCF l) (n+1)).toFun ((powPermCF (formCF l) (n+1)).invFun x)∈l :=
      ((powPermCF (formCF l) (n+1)).right_inv x).symm ▸ hx
    exact powMemOfCF l (n+1) h

-- Full native SameCycle and IsCycle shapes are the signed-iterate witness.
def sameCycleCF (p:Equiv.Perm A)(x y:A):Prop:=∃ k:Int,(zpowPermCF p k).toFun x=y
def isCycleCF (p:Equiv.Perm A):Prop:=∃ x:A,p.toFun x≠x∧∀ ⦃y:A⦄,p.toFun y≠y→sameCycleCF p x y

-- Construct an actual nonnegative exponent for any two finite listed elements.
-- Its residue is the target index, including wraparound.
theorem orbitWitnessPA {l:List A}(h:l.Nodup){x y:A}(hx:x∈l)(hy:y∈l):sameCycleCF (formCF l) x y := by
  obtain ⟨i,ei⟩:=basicMemGetPA (shiftC IC0) (zeroC IC0) hx
  obtain ⟨j,ej⟩:=basicMemGetPA (shiftC IC0) (zeroC IC0) hy
  let n:=l.length+j.val-i.val
  have hle:i.val≤l.length+j.val:=Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_right _ _)
  have e:i.val+n=l.length+j.val:=feAddSubCF hle
  have er:(i.val+n)%l.length=j.val:=(congrArg (·%l.length) e).trans (fmAddPA MC0 j.isLt)
  refine ⟨Int.ofNat n,?_⟩
  change (powPermCF (formCF l) n).toFun x=y
  exact (congrArg (powPermCF (formCF l) n).toFun ei.symm).trans
    ((exact_formPerm_pow_apply_getElem l h n i.val i.isLt).trans ((getEqOfIndex _ j.isLt er).trans ej))

theorem exact_isCycle_formPerm {l:List A}(hl:l.Nodup)(hn:2≤l.length):isCycleCF (formCF l) := by
  cases l with
  | nil=>exact False.elim (Nat.not_succ_le_zero _ hn)
  | cons a l=>
    have h:=headMemPA a l
    exact ⟨a,(exact_formPerm_apply_mem_ne_self_iff (a::l) hl a h).mpr hn,fun _ e=>orbitWitnessPA hl h (exact_mem_of_formPerm_apply_ne e)⟩

theorem pairwiseAllCF {R:A→A→Prop}(l:List A)(h:∀ a∈l,∀ b∈l,R a b):l.Pairwise R := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>exact .cons (fun b hb=>h a (headMemPA a l) b (.tail _ hb)) (ih (fun a ha b hb=>h a (.tail _ ha) b (.tail _ hb)))

theorem exact_pairwise_sameCycle_formPerm {l:List A}(hl:l.Nodup)(hn:2≤l.length):
    l.Pairwise (sameCycleCF (formCF l)) :=
  pairwiseAllCF l (fun a ha b hb=>orbitWitnessPA hl ha hb)

local instance (priority:=10000) cleanMemDec (x:A)(l:List A):Decidable (x∈l):=memDecCF x l

theorem exact_formPerm_disjoint_iff {l r:List A}(hl:l.Nodup)(hr:r.Nodup)(hn:2≤l.length)(hm:2≤r.length):
    (∀ x:A,(formCF l).toFun x=x∨(formCF r).toFun x=x)↔l.Disjoint r := by
  constructor
  · intro h x hx hy
    cases h x with
    | inl e=>exact (exact_formPerm_apply_mem_ne_self_iff l hl x hx).mpr hn e
    | inr e=>exact (exact_formPerm_apply_mem_ne_self_iff r hr x hy).mpr hm e
  · intro h x
    by_cases hx:x∈l
    · exact Or.inr (exact_formPerm_apply_of_notMem (h hx))
    · exact Or.inl (exact_formPerm_apply_of_notMem hx)

end Peanlib.ListFormPermPower
