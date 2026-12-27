-- DRAFT: actual List.formPerm and native next read coincide at every finite member.
import ListFormPermModulo
import Mathlib.Data.List.Cycle
open Peanlib.ListFormPermNative Peanlib.ListFormPermModulo Peanlib.FormPermModuloSupport Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.ListFormPermNext
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev IC0:=Replay.exportedNegative
abbrev MC0:=ReplayModulo.exportedNegative
variable {A:Type u}[DecidableEq A]

theorem nextOrBeforePA (l:List A)(h:l.Nodup)(i:Nat)(hi:i+1<l.length)(d:A):
    l.nextOr (l.get ⟨i,Nat.lt_trans (stepPositivePA i) hi⟩) d=l.get ⟨i+1,hi⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le i)) hi)
    | cons b t=>
      cases i with
      | zero=>exact if_pos rfl
      | succ i=>
        have ht:i+1<(b::t).length:=unshiftPA (b::t).length (i+1) hi
        have hg:i<(b::t).length:=Nat.lt_trans (stepPositivePA i) ht
        let x:=(b::t).get ⟨i,hg⟩
        have hm:x∈b::t:=basicGetMemPA (unshiftC IC0) (b::t) ⟨i,hg⟩
        have hn:x≠a:=fun e=>nodupNotHeadCF h (e ▸ hm)
        change (if x=a then b else (b::t).nextOr x d)=(b::t).get ⟨i+1,ht⟩
        rw [if_neg hn]
        exact ih (nodupTailCF h) i ht

theorem nextOrLastPA (a:A)(l:List A)(h:(a::l).Nodup)(d:A):
    (a::l).nextOr ((a::l).get ⟨l.length,stepPositivePA l.length⟩) d=d := by
  induction l generalizing a with
  | nil=>rfl
  | cons b t ih=>
    let x:=(b::t).get ⟨t.length,stepPositivePA t.length⟩
    have hm:x∈b::t:=basicGetMemPA (unshiftC IC0) (b::t) ⟨t.length,stepPositivePA t.length⟩
    have hn:x≠a:=fun e=>nodupNotHeadCF h (e ▸ hm)
    change (if x=a then b else (b::t).nextOr x d)=d
    rw [if_neg hn]
    exact ih b (nodupTailCF h)

theorem nonemptyMemCF {l:List A}{x:A}(h:x∈l):l≠[] := fun e=>nomatch (e ▸ h)
def nextCF (l:List A)(x:A)(hx:x∈l):A :=
  l.nextOr x (l.get ⟨0,basicLengthPosPA (zeroC IC0) l (nonemptyMemCF hx)⟩)

theorem nextGetCF (l:List A)(hl:l.Nodup)(i:Nat)(hi:i<l.length):
    nextCF l (l.get ⟨i,hi⟩) (basicGetMemPA (unshiftC IC0) l ⟨i,hi⟩)=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)⟩ := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l=>
    by_cases hs:i+1<(a::l).length
    · change (a::l).nextOr ((a::l).get ⟨i,hi⟩) a=_
      exact (nextOrBeforePA (a::l) hl i hs a).trans (getEqOfIndex hs _ (fmSmallPA MC0 hs).symm)
    · have he:i+1=(a::l).length:=Nat.le_antisymm (Nat.succ_le_of_lt hi) (Nat.le_of_not_lt hs)
      have ei:i=l.length:=Nat.succ.inj he
      subst i
      change (a::l).nextOr ((a::l).get ⟨l.length,stepPositivePA l.length⟩) a=_
      exact (nextOrLastPA a l hl a).trans
        (getEqOfIndex (l:=a::l) ((nLtIff _ _).mp (zeroC IC0 l.length)) _ (fmSelfPA MC0 (Nat.succ_pos l.length)).symm)

theorem exact_formPerm_apply_mem_eq_next {l:List A}(hl:l.Nodup)(x:A)(hx:x∈l):
    (formCF l).toFun x=nextCF l x hx := by
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC IC0) (zeroC IC0) hx
  have h: (formCF l).toFun (l.get i)=nextCF l (l.get i) (basicGetMemPA (unshiftC IC0) l i) :=
    (exact_formPerm_apply_getElem l hl i.val i.isLt).trans (nextGetCF l hl i.val i.isLt).symm
  exact e ▸ h

end Peanlib.ListFormPermNext
