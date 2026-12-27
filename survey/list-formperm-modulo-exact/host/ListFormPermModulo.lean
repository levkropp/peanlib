-- DRAFT: exact full original modular cycle and fixed-point consequences.
import ModuloSupport
open Peanlib.ListFormPermNative Peanlib.FormPermModuloSupport Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.ListFormPermModulo
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev MC:=ReplayModulo.exportedNegative
abbrev IC:=Replay.exportedNegative
variable {A:Type u}[DecidableEq A]

theorem getEqOfIndex {l:List A}{i j:Nat}(hi:i<l.length)(hj:j<l.length)(e:i=j):
    l.get ⟨i,hi⟩=l.get ⟨j,hj⟩ := congrArg l.get (Fin.eq_of_val_eq e)

theorem exact_formPerm_apply_getElem (xs:List A)(w:xs.Nodup)(i:Nat)(h:i<xs.length):
    (formCF xs).toFun (xs.get ⟨i,h⟩)=xs.get ⟨(i+1)%xs.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) h)⟩ := by
  cases xs with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs=>
    by_cases hl:i+1<(x::xs).length
    · exact (exact_formPerm_apply_lt_getElem (x::xs) w i hl).trans
        (getEqOfIndex hl _ (fmSmallPA MC hl).symm)
    · have he:i+1=(x::xs).length:=Nat.le_antisymm (Nat.succ_le_of_lt h) (Nat.le_of_not_lt hl)
      have hi:i=xs.length:=Nat.succ.inj he
      subst i
      have hz:((xs.length+1)%(x::xs).length)=0:=fmSelfPA MC (Nat.succ_pos xs.length)
      exact (lastAtPA x xs).trans (getEqOfIndex (l:=x::xs) ((nLtIff _ _).mp (zeroC IC xs.length)) _ hz.symm)

theorem nodupGetInjPA {l:List A}(h:l.Nodup)(i j:Nat)(hi:i<l.length)(hj:j<l.length)
    (e:l.get ⟨i,hi⟩=l.get ⟨j,hj⟩):i=j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>
      cases j with
      | zero=>rfl
      | succ j=>
        have hm:=basicGetMemPA (unshiftC IC) l ⟨j,unshiftPA l.length j hj⟩
        change a=l.get ⟨j,unshiftPA l.length j hj⟩ at e
        exact False.elim (nodupNotHeadCF h (Eq.mp (congrArg (fun z:A=>z∈l) e.symm) hm))
    | succ i=>
      cases j with
      | zero=>
        have hm:=basicGetMemPA (unshiftC IC) l ⟨i,unshiftPA l.length i hi⟩
        change l.get ⟨i,unshiftPA l.length i hi⟩=a at e
        exact False.elim (nodupNotHeadCF h (Eq.mp (congrArg (fun z:A=>z∈l) e) hm))
      | succ j=>exact congrArg Nat.succ (ih (nodupTailCF h) i j (unshiftPA l.length i hi) (unshiftPA l.length j hj) e)

theorem fixedAtPA (l:List A)(hl:l.Nodup)(i:Fin l.length):
    (formCF l).toFun (l.get i)=l.get i↔l.length≤1 := by
  have hp:0<l.length:=Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hr:(i.val+1)%l.length<l.length:=Nat.mod_lt _ hp
  have e:=exact_formPerm_apply_getElem l hl i.val i.isLt
  constructor
  · intro h
    have he:i.val=(i.val+1)%l.length:=nodupGetInjPA hl _ _ i.isLt hr (h.symm.trans e)
    by_cases hs:i.val+1<l.length
    · exact False.elim (Nat.ne_of_lt (stepPositivePA i.val) (he.trans (fmSmallPA MC hs)))
    · have el:i.val+1=l.length:=Nat.le_antisymm (Nat.succ_le_of_lt i.isLt) (Nat.le_of_not_lt hs)
      have ez:(i.val+1)%l.length=0:=(congrArg (·%l.length) el).trans (fmSelfPA MC hp)
      have iz:i.val=0:=he.trans ez
      exact Nat.le_of_eq (el.symm.trans (congrArg (·+1) iz))
  · intro h
    have iz:i.val=0:=Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_of_lt i.isLt) h))
    have h1:l.length≤i.val+1:=Eq.mp (congrArg (fun k:Nat=>l.length≤k+1) iz.symm) h
    have el:i.val+1=l.length:=Nat.le_antisymm (Nat.succ_le_of_lt i.isLt) h1
    have ez:(i.val+1)%l.length=0:=(congrArg (·%l.length) el).trans (fmSelfPA MC hp)
    exact e.trans (getEqOfIndex hr i.isLt (ez.trans iz.symm))

theorem exact_formPerm_apply_mem_eq_self_iff (l:List A)(hl:l.Nodup)(x:A)(hx:x∈l):
    (formCF l).toFun x=x↔l.length≤1 := by
  obtain ⟨i,e⟩:=basicMemGetPA (shiftC IC) (zeroC IC) hx
  exact e ▸ fixedAtPA l hl i

theorem exact_formPerm_apply_mem_ne_self_iff (l:List A)(hl:l.Nodup)(x:A)(hx:x∈l):
    (formCF l).toFun x≠x↔2≤l.length := by
  constructor
  · intro h
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun e=>h ((exact_formPerm_apply_mem_eq_self_iff l hl x hx).mpr e)))
  · intro h e
    exact Nat.not_succ_le_self 1 (Nat.le_trans h ((exact_formPerm_apply_mem_eq_self_iff l hl x hx).mp e))

theorem exact_formPerm_eq_one_iff (l:List A)(hl:l.Nodup):formCF l=onePermCF↔l.length≤1 := by
  constructor
  · intro h
    cases l with
    | nil=>exact Nat.zero_le _
    | cons a l=>exact (exact_formPerm_apply_mem_eq_self_iff (a::l) hl a (headMemPA a l)).mp (congrArg (fun p:Equiv.Perm A=>p.toFun a) h)
  · intro h
    cases l with
    | nil=>rfl
    | cons a l=>
      cases l with
      | nil=>rfl
      | cons b l=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))

end Peanlib.ListFormPermModulo
