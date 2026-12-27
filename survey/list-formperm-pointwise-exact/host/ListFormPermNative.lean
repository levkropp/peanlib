-- SOURCE DRAFT only; no exact credit before the actual original source and zero-axiom gates.
-- The full original domain has arbitrary α and supplied DecidableEq α.
import CanonicalSupport
import Mathlib.GroupTheory.Perm.List
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.ListFormPermNative
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev C:=Replay.exportedNegative

theorem stepPositivePA (n:Nat):n<n+1 := by
  induction n with
  | zero=>exact (nLtIff _ _).mp (zeroC C 0)
  | succ n ih=>exact (nLtIff _ _).mp (shiftC C (n+1) n ((nLtIff _ _).mpr ih))

theorem unshiftPA (n i:Nat)(h:i+1<n+1):i<n :=
  (nLtIff _ _).mp (unshiftC C n i ((nLtIff _ _).mpr h))

theorem headMemPA {A:Type u} (a:A)(l:List A):a∈a::l :=
  basicGetMemPA (unshiftC C) (a::l) ⟨0,(nLtIff _ _).mp (zeroC C l.length)⟩

section Main
variable {A:Type u} [DecidableEq A]

-- These are clean versions of the actual swap constructor and Perm list fold.
-- No equality of arbitrary function values is claimed, and proof fields are
-- compared by kernel proof irrelevance, not function extensionality.
def swapValCF (a b r:A):A := if r=a then b else if r=b then a else r

theorem swapLeftCF (a b:A):swapValCF a b a=b := if_pos rfl
theorem swapRightCF (a b:A):swapValCF a b b=a := by
  by_cases h:b=a
  · exact (if_pos h).trans h
  · rw [swapValCF,if_neg h,if_pos rfl]

theorem swapOutsideCF {a b x:A}(ha:x≠a)(hb:x≠b):swapValCF a b x=x := by
  rw [swapValCF,if_neg ha,if_neg hb]

theorem swapTwiceCF (a b r:A):swapValCF a b (swapValCF a b r)=r := by
  by_cases h:r=a
  · cases h;rw [swapLeftCF,swapRightCF]
  · by_cases h':r=b
    · cases h'; rw [swapRightCF,swapLeftCF]
    · rw [swapOutsideCF h h',swapOutsideCF h h']

def swapEquivCF (a b:A):Equiv.Perm A :=
  ⟨swapValCF a b,swapValCF a b,swapTwiceCF a b,swapTwiceCF a b⟩

def mulPermCF (p q:Equiv.Perm A):Equiv.Perm A :=
  ⟨fun x=>p.toFun (q.toFun x),
   fun x=>q.invFun (p.invFun x),
   fun x=>(congrArg q.invFun (p.left_inv (q.toFun x))).trans (q.left_inv x),
   fun x=>(congrArg p.toFun (q.right_inv (p.invFun x))).trans (p.right_inv x)⟩

def onePermCF : Equiv.Perm A := ⟨id,id,fun _=>rfl,fun _=>rfl⟩

def zipPermCF (l r:List A):Equiv.Perm A :=
  (List.zipWith swapEquivCF l r).foldr mulPermCF onePermCF

def formCF (l:List A):Equiv.Perm A := zipPermCF l l.tail

theorem zipStepCF (a b:A)(l r:List A)(x:A) :
    (zipPermCF (a::l) (b::r)).toFun x=swapValCF a b ((zipPermCF l r).toFun x) := rfl

theorem formStepCF (a b:A)(l:List A)(x:A) :
    (formCF (a::b::l)).toFun x=swapValCF a b ((formCF (b::l)).toFun x) := rfl

theorem swapChangedCF {a b x:A}(h:swapValCF a b x≠x):x=a∨x=b := by
  by_cases ha:x=a
  · exact Or.inl ha
  · by_cases hb:x=b
    · exact Or.inr hb
    · exact False.elim (h (swapOutsideCF ha hb))

theorem exact_mem_or_mem_of_zipWith_swap_prod_ne : ∀ {l r:List A} {x:A},
    (zipPermCF l r).toFun x≠x→x∈l∨x∈r := by
  intro l;induction l with
  | nil=>intro r x h;exact False.elim (h rfl)
  | cons a l ih=>
    intro r x h
    cases r with
    | nil=>exact False.elim (h rfl)
    | cons b r=>
      by_cases e:(zipPermCF l r).toFun x=x
      · have hs:swapValCF a b x≠x:=fun h0=>h ((zipStepCF a b l r x).trans ((congrArg (swapValCF a b) e).trans h0))
        cases swapChangedCF hs with
        | inl ha=>exact Or.inl (ha.symm ▸ headMemPA a l)
        | inr hb=>exact Or.inr (hb.symm ▸ headMemPA b r)
      · cases ih e with
        | inl hl=>exact Or.inl (List.Mem.tail _ hl)
        | inr hr=>exact Or.inr (List.Mem.tail _ hr)

theorem tailMemCF {x:A}{l:List A}(h:x∈l.tail):x∈l := by
  cases l with | nil=>exact nomatch h | cons a l=>exact List.Mem.tail _ h

theorem exact_mem_of_formPerm_apply_ne {l:List A}{x:A}(h:(formCF l).toFun x≠x):x∈l := by
  cases exact_mem_or_mem_of_zipWith_swap_prod_ne h with
  | inl hm=>exact hm
  | inr hm=>exact tailMemCF hm

theorem exact_formPerm_apply_of_notMem {l:List A}{x:A}(h:x∉l):(formCF l).toFun x=x :=
  Decidable.byContradiction (fun he=>h (exact_mem_of_formPerm_apply_ne he))

def memDecCF (x:A) : (l:List A)→Decidable (x∈l)
  | []=>isFalse (fun h=>nomatch h)
  | a::l=>
    if h:x=a then isTrue (h.symm ▸ List.Mem.head l)
    else match memDecCF x l with
    | isTrue hm=>isTrue (List.Mem.tail a hm)
    | isFalse hm=>isFalse (fun ha=>by cases ha with | head=>exact h rfl | tail _ ht=>exact hm ht)

local instance (priority:=10000) cleanMemDec (x:A)(l:List A):Decidable (x∈l):=memDecCF x l

theorem swapMemCF (a b:A)(l:List A){x:A}(h:x∈b::l):swapValCF a b x∈a::b::l := by
  by_cases ha:x=a
  · rw [swapValCF,if_pos ha];exact List.Mem.tail _ (headMemPA b l)
  · by_cases hb:x=b
    · rw [swapValCF,if_neg ha,if_pos hb];exact headMemPA a (b::l)
    · rw [swapOutsideCF ha hb];exact List.Mem.tail _ h

theorem exact_formPerm_apply_mem_of_mem {l:List A}{x:A}(h:x∈l):(formCF l).toFun x∈l := by
  induction l generalizing x with
  | nil=>exact nomatch h
  | cons a l ih=>
    cases l with
    | nil=>exact h
    | cons b l=>
      by_cases ht:x∈b::l
      · exact (formStepCF a b l x).symm ▸ swapMemCF a b l (ih ht)
      · have e:x=a:=by cases h with | head=>rfl | tail _ h=>exact False.elim (ht h)
        rw [formStepCF,exact_formPerm_apply_of_notMem ht,e,swapLeftCF]
        exact List.Mem.tail _ (headMemPA b l)

theorem exact_mem_of_formPerm_apply_mem {l:List A}{x:A}(h:(formCF l).toFun x∈l):x∈l := by
  by_cases hm:x∈l
  · exact hm
  · exact (exact_formPerm_apply_of_notMem hm) ▸ h

theorem exact_formPerm_mem_iff_mem {l:List A}{x:A}:(formCF l).toFun x∈l↔x∈l :=
  ⟨exact_mem_of_formPerm_apply_mem,exact_formPerm_apply_mem_of_mem⟩

-- Full native last-index recursion: the finite terminal index is obtained
-- through the actual PA successor strict inequality theorem, not a guessed bound.
theorem lastAtPA (x:A)(l:List A):
    (formCF (x::l)).toFun ((x::l).get ⟨l.length,stepPositivePA l.length⟩)=x := by
  induction l generalizing x with
  | nil=>rfl
  | cons y t ih=>
    change swapValCF x y ((formCF (y::t)).toFun ((y::t).get ⟨t.length,stepPositivePA t.length⟩))=x
    rw [ih y,swapRightCF]

theorem exact_formPerm_apply_getElem_length (x:A)(l:List A):
    (formCF (x::l)).toFun ((x::l).get ⟨l.length,stepPositivePA l.length⟩)=x := lastAtPA x l

theorem headLastCF (x:A)(l:List A):
    (x::l).getLast (fun e=>nomatch e)=(x::l).get ⟨l.length,stepPositivePA l.length⟩ := by
  induction l generalizing x with
  | nil=>rfl
  | cons y t ih=>exact ih y

theorem exact_formPerm_apply_getLast (x:A)(l:List A):
    (formCF (x::l)).toFun ((x::l).getLast (fun e=>nomatch e))=x := by
  rw [headLastCF];exact lastAtPA x l

theorem exact_formPerm_eq_head_iff_eq_getLast (l:List A)(x y:A):
    (formCF (y::l)).toFun x=y↔x=(y::l).getLast (fun e=>nomatch e) := by
  have e:=exact_formPerm_apply_getLast y l
  constructor
  · intro h
    exact ((formCF (y::l)).left_inv x).symm.trans ((congrArg (formCF (y::l)).invFun (h.trans e.symm)).trans ((formCF (y::l)).left_inv _))
  · intro h;exact (congrArg (formCF (y::l)).toFun h).trans e

theorem exact_formPerm_cons_concat_apply_last (x y:A)(l:List A):
    (formCF (x::(l++[y]))).toFun y=x := by
  have t:(x::(l++[y])).getLast (fun e=>nomatch e)=y:=by
    induction l generalizing x with
    | nil=>rfl
    | cons z t ih=>exact ih z
  exact (congrArg (formCF (x::(l++[y]))).toFun t).symm.trans (exact_formPerm_apply_getLast x (l++[y]))

theorem nodupTailCF {a:A}{l:List A}(h:(a::l).Nodup):l.Nodup := by
  cases h with | cons h1 h2=>exact h2

theorem nodupNotHeadCF {a:A}{l:List A}(h:(a::l).Nodup):a∉l := by
  cases h with | cons h1 h2=>exact fun ha=>h1 a ha rfl

theorem exact_formPerm_apply_head (x y:A)(l:List A)(h:(x::y::l).Nodup):
    (formCF (x::y::l)).toFun x=y := by
  rw [formStepCF,exact_formPerm_apply_of_notMem (nodupNotHeadCF h),swapLeftCF]

theorem exact_formPerm_apply_getElem_zero (l:List A)(h:l.Nodup)(hl:1<l.length):
    (formCF l).toFun (l.get ⟨0,Nat.lt_trans (stepPositivePA 0) hl⟩)=l.get ⟨1,hl⟩ := by
  cases l with
  | nil=>exact False.elim (Nat.not_lt_zero _ hl)
  | cons a l=>cases l with
    | nil=>exact False.elim (Nat.lt_irrefl _ hl)
    | cons b l=>exact exact_formPerm_apply_head a b l h

theorem exact_formPerm_apply_lt_getElem (xs:List A)(h:xs.Nodup)(n:Nat)(hn:n+1<xs.length):
    (formCF xs).toFun (xs.get ⟨n,Nat.lt_trans (stepPositivePA n) hn⟩)=xs.get ⟨n+1,hn⟩ := by
  induction n generalizing xs with
  | zero=>exact exact_formPerm_apply_getElem_zero xs h hn
  | succ n ih=>
    cases xs with
    | nil=>exact False.elim (Nat.not_lt_zero _ hn)
    | cons a xs=>cases xs with
      | nil=>exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le (n+1))) hn)
      | cons b t=>
        have hTail:n+1<(b::t).length:=unshiftPA (b::t).length (n+1) hn
        have hRest:n<t.length:=unshiftPA t.length n hTail
        let v := t.get ⟨n,hRest⟩
        have vm:v∈t:=basicGetMemPA (unshiftC C) t ⟨n,hRest⟩
        have va:v≠a:=fun e=>nodupNotHeadCF h (e ▸ List.Mem.tail b vm)
        have vb:v≠b:=fun e=>nodupNotHeadCF (nodupTailCF h) (e ▸ vm)
        change swapValCF a b ((formCF (b::t)).toFun ((b::t).get ⟨n,Nat.lt_trans (stepPositivePA n) hTail⟩))=v
        rw [ih (b::t) (nodupTailCF h) hTail]
        exact swapOutsideCF va vb
end Main
end Peanlib.ListFormPermNative
