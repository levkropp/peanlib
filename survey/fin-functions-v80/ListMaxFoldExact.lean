import ListMaxOpsExact
namespace Peanlib.ListMaxFoldExact
set_option linter.style.haveILetI false
open Peanlib.NatRangeExact Peanlib.ArgMaxExact Peanlib.ListMaxExact Peanlib.ListMaxOpsExact Peanlib.InitsTailsExact

abbrev maxCF {α:Type u} [o:LinearOrder α] : α→α→α := @max α o.toMax
abbrev minCF {α:Type u} [o:LinearOrder α] : α→α→α := @min α o.toMin

theorem maxL {α:Type u} [o:LinearOrder α] (a b:α) : baseLE a (maxCF a b) := by
  by_cases h:baseLE a b
  · exact Eq.mpr (congrArg (baseLE a) ((@LinearOrder.max_def α o a b).trans (if_pos h))) h
  · exact Eq.mpr (congrArg (baseLE a) ((@LinearOrder.max_def α o a b).trans (if_neg h))) (@le_refl α directPre a)

theorem maxR {α:Type u} [o:LinearOrder α] (a b:α) : baseLE b (maxCF a b) := by
  by_cases h:baseLE a b
  · exact Eq.mpr (congrArg (baseLE b) ((@LinearOrder.max_def α o a b).trans (if_pos h))) (@le_refl α directPre b)
  · have hb:baseLE b a:=(@le_total α o a b).elim (fun ha=>False.elim (h ha)) id
    exact Eq.mpr (congrArg (baseLE b) ((@LinearOrder.max_def α o a b).trans (if_neg h))) hb

theorem minL {α:Type u} [o:LinearOrder α] (a b:α) : baseLE (minCF a b) a := by
  by_cases h:baseLE a b
  · exact Eq.mpr (congrArg (fun x=>baseLE x a) ((@LinearOrder.min_def α o a b).trans (if_pos h))) (@le_refl α directPre a)
  · have hb:baseLE b a:=(@le_total α o a b).elim (fun ha=>False.elim (h ha)) id
    exact Eq.mpr (congrArg (fun x=>baseLE x a) ((@LinearOrder.min_def α o a b).trans (if_neg h))) hb

theorem minR {α:Type u} [o:LinearOrder α] (a b:α) : baseLE (minCF a b) b := by
  by_cases h:baseLE a b
  · exact Eq.mpr (congrArg (fun x=>baseLE x b) ((@LinearOrder.min_def α o a b).trans (if_pos h))) h
  · exact Eq.mpr (congrArg (fun x=>baseLE x b) ((@LinearOrder.min_def α o a b).trans (if_neg h))) (@le_refl α directPre b)

theorem maxIndexBound (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (b:α) (i:Nat) (hi:i<l.length) : baseLE (l.get ⟨i,hi⟩) (l.foldr maxCF b) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact maxL a _
    | succ i=>
      have split:=(cut c (i+1) l.length).mp hi
      have hi':i<l.length:=split.elim (fun e=>Eq.mp (congrArg (Nat.lt i) e) (Nat.lt_succ_self i)) (fun e=>Nat.lt_trans (Nat.lt_succ_self _) e)
      exact @le_trans α directPre _ _ _ (ih i hi') (maxR a _)

theorem minIndexBound (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (b:α) (i:Nat) (hi:i<l.length) : baseLE (l.foldr minCF b) (l.get ⟨i,hi⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact minL a _
    | succ i=>
      have split:=(cut c (i+1) l.length).mp hi
      have hi':i<l.length:=split.elim (fun e=>Eq.mp (congrArg (Nat.lt i) e) (Nat.lt_succ_self i)) (fun e=>Nat.lt_trans (Nat.lt_succ_self _) e)
      exact @le_trans α directPre _ _ _ (minR a _) (ih i hi')

theorem maxFoldBound (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a x b:α) (hx:x∈l) (h:baseLE a x) : baseLE a (l.foldr maxCF b) := by
  obtain ⟨i,e⟩:=memGet hx
  exact @le_trans α directPre _ _ _ h (e ▸ maxIndexBound c l b i.val i.isLt)

theorem minFoldBound (c:RangeCert) {α:Type u} [LinearOrder α] (l:List α) (a x b:α) (hx:x∈l) (h:baseLE x a) : baseLE (l.foldr minCF b) a := by
  obtain ⟨i,e⟩:=memGet hx
  exact @le_trans α directPre _ _ _ (e ▸ minIndexBound c l b i.val i.isLt) h

theorem foldMax (c:RangeCert) {α:Type u} [o:LinearOrder α] [bot:@OrderBot α directPre.toLE] (l:List α) (h:l≠[]) : (some (l.foldr maxCF ⊥):WithBot α)=maxDirect l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    rw [maxCons c l a]
    by_cases e:l=[]
    · subst l
      change some (maxCF a ⊥)=some a
      by_cases h1:baseLE a ⊥
      · have eq:a=⊥:=@le_antisymm α o.toPartialOrder a ⊥ h1 (@OrderBot.bot_le α directPre.toLE _ a)
        exact congrArg some ((@LinearOrder.max_def α o a ⊥).trans ((if_pos h1).trans eq.symm))
      · exact congrArg some ((@LinearOrder.max_def α o a ⊥).trans (if_neg h1))
    · have e':=ih e
      rw [←e']
      rfl

theorem foldMin (c:RangeCert) {α:Type u} [o:LinearOrder α] [top:@OrderTop α directPre.toLE] (l:List α) (h:l≠[]) : (some (l.foldr minCF ⊤):WithTop α)=minDirect l := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    rw [minCons c l a]
    by_cases e:l=[]
    · subst l
      change some (minCF a ⊤)=some a
      exact congrArg some ((@LinearOrder.min_def α o a ⊤).trans (if_pos (@OrderTop.le_top α directPre.toLE _ a)))
    · have e':=ih e
      rw [←e']
      rfl

theorem maxFoldAll (c:RangeCert) {α:Type u} [LinearOrder α] [bot:@OrderBot α directPre.toLE] (l:List α) (a:α) (h:∀ x∈l,baseLE x a) : baseLE (l.foldr maxCF ⊥) a := by
  by_cases e:l=[]
  · subst l;exact @OrderBot.bot_le α directPre.toLE _ a
  · have z:=foldMax c l e
    have q:=maxAll c l (some a) (fun x hx=>WithBot.LE.coe_le_coe (h x hx))
    have hq:botLE (some (l.foldr maxCF ⊥)) (some a):=Eq.mpr (congrArg (fun b=>botLE b (some a)) z) q
    cases hq with | coe_le_coe h=>exact h

theorem minFoldAll (c:RangeCert) {α:Type u} [LinearOrder α] [top:@OrderTop α directPre.toLE] (l:List α) (a:α) (h:∀ x∈l,baseLE a x) : baseLE a (l.foldr minCF ⊤) := by
  by_cases e:l=[]
  · subst l;exact @OrderTop.le_top α directPre.toLE _ a
  · have z:=foldMin c l e
    have q:=minAll c l (some a) (fun x hx=>WithBot.LE.coe_le_coe (h x hx))
    have hq:topLE (some a) (some (l.foldr minCF ⊤)):=Eq.mpr (congrArg (topLE (some a)) z) q
    cases hq with | coe_le_coe h=>exact h

theorem argMaxNil (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) : ([]:List α).argmax f=none := (maxNone c f []).mpr rfl

theorem argMinNil (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) : ([]:List α).argmin f=none := (minNone c f []).mpr rfl

theorem argMaxOne (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (a:α) : [a].argmax f=some a := by
  cases e:[a].argmax f with
  | none=>have h:= (maxNone c f [a]).mp e;cases h
  | some b=>have h:=maxMem c f [a] b e;cases h with | head=>rfl | tail _ h=>exact False.elim (nomatch h)

theorem argMinOne (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (a:α) : [a].argmin f=some a := by
  cases e:[a].argmin f with
  | none=>have h:= (minNone c f [a]).mp e;cases h
  | some b=>have h:=minMem c f [a] b e;cases h with | head=>rfl | tail _ h=>exact False.elim (nomatch h)

theorem maxNil (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] : ([]:List α).maximum=none := argMaxNil c id

theorem minNil (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] : ([]:List α).minimum=none := argMinNil c id

theorem maxOne (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (a:α) : [a].maximum=some a := argMaxOne c id a

theorem minOne (c:RangeCert) {α:Type u} [Preorder α] [DecidableLT α] (a:α) : [a].minimum=some a := argMinOne c id a

theorem foldAppend {α:Type u} {β:Type v} (f:β→α→β) (l r:List α) (o:β) : (l++r).foldl f o=r.foldl f (l.foldl f o) := by
  induction l generalizing o with | nil=>rfl | cons a l ih=>exact ih (f o a)

theorem argMaxConcat (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (a:α) (l:List α) : (l++[a]).argmax f=Option.casesOn (l.argmax f) (some a) (fun d=>if f d<f a then some a else some d) := by
  cases e:l.argmax f with
  | none=>have z:l=[]:=(maxNone c f l).mp e;subst l;exact argMaxOne c f a
  | some b=>
    change (l++[a]).foldl (List.argAux (fun x y=>f y<f x)) none=Option.casesOn (some b) (some a) (fun d=>if f d<f a then some a else some d)
    rw [foldAppend]
    change List.argAux (fun x y=>f y<f x) (l.argmax f) a=_
    rw [e];rfl

theorem argMinConcat (c:RangeCert) {α:Type u} {β:Type v} [Preorder β] [DecidableLT β] (f:α→β) (a:α) (l:List α) : (l++[a]).argmin f=Option.casesOn (l.argmin f) (some a) (fun d=>if f a<f d then some a else some d) := by
  cases e:l.argmin f with
  | none=>have z:l=[]:=(minNone c f l).mp e;subst l;exact argMinOne c f a
  | some b=>
    change (l++[a]).foldl (List.argAux (fun x y=>f x<f y)) none=Option.casesOn (some b) (some a) (fun d=>if f a<f d then some a else some d)
    rw [foldAppend]
    change List.argAux (fun x y=>f x<f y) (l.argmin f) a=_
    rw [e];rfl

theorem maxStep {α:Type u} [o:LinearOrder α] (a b:α) : @List.argAux α (fun x y=>@LT.lt α directPre.toLT y x) (fun x y=>@LinearOrder.toDecidableLT α o y x) (some a) b=some (maxCF a b) := by
  letI : Preorder α := directPre
  letI : DecidableLT α := @LinearOrder.toDecidableLT α o
  change (if a<b then some b else some a)=some (maxCF a b)
  by_cases hab:baseLE a b
  · have em:maxCF a b=b:=(@LinearOrder.max_def α o a b).trans (if_pos hab)
    rw [em]
    by_cases lt:a<b
    · rw [if_pos lt]
    · rw [if_neg lt]
      exact congrArg some (@le_antisymm α o.toPartialOrder a b hab (@le_of_not_gt α o _ _ lt))
  · have em:maxCF a b=a:=(@LinearOrder.max_def α o a b).trans (if_neg hab)
    rw [em]
    have nlt:¬a<b:=fun h=>hab ((@lt_iff_le_not_ge α directPre a b).mp h).1
    rw [if_neg nlt]

theorem minStep {α:Type u} [o:LinearOrder α] (a b:α) : @List.argAux α (fun x y=>@LT.lt α directPre.toLT x y) (fun x y=>@LinearOrder.toDecidableLT α o x y) (some a) b=some (minCF a b) := by
  letI : Preorder α := directPre
  letI : DecidableLT α := @LinearOrder.toDecidableLT α o
  change (if b<a then some b else some a)=some (minCF a b)
  by_cases hab:baseLE a b
  · have em:minCF a b=a:=(@LinearOrder.min_def α o a b).trans (if_pos hab)
    rw [em]
    have nlt:¬b<a:=not_lt_of_ge hab
    rw [if_neg nlt]
  · have em:minCF a b=b:=(@LinearOrder.min_def α o a b).trans (if_neg hab)
    rw [em]
    have hba:baseLE b a:=(@le_total α o a b).elim (fun h=>False.elim (hab h)) id
    have lt:b<a:=(@lt_iff_le_not_ge α directPre b a).mpr ⟨hba,hab⟩
    rw [if_pos lt]

theorem maxFoldSeed {α:Type u} [o:LinearOrder α] (l:List α) (a:α) : l.foldl (@List.argAux α (fun x y=>@LT.lt α directPre.toLT y x) (fun x y=>@LinearOrder.toDecidableLT α o y x)) (some a)=some (l.foldl maxCF a) := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>
    change l.foldl (@List.argAux α (fun x y=>@LT.lt α directPre.toLT y x) (fun x y=>@LinearOrder.toDecidableLT α o y x)) (@List.argAux α (fun x y=>@LT.lt α directPre.toLT y x) (fun x y=>@LinearOrder.toDecidableLT α o y x) (some a) b)=some (l.foldl maxCF (maxCF a b))
    rw [maxStep a b];exact ih _

theorem minFoldSeed {α:Type u} [o:LinearOrder α] (l:List α) (a:α) : l.foldl (@List.argAux α (fun x y=>@LT.lt α directPre.toLT x y) (fun x y=>@LinearOrder.toDecidableLT α o x y)) (some a)=some (l.foldl minCF a) := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>
    change l.foldl (@List.argAux α (fun x y=>@LT.lt α directPre.toLT x y) (fun x y=>@LinearOrder.toDecidableLT α o x y)) (@List.argAux α (fun x y=>@LT.lt α directPre.toLT x y) (fun x y=>@LinearOrder.toDecidableLT α o x y) (some a) b)=some (l.foldl minCF (minCF a b))
    rw [minStep a b];exact ih _

theorem maxOptionEq (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) : @List.max? α o.toMax l=maxDirect l := by
  cases l with
  | nil=>exact (@maxNil c α directPre (@LinearOrder.toDecidableLT α o)).symm
  | cons a l=>exact (maxFoldSeed l a).symm

theorem minOptionEq (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) : @List.min? α o.toMin l=minDirect l := by
  cases l with
  | nil=>exact (@minNil c α directPre (@LinearOrder.toDecidableLT α o)).symm
  | cons a l=>exact (minFoldSeed l a).symm

theorem unbotDGet {α:Type u} (o:WithBot α) (d:α) : Option.getD o d=WithBot.unbotD d o := by cases o with | bot=>rfl | coe a=>rfl

theorem untopDGet {α:Type u} (o:WithTop α) (d:α) : Option.getD o d=WithTop.untopD d o := by cases o with | top=>rfl | coe a=>rfl

theorem maxDefault (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (d:α) : (@List.max? α o.toMax l).getD d=WithBot.unbotD d (maxDirect l) := (congrArg (fun p=>Option.getD p d) (maxOptionEq c l)).trans (unbotDGet _ _)

theorem minDefault (c:RangeCert) {α:Type u} [o:LinearOrder α] (l:List α) (d:α) : (@List.min? α o.toMin l).getD d=WithTop.untopD d (minDirect l) := (congrArg (fun p=>Option.getD p d) (minOptionEq c l)).trans (untopDGet _ _)

#print axioms maxStep
#print axioms minStep
#print axioms maxFoldSeed
#print axioms minFoldSeed
#print axioms maxOptionEq
#print axioms minOptionEq
#print axioms unbotDGet
#print axioms untopDGet
#print axioms maxDefault
#print axioms minDefault
#print axioms argMaxNil
#print axioms argMinNil
#print axioms argMaxOne
#print axioms argMinOne
#print axioms maxNil
#print axioms minNil
#print axioms maxOne
#print axioms minOne
#print axioms foldAppend
#print axioms argMaxConcat
#print axioms argMinConcat
#print axioms maxL
#print axioms maxR
#print axioms minL
#print axioms minR
#print axioms maxIndexBound
#print axioms minIndexBound
#print axioms maxFoldBound
#print axioms minFoldBound
#print axioms foldMax
#print axioms foldMin
#print axioms maxFoldAll
#print axioms minFoldAll
end Peanlib.ListMaxFoldExact
