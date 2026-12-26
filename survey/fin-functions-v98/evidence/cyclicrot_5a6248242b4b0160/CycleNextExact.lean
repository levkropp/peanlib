import LastBoundaryExact
import Mathlib.Data.List.Cycle
namespace Peanlib.CycleNextExact
open Peanlib.NatRangeExact Peanlib.LastBoundaryExact
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
theorem shiftFind {α:Type u} (p:α→Bool) (l:List α) (k:Nat) :
    List.findIdx.go p l (k+1)=List.findIdx.go p l k+1 := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then k+1 else List.findIdx.go p l (k+1+1))=(bif p a then k else List.findIdx.go p l (k+1))+1
    cases e:p a with | true=>rfl | false=>exact ih (k+1)
theorem idxCons {α:Type u} [BEq α] (a b:α) (l:List α) :
    List.idxOf a (b::l)=(bif b==a then 0 else List.idxOf a l+1) := by
  change (bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 1)=(bif b==a then 0 else List.findIdx.go (fun x=>x==a) l 0+1)
  cases e:b==a with | true=>rfl | false=>exact shiftFind _ _ 0
theorem idxHead {α:Type u} [DecidableEq α] (a:α) (l:List α) : (a::l).idxOf a=0 := by
  rw [idxCons]
  change (bif a==a then 0 else List.idxOf a l+1)=0
  rw [beq_self_eq_true];rfl
theorem idxTail {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a≠b) :
    (b::l).idxOf a=l.idxOf a+1 := by
  have e:(b==a)=false:=by cases z:b==a with | false=>rfl | true=>exact False.elim (h (eq_of_beq z).symm)
  rw [idxCons,e]
  rfl
theorem memHeadCase {α:Type u} {a b:α} {l:List α} (h:a∈b::l) : a=b∨a∈l := by
  cases h with | head=>exact .inl rfl | tail _ h=>exact .inr h
theorem memTailOfNe {α:Type u} {a b:α} {l:List α} (h:a∈b::l) (hne:a≠b) : a∈l :=
  (memHeadCase h).elim (fun e=>False.elim (hne e)) id
def memDec {α:Type u} [DecidableEq α] (a:α) : (l:List α)→Decidable (a∈l)
  | []=>isFalse (fun h=>nomatch h)
  | b::l=>
    if e:a=b then isTrue (Eq.mp (congrArg (fun a=>a∈b::l) e.symm) (.head _))
    else match memDec a l with
      | isTrue h=>isTrue (.tail _ h)
      | isFalse h=>isFalse (fun hm=>h (memTailOfNe hm e))

theorem nonemptyOfMem {α:Type u} {a:α} {l:List α} (h:a∈l) : l≠[] := fun e=>Eq.mp (congrArg (fun l=>a∈l) e) h |> fun h=>nomatch h
theorem idxBound (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.idxOf a<l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    by_cases e:a=b
    · subst b;rw [idxHead];exact (cut c 0 l.length).mpr (match l.length with | 0=>.inl rfl | k+1=>.inr (Nat.succ_pos _))
    · rw [idxTail a b l e];exact Nat.succ_lt_succ (ih (memTailOfNe h e))
theorem idxAbsent (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∉l) :
    l.idxOf a=l.length := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have e:a≠b:=fun e=>h (Eq.mp (congrArg (fun x=>x∈b::l) e.symm) (.head _))
    rw [idxTail a b l e,ih (fun hm=>h (.tail _ hm))]
    rfl
theorem getEqIndex {α:Type u} (l:List α) {i j:Nat} (hi:i<l.length) (hj:j<l.length) (h:i=j) :
    l.get ⟨i,hi⟩=l.get ⟨j,hj⟩ := by subst j;rfl
theorem getMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))
theorem idxRead (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) :
    l.get ⟨l.idxOf a,idxBound c a l h⟩=a := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    by_cases e:a=b
    · subst b;exact getEqIndex (a::l) _ (Nat.succ_pos _) (idxHead a l)
    · have ht:=memTailOfNe h e
      exact (getEqIndex (b::l) _ (Nat.succ_lt_succ (idxBound c a l ht)) (idxTail a b l e)).trans (ih ht)
theorem memDropLastNative {α:Type u} {a:α} {l:List α} (h:a∈l.dropLast) : a∈l := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x l=>
      change a∈b::(x::l).dropLast at h
      cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (ih h)
theorem dropLastBound (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l.dropLast) :
    l.idxOf a+1<l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x r=>
      by_cases e:a=b
      · subst b;rw [idxHead];exact (cut c 1 (r.length+1)).mpr (match r.length with | 0=>.inl rfl | k+1=>.inr (Nat.succ_lt_succ (Nat.succ_pos _)))
      · have ht:=memTailOfNe h e
        rw [idxTail a b (x::r) e]
        exact Nat.succ_lt_succ (ih ht)
theorem nextOrAt (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∈l.dropLast) :
    l.nextOr a d=l.get ⟨l.idxOf a+1,dropLastBound c a l h⟩ := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x r=>
      change (if a=b then x else (x::r).nextOr a d)=_
      by_cases e:a=b
      · subst b;rw [if_pos rfl];exact (getEqIndex (a::x::r) _ (Nat.succ_lt_succ (Nat.succ_pos _)) (congrArg Nat.succ (idxHead a (x::r)))).symm
      · rw [if_neg e]
        have ht:=memTailOfNe h e
        have ge:=idxTail a b (x::r) e
        exact (ih ht).trans ((getEqIndex (b::x::r) _ (Nat.succ_lt_succ (dropLastBound c a (x::r) ht)) (congrArg Nat.succ ge)).symm)
theorem idxAppendAbsent {α:Type u} [DecidableEq α] (a:α) (l r:List α) (h:a∉l) :
    (l++r).idxOf a=l.length+r.idxOf a := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l ih=>
    have e:a≠b:=fun e=>h (Eq.mp (congrArg (fun x=>x∈b::l) e.symm) (.head _))
    change (b::(l++r)).idxOf a=l.length+1+r.idxOf a
    rw [idxTail a b (l++r) e,ih (fun hm=>h (.tail _ hm))]
    exact Nat.add_right_comm _ _ _
theorem appendLength {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons b l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
theorem idxOutsideDropLast (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∉l.dropLast) :
    l.length≤l.idxOf a+1 := by
  cases l with
  | nil=>exact Nat.zero_le _
  | cons b l=>
    let s:=b::l
    let hn:s≠[]:=fun e=>nomatch e
    have he:=dropLastAppend c s hn
    have ei:=idxAppendAbsent a s.dropLast [s.getLast hn] h
    have el:=appendLength s.dropLast [s.getLast hn]
    calc
      s.length = (s.dropLast++[s.getLast hn]).length := congrArg List.length he.symm
      _ = s.dropLast.length+1 := el
      _ ≤ (s.dropLast.length+[s.getLast hn].idxOf a)+1 := Nat.succ_le_succ (Nat.le_add_right _ _)
      _ = (s.dropLast++[s.getLast hn]).idxOf a+1 := congrArg Nat.succ ei.symm
      _ = s.idxOf a+1 := congrArg (fun l=>l.idxOf a+1) he
theorem nextOrDefaultNum (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α)
    (h:l.length≤l.idxOf a+1) : l.nextOr a d=d := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    cases l with
    | nil=>rfl
    | cons x r=>
      change (if a=b then x else (x::r).nextOr a d)=d
      by_cases e:a=b
      · subst b
        rw [idxHead] at h
        have hl:(a::x::r).length>1:= (cut c 1 (r.length+1)).mpr
          (match r.length with | 0=>.inl rfl | k+1=>.inr (Nat.succ_lt_succ (Nat.succ_pos _)))
        exact False.elim (Nat.not_le_of_lt hl h)
      · rw [if_neg e]
        rw [idxTail a b (x::r) e] at h
        exact ih (Nat.le_of_succ_le_succ h)
theorem nextOrDefault (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∉l.dropLast) :
    l.nextOr a d=d := nextOrDefaultNum c a d l (idxOutsideDropLast c a l h)

theorem nextOrEqDefault (c:RangeCert) {α:Type u} [DecidableEq α] (a d e:α) (l:List α)
    (h:a∈l.dropLast) : l.nextOr a d=l.nextOr a e := (nextOrAt c a d l h).trans (nextOrAt c a e l h).symm
theorem nextOrMem (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (hd:d∈l) :
    l.nextOr a d∈l := by
  letI := memDec a l.dropLast
  by_cases h:a∈l.dropLast
  · rw [nextOrAt c a d l h];exact getMem l _ _
  · rw [nextOrDefault c a d l h];exact hd
theorem memOfNextOr (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:l.nextOr a d≠d) : a∈l := by
  letI := memDec a l.dropLast
  by_cases e:a∈l.dropLast
  · exact memDropLastNative e
  · exact False.elim (h (nextOrDefault c a d l e))
theorem dropLastOne {α:Type u} (l:List α) (a:α) : (l++[a]).dropLast=l := by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases l with | nil=>rfl | cons x l=>exact congrArg (List.cons b) ih
theorem nextOrAppend (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∉l) :
    (l++[a]).nextOr a d=d :=
  nextOrDefault c a d (l++[a]) (fun h'=>h (Eq.mp (congrArg (fun l=>a∈l) (dropLastOne l a)) h'))
theorem lastMember {α:Type u} (l:List α) (hn:l≠[]) : l.getLast hn∈l := by
  induction l with
  | nil=>exact False.elim (hn rfl)
  | cons a l ih=>cases l with | nil=>exact .head _ | cons b l=>exact .tail _ (ih (fun e=>nomatch e))
theorem nextOrLast (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[])
    (h:l.getLast hn∉l.dropLast) (d:α) : l.nextOr (l.getLast hn) d=d :=
  nextOrDefault c _ d l h
theorem headFromGet {α:Type u} (l:List α) (hn:l≠[]) (h:0<l.length) : l.get ⟨0,h⟩=l.head hn := by
  cases l with | nil=>exact False.elim (hn rfl) | cons a l=>rfl
theorem nextLast (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[])
    (h:l.getLast hn∉l.dropLast) : l.next (l.getLast hn) (lastMember l hn)=l.head hn := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact nextOrLast c (a::l) hn h a
theorem nextMem (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.next a h∈l := by
  cases l with
  | nil=>nomatch h
  | cons b l=>exact nextOrMem c a b (b::l) (.head _)
theorem memAppendCase {α:Type u} {a:α} (l r:List α) (h:a∈l++r) : a∈l∨a∈r := by
  induction l with
  | nil=>exact .inr h
  | cons b l ih=>
    cases h with
    | head=>exact .inl (.head _)
    | tail _ h=>cases ih h with | inl hx=>exact .inl (.tail _ hx) | inr hr=>exact .inr hr
theorem singleMemEq {α:Type u} {a b:α} (h:a∈[b]) : a=b := by cases h with | head=>rfl | tail _ h=>nomatch h
theorem lastEqOfOutside (c:RangeCert) {α:Type u} (a:α) (l:List α) (ha:a∈l) (hn:l≠[]) (h:a∉l.dropLast) :
    a=l.getLast hn := by
  have e:=dropLastAppend c l hn
  have hm: a∈l.dropLast++[l.getLast hn]:=Eq.mp (congrArg (fun l=>a∈l) e.symm) ha
  exact (memAppendCase l.dropLast [l.getLast hn] hm).elim (fun hm=>False.elim (h hm)) singleMemEq
theorem dropLastLen (c:RangeCert) {α:Type u} (l:List α) : l.dropLast.length=l.length-1 :=
  (congrArg List.length (dropLastTake l)).trans ((Peanlib.TakeBoundaryExact.takeLen c l (l.length-1)).trans (Nat.min_eq_left (Nat.sub_le _ _)))
theorem idxLast (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) (h:a∉l.dropLast) :
    l.idxOf a=l.length-1 := by
  let hn:=nonemptyOfMem ha
  have e:=dropLastAppend c l hn
  have he:=lastEqOfOutside c a l ha hn h
  have eq:([l.getLast hn]:List α).idxOf a=0:=Eq.mp (congrArg (fun x=>([l.getLast hn]:List α).idxOf x=0) he.symm) (idxHead _ [])
  exact (congrArg (fun l=>l.idxOf a) e.symm).trans ((idxAppendAbsent a l.dropLast [l.getLast hn] h).trans
    ((congrArg (Nat.add l.dropLast.length) eq).trans ((Nat.add_zero _).trans (dropLastLen c l))))
theorem lengthPos {α:Type u} {a:α} {l:List α} (h:a∈l) : 0<l.length := by cases l with | nil=>nomatch h | cons a l=>exact Nat.succ_pos _
theorem lenPredSucc {α:Type u} (l:List α) (h:l≠[]) : l.length-1+1=l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>rfl
theorem nextIndex (c:RangeCert) (small:∀ n m:Nat,n<m→n%m=n) (self:∀ m:Nat,0<m→m%m=0) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    l.next a ha=l.get ⟨(l.idxOf a+1)%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := by
  cases l with
  | nil=>nomatch ha
  | cons b l=>
    let s:=b::l
    letI := memDec a s.dropLast
    by_cases h:a∈s.dropLast
    · change s.nextOr a b=_
      exact (nextOrAt c a b s h).trans (getEqIndex s _ _ (small _ _ (dropLastBound c a s h)).symm)
    · have ei: s.idxOf a+1=s.length:=(congrArg Nat.succ (idxLast c a s ha h)).trans (lenPredSucc s (fun e=>nomatch e))
      have ez:(s.idxOf a+1)%s.length=0 := (congrArg (fun x=>x%s.length) ei).trans (self _ (lengthPos ha))
      change s.nextOr a b=_
      exact (nextOrDefault c a b s h).trans ((getEqIndex s _ (Nat.succ_pos _) ez).symm)
theorem readInj (c:RangeCert) {α:Type u} (l:List α) (h:l.Nodup) (i j:Nat)
    (hi:i<l.length) (hj:j<l.length) (he:l.get ⟨i,hi⟩=l.get ⟨j,hj⟩) : i=j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases h with
    | cons hn hl=>
      cases i with
      | zero=>
        cases j with
        | zero=>rfl
        | succ j=>
          have e:a=l.get ⟨j,Nat.lt_of_succ_lt_succ hj⟩:=he
          exact False.elim (hn _ (getMem l j (Nat.lt_of_succ_lt_succ hj)) e)
      | succ i=>
        cases j with
        | zero=>
          have e:l.get ⟨i,Nat.lt_of_succ_lt_succ hi⟩=a:=he
          exact False.elim (hn _ (getMem l i (Nat.lt_of_succ_lt_succ hi)) e.symm)
        | succ j=>
          exact congrArg Nat.succ (ih hl i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) he)
theorem idxGet (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup)
    (i:Nat) (hi:i<l.length) : l.idxOf (l.get ⟨i,hi⟩)=i :=
  readInj c l h _ i (idxBound c _ l (getMem l i hi)) hi (idxRead c _ l (getMem l i hi))
theorem nextAtIndex (c:RangeCert) (small:∀ n m:Nat,n<m→n%m=n) (self:∀ m:Nat,0<m→m%m=0) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (i:Nat) (hi:i<l.length) :
    l.next (l.get ⟨i,hi⟩) (getMem l i hi)=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ :=
  (nextIndex c small self _ l (getMem l i hi)).trans (getEqIndex l _ _ (congrArg (fun x=>(x+1)%l.length) (idxGet c l h i hi)))
theorem nextCongr {α:Type u} [DecidableEq α] (l:List α) {x y:α} (hx:x∈l) (hy:y∈l) (e:x=y) : l.next x hx=l.next y hy := by subst y;rfl
theorem nextLastNodup (c:RangeCert) (small:∀ n m:Nat,n<m→n%m=n) (self:∀ m:Nat,0<m→m%m=0) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]) (h:l.Nodup) :
    l.next (l.getLast hn) (lastMember l hn)=l.head hn := by
  have el:=lastIndex l hn
  have ei: (l.length-1+1)%l.length=0 := (congrArg (fun x=>x%l.length) (lenPredSucc l hn)).trans (self _ (lengthPos (lastMember l hn)))
  have E:=nextAtIndex c small self l h (l.length-1) (lastLt l hn)
  exact (nextCongr l (getMem l _ _) (lastMember l hn) el).symm.trans (E.trans ((getEqIndex l _ (lengthPos (lastMember l hn)) ei).trans (headFromGet l hn _)))
def readOpt {α:Type u} : List α→Nat→Option α
  | [],_=>none
  | a::_,0=>some a
  | _::l,i+1=>readOpt l i
theorem readOptSome {α:Type u} (l:List α) (i:Nat) (h:i<l.length) :
    readOpt l i=some (l.get ⟨i,h⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)
theorem nextOrOpt (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∈l.dropLast) :
    some (l.nextOr a d)=readOpt l (l.idxOf a+1) :=
  (congrArg some (nextOrAt c a d l h)).trans (readOptSome l _ (dropLastBound c a l h)).symm

theorem idxBoundPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.idxOf a<l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    by_cases e:a=b
    · subst b;rw [idxHead];exact Nat.succ_pos _
    · rw [idxTail a b l e];exact Nat.succ_lt_succ (ih (memTailOfNe h e))
theorem dropLastBoundPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l.dropLast) :
    l.idxOf a+1<l.length := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>nomatch h
    | cons x r=>
      by_cases e:a=b
      · subst b;rw [idxHead];exact Nat.succ_lt_succ (Nat.succ_pos _)
      · have ht:=memTailOfNe h e
        rw [idxTail a b (x::r) e]
        exact Nat.succ_lt_succ (ih ht)
theorem assoc {α:Type u} (l r s:List α) : (l++r)++s=l++(r++s) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem adjacentInfix (c:RangeCert) {α:Type u} (l:List α) (i:Nat) (hi:i+1<l.length) :
    ([l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩,l.get ⟨i+1,hi⟩]:List α).IsInfix l := by
  let a:=l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩
  let b:=l.get ⟨i+1,hi⟩
  let p:=l.take i
  let r:=l.drop (i+2)
  refine ⟨p,r,?_⟩
  have h1:=Peanlib.TakeBoundaryExact.dropGet c l i (Nat.lt_trans (Nat.lt_succ_self _) hi)
  have h2:=Peanlib.TakeBoundaryExact.dropGet c l (i+1) hi
  have h:(a::b::r)=l.drop i:=(congrArg (List.cons a) h2).trans h1
  exact (assoc p [a,b] r).trans ((congrArg (List.append p) h).trans (takeDropAppend l i))
theorem nextOrInfix (c:RangeCert) {α:Type u} [DecidableEq α] (a d:α) (l:List α) (h:a∈l.dropLast) :
    ([a,l.nextOr a d]:List α).IsInfix l := by
  have H:=adjacentInfix c l (l.idxOf a) (dropLastBound c a l h)
  have e1:=idxRead c a l (memDropLastNative h)
  have e2:=(nextOrAt c a d l h).symm
  exact Eq.mp (congrArg (fun s=>s.IsInfix l) (congrArg₂ List.cons e1 (congrArg (fun x=>[x]) e2))) H
theorem nextConsShift (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α)
    (h:a∈l.dropLast) (hne:a≠b) :
    (b::l).next a (.tail _ (memDropLastNative h))=l.next a (memDropLastNative h) := by
  cases l with
  | nil=>nomatch h
  | cons x r=>
    change (if a=b then x else (x::r).nextOr a b)=(x::r).nextOr a x
    rw [if_neg hne]
    exact nextOrEqDefault c a b x (x::r) h
theorem nextConcat (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α)
    (hne:a≠b) (h:a∉l) (ha:a∈b::l++[a]) :
    (b::l++[a]).next a ha=b :=
  nextOrAppend c a b (b::l) (fun hm=>(memHeadCase hm).elim hne h)
theorem nextConsEq (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a∈a::b::l) :
    (a::b::l).next a h=b := by
  have e:=nextOrAt c a a (a::b::l) (.head _)
  exact e.trans (getEqIndex (a::b::l) _ (Nat.succ_lt_succ (Nat.succ_pos _)) (congrArg Nat.succ (idxHead a (b::l))))
theorem nextConsEq' (c:RangeCert) {α:Type u} [DecidableEq α] (a b z:α) (l:List α) (h:a∈b::z::l) (e:a=b) :
    (b::z::l).next a h=z := by subst b;exact nextConsEq c a z l h
theorem nextGetLastCons (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (l:List α)
    (ha:a∈l) (hh:a∈b::l) (hne:a≠b)
    (he:a=(b::l).getLast (fun e=>nomatch e)) (hn:l.Nodup) : (b::l).next a hh=b := by
  cases l with
  | nil=>nomatch ha
  | cons x l=>
    have hlast:a=(x::l).getLast (fun e=>nomatch e):=he
    have hnlast:a∉(b::x::l).dropLast:=by
      intro hm
      have ht:=memTailOfNe hm hne
      have hb:=dropLastBound c a (x::l) ht
      have e1:(x::l).idxOf a=(x::l).length-1:=
        (congrArg (fun z=>(x::l).idxOf z) hlast).trans ((congrArg (fun z=>(x::l).idxOf z) (lastIndex (x::l) (fun e=>nomatch e)).symm).trans (idxGet c (x::l) hn _ (lastLt (x::l) (fun e=>nomatch e))))
      rw [e1,lenPredSucc (x::l) (fun e=>nomatch e)] at hb
      exact Nat.lt_irrefl _ hb
    exact nextOrDefault c a b (b::x::l) hnlast

theorem nextOrChoice {α:Type u} [DecidableEq α] (a d:α) (l:List α) :
    l.nextOr a d=d∨l.nextOr a d∈l := by
  induction l with
  | nil=>exact .inl rfl
  | cons b l ih=>
    cases l with
    | nil=>exact .inl rfl
    | cons x r=>
      change (if a=b then x else (x::r).nextOr a d)=d∨(if a=b then x else (x::r).nextOr a d)∈b::x::r
      by_cases e:a=b
      · rw [if_pos e];exact .inr (.tail _ (.head _))
      · rw [if_neg e];exact ih.elim Or.inl (fun hm=>Or.inr (.tail _ hm))
theorem nextMemPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : l.next a h∈l := by
  cases l with
  | nil=>nomatch h
  | cons b l=>
    change (b::l).nextOr a b∈b::l
    exact (nextOrChoice a b (b::l)).elim (fun e=>Eq.mp (congrArg (fun a=>a∈b::l) e.symm) (.head _)) id
theorem headMember {α:Type u} (l:List α) (hn:l≠[]) : l.head hn∈l := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact .head _

end Peanlib.CycleNextExact
#print axioms Peanlib.CycleNextExact.idxBound
#print axioms Peanlib.CycleNextExact.idxAbsent
#print axioms Peanlib.CycleNextExact.idxRead
#print axioms Peanlib.CycleNextExact.dropLastBound
#print axioms Peanlib.CycleNextExact.nextOrAt
#print axioms Peanlib.CycleNextExact.nextOrDefault
#print axioms Peanlib.CycleNextExact.nextOrEqDefault
#print axioms Peanlib.CycleNextExact.nextOrMem
#print axioms Peanlib.CycleNextExact.memOfNextOr
#print axioms Peanlib.CycleNextExact.nextOrAppend
#print axioms Peanlib.CycleNextExact.nextOrLast
#print axioms Peanlib.CycleNextExact.nextLast
#print axioms Peanlib.CycleNextExact.nextMem

#print axioms Peanlib.CycleNextExact.idxLast
#print axioms Peanlib.CycleNextExact.nextIndex
#print axioms Peanlib.CycleNextExact.idxGet
#print axioms Peanlib.CycleNextExact.nextAtIndex
#print axioms Peanlib.CycleNextExact.nextLastNodup
#print axioms Peanlib.CycleNextExact.nextOrOpt

#print axioms Peanlib.CycleNextExact.idxBoundPlain
#print axioms Peanlib.CycleNextExact.dropLastBoundPlain
#print axioms Peanlib.CycleNextExact.adjacentInfix
#print axioms Peanlib.CycleNextExact.nextOrInfix
#print axioms Peanlib.CycleNextExact.nextConsShift
#print axioms Peanlib.CycleNextExact.nextConcat
#print axioms Peanlib.CycleNextExact.nextConsEq
#print axioms Peanlib.CycleNextExact.nextConsEq'
#print axioms Peanlib.CycleNextExact.nextGetLastCons

#print axioms Peanlib.CycleNextExact.nextMemPlain
#print axioms Peanlib.CycleNextExact.headMember
