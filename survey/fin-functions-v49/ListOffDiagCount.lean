import ListSubpermCount
import ListPermAuxCount
import ListCountMap
import Mathlib.Data.List.OffDiag
namespace Peanlib.ListOffDiagCount
open Peanlib.FinTableBase
open Peanlib.ListCountErase
open Peanlib.ListCountMap
open Peanlib.ListSubpermCount
open Peanlib.ListNodupCount
set_option linter.style.haveILetI false
theorem zipShift {α:Type u} (l:List α) (k:Nat) : l.zipIdx (k+1)=(l.zipIdx k).map (fun p=>(p.1,p.2+1)) := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (a,k+1)) (ih (k+1))
theorem zipSecond {α:Type u} (l:List α) (k:Nat) (a:α) : (l.zipIdx k).map (fun p=>(p.1,a))=l.map (fun x=>(x,a)) := by
  induction l generalizing k with
  | nil=>rfl
  | cons b l ih=>exact congrArg (List.cons (b,a)) (ih (k+1))
theorem flatMapMap {α:Type u} {β:Type v} {γ:Type w} (l:List α) (g:α→β) (f:β→List γ) :
    (l.map g).flatMap f=l.flatMap (fun x=>f (g x)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (fun z=>f (g a)++z) ih
theorem shiftRows {α:Type u} [BEq (α×α)] (l:List α) (c a b:α) (xs:List (α×Nat)) :
    (xs.flatMap (fun p=>( (c::l).eraseIdx (p.2+1)).map (Prod.mk p.1))).count (a,b)=
    (xs.map (fun p=>(p.1,c))).count (a,b)+(xs.flatMap (fun p=>(l.eraseIdx p.2).map (Prod.mk p.1))).count (a,b) := by
  induction xs with
  | nil=>rfl
  | cons p xs ih=>
    change (((p.1,c)::(l.eraseIdx p.2).map (Prod.mk p.1))++xs.flatMap (fun p=>((c::l).eraseIdx (p.2+1)).map (Prod.mk p.1))).count (a,b)=
      ((p.1,c)::xs.map (fun p=>(p.1,c))).count (a,b)+((l.eraseIdx p.2).map (Prod.mk p.1)++xs.flatMap (fun p=>(l.eraseIdx p.2).map (Prod.mk p.1))).count (a,b)
    rw [countAppend,countStep,countStep,countAppend,ih]
    exact (Nat.add_assoc _ _ _).trans ((congrArg (Nat.add _) (Nat.add_left_comm _ _ _)).trans (Nat.add_assoc _ _ _).symm)
theorem offDiagStep {α:Type u} [BEq (α×α)] (l:List α) (a b c:α) :
    ((c::l).offDiag).count (a,b)= (l.map (Prod.mk c)).count (a,b)+(l.map (fun x=>(x,c))).count (a,b)+l.offDiag.count (a,b) := by
  change ((l.map (Prod.mk c))++(l.zipIdx 1).flatMap (fun p=>((c::l).eraseIdx p.2).map (Prod.mk p.1))).count (a,b)=_
  rw [zipShift l 0,flatMapMap,countAppend,shiftRows,zipSecond l 0 c]
  exact (Nat.add_assoc _ _ _).symm

theorem pairBeqRefl {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (p:α×β) : (p==p)=true := by
  obtain ⟨a,b⟩:=p
  change ((a==a) && (b==b))=true
  rw [beq_self_eq_true a,beq_self_eq_true b];rfl
theorem pairEqOfBeq {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (p q:α×β) (h:(p==q)=true) : p=q := by
  obtain ⟨a,b⟩:=p;obtain ⟨c,d⟩:=q
  change ((a==c) && (b==d))=true at h
  by_cases e:a==c
  · rw [e] at h
    exact Prod.ext (eq_of_beq e) (eq_of_beq h)
  · have he:(a==c)=false:=by cases hh:a==c; rfl; exact False.elim (e hh)
    rw [he] at h
    exact False.elim (Bool.noConfusion h)
theorem pairLawful {α:Type u} {β:Type v} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] : LawfulBEq (α×β) :=
  { rfl := pairBeqRefl _, eq_of_beq := fun h=>pairEqOfBeq _ _ h }
theorem rowOne (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l:List α) (a b x:α) :
    (l.map (Prod.mk x)).count (a,b)=if x=a then l.count b else 0 := by
  letI : LawfulBEq (α×α) := pairLawful
  by_cases h:x=a
  · subst x; exact (countMap c l (Prod.mk a) (fun i j e=>congrArg Prod.snd e) b).trans (if_pos rfl).symm
  · have hn:(a,b)∉l.map (Prod.mk x) := by
      intro hm
      obtain ⟨i,hi,e⟩:=ListPermAuxCount.mapOrigin (Prod.mk x) l (a,b) hm
      exact h (congrArg Prod.fst e)
    exact ((countZero (listCert c) (a,b) _).mpr hn).trans (if_neg h).symm
theorem rowTwo (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l:List α) (a b x:α) :
    (l.map (fun y=>(y,x))).count (a,b)=if x=b then l.count a else 0 := by
  letI : LawfulBEq (α×α) := pairLawful
  by_cases h:x=b
  · subst x; exact (countMap c l (fun y=>(y,b)) (fun i j e=>congrArg Prod.fst e) a).trans (if_pos rfl).symm
  · have hn:(a,b)∉l.map (fun y=>(y,x)) := by
      intro hm
      obtain ⟨i,hi,e⟩:=ListPermAuxCount.mapOrigin (fun y=>(y,x)) l (a,b) hm
      exact h (congrArg Prod.snd e)
    exact ((countZero (listCert c) (a,b) _).mpr hn).trans (if_neg h).symm
theorem selfSub (n:Nat) : n*n-n=n*(n-1) := by
  cases n with
  | zero=>rfl
  | succ n =>
    have e:(n+1)+(n+1)*n=(n+1)*(n+1):=Nat.add_comm _ _
    exact (readSub e).symm
theorem diagStep (n:Nat) : n+n+(n*n-n)=(n+1)*(n+1)-(n+1) := by
  cases n with
  | zero=>rfl
  | succ n =>
    rw [selfSub,selfSub]
    change (n+1)+(n+1)+(n+1)*n=(n+2)*(n+1)
    have e:(n+1)+(n+1)*n=(n+1)*(n+1):=Nat.add_comm _ _
    exact (Nat.add_assoc _ _ _).trans ((congrArg (Nat.add (n+1)) e).trans ((Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm))
theorem offDiagCount (c:Peanlib.ListCountErase.Cert) {α:Type u} [DecidableEq α] (l:List α) (a b:α) :
    l.offDiag.count (a,b)=l.count a*l.count b-(if a=b then l.count a else 0) := by
  induction l with
  | nil =>
    change 0=0*0-(if a=b then 0 else 0)
    by_cases h:a=b
    · rw [if_pos h]
    · rw [if_neg h]
  | cons x l ih =>
    rw [offDiagStep,rowOne c,rowTwo c,ih,countStep,countStep]
    by_cases hab:a=b
    · subst b
      by_cases h:x=a
      · subst x
        repeat rw [if_pos rfl]
        repeat rw [if_pos (beq_self_eq_true a)]
        repeat rw [Nat.one_add]
        exact diagStep _
      · have hn:(x==a)≠true:=fun e=>h (eq_of_beq e)
        repeat rw [if_pos rfl]
        repeat rw [if_neg h]
        repeat rw [if_neg hn]
        repeat rw [Nat.zero_add]
    · repeat rw [if_neg hab]
      repeat rw [Nat.sub_zero]
      by_cases ha:x=a
      · subst x
        have hn:(a==b)≠true:=fun e=>hab (eq_of_beq e)
        repeat rw [if_pos rfl]
        repeat rw [if_neg hab]
        repeat rw [if_pos (beq_self_eq_true a)]
        repeat rw [if_neg hn]
        repeat rw [Nat.add_zero]
        repeat rw [Nat.zero_add]
        rw [Nat.one_add]
        exact (Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm
      · by_cases hb:x=b
        · subst x
          have hn:(b==a)≠true:=fun e=>ha (eq_of_beq e)
          repeat rw [if_neg ha]
          repeat rw [if_pos rfl]
          repeat rw [if_neg hn]
          repeat rw [if_pos (beq_self_eq_true b)]
          repeat rw [Nat.zero_add]
          rw [Nat.mul_add,Nat.mul_one]
        · have hna:(x==a)≠true:=fun e=>ha (eq_of_beq e)
          have hnb:(x==b)≠true:=fun e=>hb (eq_of_beq e)
          repeat rw [if_neg ha]
          repeat rw [if_neg hb]
          repeat rw [if_neg hna]
          repeat rw [if_neg hnb]
          repeat rw [Nat.zero_add]
end Peanlib.ListOffDiagCount

#print axioms Peanlib.ListOffDiagCount.zipShift
#print axioms Peanlib.ListOffDiagCount.zipSecond
#print axioms Peanlib.ListOffDiagCount.flatMapMap
#print axioms Peanlib.ListOffDiagCount.shiftRows
#print axioms Peanlib.ListOffDiagCount.offDiagStep
#print axioms Peanlib.ListOffDiagCount.pairBeqRefl
#print axioms Peanlib.ListOffDiagCount.pairEqOfBeq
#print axioms Peanlib.ListOffDiagCount.pairLawful
#print axioms Peanlib.ListOffDiagCount.rowOne
#print axioms Peanlib.ListOffDiagCount.rowTwo
#print axioms Peanlib.ListOffDiagCount.selfSub
#print axioms Peanlib.ListOffDiagCount.diagStep
#print axioms Peanlib.ListOffDiagCount.offDiagCount
