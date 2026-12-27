import Replay
import ListDedupCount
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
open Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListBoolCount Peanlib.FinTableBase Peanlib.FinCountClean
namespace Peanlib.ListWeightedDedup
universe u
set_option maxHeartbeats 0
set_option linter.unusedVariables false

theorem sumSplit {A:Type u}(f g:A→Nat)(l:List A): (l.map (fun x=>f x+g x)).foldr Nat.add 0=(l.map f).foldr Nat.add 0+(l.map g).foldr Nat.add 0 := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    change f x+g x+(l.map (fun x=>f x+g x)).foldr Nat.add 0=(f x+(l.map f).foldr Nat.add 0)+(g x+(l.map g).foldr Nat.add 0)
    rw [ih,Nat.add_assoc,Nat.add_left_comm (g x),←Nat.add_assoc]

theorem sumPoint {A:Type u}(f g:A→Nat)(l:List A)(h:∀ x∈l,f x=g x):(l.map f).foldr Nat.add 0=(l.map g).foldr Nat.add 0 := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    change f x+(l.map f).foldr Nat.add 0=g x+(l.map g).foldr Nat.add 0
    rw [h x (.head _),ih (fun y hy=>h y (.tail _ hy))]

theorem symmBEq {A:Type u}[DecidableEq A](a x:A):(a==x)=(x==a) := by
  by_cases h:a=x
  · subst x;rfl
  · have h1:(a==x)=false:=by cases e:a==x with | false=>rfl | true=>exact False.elim (h (eq_of_beq e))
    have h2:(x==a)=false:=by cases e:x==a with | false=>rfl | true=>exact False.elim (h (eq_of_beq e).symm)
    exact h1.trans h2.symm

theorem sumIndicator {A:Type u}[DecidableEq A](a:A)(l:List A):(l.map (fun x=>if a==x then 1 else 0)).foldr Nat.add 0=l.count a := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    change (if a==x then 1 else 0)+(l.map (fun x=>if a==x then 1 else 0)).foldr Nat.add 0=(x::l).count a
    rw [ih,countStep,symmBEq]

theorem filterCount {A:Type u}[DecidableEq A](p:A→Bool)(a:A)(l:List A):(l.filter p).count a=if p a then l.count a else 0 := by
  induction l with
  | nil=>cases p a <;>rfl
  | cons x l ih=>
    by_cases hx:p x=true
    · have he:(x::l).filter p=x::l.filter p:=by change (match p x with | true=>x::l.filter p | false=>l.filter p)=_;rw [hx]
      rw [he,countStep,countStep,ih]
      by_cases h:x=a
      · subst x;rw [hx];rfl
      · have hn:(x==a)=false:=by cases e:x==a with | false=>rfl | true=>exact False.elim (h (eq_of_beq e))
        rw [hn]; cases p a <;>rfl
    · have he0:p x=false:=by cases e:p x with | false=>rfl | true=>exact False.elim (hx e)
      have he:(x::l).filter p=l.filter p:=by change (match p x with | true=>x::l.filter p | false=>l.filter p)=_;rw [he0]
      rw [he,ih,countStep]
      by_cases h:x=a
      · subst x;rw [he0];rfl
      · have hn:(x==a)=false:=by cases e:x==a with | false=>rfl | true=>exact False.elim (h (eq_of_beq e))
        rw [hn];cases p a <;>first | rfl | exact (Nat.zero_add _).symm

def W {A:Type u}[DecidableEq A](p:A→Bool)(l t:List A):Nat:=((t.filter p).map (fun x=>l.count x)).foldr Nat.add 0

theorem Wstep {A:Type u}[DecidableEq A](p:A→Bool)(a:A)(l t:List A): W p (a::l) t = (t.filter p).count a+W p l t := by
  unfold W
  exact (sumPoint (fun x=>(a::l).count x) (fun x=>(if a==x then 1 else 0)+l.count x) _ (fun x _=>countStep x a l)).trans ((sumSplit _ _ _).trans (congrArg (fun z=>z+_) (sumIndicator a _)))

theorem WconsTarget {A:Type u}[DecidableEq A](p:A→Bool)(l:List A)(a:A)(t:List A):W p l (a::t)=if p a then l.count a+W p l t else W p l t := by
  unfold W
  cases e:p a with
  | false=>
    have h:(a::t).filter p=t.filter p:=by change (match p a with | true=>a::t.filter p | false=>t.filter p)=_;rw [e]
    rw [h,if_neg (fun h=>Bool.noConfusion h)]
  | true=>
    have h:(a::t).filter p=a::t.filter p:=by change (match p a with | true=>a::t.filter p | false=>t.filter p)=_;rw [e]
    rw [h];rfl

theorem countPstepCF {A:Type u}(p:A→Bool)(a:A)(l:List A):(a::l).countP p=bit p a+l.countP p :=
  (countTally p (a::l)).trans ((tallyCons p a l l.length).trans (congrArg (Nat.add (bit p a)) (countTally p l).symm))

theorem partitionPA {A:Type u}[DecidableEq A](cert:Peanlib.ListBoolCount.Cert)(p:A→Bool)(l:List A):W p l l.dedup=l.countP p := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [dedupStep]
    letI := decMemCF a l.dedup
    by_cases hm:a∈l.dedup
    · rw [if_pos hm,Wstep,filterCount,oneOfMem cert l.dedup a (dedupNodup l) hm,ih,countPstepCF]
      unfold bit;cases p a <;>rfl
    · rw [if_neg hm,WconsTarget,Wstep,filterCount,(countZero cert a l.dedup).mpr hm,ih,countPstepCF,countStep,beq_self_eq_true,(countZero cert a l).mpr (fun h=>hm ((memDedup a l).mpr h))]
      unfold bit
      cases p a with
      | false=>rfl
      | true=>change 1+(0+l.countP p)=1+l.countP p;rw [Nat.zero_add]

theorem filterTrue {A:Type u}(l:List A):l.filter (fun _=>true)=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih

theorem exact_sum_map_count_dedup_filter_eq_countP {α:Type u}[DecidableEq α](p:α→Bool)(l:List α): ((l.dedup.filter p).map (fun x=>l.count x)).foldr Nat.add 0=l.countP p := partitionPA Replay.exportedNegative p l

theorem exact_sum_map_count_dedup_eq_length {α:Type u}[DecidableEq α](l:List α):(l.dedup.map (fun x=>l.count x)).foldr Nat.add 0=l.length := by
  have h:=partitionPA Replay.exportedNegative (fun _=>true) l
  unfold W at h
  rw [filterTrue] at h
  exact h.trans (fullEq Replay.exportedNegative _ l (fun _ _=>rfl))
#print axioms sumSplit
#print axioms sumPoint
#print axioms symmBEq
#print axioms sumIndicator
#print axioms filterCount
#print axioms W
#print axioms Wstep
#print axioms WconsTarget
#print axioms countPstepCF
#print axioms partitionPA
#print axioms filterTrue
#print axioms exact_sum_map_count_dedup_filter_eq_countP
#print axioms exact_sum_map_count_dedup_eq_length
end Peanlib.ListWeightedDedup
