import CycleModExact
import RevzipExact
namespace Peanlib.CycleRotateExact
open Peanlib.CycleNextExact Peanlib.CycleModExact Peanlib.LastBoundaryExact Peanlib.RevzipExact
set_option linter.unusedVariables false
set_option linter.unusedTactic false
theorem appendNil {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem splitTake {α:Type u} (orig xs acc:List α) (n:Nat) (h:acc.reverse++xs=orig) :
    (List.splitAt.go orig xs n acc).1=acc.reverse++xs.take n := by
  induction xs generalizing acc n with
  | nil=>cases n <;> exact h.symm
  | cons a xs ih=>
    cases n with
    | zero=>exact (appendNil _).symm
    | succ n=>
      have e:(a::acc).reverse++xs=orig:=by rw [reverseCons,assoc];exact h
      change (List.splitAt.go orig xs n (a::acc)).1=acc.reverse++a::xs.take n
      rw [ih (a::acc) n e,reverseCons,assoc]
      rfl
theorem splitDrop {α:Type u} (orig xs acc:List α) (n:Nat) :
    (List.splitAt.go orig xs n acc).2=xs.drop n := by
  induction xs generalizing n acc with
  | nil=>cases n <;> rfl
  | cons a xs ih=>cases n with | zero=>rfl | succ n=>exact ih (a::acc) n
theorem rotateForm {α:Type u} (l:List α) (n:Nat) : l.rotate n=l.drop (n%l.length)++l.take (n%l.length) := by
  change (List.splitAt.go l l (n%l.length) []).2++(List.splitAt.go l l (n%l.length) []).1=_
  rw [splitDrop,splitTake l l [] _ rfl]
  rfl
theorem rotateOnce (c:Cert) {α:Type u} (a:α) (l:List α) : (a::l).rotate 1=l++[a] := by
  rw [rotateForm]
  cases l with
  | nil=>
    change List.drop (1%1) [a]++List.take (1%1) [a]=[]++[a]
    rw [modSelf c 1 (Nat.succ_pos _)];rfl
  | cons b l=>rw [modSmall c 1 (a::b::l).length (Nat.succ_lt_succ (Nat.succ_pos _))];rfl
theorem rotatePred (c:Cert) {α:Type u} (l:List α) (hn:l≠[]) :
    l.rotate (l.length-1)=[l.getLast hn]++l.dropLast := by
  rw [rotateForm,modSmall c _ _ (lastLt l hn),lastDrop (rangeCert c) l hn,dropLastTake]
theorem getAppendLeft {α:Type u} (l r:List α) (i:Nat) (hi:i<l.length) (ha:i<(l++r).length) :
    (l++r).get ⟨i,ha⟩=l.get ⟨i,hi⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ ha)
theorem getAppendAt {α:Type u} (l r:List α) (i:Nat) (hi:i<r.length) (ha:l.length+i<(l++r).length) :
    (l++r).get ⟨l.length+i,ha⟩=r.get ⟨i,hi⟩ := by
  induction l with
  | nil=>
    exact getEqIndex r _ hi (Nat.zero_add _)
  | cons a l ih=>
    have e: (a::l).length+i=(l.length+i)+1:=Nat.add_right_comm _ _ _
    have h' : (l.length+i)+1 < (a::l++r).length := Eq.mp (congrArg (fun k=>k<(a::l++r).length) e) ha
    exact (getEqIndex (a::l++r) ha h' e).trans (ih (Nat.lt_of_succ_lt_succ h'))
theorem getTake {α:Type u} (l:List α) (n i:Nat) (hi:i<(l.take n).length) (hl:i<l.length) :
    (l.take n).get ⟨i,hi⟩=l.get ⟨i,hl⟩ := by
  induction l generalizing n i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hl)
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ hi)
    | succ n=>cases i with | zero=>rfl | succ i=>exact ih n i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hl)
theorem pmapLen {α:Type u} {β:Type v} {p:α→Prop} (f:∀ a,p a→β) (l:List α) (h:∀ a∈l,p a) :
    (l.pmap f h).length=l.length := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ (ih (fun a ha=>h a (.tail _ ha)))
theorem pmapRead {α:Type u} {β:Type v} {p:α→Prop} (f:∀ a,p a→β) (l:List α) (h:∀ a∈l,p a)
    (i:Nat) (hi:i<l.length) (hp:i<(l.pmap f h).length) :
    (l.pmap f h).get ⟨i,hp⟩=f (l.get ⟨i,hi⟩) (h _ (getMem l i hi)) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih (fun a ha=>h a (.tail _ ha)) i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hp)
theorem extIndex {α:Type u} (l r:List α) (h:l.length=r.length)
    (H:∀ i (hi:i<l.length) (hj:i<r.length),l.get ⟨i,hi⟩=r.get ⟨i,hj⟩) : l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons a r=>nomatch h
  | cons a l ih=>
    cases r with
    | nil=>nomatch h
    | cons b r=>
      exact congrArg₂ List.cons (H 0 (Nat.succ_pos _) (Nat.succ_pos _))
        (ih r (Nat.succ.inj h) (fun i hi hj=>H (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)))
theorem pmapNext (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) :
    (l.pmap l.next (fun _ h=>h))=l.rotate 1 := by
  cases l with
  | nil=>rfl
  | cons a r=>
    let l:=a::r
    rw [rotateOnce c a r]
    have lenp:(l.pmap l.next (fun _ h=>h)).length=l.length:=pmapLen l.next l _
    have lenr:(r++[a]).length=l.length:=appendLength r [a]
    apply extIndex _ _ (lenp.trans lenr.symm)
    intro i hi hj
    have hii:i<l.length:=lenp ▸ hi
    have hfirst: (l.pmap l.next (fun _ h=>h)).get ⟨i,hi⟩=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hii)⟩ :=
      (pmapRead l.next l _ i hii hi).trans (nextAtIndex c l h i hii)
    have casesI: i=r.length∨i<r.length:=(Peanlib.NatRangeExact.cut (rangeCert c) i r.length).mp hii
    cases casesI with
    | inl e=>
      have e2:(i+1)%l.length=0:=(congrArg (fun x=>(x+1)%l.length) e).trans (modSelf c l.length (Nat.succ_pos _))
      have rget:(r++[a]).get ⟨i,hj⟩=a:=
        (getEqIndex (r++[a]) hj (e ▸ hj) e).trans (getAppendAt r [a] 0 (Nat.succ_pos _) _)
      exact hfirst.trans ((getEqIndex l _ (Nat.succ_pos _) e2).trans rget.symm)
    | inr hlt=>
      have e2:(i+1)%l.length=i+1:=modSmall c _ _ (Nat.succ_lt_succ hlt)
      exact hfirst.trans ((getEqIndex l _ (Nat.succ_lt_succ hlt) e2).trans (getAppendLeft r [a] i hlt hj).symm)
theorem pmapPrev (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) :
    (l.pmap (prevCF l) (fun _ h=>h))=l.rotate (l.length-1) := by
  cases l with
  | nil=>rfl
  | cons a r=>
    let l:=a::r
    let hn:l≠[]:=fun e=>nomatch e
    rw [rotatePred c l hn]
    have lenp:(l.pmap (prevCF l) (fun _ h=>h)).length=l.length:=pmapLen (prevCF l) l _
    have lend:l.dropLast.length=l.length-1:=dropLastLen (rangeCert c) l
    have lenr:([l.getLast hn]++l.dropLast).length=l.length:=
      (appendLength [l.getLast hn] l.dropLast).trans
        ((congrArg (Nat.add 1) lend).trans ((Nat.add_comm _ _).trans (lenPredSucc l hn)))
    apply extIndex _ _ (lenp.trans lenr.symm)
    intro i hi hj
    have hii:i<l.length:=lenp ▸ hi
    have hfirst:(l.pmap (prevCF l) (fun _ h=>h)).get ⟨i,hi⟩=l.get ⟨(i+(l.length-1))%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hii)⟩:=
      (pmapRead (prevCF l) l _ i hii hi).trans (prevAtIndex c l h i hii)
    cases i with
    | zero=>
      have e:(0+(l.length-1))%l.length=l.length-1:=(congrArg (fun x=>x%l.length) (Nat.zero_add _)).trans (modSmall c _ _ (lastLt l hn))
      exact hfirst.trans ((getEqIndex l _ (lastLt l hn) e).trans (lastIndex l hn))
    | succ i=>
      have hb:i<l.dropLast.length:=Nat.lt_of_succ_lt_succ hj
      have hl:i<l.length:=Nat.lt_trans (Nat.lt_succ_self _) hii
      have e: (i+1+(l.length-1))%l.length=i:=predMod c (i+1) l.length hii (Nat.succ_pos _)
      have hr:l.dropLast.get ⟨i,hb⟩=l.get ⟨i,hl⟩ := by
        have he:=dropLastTake l
        exact Eq.mp (congrArg (fun t=>∀ hi:i<t.length,t.get ⟨i,hi⟩=l.get ⟨i,hl⟩) he.symm) (fun hi=>getTake l (l.length-1) i hi hl) hb
      exact hfirst.trans ((getEqIndex l _ hl e).trans hr.symm)
theorem readOptAppendLeft {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) :
    readOpt (l++r) i=readOpt l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)
theorem readOptAppendAt {α:Type u} (l r:List α) (i:Nat) :
    readOpt (l++r) (l.length+i)=readOpt r i := by
  induction l with
  | nil=>change readOpt r (0+i)=readOpt r i;rw [Nat.zero_add]
  | cons a l ih=>
    change readOpt (a::(l++r)) (l.length.succ+i)=readOpt r i
    rw [Nat.succ_add];exact ih
theorem reverseReadOpt {α:Type u} (l:List α) (i j:Nat) (e:i+j+1=l.length) :
    readOpt l.reverse i=readOpt l j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases j with
    | zero=>
      have h:i=l.length:=Nat.succ.inj e
      rw [reverseCons,h,←reverseLen l]
      exact readOptAppendAt l.reverse [a] 0
    | succ j=>
      have h:i+j+1=l.length:=Nat.succ.inj e
      have hi:i<l.length:=Eq.mpr (congrArg (fun z=>i<z) h.symm) (Nat.succ_le_succ (Nat.le_add_right i j))
      have hr:i<l.reverse.length:=(reverseLen l).symm ▸ hi
      rw [reverseCons,readOptAppendLeft _ _ _ hr]
      exact ih i j h
theorem reverseRead {α:Type u} (l:List α) (i j:Nat) (hi:i<l.reverse.length) (hj:j<l.length) (e:i+j+1=l.length) :
    l.reverse.get ⟨i,hi⟩=l.get ⟨j,hj⟩ :=
  Option.some.inj ((readOptSome l.reverse i hi).symm.trans ((reverseReadOpt l i j e).trans (readOptSome l j hj)))
theorem compIndex (m i:Nat) (hi:i<m) : i+(m-(i+1))+1=m :=
  (Nat.add_right_comm i (m-(i+1)) 1).trans (Peanlib.FinTupleRepeat.addSub hi)
theorem compBound (m i:Nat) (hi:i<m) : m-(i+1)<m := by
  exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) (Nat.succ_pos _)
theorem memAppendLeft {α:Type u} {a:α} {l:List α} (r:List α) (h:a∈l) : a∈l++r := by
  induction h with | head=>exact .head _ | tail b h ih=>exact .tail b ih
theorem memAppendRight {α:Type u} {a:α} (l:List α) {r:List α} (h:a∈r) : a∈l++r := by
  induction l with | nil=>exact h | cons b l ih=>exact .tail b ih
theorem reverseMemPlain {α:Type u} {a:α} {l:List α} (h:a∈l) : a∈l.reverse := by
  induction h with
  | head=>rw [reverseCons];exact memAppendRight _ (.head _)
  | tail b h ih=>rw [reverseCons];exact memAppendLeft [b] ih
theorem nodupFromIndex (c:Cert) {α:Type u} [DecidableEq α] (l:List α)
    (H:∀ i j:Nat,∀ (hi:i<l.length) (hj:j<l.length),l.get ⟨i,hi⟩=l.get ⟨j,hj⟩→i=j) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    apply List.Pairwise.cons
    · intro b hb e
      subst b
      have hi:=idxBound (rangeCert c) a l hb
      have he:a=(a::l).get ⟨l.idxOf a+1,Nat.succ_lt_succ hi⟩:=(idxRead (rangeCert c) a l hb).symm
      exact Nat.noConfusion (H 0 _ (Nat.succ_pos _) (Nat.succ_lt_succ hi) he)
    · apply ih
      intro i j hi hj he
      exact Nat.succ.inj (H (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) he)
theorem addCancelRight {a b c:Nat} (h:a+c=b+c) : a=b := by
  induction c with | zero=>exact h | succ c ih=>exact ih (Nat.succ.inj h)
theorem reverseNodup (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) : l.reverse.Nodup := by
  apply nodupFromIndex c
  intro i j hi hj he
  have hi':i<l.length:=reverseLen l ▸ hi
  have hj':j<l.length:=reverseLen l ▸ hj
  let p:=l.length-(i+1)
  let q:=l.length-(j+1)
  have ep:=compIndex l.length i hi'
  have eq:=compIndex l.length j hj'
  have hp:=compBound l.length i hi'
  have hq:=compBound l.length j hj'
  have hpq:p=q:=readInj (rangeCert c) l h p q hp hq
    ((reverseRead l i p hi hp ep).symm.trans (he.trans (reverseRead l j q hj hq eq)))
  exact addCancelRight (Nat.succ.inj (ep.trans (eq.symm.trans (congrArg (fun z=>j+z+1) hpq.symm))))

theorem complementStep (c:Cert) (m i j:Nat) (hi:i<m) (e:i+j+1=m) :
    ((j+(m-1))%m)+((i+1)%m)+1=m := by
  cases j with
  | zero=>
    have ei:i+1=m:=e
    rw [Nat.zero_add,ei,modSelf c m (Nat.lt_of_le_of_lt (Nat.zero_le _) hi),modSmall c _ _ (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) (Nat.succ_pos _)),Nat.add_zero]
    exact predSucc m (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  | succ j=>
    have e1:(i+1)+(j+1)=m:=(Nat.add_right_comm i 1 (j+1)).trans e
    have e2:(j+1)+(i+1)=m:=(Nat.add_comm (j+1) (i+1)).trans e1
    have hii:i+1<m:=Eq.mp (congrArg (fun x=>i+1<x) e1) (Nat.succ_le_succ (Nat.le_add_right (i+1) j))
    have hj:j+1<m:=Eq.mp (congrArg (fun x=>j+1<x) e2) (Nat.succ_le_succ (Nat.le_add_right (j+1) i))
    rw [predMod c _ _ hj (Nat.succ_pos _),modSmall c _ _ hii]
    exact (congrArg Nat.succ (congrArg Nat.succ (Nat.add_comm j i))).trans e
theorem prevReverse (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (a:α) (ha:a∈l) :
    prevCF l.reverse a (reverseMemPlain ha)=l.next a ha := by
  let i:=l.idxOf a
  have hi:i<l.length:=idxBound (rangeCert c) a l ha
  let j:=l.length-(i+1)
  have hj:j<l.length:=compBound l.length i hi
  have hrj:j<l.reverse.length:=(reverseLen l).symm ▸ hj
  have e:j+i+1=l.length:=(congrArg Nat.succ (Nat.add_comm j i)).trans (compIndex l.length i hi)
  have he:l.reverse.get ⟨j,hrj⟩=a:=(reverseRead l j i hrj hi e).trans (idxRead (rangeCert c) a l ha)
  let k:=(j+(l.reverse.length-1))%l.reverse.length
  have hk:k<l.reverse.length:=Nat.mod_lt _ (lengthPos (reverseMemPlain ha))
  let t:=(i+1)%l.length
  have ht:t<l.length:=Nat.mod_lt _ (lengthPos ha)
  have eq:k+t+1=l.length:=by
    change ((j+(l.reverse.length-1))%l.reverse.length)+((i+1)%l.length)+1=l.length
    rw [reverseLen]
    exact complementStep c l.length i j hi (compIndex l.length i hi)
  calc
    prevCF l.reverse a (reverseMemPlain ha) =
      prevCF l.reverse (l.reverse.get ⟨j,hrj⟩) (getMem _ _ _) := prevCongr _ _ _ he.symm
    _=l.reverse.get ⟨k,hk⟩ := prevAtIndex c _ (reverseNodup c l h) j hrj
    _=l.get ⟨t,ht⟩ := reverseRead l k t hk ht eq
    _=l.next a ha := (nextIndex c a l ha).symm
theorem prevListCongr {α:Type u} [DecidableEq α] {l r:List α} (a:α) (hl:a∈l) (hr:a∈r) (e:l=r) :
    prevCF l a hl=prevCF r a hr := by subst r;rfl
theorem nextReverse (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (a:α) (ha:a∈l) :
    l.reverse.next a (reverseMemPlain ha)=prevCF l a ha :=
  (prevReverse c l.reverse (reverseNodup c l h) a (reverseMemPlain ha)).symm.trans
    (prevListCongr a _ _ (reverseReverse l))

end Peanlib.CycleRotateExact
#print axioms Peanlib.CycleRotateExact.rotateOnce
#print axioms Peanlib.CycleRotateExact.rotatePred
#print axioms Peanlib.CycleRotateExact.getAppendLeft
#print axioms Peanlib.CycleRotateExact.getAppendAt
#print axioms Peanlib.CycleRotateExact.getTake
#print axioms Peanlib.CycleRotateExact.pmapLen
#print axioms Peanlib.CycleRotateExact.pmapRead
#print axioms Peanlib.CycleRotateExact.extIndex
#print axioms Peanlib.CycleRotateExact.pmapNext
#print axioms Peanlib.CycleRotateExact.pmapPrev

#print axioms Peanlib.CycleRotateExact.reverseRead
#print axioms Peanlib.CycleRotateExact.reverseMemPlain
#print axioms Peanlib.CycleRotateExact.reverseNodup

#print axioms Peanlib.CycleRotateExact.complementStep
#print axioms Peanlib.CycleRotateExact.prevReverse
#print axioms Peanlib.CycleRotateExact.nextReverse
