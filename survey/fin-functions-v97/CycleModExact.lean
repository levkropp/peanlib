import CycleNextExact
import FinTupleRepeat
namespace Peanlib.CycleModExact
open Peanlib.NatRangeExact Peanlib.CycleNextExact Peanlib.LastBoundaryExact Peanlib.FinTableBase
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
abbrev RGraph (n m r : Nat) : Prop := NPair (m = 0 → r = n) (NLt 0 m → NPair (NLt r m) (NEx fun q => m*q+r=n))
abbrev SmallLaw : Prop := ∀ (n m r : Nat), RGraph n m r → NLt n m → r = n
abbrev SelfLaw : Prop := ∀ (m r : Nat), RGraph m m r → NLt 0 m → r = 0
abbrev AddLaw : Prop := ∀ (n m r : Nat), RGraph (n+m) m r → NLt n m → r = n
abbrev Cert:=NPair RangeCert (NPair SmallLaw (NPair SelfLaw AddLaw))
theorem rangeCert (c:Cert) : RangeCert := fun no=>c (fun r _=>r no)
theorem remGraph (n m:Nat) (hm:0<m) : RGraph n m (n%m) := by
  intro no
  apply no
  · intro e;exact False.elim (Nat.ne_of_gt hm e)
  · intro h con
    apply con ((nLtIff _ _).mpr (Nat.mod_lt n hm))
    intro no
    exact no (n/m) (Peanlib.FinTupleRepeat.splitNat hm n)
theorem modSmall (c:Cert) (n m:Nat) (h:n<m) : n%m=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun sm _=>no (sm n m _ (remGraph n m (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) ((nLtIff _ _).mpr h))))
theorem modSelf (c:Cert) (m:Nat) (h:0<m) : m%m=0 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun _ z=>z (fun sm _=>no (sm m _ (remGraph m m h) ((nLtIff _ _).mpr h)))))
theorem modAdd (c:Cert) (n m:Nat) (h:n<m) : (n+m)%m=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ z=>z (fun _ z=>z (fun _ sm=>no (sm n m _ (remGraph (n+m) m (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) ((nLtIff _ _).mpr h)))))
theorem nextIndex (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    l.next a ha=l.get ⟨(l.idxOf a+1)%l.length,Nat.mod_lt _ (lengthPos ha)⟩ :=
  Peanlib.CycleNextExact.nextIndex (rangeCert c) (modSmall c) (modSelf c) a l ha
theorem nextAtIndex (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (i:Nat) (hi:i<l.length) :
    l.next (l.get ⟨i,hi⟩) (getMem l i hi)=l.get ⟨(i+1)%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ :=
  Peanlib.CycleNextExact.nextAtIndex (rangeCert c) (modSmall c) (modSelf c) l h i hi
theorem nextLastNodup (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]) (h:l.Nodup) :
    l.next (l.getLast hn) (lastMember l hn)=l.head hn :=
  Peanlib.CycleNextExact.nextLastNodup (rangeCert c) (modSmall c) (modSelf c) l hn h

-- The native recursive value algorithm is retained; only the proof-only tail
-- membership argument from the original sparse matcher is reconstructed.
def prevCF {α:Type u} [DecidableEq α] : (l:List α)→(a:α)→a∈l→α
  | [],_,h=>False.elim (nomatch h)
  | [y],_,_=>y
  | y::z::xs,a,h=>
    if hx:a=y then (z::xs).getLast (fun e=>nomatch e)
    else if a=z then y else prevCF (z::xs) a (memTailOfNe h hx)
theorem prevCongr {α:Type u} [DecidableEq α] (l:List α) {x y:α} (hx:x∈l) (hy:y∈l) (e:x=y) :
    prevCF l x hx=prevCF l y hy := by subst y;rfl
theorem idxPositive {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a≠b) :
    0<(b::l).idxOf a := by rw [idxTail a b l h];exact Nat.succ_pos _
theorem predSucc (n:Nat) (h:0<n) : n-1+1=n := by cases n with | zero=>exact False.elim (Nat.not_lt_zero _ h) | succ n=>rfl
theorem predBound (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) :
    l.idxOf a-1<l.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (idxBound (rangeCert c) a l h)
theorem prevAtPred (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (ha:a∈b::l) (h:a≠b) :
    prevCF (b::l) a ha=(b::l).get ⟨(b::l).idxOf a-1,predBound c a (b::l) ha⟩ := by
  induction l generalizing b with
  | nil=>exact False.elim (h (singleMemEq ha))
  | cons z l ih=>
    change (if hx:a=b then (z::l).getLast (fun e=>nomatch e) else if a=z then b else prevCF (z::l) a (memTailOfNe ha hx))=_
    rw [dif_neg h]
    have ht:=memTailOfNe ha h
    by_cases e:a=z
    · subst z;rw [if_pos rfl]
      have ei: (b::a::l).idxOf a-1=0:=by rw [idxTail a b (a::l) h,idxHead]
      exact (getEqIndex (b::a::l) _ (Nat.succ_pos _) ei).symm
    · rw [if_neg e]
      have ep: (z::l).idxOf a-1+1=(b::z::l).idxOf a-1:=by
        rw [idxTail a b (z::l) h,Nat.add_one_sub_one]
        exact predSucc _ (idxPositive a z l e)
      exact (ih z ht e).trans (getEqIndex (b::z::l) (Nat.succ_lt_succ (predBound c a (z::l) ht)) _ ep)
theorem prevHead (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈a::l) :
    prevCF (a::l) a ha=(a::l).getLast (fun e=>nomatch e) := by
  cases l with
  | nil=>rfl
  | cons b l=>
    change (if hx:a=a then (b::l).getLast (fun e=>nomatch e) else _)=_
    rw [dif_pos rfl]
    rfl
theorem predMod (c : Cert) (i n : Nat) (hi : Nat.lt i n) (hp : Nat.lt 0 i) :
    (i+(n-1))%n=i-1 := by
  have eq:i+(n-1)=(i-1)+n:= calc
    i+(n-1) = (i-1+1)+(n-1) := congrArg (fun x=>x+(n-1)) (predSucc i hp).symm
    _ = (i-1)+(1+(n-1)) := Nat.add_assoc _ _ _
    _ = (i-1)+(n-1+1) := congrArg (Nat.add (i-1)) (Nat.add_comm _ _)
    _ = (i-1)+n := congrArg (Nat.add (i-1)) (predSucc n (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
  exact (congrArg (fun x=>x%n) eq).trans (modAdd c (i-1) n (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi))
theorem prevIndex (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    prevCF l a ha=l.get ⟨(l.idxOf a+(l.length-1))%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := by
  cases l with
  | nil=>nomatch ha
  | cons b l=>
    by_cases e:a=b
    · subst b
      have eq: ((a::l).idxOf a+((a::l).length-1))%(a::l).length=(a::l).length-1:=by
        rw [idxHead,Nat.zero_add];exact modSmall c _ _ (lastLt (a::l) (fun e=>nomatch e))
      exact (prevHead c a l ha).trans ((lastIndex (a::l) (fun e=>nomatch e)).symm.trans
        ((getEqIndex (a::l) _ (lastLt (a::l) (fun e=>nomatch e)) eq).symm))
    · exact (prevAtPred c a b l ha e).trans
        ((getEqIndex (b::l) _ (predBound c a (b::l) ha)
          (predMod c _ _ (idxBound (rangeCert c) a (b::l) ha) (idxPositive a b l e))).symm)
theorem prevAtIndex (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (i:Nat) (hi:i<l.length) :
    prevCF l (l.get ⟨i,hi⟩) (getMem l i hi)=l.get ⟨(i+(l.length-1))%l.length,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)⟩ :=
  (prevIndex c _ l (getMem l i hi)).trans (getEqIndex l _ _ (congrArg (fun x=>(x+(l.length-1))%l.length) (idxGet (rangeCert c) l h i hi)))
theorem prevMem (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (ha:a∈l) :
    prevCF l a ha∈l := by rw [prevIndex c a l ha];exact getMem l _ _
theorem succPred (c:Cert) (i n:Nat) (hi:i<n) : (((i+1)%n)+(n-1))%n=i := by
  by_cases h:i+1<n
  · rw [modSmall c _ _ h]
    have e:(i+1)+(n-1)=i+n:=(Nat.add_assoc _ _ _).trans ((congrArg (Nat.add i) (Nat.add_comm 1 (n-1))).trans (congrArg (Nat.add i) (predSucc n (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))))
    rw [e];exact modAdd c _ _ hi
  · have en:i+1=n:=Nat.le_antisymm hi (Nat.le_of_not_gt h)
    rw [en,modSelf c n (Nat.lt_of_le_of_lt (Nat.zero_le _) hi),Nat.zero_add]
    exact (modSmall c _ _ ((congrArg (fun x=>x-1) en) ▸ hi)).trans (congrArg (fun x=>x-1) en).symm
theorem predSuccMod (c:Cert) (i n:Nat) (hi:i<n) : (((i+(n-1))%n)+1)%n=i := by
  cases i with
  | zero=>
    rw [Nat.zero_add,modSmall c _ _ (Nat.sub_lt hi (Nat.succ_pos _)),predSucc n hi]
    exact modSelf c n hi
  | succ i=>
    rw [predMod c _ _ hi (Nat.succ_pos _)]
    exact modSmall c _ _ hi
theorem prevNext (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (a:α) (ha:a∈l) :
    prevCF l (l.next a ha) (nextMem (rangeCert c) a l ha)=a := by
  let i:=l.idxOf a
  have hi:=idxBound (rangeCert c) a l ha
  let j:Nat:=(i+1)%l.length
  have hj:j<l.length:=Nat.mod_lt _ (lengthPos ha)
  have he:l.next a ha=l.get ⟨j,hj⟩:=nextIndex c a l ha
  calc
    prevCF l (l.next a ha) (nextMem (rangeCert c) a l ha) =
      prevCF l (l.get ⟨j,hj⟩) (getMem l j hj) := prevCongr l _ _ he
    _ = l.get ⟨(j+(l.length-1))%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := prevAtIndex c l h j hj
    _ = l.get ⟨i,hi⟩ := getEqIndex l _ _ (succPred c i l.length hi)
    _ = a := idxRead (rangeCert c) a l ha
theorem nextPrev (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (h:l.Nodup) (a:α) (ha:a∈l) :
    l.next (prevCF l a ha) (prevMem c a l ha)=a := by
  let i:=l.idxOf a
  have hi:=idxBound (rangeCert c) a l ha
  let j:Nat:=(i+(l.length-1))%l.length
  have hj:j<l.length:=Nat.mod_lt _ (lengthPos ha)
  have he:prevCF l a ha=l.get ⟨j,hj⟩:=prevIndex c a l ha
  calc
    l.next (prevCF l a ha) (prevMem c a l ha) =
      l.next (l.get ⟨j,hj⟩) (getMem l j hj) := nextCongr l _ _ he
    _ = l.get ⟨(j+1)%l.length,Nat.mod_lt _ (lengthPos ha)⟩ := nextAtIndex c l h j hj
    _ = l.get ⟨i,hi⟩ := getEqIndex l _ _ (predSuccMod c i l.length hi)
    _ = a := idxRead (rangeCert c) a l ha
theorem predBoundPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) :
    l.idxOf a-1<l.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (idxBoundPlain a l h)
theorem prevAtOpt (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (ha:a∈b::l) (hn:a≠b) :
    some (prevCF (b::l) a ha)=readOpt (b::l) ((b::l).idxOf a-1) :=
  (congrArg some (prevAtPred c a b l ha hn)).trans (readOptSome (b::l) _ (predBound c a (b::l) ha)).symm
theorem prevAtPredHead (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α)
    (h:a∈l) (hne:a≠l.head (nonemptyOfMem h)) :
    prevCF l a h=l.get ⟨l.idxOf a-1,predBound c a l h⟩ := by
  cases l with
  | nil=>nomatch h
  | cons b l=>exact prevAtPred c a b l h hne
theorem prevAtOptHead (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α)
    (h:a∈l) (hne:a≠l.head (nonemptyOfMem h)) :
    some (prevCF l a h)=readOpt l (l.idxOf a-1) :=
  (congrArg some (prevAtPredHead c a l h hne)).trans (readOptSome l _ (predBound c a l h)).symm
theorem prevInfix (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) (hne:a≠l.head (nonemptyOfMem h)) :
    ([prevCF l a h,a]:List α).IsInfix l := by
  cases l with
  | nil=>nomatch h
  | cons b r=>
    let l:=b::r
    let i:=l.idxOf a-1
    have ep:i+1=l.idxOf a:=predSucc _ (idxPositive a b r hne)
    have hi:i+1<l.length:=ep.symm ▸ idxBound (rangeCert c) a l h
    have E:=adjacentInfix (rangeCert c) l i hi
    have e1: l.get ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩=prevCF l a h:=(prevAtPred c a b r h hne).symm
    have e2: l.get ⟨i+1,hi⟩=a:=(getEqIndex l hi (idxBound (rangeCert c) a l h) ep).trans (idxRead (rangeCert c) a l h)
    exact Eq.mp (congrArg (fun xs=>xs.IsInfix l) (congrArg₂ List.cons e1 (congrArg (fun x=>[x]) e2))) E
theorem prevHeadPA (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈a::l) :
    prevCF (a::l) a h=(a::l).getLast (fun e=>nomatch e) := by
  have e: ((a::l).idxOf a+((a::l).length-1))%(a::l).length=(a::l).length-1:=by
    rw [idxHead,Nat.zero_add];exact modSmall c _ _ (lastLt (a::l) (fun e=>nomatch e))
  exact (prevIndex c a (a::l) h).trans ((getEqIndex (a::l) _ (lastLt (a::l) (fun e=>nomatch e)) e).trans (lastIndex (a::l) (fun e=>nomatch e)))
theorem prevHeadPA' (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a∈b::l) (e:a=b) :
    prevCF (b::l) a h=(b::l).getLast (fun e=>nomatch e) := by subst b;exact prevHeadPA c a l h
theorem prevHeadValue (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (hn:l≠[]) (h:l.head hn∈l) :
    prevCF l (l.head hn) h=l.getLast hn := by
  cases l with
  | nil=>exact False.elim (hn rfl)
  | cons a l=>exact prevHeadPA c a l h
theorem prevSecond (c:Cert) {α:Type u} [DecidableEq α] (a b:α) (l:List α) (h:a∈b::a::l) (hne:a≠b) :
    prevCF (b::a::l) a h=b := by
  have e:(b::a::l).idxOf a-1=0:=by rw [idxTail a b (a::l) hne,idxHead]
  exact (prevAtPred c a b (a::l) h hne).trans (getEqIndex (b::a::l) _ (Nat.succ_pos _) e)
theorem prevSecond' (c:Cert) {α:Type u} [DecidableEq α] (a b z:α) (l:List α) (h:a∈b::z::l) (h1:a≠b) (h2:a=z) :
    prevCF (b::z::l) a h=b := by subst z;exact prevSecond c a b l h h1
theorem prevSkip (c:Cert) {α:Type u} [DecidableEq α] (a b z:α) (l:List α) (h:a∈b::z::l) (h1:a≠b) (h2:a≠z) :
    prevCF (b::z::l) a h=prevCF (z::l) a (memTailOfNe h h1) := by
  have ht:=memTailOfNe h h1
  have ep: (z::l).idxOf a-1+1=(b::z::l).idxOf a-1:=by
    rw [idxTail a b (z::l) h1,Nat.add_one_sub_one]
    exact predSucc _ (idxPositive a z l h2)
  exact (prevAtPred c a b (z::l) h h1).trans ((getEqIndex (b::z::l) (Nat.succ_lt_succ (predBound c a (z::l) ht)) _ ep).symm.trans (prevAtPred c a z l ht h2).symm)

theorem prevMemPlain {α:Type u} [DecidableEq α] (a:α) (l:List α) (h:a∈l) : prevCF l a h∈l := by
  induction l with
  | nil=>nomatch h
  | cons b l ih=>
    cases l with
    | nil=>exact .head _
    | cons z r=>
      change (if hx:a=b then (z::r).getLast (fun e=>nomatch e) else if a=z then b else prevCF (z::r) a (memTailOfNe h hx))∈b::z::r
      by_cases e:a=b
      · rw [dif_pos e];exact .tail _ (lastMember (z::r) (fun e=>nomatch e))
      · rw [dif_neg e]
        by_cases ez:a=z
        · rw [if_pos ez];exact .head _
        · rw [if_neg ez];exact .tail _ (ih (memTailOfNe h e))

end Peanlib.CycleModExact
#print axioms Peanlib.CycleModExact.modSmall
#print axioms Peanlib.CycleModExact.modSelf
#print axioms Peanlib.CycleModExact.modAdd
#print axioms Peanlib.CycleModExact.nextIndex
#print axioms Peanlib.CycleModExact.nextAtIndex
#print axioms Peanlib.CycleModExact.nextLastNodup
#print axioms Peanlib.CycleModExact.prevCF
#print axioms Peanlib.CycleModExact.prevAtPred
#print axioms Peanlib.CycleModExact.prevHead
#print axioms Peanlib.CycleModExact.predMod
#print axioms Peanlib.CycleModExact.prevIndex
#print axioms Peanlib.CycleModExact.prevAtIndex
#print axioms Peanlib.CycleModExact.prevMem
#print axioms Peanlib.CycleModExact.succPred
#print axioms Peanlib.CycleModExact.predSuccMod
#print axioms Peanlib.CycleModExact.prevNext
#print axioms Peanlib.CycleModExact.nextPrev
#print axioms Peanlib.CycleModExact.predBoundPlain
#print axioms Peanlib.CycleModExact.prevAtOpt
#print axioms Peanlib.CycleModExact.prevAtPredHead
#print axioms Peanlib.CycleModExact.prevAtOptHead
#print axioms Peanlib.CycleModExact.prevInfix
#print axioms Peanlib.CycleModExact.prevHeadPA
#print axioms Peanlib.CycleModExact.prevHeadPA'
#print axioms Peanlib.CycleModExact.prevHeadValue
#print axioms Peanlib.CycleModExact.prevSecond
#print axioms Peanlib.CycleModExact.prevSecond'
#print axioms Peanlib.CycleModExact.prevSkip
#print axioms Peanlib.CycleModExact.prevMemPlain
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let lev := [Level.param `u]
  let .ok true := Kernel.isDefEq env {} (mkConst `List.prev lev) (mkConst `Peanlib.CycleModExact.prevCF lev) | throwError "kernel rejected native List.prev definition"
  IO.println "kernel List.prev definitional identity"
