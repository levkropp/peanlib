import ArgMaxExact
namespace Peanlib.ArgMaxConsExact
set_option linter.style.haveILetI false
open Peanlib.NatRangeExact Peanlib.ArgMaxExact

def pick {α:Type u} (R:α→α→Prop) [DecidableRel R] (a b:α) : α := if R b a then b else a

theorem pickAssoc {α:Type u} (R:α→α→Prop) [DecidableRel R] (tr:IsTrans α R) (anti:∀ a b d,¬R b a→¬R d b→¬R d a) (a b d:α) : pick R (pick R a b) d=pick R a (pick R b d) := by
  by_cases h1:R b a
  · have e1:pick R a b=b:=if_pos h1
    by_cases h2:R d b
    · have e2:pick R b d=d:=if_pos h2
      have e3:pick R a d=d:=if_pos (tr.trans _ _ _ h2 h1)
      rw [e1,e2,e3]
    · have e2:pick R b d=b:=if_neg h2
      rw [e1,e2,e1]
  · have e1:pick R a b=a:=if_neg h1
    by_cases h2:R d b
    · have e2:pick R b d=d:=if_pos h2
      rw [e1,e2]
    · have e2:pick R b d=b:=if_neg h2
      have e3:pick R a d=a:=if_neg (anti a b d h1 h2)
      rw [e1,e2,e3,e1]

theorem stepPick {α:Type u} (R:α→α→Prop) [DecidableRel R] (a b:α) : List.argAux R (some a) b=some (pick R a b) := by
  change (if R b a then some b else some a)=some (if R b a then b else a)
  by_cases h:R b a
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem changeStep {α:Type u} (R:α→α→Prop) [DecidableRel R] (l:List α) (a b:α) : (a::l).foldl (List.argAux R) (some b)=l.foldl (List.argAux R) (some (pick R b a)) := by change l.foldl (List.argAux R) (List.argAux R (some b) a)=_;rw [stepPick]

theorem foldSeed (c:RangeCert) {α:Type u} (R:α→α→Prop) [DecidableRel R] (tr:IsTrans α R) (anti:∀ a b d,¬R b a→¬R d b→¬R d a) (l:List α) (a:α) : l.foldl (List.argAux R) (some a)=Option.casesOn (l.foldl (List.argAux R) none) (some a) (fun b=>some (pick R a b)) := by
  induction l generalizing a with
  | nil=>rfl
  | cons b l ih=>
    rw [changeStep,ih (pick R a b)]
    rw [show (b::l).foldl (List.argAux R) none=l.foldl (List.argAux R) (some b) from rfl,ih b]
    cases e:l.foldl (List.argAux R) none with
    | none=>
      have z:l=[]:=((foldNone c R l none).mp e).1
      subst l;rfl
    | some d=>
      change some (pick R (pick R a b) d)=some (pick R a (pick R b d))
      exact congrArg some (pickAssoc R tr anti a b d)

theorem maxCons (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] (f:α→β) (a:α) (l:List α) : @List.argmax α β directPre (@LinearOrder.toDecidableLT β o) f (a::l)=Option.casesOn (@List.argmax α β directPre (@LinearOrder.toDecidableLT β o) f l) (some a) (fun b=>if @LT.lt β directPre.toLT (f a) (f b) then some b else some a) := by
  letI : Preorder β := directPre
  letI : DecidableLT β := @LinearOrder.toDecidableLT β o
  let R : α→α→Prop := fun x y=>f y<f x
  have tr:IsTrans α R:=⟨fun _ _ _ h1 h2=>lt_trans h2 h1⟩
  have anti:∀ a b d,¬R b a→¬R d b→¬R d a := by
    intro a b d h1 h2 h3
    exact not_lt_of_ge (@le_trans β directPre _ _ _ (@le_of_not_gt β o _ _ h2) (@le_of_not_gt β o _ _ h1)) h3
  have e:=foldSeed c R tr anti l a
  change l.foldl (List.argAux R) (some a)=Option.casesOn (l.foldl (List.argAux R) none) (some a) (fun b=>if R b a then some b else some a)
  rw [e]
  cases h:l.foldl (List.argAux R) none with
  | none=>rfl
  | some b=>exact (stepPick R a b).symm

theorem minCons (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] (f:α→β) (a:α) (l:List α) : @List.argmin α β directPre (@LinearOrder.toDecidableLT β o) f (a::l)=Option.casesOn (@List.argmin α β directPre (@LinearOrder.toDecidableLT β o) f l) (some a) (fun b=>if @LT.lt β directPre.toLT (f b) (f a) then some b else some a) := by
  letI : Preorder β := directPre
  letI : DecidableLT β := @LinearOrder.toDecidableLT β o
  let R : α→α→Prop := fun x y=>f x<f y
  have tr:IsTrans α R:=⟨fun _ _ _ h1 h2=>lt_trans h1 h2⟩
  have anti:∀ a b d,¬R b a→¬R d b→¬R d a := by
    intro a b d h1 h2 h3
    exact not_lt_of_ge (@le_trans β directPre _ _ _ (@le_of_not_gt β o _ _ h1) (@le_of_not_gt β o _ _ h2)) h3
  have e:=foldSeed c R tr anti l a
  change l.foldl (List.argAux R) (some a)=Option.casesOn (l.foldl (List.argAux R) none) (some a) (fun b=>if R b a then some b else some a)
  rw [e]
  cases h:l.foldl (List.argAux R) none with
  | none=>rfl
  | some b=>exact (stepPick R a b).symm

theorem goOffset {α:Type u} (p:α→Bool) (l:List α) (i:Nat) : List.findIdx.go p l i=i+l.findIdx p := by
  induction l generalizing i with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then i else List.findIdx.go p l (i+1))=i+(bif p a then 0 else List.findIdx.go p l 1)
    cases h:p a with
    | true=>rfl
    | false=>
      change List.findIdx.go p l (i+1)=i+List.findIdx.go p l 1
      rw [ih (i+1),ih 1]
      exact Nat.add_assoc _ _ _

theorem idxHead {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a:α) : (a::l).idxOf a=0 := by
  change (bif a==a then 0 else List.findIdx.go (fun b=>b==a) l 1)=0
  rw [BEq.rfl]
  rfl

theorem idxTail {α:Type u} [BEq α] [LawfulBEq α] (l:List α) (a b:α) (h:a≠b) : (a::l).idxOf b=l.idxOf b+1 := by
  have e:(a==b)=false:=by cases z:a==b with | false=>rfl | true=>exact False.elim (h (LawfulBEq.eq_of_beq z))
  change (bif a==b then 0 else List.findIdx.go (fun x=>x==b) l 1)=l.idxOf b+1
  rw [e,goOffset]
  exact Nat.add_comm 1 _

theorem earliest (c:RangeCert) {α:Type u} [DecidableEq α] (R:α→α→Prop) [DecidableRel R] (irr:Std.Irrefl R) (tr:IsTrans α R) (anti:∀ a b d,¬R b a→¬R d b→¬R d a) (l:List α) (m a:α) (hm:l.foldl (List.argAux R) none=some m) (ha:a∈l) (hn:¬R m a) : l.idxOf m≤l.idxOf a := by
  induction l generalizing m a with
  | nil=>exact False.elim (nomatch ha)
  | cons b l ih=>
    change l.foldl (List.argAux R) (some b)=some m at hm
    rw [foldSeed c R tr anti l b] at hm
    cases h:l.foldl (List.argAux R) none with
    | none=>
      rw [h] at hm
      have eq:=Option.some.inj hm
      subst m
      rw [idxHead]
      exact Nat.zero_le _
    | some d=>
      rw [h] at hm
      change some (pick R b d)=some m at hm
      have eq:=Option.some.inj hm
      by_cases hdb:R d b
      · have pe:pick R b d=d:=if_pos hdb
        rw [pe] at eq;subst m
        have dNe:b≠d:=fun e=>irr.irrefl b (Eq.mpr (congrArg (fun x=>R x b) e) hdb)
        have aNe:b≠a:=fun e=>hn (e ▸ hdb)
        have ht:a∈l:=by cases ha with | head=>exact False.elim (aNe rfl) | tail _ ha=>exact ha
        rw [idxTail l b d dNe,idxTail l b a aNe]
        exact Nat.succ_le_succ (ih d a h ht hn)
      · have pe:pick R b d=b:=if_neg hdb
        rw [pe] at eq;subst m;rw [idxHead];exact Nat.zero_le _

theorem idxRead (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (a:α) (ha:a∈l) : ∃ (i:Nat) (hi:i<l.length),l.idxOf a=i ∧ l.get ⟨i,hi⟩=a := by
  induction l with
  | nil=>exact False.elim (nomatch ha)
  | cons b l ih=>
    by_cases e:b=a
    · subst b
      exact ⟨0,(Peanlib.NatRangeExact.mem c (l.length+1) 0).mp (subsetForward c 1 (l.length+1) (Nat.succ_le_succ (Nat.zero_le _)) (selfSucc c 0)),idxHead l a,rfl⟩
    · have ht:a∈l:=by cases ha with | head=>exact False.elim (e rfl) | tail _ h=>exact h
      obtain ⟨i,hi,ei,eg⟩:=ih ht
      exact ⟨i+1,(cut c (i+1) l.length).mpr (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi)),(idxTail l b a e).trans (congrArg Nat.succ ei),eg⟩

theorem idxInjective (c:RangeCert) {α:Type u} [DecidableEq α] (l:List α) (a b:α) (ha:a∈l) (hb:b∈l) (e:l.idxOf a=l.idxOf b) : a=b := by
  obtain ⟨i,hi,ei,egi⟩:=idxRead c l a ha
  obtain ⟨j,hj,ej,egj⟩:=idxRead c l b hb
  have eij:i=j:=ei.symm.trans (e.trans ej)
  exact egi.symm.trans ((congrArg l.get (Fin.val_inj.mp eij)).trans egj)

theorem maxEarliest (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] [DecidableEq α] (f:α→β) (l:List α) (m a:α) (hm:m∈@List.argmax α β directPre (@LinearOrder.toDecidableLT β o) f l) (ha:a∈l) (hle:@LE.le β directPre.toLE (f m) (f a)) : l.idxOf m≤l.idxOf a := by
  letI : Preorder β := directPre
  letI : DecidableLT β := @LinearOrder.toDecidableLT β o
  let R : α→α→Prop := fun x y=>f y<f x
  have tr:IsTrans α R:=⟨fun _ _ _ h1 h2=>lt_trans h2 h1⟩
  have anti:∀ a b d,¬R b a→¬R d b→¬R d a := by
    intro a b d h1 h2 h3
    exact not_lt_of_ge (@le_trans β directPre _ _ _ (@le_of_not_gt β o _ _ h2) (@le_of_not_gt β o _ _ h1)) h3
  exact earliest c R ⟨fun x=>lt_irrefl (f x)⟩ tr anti l m a hm ha (not_lt_of_ge hle)

theorem minEarliest (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] [DecidableEq α] (f:α→β) (l:List α) (m a:α) (hm:m∈@List.argmin α β directPre (@LinearOrder.toDecidableLT β o) f l) (ha:a∈l) (hle:@LE.le β directPre.toLE (f a) (f m)) : l.idxOf m≤l.idxOf a := by
  letI : Preorder β := directPre
  letI : DecidableLT β := @LinearOrder.toDecidableLT β o
  let R : α→α→Prop := fun x y=>f x<f y
  have tr:IsTrans α R:=⟨fun _ _ _ h1 h2=>lt_trans h1 h2⟩
  have anti:∀ a b d,¬R b a→¬R d b→¬R d a := by
    intro a b d h1 h2 h3
    exact not_lt_of_ge (@le_trans β directPre _ _ _ (@le_of_not_gt β o _ _ h1) (@le_of_not_gt β o _ _ h2)) h3
  exact earliest c R ⟨fun x=>lt_irrefl (f x)⟩ tr anti l m a hm ha (not_lt_of_ge hle)

theorem maxCharacter (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] [DecidableEq α] (f:α→β) (l:List α) (m:α) : m∈@List.argmax α β directPre (@LinearOrder.toDecidableLT β o) f l ↔ m∈l ∧ (∀ a∈l,@LE.le β directPre.toLE (f a) (f m)) ∧ ∀ a∈l,@LE.le β directPre.toLE (f m) (f a)→l.idxOf m≤l.idxOf a := by
  letI : Preorder β := directPre
  letI : DecidableLT β := @LinearOrder.toDecidableLT β o
  constructor
  · intro h
    exact ⟨maxMem c f l m h,fun a ha=>maxLe c f l a m ha h,fun a ha hle=>maxEarliest c f l m a h ha hle⟩
  · intro h
    cases e:@List.argmax α β directPre (@LinearOrder.toDecidableLT β o) f l with
    | none=>
      have z:l=[]:=(maxNone c f l).mp e
      have hm:m∈([]:List α):=z ▸ h.1
      exact False.elim (nomatch hm)
    | some n=>
      have hn:=maxMem c f l n e
      have hmn:=maxLe c f l m n h.1 e
      have hnm:=h.2.1 n hn
      have x:=h.2.2 n hn hmn
      have y:=maxEarliest c f l n m e h.1 hnm
      have eq:=idxInjective c l m n h.1 hn (Nat.le_antisymm x y)
      subst n;rfl

theorem minCharacter (c:RangeCert) {α:Type u} {β:Type v} [o:LinearOrder β] [DecidableEq α] (f:α→β) (l:List α) (m:α) : m∈@List.argmin α β directPre (@LinearOrder.toDecidableLT β o) f l ↔ m∈l ∧ (∀ a∈l,@LE.le β directPre.toLE (f m) (f a)) ∧ ∀ a∈l,@LE.le β directPre.toLE (f a) (f m)→l.idxOf m≤l.idxOf a := by
  letI : Preorder β := directPre
  letI : DecidableLT β := @LinearOrder.toDecidableLT β o
  constructor
  · intro h
    exact ⟨minMem c f l m h,fun a ha=>minLe c f l a m ha h,fun a ha hle=>minEarliest c f l m a h ha hle⟩
  · intro h
    cases e:@List.argmin α β directPre (@LinearOrder.toDecidableLT β o) f l with
    | none=>
      have z:l=[]:=(minNone c f l).mp e
      have hm:m∈([]:List α):=z ▸ h.1
      exact False.elim (nomatch hm)
    | some n=>
      have hn:=minMem c f l n e
      have hmn:=minLe c f l m n h.1 e
      have hnm:=h.2.1 n hn
      have x:=h.2.2 n hn hmn
      have y:=minEarliest c f l n m e h.1 hnm
      have eq:=idxInjective c l m n h.1 hn (Nat.le_antisymm x y)
      subst n;rfl

#print axioms maxEarliest
#print axioms minEarliest
#print axioms maxCharacter
#print axioms minCharacter
#print axioms goOffset
#print axioms idxHead
#print axioms idxTail
#print axioms earliest
#print axioms idxRead
#print axioms idxInjective
#print axioms pickAssoc
#print axioms stepPick
#print axioms changeStep
#print axioms foldSeed
#print axioms maxCons
#print axioms minCons
end Peanlib.ArgMaxConsExact
