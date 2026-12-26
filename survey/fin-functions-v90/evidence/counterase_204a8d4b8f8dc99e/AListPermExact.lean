import AListUnionExact
import LookmapClean
namespace Peanlib.AListPermExact
open Peanlib.ListSigmaLookup Peanlib.ListSigmaKeyNodup Peanlib.ListCountErase Peanlib.ListNodupCount Peanlib.AListUnionExact
abbrev Cert := Peanlib.ListCountErase.Cert

theorem permKeys (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] {l r:List (Sigma β)} (h:l.Perm r) (hl:l.NodupKeys) : r.NodupKeys :=
  boundNodup (listCert c) r.keys (fun k=>countPerm k (mapPerm Sigma.fst h) ▸ nodupBound (listCert c) l.keys hl k)
theorem tailKeys {α:Type u} {β:α→Type v} {p:Sigma β} {l:List (Sigma β)} (h:(p::l).NodupKeys) : l.NodupKeys := by cases h with | cons _ h=>exact h
theorem eraseConsEq {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a=p.1) : List.kerase a (p::l)=l := by
  change (bif decide (a=p.1) then l else p::List.kerase a l)=l
  rw [decide_eq_true h];rfl
theorem eraseConsNe {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) : List.kerase a (p::l)=p::List.kerase a l := by
  change (bif decide (a=p.1) then l else p::List.kerase a l)=p::List.kerase a l
  rw [decide_eq_false h];rfl
theorem twoKeysNot (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (p q:Sigma β) (l:List (Sigma β))
    (hl:(q::p::l).NodupKeys) (hp:a=p.1) (hq:a=q.1) : False := by
  have h:=nodupBound (listCert c) (q::p::l).keys hl a
  change (q.1::p.1::l.keys).count a≤1 at h
  rw [countStep,countStep,if_pos (show (q.1==a)=true from (congrArg (fun x=>x==a) hq).symm.trans (beq_self_eq_true a)),if_pos (show (p.1==a)=true from (congrArg (fun x=>x==a) hp).symm.trans (beq_self_eq_true a))] at h
  have hh:2≤(1+(1+l.keys.count a)):=Eq.mp (congrArg (fun k=>2≤k) (Nat.add_assoc 1 1 (l.keys.count a))) (Nat.le_add_right 2 _)
  exact Nat.not_succ_le_self 1 (Nat.le_trans hh h)
theorem erasePerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) {l r:List (Sigma β)} (hp:l.Perm r) (hl:l.NodupKeys) :
    (List.kerase a l).Perm (List.kerase a r) := by
  induction hp with
  | nil=>exact .nil
  | cons p h ih=>
    by_cases e:a=p.1
    · rw [eraseConsEq _ _ _ e,eraseConsEq _ _ _ e];exact h
    · rw [eraseConsNe _ _ _ e,eraseConsNe _ _ _ e];exact .cons _ (ih (tailKeys hl))
  | swap p q l=>
    by_cases ep:a=p.1
    · by_cases eq:a=q.1
      · exact False.elim (twoKeysNot c a p q l hl ep eq)
      · rw [eraseConsNe _ _ _ eq,eraseConsEq _ _ _ ep,eraseConsEq _ _ _ ep]
    · by_cases eq:a=q.1
      · rw [eraseConsEq _ _ _ eq,eraseConsNe _ _ _ ep,eraseConsEq _ _ _ eq]
      · rw [eraseConsNe _ _ _ ep,eraseConsNe _ _ _ eq,eraseConsNe _ _ _ ep,eraseConsNe _ _ _ eq];exact .swap _ _ _
  | trans h1 h2 ih1 ih2=>exact (ih1 hl).trans (ih2 (permKeys c h1 hl))
theorem insertPerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) {l r:List (Sigma β)} (hp:l.Perm r) (hl:l.NodupKeys) :
    (List.kinsert a v l).Perm (List.kinsert a v r) := .cons _ (erasePerm c a hp hl)

theorem replaceConsEq {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (p:Sigma β) (l:List (Sigma β)) (h:a=p.1) :
    List.kreplace a v (p::l)=Sigma.mk a v::l := by
  exact Peanlib.LookmapClean.consSome _ _ _ _ (if_pos h)
theorem replaceConsNe {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (p:Sigma β) (l:List (Sigma β)) (h:a≠p.1) :
    List.kreplace a v (p::l)=p::List.kreplace a v l := by
  exact Peanlib.LookmapClean.consNone _ _ _ (if_neg h)
theorem replaceKeys {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) (l:List (Sigma β)) :
    (List.kreplace a v l).keys=l.keys := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    by_cases h:a=p.1
    · rw [replaceConsEq _ _ _ _ h];exact congrArg (fun x=>x::l.keys) h
    · rw [replaceConsNe _ _ _ _ h];exact congrArg (List.cons p.1) ih
theorem replaceMem (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (v:β a) (l:List (Sigma β)) :
    b∈(List.kreplace a v l).keys↔b∈l.keys := by
  have e:((List.kreplace a v l).keys.count b)=l.keys.count b:=congrArg (fun xs:List α=>xs.count b) (replaceKeys a v l)
  constructor
  · intro h;cases memOrNot b l.keys with
    | inl h=>exact h
    | inr hn=>exact False.elim ((countZero (listCert c) b _).mp (e.trans ((countZero (listCert c) b _).mpr hn)) h)
  · intro h;cases memOrNot b (List.kreplace a v l).keys with
    | inl hh=>exact hh
    | inr hn=>exact False.elim ((countZero (listCert c) b l.keys).mp (e.symm.trans ((countZero (listCert c) b _).mpr hn)) h)
theorem replacePerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (v:β a) {l r:List (Sigma β)} (hp:l.Perm r) (hl:l.NodupKeys) :
    (List.kreplace a v l).Perm (List.kreplace a v r) := by
  induction hp with
  | nil=>exact .nil
  | cons p h ih=>
    by_cases e:a=p.1
    · rw [replaceConsEq _ _ _ _ e,replaceConsEq _ _ _ _ e];exact .cons _ h
    · rw [replaceConsNe _ _ _ _ e,replaceConsNe _ _ _ _ e];exact .cons _ (ih (tailKeys hl))
  | swap p q l=>
    by_cases ep:a=p.1
    · by_cases eq:a=q.1
      · exact False.elim (twoKeysNot c a p q l hl ep eq)
      · rw [replaceConsNe _ _ _ _ eq,replaceConsEq _ _ _ _ ep,replaceConsEq _ _ _ _ ep];exact .swap _ _ _
    · by_cases eq:a=q.1
      · rw [replaceConsEq _ _ _ _ eq,replaceConsNe _ _ _ _ ep,replaceConsEq _ _ _ _ eq];exact .swap _ _ _
      · rw [replaceConsNe _ _ _ _ ep,replaceConsNe _ _ _ _ eq,replaceConsNe _ _ _ _ ep,replaceConsNe _ _ _ _ eq];exact .swap _ _ _
  | trans h1 h2 ih1 ih2=>exact (ih1 hl).trans (ih2 (permKeys c h1 hl))
theorem eraseComm {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (l:List (Sigma β)) : List.kerase a (List.kerase b l)=List.kerase b (List.kerase a l) := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    by_cases ha:a=p.1
    · by_cases hb:b=p.1
      · have e:a=b:=ha.trans hb.symm;rw [e]
      · rw [eraseConsNe _ _ _ hb,eraseConsEq _ _ _ ha,eraseConsEq _ _ _ ha]
    · by_cases hb:b=p.1
      · rw [eraseConsEq _ _ _ hb,eraseConsNe _ _ _ ha,eraseConsEq _ _ _ hb]
      · rw [eraseConsNe _ _ _ hb,eraseConsNe _ _ _ ha,eraseConsNe _ _ _ ha,eraseConsNe _ _ _ hb,ih]
theorem unionRightPerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] (l:List (Sigma β)) {r s:List (Sigma β)} (hp:r.Perm s) (hr:r.NodupKeys) :
    (List.kunion l r).Perm (List.kunion l s) := by
  induction l generalizing r s with
  | nil=>exact hp
  | cons p l ih=>exact .cons _ (ih (erasePerm c p.1 hp hr) (eraseKeyNodup c p.1 r hr))
theorem unionLeftPerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] {l t:List (Sigma β)} (r:List (Sigma β)) (hp:l.Perm t) (hl:l.NodupKeys) (hr:r.NodupKeys) :
    (List.kunion l r).Perm (List.kunion t r) := by
  induction hp generalizing r with
  | nil=>exact List.Perm.refl _
  | cons p hp ih=>exact .cons _ (ih _ (tailKeys hl) (eraseKeyNodup c p.1 r hr))
  | swap p q l=>
    change (q::p::List.kunion l (List.kerase p.1 (List.kerase q.1 r))).Perm (p::q::List.kunion l (List.kerase q.1 (List.kerase p.1 r)))
    rw [eraseComm p.1 q.1 r]
    exact .swap _ _ _
  | trans h1 h2 ih1 ih2=>exact (ih1 r hl hr).trans (ih2 r (permKeys c h1 hl) hr)
theorem unionPerm (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] {l t r s:List (Sigma β)} (h1:l.Perm t) (h2:r.Perm s) (hl:l.NodupKeys) (hr:r.NodupKeys) :
    (List.kunion l r).Perm (List.kunion t s) := (unionLeftPerm c r h1 hl hr).trans (unionRightPerm c t h2 hr)
theorem unionFixedRight {α:Type u} {β:α→Type v} [DecidableEq α] {l t:List (Sigma β)} (r:List (Sigma β)) (hp:l.Perm t) :
    (List.kunion l r).Perm (List.kunion t r) := by
  induction hp generalizing r with
  | nil=>exact List.Perm.refl _
  | cons p hp ih=>exact .cons _ (ih _)
  | swap p q l=>
    change (q::p::List.kunion l (List.kerase p.1 (List.kerase q.1 r))).Perm (p::q::List.kunion l (List.kerase q.1 (List.kerase p.1 r)))
    rw [eraseComm p.1 q.1 r]
    exact .swap _ _ _
  | trans h1 h2 ih1 ih2=>exact (ih1 r).trans (ih2 r)
theorem unionPermAny (c:Cert) {α:Type u} {β:α→Type v} [DecidableEq α] {l t r s:List (Sigma β)} (h1:l.Perm t) (h2:r.Perm s) (hr:r.NodupKeys) :
    (List.kunion l r).Perm (List.kunion t s) := (unionFixedRight r h1).trans (unionRightPerm c t h2 hr)
end Peanlib.AListPermExact
#print axioms Peanlib.AListPermExact.erasePerm
#print axioms Peanlib.AListPermExact.insertPerm
#print axioms Peanlib.AListPermExact.replaceMem
#print axioms Peanlib.AListPermExact.replacePerm
#print axioms Peanlib.AListPermExact.unionPerm

#print axioms Peanlib.AListPermExact.unionRightPerm
#print axioms Peanlib.AListPermExact.unionPermAny
