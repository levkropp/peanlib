import SublistsRelationsExact
namespace Peanlib.SublistsComplementExact
open Peanlib.NatRangeExact Peanlib.SublistsMembershipExact Peanlib.SublistsRelationsExact Peanlib.RevzipExact Peanlib.InitsTailsExact Peanlib.InitsTailsRelations Peanlib.ReplicateExact Peanlib.PrefixExact

theorem zipAppendFull {α:Type u} {β:Type v} (l r:List α) (s t:List β) (hl:(l.zip s).length=l.length) (hs:(l.zip s).length=s.length) :
    (l++r).zip (s++t)=l.zip s++r.zip t := by
  induction l generalizing s with
  | nil=>cases s with | nil=>rfl | cons b s=>exact False.elim (Nat.noConfusion hs)
  | cons a l ih=>
    cases s with
    | nil=>exact False.elim (Nat.noConfusion hl)
    | cons b s=>exact congrArg (List.cons (a,b)) (ih s (Nat.succ.inj hl) (Nat.succ.inj hs))

theorem zipMapLeft {α:Type u} {β:Type v} {γ:Type w} (l:List α) (r:List β) (f:α→γ) :
    (l.map f).zip r=(l.zip r).map (fun p=>(f p.1,p.2)) := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with | nil=>rfl | cons b r=>exact congrArg (List.cons (f a,b)) (ih r)

theorem zipMapRight {α:Type u} {β:Type v} {γ:Type w} (l:List α) (r:List β) (f:β→γ) :
    l.zip (r.map f)=(l.zip r).map (fun p=>(p.1,f p.2)) := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>cases r with | nil=>rfl | cons b r=>exact congrArg (List.cons (a,f b)) (ih r)

theorem revzipPrime (c:RangeCert) {α:Type u} (a:α) (l:List α) : (a::l).sublists'.revzip =
    l.sublists'.revzip.map (fun p=>(p.1,a::p.2)) ++ l.sublists'.revzip.map (fun p=>(a::p.1,p.2)) := by
  let r:=l.sublists'
  have e:r.length=(r.reverse.map (List.cons a)).length := ((Peanlib.RevzipExact.reverseLen r).symm.trans (mapLen r.reverse (List.cons a)).symm)
  have h:=zipLen c r (r.reverse.map (List.cons a)) e
  change ((a::l).sublists').zip ((a::l).sublists').reverse=_
  rw [primeCons c,reverseAppend,←mapReverse r (List.cons a)]
  rw [zipAppendFull r (r.map (List.cons a)) (r.reverse.map (List.cons a)) r.reverse h (h.trans e)]
  rw [zipMapLeft,zipMapRight]
  rfl

theorem memMapOrigin {α:Type u} {β:Type v} (l:List α) (f:α→β) (b:β) (h:b∈l.map f) : ∃ a∈l,b=f a := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih=>
    cases h with
    | head=>exact ⟨a,.head _,rfl⟩
    | tail _ h=>obtain ⟨x,hx,e⟩:=ih h;exact ⟨x,.tail _ hx,e⟩

theorem complementPrime (c:RangeCert) {α:Type u} (l s t:List α) (h:(s,t)∈l.sublists'.revzip) : (s++t).Perm l := by
  induction l generalizing s t with
  | nil=>
    change (s,t)∈[([],[])] at h
    cases h with | head=>exact .nil | tail _ h=>exact False.elim (nomatch h)
  | cons a l ih=>
    rw [revzipPrime c] at h
    cases appendMem _ _ _ h with
    | inl h=>
      obtain ⟨⟨u,v⟩,hu,e⟩:=memMapOrigin l.sublists'.revzip (fun p=>(p.1,a::p.2)) (s,t) h
      have es:=congrArg Prod.fst e;have et:=congrArg Prod.snd e
      change s=u at es;change t=a::v at et;subst s;subst t
      exact (permSymm (permMove a u v)).trans (List.Perm.cons a (ih u v hu))
    | inr h=>
      obtain ⟨⟨u,v⟩,hu,e⟩:=memMapOrigin l.sublists'.revzip (fun p=>(a::p.1,p.2)) (s,t) h
      have es:=congrArg Prod.fst e;have et:=congrArg Prod.snd e
      change s=a::u at es;change t=v at et;subst s;subst t
      exact .cons a (ih u v hu)

theorem flatAppend {α:Type u} {β:Type v} (l r:List α) (f:α→List β) : (l++r).flatMap f=l.flatMap f++r.flatMap f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change f a++(l++r).flatMap f=(f a++l.flatMap f)++r.flatMap f;exact (congrArg (List.append (f a)) ih).trans (appendAssoc (f a) (l.flatMap f) (r.flatMap f)).symm

theorem reverseDouble {α:Type u} (a:α) (l:List (List α)) : (l.flatMap (fun x=>[x,a::x])).reverse=l.reverse.flatMap (fun x=>[a::x,x]) := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    change (x::(a::x)::l.flatMap (fun t=>[t,a::t])).reverse=(x::l).reverse.flatMap (fun t=>[a::t,t])
    rw [reverseCons,reverseCons,reverseCons,appendAssoc,ih,flatAppend]
    rfl

theorem zipDoubleFull {α:Type u} (a:α) (l r:List (List α)) (hl:(l.zip r).length=l.length) (hr:(l.zip r).length=r.length) :
    (l.flatMap (fun x=>[x,a::x])).zip (r.flatMap (fun x=>[a::x,x]))=(l.zip r).flatMap (fun p=>[(p.1,a::p.2),(a::p.1,p.2)]) := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons b r=>exact False.elim (Nat.noConfusion hr)
  | cons x l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion hl)
    | cons y r=>
      exact congrArg (fun t=>(x,a::y)::(a::x,y)::t) (ih r (Nat.succ.inj hl) (Nat.succ.inj hr))

theorem revzipAll (c:RangeCert) {α:Type u} (a:α) (l:List α) : (a::l).sublists.revzip =
    l.sublists.revzip.flatMap (fun p=>[(p.1,a::p.2),(a::p.1,p.2)]) := by
  let r:=l.sublists
  have e:r.length=r.reverse.length:=(Peanlib.RevzipExact.reverseLen r).symm
  have h:=zipLen c r r.reverse e
  change (r.flatMap (fun x=>[x,a::x])).zip (r.flatMap (fun x=>[x,a::x])).reverse=_
  rw [reverseDouble]
  exact zipDoubleFull a r r.reverse h (h.trans e)

theorem memPairFlat {α:Type u} {β:Type v} (l:List α) (f g:α→β) (x:β) (h:x∈l.flatMap (fun a=>[f a,g a])) :
    (∃ a∈l,x=f a)∨(∃ a∈l,x=g a) := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons a l ih=>
    change x∈f a::g a::l.flatMap (fun a=>[f a,g a]) at h
    cases h with
    | head=>exact Or.inl ⟨a,.head _,rfl⟩
    | tail _ h=>
      cases h with
      | head=>exact Or.inr ⟨a,.head _,rfl⟩
      | tail _ h=>
        cases ih h with
        | inl h=>obtain ⟨b,hb,e⟩:=h;exact Or.inl ⟨b,.tail _ hb,e⟩
        | inr h=>obtain ⟨b,hb,e⟩:=h;exact Or.inr ⟨b,.tail _ hb,e⟩

theorem complementAll (c:RangeCert) {α:Type u} (l s t:List α) (h:(s,t)∈l.sublists.revzip) : (s++t).Perm l := by
  induction l generalizing s t with
  | nil=>change (s,t)∈[([],[])] at h;cases h with | head=>exact .nil | tail _ h=>exact False.elim (nomatch h)
  | cons a l ih=>
    rw [revzipAll c] at h
    cases memPairFlat l.sublists.revzip (fun p=>(p.1,a::p.2)) (fun p=>(a::p.1,p.2)) (s,t) h with
    | inl h=>
      obtain ⟨⟨u,v⟩,hu,e⟩:=h
      have es:=congrArg Prod.fst e;have et:=congrArg Prod.snd e
      change s=u at es;change t=a::v at et;subst s;subst t
      exact (permSymm (permMove a u v)).trans (List.Perm.cons a (ih u v hu))
    | inr h=>
      obtain ⟨⟨u,v⟩,hu,e⟩:=h
      have es:=congrArg Prod.fst e;have et:=congrArg Prod.snd e
      change s=a::u at es;change t=v at et;subst s;subst t
      exact .cons a (ih u v hu)
end Peanlib.SublistsComplementExact
#print axioms Peanlib.SublistsComplementExact.zipAppendFull
#print axioms Peanlib.SublistsComplementExact.zipMapLeft
#print axioms Peanlib.SublistsComplementExact.zipMapRight
#print axioms Peanlib.SublistsComplementExact.revzipPrime
#print axioms Peanlib.SublistsComplementExact.memMapOrigin
#print axioms Peanlib.SublistsComplementExact.complementPrime
#print axioms Peanlib.SublistsComplementExact.flatAppend
#print axioms Peanlib.SublistsComplementExact.reverseDouble
#print axioms Peanlib.SublistsComplementExact.zipDoubleFull
#print axioms Peanlib.SublistsComplementExact.revzipAll
#print axioms Peanlib.SublistsComplementExact.memPairFlat
#print axioms Peanlib.SublistsComplementExact.complementAll