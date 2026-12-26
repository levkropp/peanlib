import InitsTailsExact
import ListLengthExact
namespace Peanlib.PrefixExact
open Peanlib.NatRangeExact Peanlib.InitsTailsExact Peanlib.TakeBoundaryExact Peanlib.ReplicateExact

theorem appendAssoc {α:Type u} (l r s:List α) : (l++r)++s=l++(r++s) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem prefixTake (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) : l=r.take l.length := by
  obtain ⟨i,e⟩:=memGet ((memInits c l r).mpr h)
  have ht:l=r.take i.val:=e.symm.trans (getInitsFin c r i)
  have hi:i.val≤r.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt i.val) (initsLen c r)) i.isLt)
  have hl:l.length=i.val:=(congrArg List.length ht).trans ((takeLen c r i.val).trans (Nat.min_eq_left hi))
  exact ht.trans (congrArg (fun n=>r.take n) hl.symm)

theorem prefixFromTake {α:Type u} (l:List α) (n:Nat) : List.IsPrefix (l.take n) l := ⟨l.drop n,splitAppend l n⟩

theorem prefixLen {α:Type u} {l r:List α} (h:List.IsPrefix l r) : l.length≤r.length := by
  obtain ⟨t,e⟩:=h
  exact Eq.mp (congrArg (fun k=>l.length≤k) ((appendLen l t).symm.trans (congrArg List.length e))) (Nat.le_add_right _ _)

theorem takePrefixIff (c:RangeCert) {α:Type u} (l:List α) (m n:Nat) : List.IsPrefix (l.take m) (l.take n)↔m≤n∨l.length≤n := by
  constructor
  · intro h
    have he:=prefixLen h
    have hm:Nat.min m l.length≤Nat.min n l.length:=Eq.mp (congrArg₂ Nat.le (takeLen c l m) (takeLen c l n)) he
    by_cases hn:m≤n
    · exact Or.inl hn
    · apply Or.inr
      by_cases hd:l.length≤n
      · exact hd
      · have h1:n<m:=Nat.lt_of_not_ge hn
        have h2:n<l.length:=Nat.lt_of_not_ge hd
        have ht:n<Nat.min m l.length := by
          by_cases u:m≤l.length
          · exact Eq.mpr (congrArg (Nat.lt n) (show Nat.min m l.length=m from Nat.min_eq_left u)) h1
          · exact Eq.mpr (congrArg (Nat.lt n) (minRight (Nat.le_of_lt (Nat.lt_of_not_ge u)))) h2
        exact False.elim (Nat.not_le_of_gt ht (Nat.le_trans hm (minLeftBound n l.length)))
  · intro h
    cases h with
    | inl h=>
      have e:(l.take n).take m=l.take m:=(takeTake l n m).trans (congrArg (fun k=>l.take k) (Nat.min_eq_left h))
      exact Eq.mp (congrArg (fun t=>List.IsPrefix t (l.take n)) e) (prefixFromTake (l.take n) m)
    | inr h=>exact Eq.mpr (congrArg (List.IsPrefix (l.take m)) ((takeSelf c l n).mpr h)) (prefixFromTake l m)

theorem prefixTakeRel (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) (n:Nat) : List.IsPrefix (l.take n) (r.take n) := by
  have he:l.take n=r.take (Nat.min n l.length) := (congrArg (List.take n) (prefixTake c l r h)).trans (takeTake r l.length n)
  exact Eq.mpr (congrArg (fun t=>List.IsPrefix t (r.take n)) he) ((takePrefixIff c r _ _).mpr (Or.inl (minLeftBound n l.length)))

theorem subZero {m n:Nat} (h:m≤n) : m-n=0 := by
  induction m generalizing n with
  | zero=>exact Nat.zero_sub _
  | succ m ih=>cases n with | zero=>exact False.elim (Nat.not_succ_le_zero _ h) | succ n=>exact (Nat.succ_sub_succ m n).trans (ih (Nat.le_of_succ_le_succ h))

theorem dropAppendLE {α:Type u} (l r:List α) (n:Nat) (h:n≤l.length) : (l++r).drop n=l.drop n++r := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>cases l with | nil=>exact False.elim (Nat.not_succ_le_zero _ h) | cons a l=>exact ih l (Nat.le_of_succ_le_succ h)

theorem prefixDropRel (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) (n:Nat) : List.IsPrefix (l.drop n) (r.drop n) := by
  by_cases hn:n≤l.length
  · obtain ⟨t,e⟩:=h
    subst r;exact ⟨t,(dropAppendLE l t n hn).symm⟩
  · have he:=Peanlib.ListLengthExact.lenNil (l.drop n) ((dropLen c l n).trans (subZero (Nat.le_of_lt (Nat.lt_of_not_ge hn))))
    exact Eq.mpr (congrArg (fun t=>List.IsPrefix t (r.drop n)) he) ⟨r.drop n,rfl⟩

theorem prefixAppendIff (c:RangeCert) {α:Type u} (l r s:List α) (h:l.length≤r.length) : List.IsPrefix l (r++s)↔List.IsPrefix l r := by
  constructor
  · intro hh
    have e:l=r.take l.length:=(prefixTake c l (r++s) hh).trans (takeAppPrefix r s l.length h)
    exact Eq.mpr (congrArg (fun t=>List.IsPrefix t r) e) (prefixFromTake r l.length)
  · intro hh;obtain ⟨t,e⟩:=hh;exact ⟨t++s,(appendAssoc l t s).symm.trans (congrArg (fun k=>k++s) e)⟩

theorem concatPrefix (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) (hl:l.length<r.length) : List.IsPrefix (l++[r.get ⟨l.length,hl⟩]) r := by
  have e:(l++[r.get ⟨l.length,hl⟩])=r.take (l.length+1) := (congrArg (fun k=>k++[r.get ⟨l.length,hl⟩]) (prefixTake c l r h)).trans (takeConcat c r l.length hl)
  exact Eq.mpr (congrArg (fun t=>List.IsPrefix t r) e) (prefixFromTake r (l.length+1))

theorem prefixDropAppend (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) : r=l++r.drop l.length :=
  ((congrArg (fun t=>t++r.drop l.length) (prefixTake c l r h)).trans (splitAppend r l.length)).symm

theorem memAppendLeft {α:Type u} {l:List α} (r:List α) {x:α} (h:x∈l) : x∈l++r := by
  induction h with | head l=>exact .head _ | tail a h ih=>exact .tail _ ih

theorem memAppendRight {α:Type u} (l:List α) {r:List α} {x:α} (h:x∈r) : x∈l++r := by
  induction l with | nil=>exact h | cons a l ih=>exact .tail _ ih

theorem singletonInfix (c:RangeCert) {α:Type u} (x:α) (l:List α) : List.IsInfix [x] l↔x∈l := by
  constructor
  · intro h;obtain ⟨s,t,e⟩:=h
    exact e ▸ memAppendLeft t (memAppendRight s (List.Mem.head []))
  · intro h
    obtain ⟨i,e⟩:=memGet h
    refine ⟨l.take i.val,l.drop (i.val+1),?_⟩
    exact (appendAssoc (l.take i.val) [x] (l.drop (i.val+1))).trans ((congrArg (fun y=>l.take i.val++(y::l.drop (i.val+1))) e.symm).trans ((congrArg (List.append (l.take i.val)) (dropGetFin c l i)).trans (splitAppend l i.val)))

theorem singletonInfixSingleton (c:RangeCert) {α:Type u} (a b:α) : List.IsInfix [a] [b]↔a=b := by
  constructor
  · intro h;have hm:=(singletonInfix c a [b]).mp h;cases hm with | head=>rfl | tail _ h=>exact False.elim (nomatch h)
  · intro h;subst b;exact ⟨[],[],rfl⟩

theorem infixLen {α:Type u} {l r:List α} (h:List.IsInfix l r) : l.length≤r.length := by
  obtain ⟨s,t,e⟩:=h
  have e':r.length=s.length+l.length+t.length:=(congrArg List.length e).symm.trans ((appendLen (s++l) t).trans (congrArg (fun k=>k+t.length) (appendLen s l)))
  exact Eq.mpr (congrArg (Nat.le l.length) e') (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem infixSingleton (c:RangeCert) {α:Type u} (l:List α) (a:α) : List.IsInfix l [a]↔l=[]∨l=[a] := by
  constructor
  · intro h
    have hl:l.length≤1:=infixLen h
    cases (cut c l.length 1).mp (Nat.lt_succ_of_le hl) with
    | inr e=>exact Or.inl (Peanlib.ListLengthExact.lenNil l (Nat.le_antisymm (Nat.le_of_lt_succ e) (Nat.zero_le _)))
    | inl e=>
      obtain ⟨b,t,he,ht⟩:=(Peanlib.ListLengthExact.lenSucc c l 0).mp e
      have ht':=Peanlib.ListLengthExact.lenNil t ht
      subst t;subst l
      have hb: b=a:=(singletonInfixSingleton c b a).mp h
      subst b;exact Or.inr rfl
  · intro h;cases h with | inl e=>subst l;exact ⟨[],[a],rfl⟩ | inr e=>subst l;exact ⟨[],[],rfl⟩
end Peanlib.PrefixExact
#print axioms Peanlib.PrefixExact.appendAssoc
#print axioms Peanlib.PrefixExact.prefixTake
#print axioms Peanlib.PrefixExact.prefixFromTake
#print axioms Peanlib.PrefixExact.prefixLen
#print axioms Peanlib.PrefixExact.takePrefixIff
#print axioms Peanlib.PrefixExact.prefixTakeRel
#print axioms Peanlib.PrefixExact.subZero
#print axioms Peanlib.PrefixExact.dropAppendLE
#print axioms Peanlib.PrefixExact.prefixDropRel
#print axioms Peanlib.PrefixExact.prefixAppendIff
#print axioms Peanlib.PrefixExact.concatPrefix
#print axioms Peanlib.PrefixExact.prefixDropAppend
#print axioms Peanlib.PrefixExact.memAppendLeft
#print axioms Peanlib.PrefixExact.memAppendRight
#print axioms Peanlib.PrefixExact.singletonInfix
#print axioms Peanlib.PrefixExact.singletonInfixSingleton
#print axioms Peanlib.PrefixExact.infixLen
#print axioms Peanlib.PrefixExact.infixSingleton