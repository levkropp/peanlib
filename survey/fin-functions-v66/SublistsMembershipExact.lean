import SublistsLenExact
import LastBoundaryExact
import PrefixExact
namespace Peanlib.SublistsMembershipExact
open Peanlib.NatRangeExact Peanlib.TakeBoundaryExact Peanlib.LastBoundaryExact Peanlib.ReplicateExact Peanlib.PrefixExact Peanlib.SublistsLenExact

theorem pushToList {α:Type u} (xs:Array α) (a:α) : (xs.push a).toList=xs.toList++[a] := concatAppend xs.toList a

def pushStep {α:Type u} (a:α) (r:Array (List α)) (l:List α) : Id (Array (List α)) := r.push (a::l)

theorem loopEq (c:RangeCert) {α:Type u} (a:α) (xs:Array (List α)) (i j:Nat) (acc:Array (List α)) (h:j+i=xs.size) :
    ((Array.foldlM.loop (m:=Id) (pushStep a) xs xs.size (Nat.le_refl _) i j acc).run).toList = acc.toList++((xs.toList.drop j).map (List.cons a)) := by
  induction i generalizing j acc with
  | zero=>
    have hj:j=xs.size:=h
    have hn:¬j<xs.size:=fun he=>Nat.lt_irrefl j (Eq.mp (congrArg (fun z=>j<z) hj.symm) he)
    unfold Array.foldlM.loop
    rw [dif_neg hn]
    have hd:xs.toList.drop j=[] := Peanlib.ListLengthExact.lenNil _ ((dropLen c xs.toList j).trans (by change xs.size-j=0;rw [←hj];exact subSelf j))
    rw [hd];exact (Peanlib.SublistsLenExact.appNil _).symm
  | succ i ih=>
    have hlt:j<xs.size:=h ▸ Nat.lt_succ_of_le (Nat.le_add_right j i)
    unfold Array.foldlM.loop
    rw [dif_pos hlt]
    change ((Array.foldlM.loop (m:=Id) (pushStep a) xs xs.size (Nat.le_refl _) i (j+1) (acc.push (a::xs[j]))).run).toList=acc.toList++((xs.toList.drop j).map (List.cons a))
    have hnext:j+1+i=xs.size:=(Nat.succ_add j i).trans h
    have eq:=dropGet c xs.toList j hlt
    change xs[j]::xs.toList.drop (j+1)=xs.toList.drop j at eq
    rw [ih (j+1) (acc.push (a::xs[j])) hnext,pushToList,←eq]
    exact appendAssoc acc.toList [a::xs[j]] ((xs.toList.drop (j+1)).map (List.cons a))

theorem foldPush (c:RangeCert) {α:Type u} (a:α) (xs:Array (List α)) : (xs.foldl (fun r l=>r.push (a::l)) xs).toList=xs.toList++xs.toList.map (List.cons a) := by
  unfold Array.foldl Array.foldlM
  rw [dif_pos (Nat.le_refl xs.size)]
  change ((Array.foldlM.loop (m:=Id) (pushStep a) xs xs.size (Nat.le_refl _) xs.size 0 xs).run).toList=_
  exact loopEq c a xs xs.size 0 xs (Nat.zero_add _)

theorem primeCons (c:RangeCert) {α:Type u} (a:α) (l:List α) : (a::l).sublists'=l.sublists'++l.sublists'.map (List.cons a) := by
  let f:=fun (a:α) (arr:Array (List α))=>arr.foldl (fun r l=>r.push (a::l)) arr
  change (f a (l.foldr f #[[]])).toList=(l.foldr f #[[]]).toList++(l.foldr f #[[]]).toList.map (List.cons a)
  exact foldPush c a _

theorem memMapCons {α:Type u} (a:α) (l:List (List α)) (x:List α) : x∈l.map (List.cons a)↔∃ t∈l,x=a::t := by
  induction l with
  | nil=>exact ⟨fun h=>False.elim (nomatch h),fun ⟨t,h,_⟩=>False.elim (nomatch h)⟩
  | cons s l ih=>
    constructor
    · intro h;cases h with
      | head=>exact ⟨s,.head _,rfl⟩
      | tail _ h=>obtain ⟨t,ht,e⟩:=ih.mp h;exact ⟨t,.tail _ ht,e⟩
    · intro h;obtain ⟨t,ht,e⟩:=h;subst x
      cases ht with
      | head=>exact .head _
      | tail _ h=>exact .tail _ (ih.mpr ⟨t,h,rfl⟩)

theorem memPrime (c:RangeCert) {α:Type u} (l s:List α) : s∈l.sublists'↔List.Sublist s l := by
  induction l generalizing s with
  | nil=>
    constructor
    · intro h;change s∈[[]] at h;cases h with | head=>exact .slnil | tail _ h=>exact False.elim (nomatch h)
    · intro h;cases h;exact .head _
  | cons a l ih=>
    rw [primeCons c a l]
    constructor
    · intro h
      cases appendMem _ _ _ h with
      | inl h=>exact .cons a ((ih s).mp h)
      | inr h=>obtain ⟨t,ht,e⟩:=(memMapCons a l.sublists' s).mp h;subst s;exact .cons_cons a ((ih t).mp ht)
    · intro h
      cases h with
      | cons a h=>exact memAppendLeft _ ((ih s).mpr h)
      | cons_cons a h=>exact memAppendRight _ ((memMapCons a l.sublists' _).mpr ⟨_,(ih _).mpr h,rfl⟩)

theorem memDouble {α:Type u} (a:α) (l:List (List α)) (x:List α) : x∈l.flatMap (fun t=>[t,a::t])↔x∈l∨∃ s∈l,x=a::s := by
  induction l with
  | nil=>exact ⟨fun h=>False.elim (nomatch h),fun h=>h.elim (fun h=>False.elim (nomatch h)) (fun ⟨s,h,_⟩=>False.elim (nomatch h))⟩
  | cons s l ih=>
    change x∈s::(a::s)::l.flatMap (fun t=>[t,a::t])↔x∈s::l∨∃ b∈s::l,x=a::b
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (.head _)
      | tail _ h=>
        cases h with
        | head=>exact Or.inr ⟨s,.head _,rfl⟩
        | tail _ h=>
          cases ih.mp h with
          | inl h=>exact Or.inl (.tail s h)
          | inr h=>obtain ⟨t,ht,e⟩:=h;exact Or.inr ⟨t,.tail _ ht,e⟩
    · intro h
      cases h with
      | inl h=>cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (.tail _ (ih.mpr (Or.inl h)))
      | inr h=>
        obtain ⟨t,ht,e⟩:=h;subst x
        cases ht with | head=>exact .tail _ (.head _) | tail _ h=>exact .tail _ (.tail _ (ih.mpr (Or.inr ⟨t,h,rfl⟩)))

theorem memAll (c:RangeCert) {α:Type u} (l s:List α) : s∈l.sublists↔List.Sublist s l := by
  induction l generalizing s with
  | nil=>
    constructor
    · intro h;exact ((memLen c [] s 0).mp h).1
    · intro h;exact (memLen c [] s 0).mpr ⟨h,Nat.le_antisymm (Peanlib.NatRangeSubperm.sublistLen h) (Nat.zero_le _)⟩
  | cons a l ih=>
    change s∈l.sublists.flatMap (fun t=>[t,a::t])↔List.Sublist s (a::l)
    constructor
    · intro h;cases (memDouble a l.sublists s).mp h with
      | inl h=>exact .cons a ((ih s).mp h)
      | inr h=>obtain ⟨t,ht,e⟩:=h;subst s;exact .cons_cons a ((ih t).mp ht)
    · intro h
      apply (memDouble a l.sublists s).mpr
      cases h with
      | cons a h=>exact Or.inl ((ih s).mpr h)
      | cons_cons a h=>exact Or.inr ⟨_,(ih _).mpr h,rfl⟩

theorem singletonSublist {α:Type u} {l:List α} {a:α} (h:a∈l) : List.Sublist [a] l := by
  induction h with | head l=>exact .cons_cons _ (nilSublist l) | tail b h ih=>exact .cons _ ih

theorem lenSubPrime (c:RangeCert) {α:Type u} (n:Nat) (l:List α) : List.Sublist (List.sublistsLen n l) l.sublists' := by
  induction l generalizing n with
  | nil=>cases n with | zero=>exact List.Sublist.refl _ | succ n=>exact nilSublist _
  | cons a l ih=>
    cases n with
    | zero=>exact singletonSublist ((memPrime c (a::l) []).mpr (nilSublist _))
    | succ n=>rw [lenCons,primeCons c];exact sublistAppend (ih (n+1)) (sublistMap (List.cons a) (ih n))
end Peanlib.SublistsMembershipExact
#print axioms Peanlib.SublistsMembershipExact.pushToList
#print axioms Peanlib.SublistsMembershipExact.loopEq
#print axioms Peanlib.SublistsMembershipExact.foldPush
#print axioms Peanlib.SublistsMembershipExact.primeCons
#print axioms Peanlib.SublistsMembershipExact.memMapCons
#print axioms Peanlib.SublistsMembershipExact.memPrime
#print axioms Peanlib.SublistsMembershipExact.memDouble
#print axioms Peanlib.SublistsMembershipExact.memAll
#print axioms Peanlib.SublistsMembershipExact.singletonSublist
#print axioms Peanlib.SublistsMembershipExact.lenSubPrime