namespace Peanlib.ScopeListSum
universe u v
def nodupUpdateViewCF {α:Type u} {β:Type v} [DecidableEq α] (l:List α) (f:α→β) (x:α) (y:β) : List β :=
  @ite (List β) (x∈l) (nodupMemDecCF x l) ((l.map f).set (List.idxOf x l) y) (l.map f)
theorem nodupUpdateAbsentCF {α:Type u} {β:Type v} [DecidableEq α] (l:List α) (f:α→β) (x:α) (y:β) (h:x∉l) :
    l.map (Function.update f x y)=l.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have e:a≠x:=fun e=>h (e ▸ List.Mem.head l)
    have ht:x∉l:=fun ht=>h (List.Mem.tail _ ht)
    change Function.update f x y a::l.map (Function.update f x y)=f a::l.map f
    rw [Function.update_of_ne e,ih ht]
theorem nodupFindIdxShiftCF {α:Type u} (p:α→Bool) (l:List α) (k:Nat) : List.findIdx.go p l (k+1)=List.findIdx.go p l k+1 := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    change (bif p a then k+1 else List.findIdx.go p l (k+1+1))=(bif p a then k else List.findIdx.go p l (k+1))+1
    cases e:p a with
    | true=>rfl
    | false=>exact ih (k+1)
theorem nodupIdxOfHeadCF {α:Type u} [DecidableEq α] (a:α) (l:List α) : List.idxOf a (a::l)=0 := by
  change (bif decide (a=a) then 0 else List.findIdx.go (fun x=>decide (x=a)) l 1)=0
  rw [decide_eq_true rfl];rfl
theorem nodupIdxOfTailCF {α:Type u} [DecidableEq α] (a x:α) (l:List α) (e:a≠x) : List.idxOf x (a::l)=List.idxOf x l+1 := by
  change (bif decide (a=x) then 0 else List.findIdx.go (fun b=>decide (b=x)) l 1)=List.findIdx.go (fun b=>decide (b=x)) l 0+1
  rw [decide_eq_false e]
  exact nodupFindIdxShiftCF _ l 0
theorem nodupMapUpdatePA {α:Type u} {β:Type v} [DecidableEq α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.Nodup) (f:α→β) (x:α) (y:β) :
    l.map (Function.update f x y)=nodupUpdateViewCF l f x y := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    obtain ⟨na,hn⟩:=(nodupConsPA shift unshift zero a l).mp h
    by_cases e:a=x
    · subst a
      unfold nodupUpdateViewCF
      have he : x∈x::l := List.Mem.head _
      rw [if_pos he,nodupIdxOfHeadCF]
      change Function.update f x y x::l.map (Function.update f x y)=y::l.map f
      rw [Function.update_self,nodupUpdateAbsentCF l f x y na]
    · let d:=nodupMemDecCF x l
      have nh : x∉a::l ↔ x∉l := ⟨fun h hm=>h (List.Mem.tail _ hm),fun h hm=>by cases hm with | head=>exact e rfl | tail _ hm=>exact h hm⟩
      cases hd:d with
      | isFalse hm=>
        unfold nodupUpdateViewCF
        rw [if_neg (nh.mpr hm)]
        exact nodupUpdateAbsentCF _ f x y (nh.mpr hm)
      | isTrue hm=>
        have ih':=ih hn
        unfold nodupUpdateViewCF at ih' ⊢
        rw [if_pos hm] at ih'
        have he : x∈a::l:=List.Mem.tail _ hm
        rw [if_pos he,nodupIdxOfTailCF _ _ _ e]
        change Function.update f x y a::l.map (Function.update f x y)=f a::(l.map f).set (List.idxOf x l) y
        rw [Function.update_of_ne e,ih']
end Peanlib.ScopeListSum
