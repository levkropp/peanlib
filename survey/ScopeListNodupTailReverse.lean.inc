namespace Peanlib.ScopeListSum
universe u
theorem nodupLastDecompCF {α:Type u} (l:List α) (h:l≠[]) : ∃ m,l=m++[l.getLast h] := by
  induction l with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>cases l with
    | nil=>exact ⟨[],rfl⟩
    | cons b l=>
      obtain ⟨m,e⟩:=ih (fun h=>nomatch h)
      exact ⟨a::m,congrArg (List.cons a) e⟩
theorem nodupReverseAuxAppendCF {α:Type u} (l t acc:List α) : (l++t).reverseAux acc=t.reverseAux (l.reverseAux acc) := by
  induction l generalizing acc with
  | nil=>rfl
  | cons a l ih=>exact ih (a::acc)
theorem nodupTailReversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:l.rotGetOpt 0=l.getLast?) :
    l.reverse.tail.Nodup↔l.tail.Nodup := by
  cases l with
  | nil=>exact Iff.rfl
  | cons a l=>cases l with
    | nil=>exact Iff.rfl
    | cons b l=>
      change some a=some ((b::l).getLast (fun h=>nomatch h)) at h
      have e:=Option.some.inj h
      obtain ⟨m,em⟩:=nodupLastDecompCF (b::l) (fun h=>nomatch h)
      have et:b::l=m++[a]:=em.trans (congrArg (fun z=>m++[z]) e.symm)
      change (((a::b::l).reverse).tail).Nodup↔(b::l).Nodup
      rw [et]
      change ((m++[a]).reverseAux [a]).tail.Nodup↔(m++[a]).Nodup
      rw [nodupReverseAuxAppendCF]
      change (m.reverseAux [a]).Nodup↔(m++[a]).Nodup
      exact nodupReverseAuxPA shift unshift zero m [a]
end Peanlib.ScopeListSum
