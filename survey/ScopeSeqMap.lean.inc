namespace Peanlib.SeqMap
open Stream' Stream'.Seq Peanlib.SeqLength Peanlib.FinPredicate
universe u v
def mapCF {α:Type u} {β:Type v} (f:α→β) (s:Seq α) : Seq β :=
  ⟨fun n=>Option.map f (s.get? n),by
    intro n h
    change Option.map f (s.get? n)=none at h
    have hn:s.get? n=none:=by
      cases e:s.get? n with
      | none=>rfl
      | some x=>rw [e] at h;nomatch h
    change Option.map f (s.get? (n+1))=none
    have he:s.get? (n+1)=none:=s.property hn
    rw [he]
    rfl⟩
theorem mapTermCF {α:Type u} {β:Type v} (f:α→β) (s:Seq α) (n:Nat) : (mapCF f s).TerminatedAt n↔s.TerminatedAt n := by
  change (Option.map f (s.get? n)=none)↔s.get? n=none
  cases s.get? n with
  | none=>exact ⟨fun _=>rfl,fun _=>rfl⟩
  | some x=>exact ⟨fun h=>(nomatch h),fun h=>(nomatch h)⟩
theorem mapTerminatesCF {α:Type u} {β:Type v} (f:α→β) (s:Seq α) : (mapCF f s).Terminates↔s.Terminates :=
  ⟨fun ⟨n,h⟩=>⟨n,(mapTermCF f s n).mp h⟩,fun ⟨n,h⟩=>⟨n,(mapTermCF f s n).mpr h⟩⟩
theorem lengthMapPA (c:Cert) {α:Type u} {β:Type v} (f:α→β) (s:Seq α) (h:(mapCF f s).Terminates) : seqLengthCF (mapCF f s) h=seqLengthCF s ((mapTerminatesCF f s).mp h) := by
  let hs:=(mapTerminatesCF f s).mp h
  apply Nat.le_antisymm
  · exact lengthBoundPA c (mapCF f s) h _ ((mapTermCF f s _).mpr (lengthSpecPA c s hs))
  · exact lengthBoundPA c s hs _ ((mapTermCF f s _).mp (lengthSpecPA c (mapCF f s) h))
end Peanlib.SeqMap
