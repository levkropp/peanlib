import GroupedPort
-- Source-only: independent Seq-prefix receipt, do not combine Replays.
namespace Peanlib.SeqObservationDraft
open Stream' Stream'.Seq Peanlib.SeqPrefix Peanlib.ScopeListSum
universe u v
private abbrev c:=Replay.exportedNegative

-- Exact finite membership uses a PA-checked bounded read at n+1, then
-- converts to the actual native membership witness.
theorem finiteMember {α:Type u} {s:Seq α} {a:α} {n:Nat} (h:s.get? n=some a) :
    a∈s.take (n+1) :=
  readMemTakePA c s n (n+1) (Nat.lt_succ_self n) a h
theorem memberFromPrefix {α:Type u} {s:Seq α} {a:α} {n:Nat} (h:a∈s.take n) :
    a∈s := by
  obtain ⟨i,e⟩:=basicMemGetPA (sShift c) (sZero c) h
  have b:i.val<n:=Nat.lt_of_lt_of_le i.isLt (takeLenPA c n s)
  have rd:=takeReadPA c i.val n s
  rw [if_pos b] at rd
  have v:=rotGetSome (s.take n) i.val i.isLt
  exact ⟨i.val,(congrArg some e).symm.trans (v.symm.trans rd)⟩
theorem readMember {α:Type u} {s:Seq α} {n:Nat} {a:α} (h:s.get? n=some a) :
    a∈s := memberFromPrefix (finiteMember h)
theorem consMember {α:Type u} (a:α) (s:Seq α) : a∈Seq.cons a s :=
  readMember (n:=0) rfl
theorem consShiftMem {α:Type u} (b:α) {a:α} {s:Seq α} (h:a∈s) :
    a∈Seq.cons b s := by
  obtain ⟨i,e⟩:=h
  exact readMember (n:=i+1) e.symm
theorem consMemberSplit {α:Type u} {a b:α} {s:Seq α} (h:a∈Seq.cons b s) : a=b∨a∈s := by
  obtain ⟨n,e⟩:=h
  cases n with
  | zero=>exact Or.inl (Option.some.inj e)
  | succ n=>exact Or.inr (readMember (n:=n) e.symm)
theorem consMemberIff {α:Type u} {a b:α} {s:Seq α} :
    a∈Seq.cons b s ↔ a=b∨a∈s :=
  ⟨consMemberSplit,fun h=>h.elim (fun e=>e.symm ▸ consMember b s) (consShiftMem b)⟩
theorem allCons {α:Type u} {p:α→Prop} {hd:α} {tl:Seq α}
    (hhd:p hd) (htl:∀ x∈tl,p x) : ∀ x∈Seq.cons hd tl,p x :=
  fun x h=> (consMemberSplit h).elim (fun e=>e.symm ▸ hhd) (htl x)
theorem allRead {α:Type u} {p:α→Prop} {s:Seq α} (h:∀ x∈s,p x) {n:Nat} {x:α}
    (hx:s.get? n=some x) : p x := h x (readMember hx)
theorem allFromRead {α:Type u} {p:α→Prop} {s:Seq α}
    (h:∀ n x,s.get? n=some x→p x) : ∀ x∈s,p x := by
  intro x hx
  -- Recover a bounded prefix containing x then extract the checked read;
  -- actual finite index is essential to this graph interpretation.
  obtain ⟨n,e⟩:=hx
  have pre:=finiteMember e.symm
  obtain ⟨i,g⟩:=basicMemGetPA (sShift c) (sZero c) pre
  have lt:i.val<n+1:=Nat.lt_of_lt_of_le i.isLt (takeLenPA c (n+1) s)
  have rd:=takeReadPA c i.val (n+1) s
  rw [if_pos lt] at rd
  exact h i.val x (rd.symm.trans ((rotGetSome _ i.val i.isLt).trans (congrArg some g)))
end Peanlib.SeqObservationDraft
-- Source-only; use immutable list-sort-insert-core Replay plus
-- seq-pairwise/receipt/GroupedPort providing checked finite prefix reads.
namespace Peanlib.SeqMapResidualDraft
open Stream' Stream'.Seq Peanlib.SeqPrefix Peanlib.SeqObservationDraft
open Peanlib.ScopeListSum
universe u v
private abbrev c:=Replay.exportedNegative
theorem mapMember {α:Type u} {β:Type v} (f:α→β) {a:α} {s:Seq α} (h:a∈s) :
    f a∈s.map f := by
  obtain ⟨n,e⟩:=h
  have rd:(s.map f).get? n=some (f a) := by
    change (s.get? n).map f=some (f a)
    change some a=s.get? n at e;rw [←e];rfl
  exact readMember rd
theorem mapOrigin {α:Type u} {β:Type v} {f:α→β} {b:β} {s:Seq α}
    (h:b∈s.map f) : ∃ a,a∈s∧f a=b := by
  obtain ⟨n,e⟩:=h
  change some b=(s.get? n).map f at e
  cases rd:s.get? n with
  | none=>rw [rd] at e;nomatch e
  | some a=>rw [rd] at e;exact ⟨a,readMember rd,(Option.some.inj e).symm⟩
theorem allMap {α β:Type u} {f:α→β} {p:β→Prop} {s:Seq α} :
    (∀ x∈s.map f,p x)↔∀ x∈s,(p∘f) x :=
  ⟨fun h x hx=>h _ (mapMember f hx),
   fun h b hb=>let ⟨a,ha,e⟩:=mapOrigin hb;e ▸ h a ha⟩
end Peanlib.SeqMapResidualDraft
