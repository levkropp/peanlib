namespace Peanlib.SeqPrefix
open Stream' Stream'.Seq Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative

theorem sShift (c:Cert) : VecShift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad)))
theorem sUnshift (c:Cert) : VecUnshift := by intro n i h bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n i h bad))))
theorem sZero (c:Cert) : VecZero := by intro n bad;exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n bad)))))
theorem sOutside (c:Cert) : BasicOutside := by intro n i h bad;exact c (fun _ r=>r (fun law _=>law n i h bad))
theorem sLEShift (c:Cert) : BasicLEShift := by intro n m h bad; exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n m h bad))))))
theorem sLEUnshift (c:Cert) : BasicLEUnshift := by intro n m h bad; exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n m h bad)))))))

theorem noneStablePA (c:Cert) {α:Type u} (s:Seq α) (m n:Nat) (hm:m≤n) (h:s.get? m=none) : s.get? n=none := by
  induction n generalizing m with
  | zero=>have e:m=0:=Nat.eq_zero_of_le_zero hm;exact e ▸ h
  | succ n ih=>
    by_cases hlt:m<n+1
    · exact s.2 (ih m (Nat.le_of_lt_succ hlt) h)
    · have hge:n+1≤m:=(nLeIff _ _).mp (sOutside c _ _ (fun q=>hlt ((nLtIff _ _).mp q)))
      exact (Nat.le_antisymm hm hge) ▸ h

theorem someStablePA (c:Cert) {α:Type u} (s:Seq α) (m n:Nat) (hm:m≤n) (a:α) (h:s.get? n=some a) : ∃ b:α,s.get? m=some b := by
  cases e:s.get? m with
  | none=>exact False.elim (by have g:=noneStablePA c s m n hm e;rw [h] at g;nomatch g)
  | some b=>exact ⟨b,rfl⟩

theorem destructNoneCF {α:Type u} (s:Seq α) (h:s.get? 0=none) : s.destruct=none := by
  unfold Stream'.Seq.destruct; change (s.get? 0).map (fun a=>(a,s.tail))=none;rw [h];rfl

theorem destructSomeCF {α:Type u} (s:Seq α) (a:α) (h:s.get? 0=some a) : s.destruct=some (a,s.tail) := by
  unfold Stream'.Seq.destruct;change (s.get? 0).map (fun a=>(a,s.tail))=some (a,s.tail);rw [h];rfl

theorem takeReadPA (c:Cert) {α:Type u} (n k:Nat) (s:Seq α) : (s.take k).rotGetOpt n=(if n<k then s.get? n else none) := by
  induction k generalizing s n with
  | zero=>change (none:Option α)=if n<0 then s.get? n else none;rw [if_neg (Nat.not_lt_zero n)]
  | succ k ih=>
    cases h:s.get? 0 with
    | none=>
      change ((match s.destruct with | none=>[] | some (a,t)=>a::t.take k):List α).rotGetOpt n=(if n<k+1 then s.get? n else none)
      rw [destructNoneCF s h]
      change (none:Option α)=if n<k+1 then s.get? n else none
      rw [noneStablePA c s 0 n (Nat.zero_le n) h]
      split_ifs <;> rfl
    | some a=>
      change ((match s.destruct with | none=>[] | some (b,t)=>b::t.take k):List α).rotGetOpt n=(if n<k+1 then s.get? n else none)
      rw [destructSomeCF s a h]
      cases n with
      | zero=>change some a=if 0<k+1 then s.get? 0 else none;rw [if_pos ((nLtIff _ _).mp (sZero c k)),h]
      | succ n=>
        change (s.tail.take k).rotGetOpt n=(if n+1<k+1 then s.get? (n+1) else none)
        rw [ih n s.tail]
        change (if n<k then s.get? (n+1) else none)=(if n+1<k+1 then s.get? (n+1) else none)
        by_cases e:n<k
        · rw [if_pos e,if_pos ((nLtIff _ _).mp (sShift c k n ((nLtIff _ _).mpr e)))]
        · rw [if_neg e,if_neg (fun g=>e ((nLtIff _ _).mp (sUnshift c k n ((nLtIff _ _).mpr g))))]

theorem takeLenPA (c:Cert) {α:Type u} (n:Nat) (s:Seq α) : (s.take n).length≤n := by
  induction n generalizing s with
  | zero=>exact Nat.le_refl 0
  | succ n ih=>
    cases h:s.get? 0 with
    | none=>change ((match s.destruct with | none=>[] | some (a,t)=>a::t.take n):List α).length≤n+1;rw [destructNoneCF s h];exact Nat.zero_le _
    | some a=>
      change ((match s.destruct with | none=>[] | some (b,t)=>b::t.take n):List α).length≤n+1
      rw [destructSomeCF s a h]
      exact (nLeIff _ _).mp (sLEShift c _ _ ((nLeIff _ _).mpr (ih s.tail)))

theorem readMemTakePA (c:Cert) {α:Type u} (s:Seq α) (m n:Nat) (h:m<n) (a:α) (e:s.get? m=some a) : a∈s.take n := by
  have r: (s.take n).rotGetOpt m=some a := (takeReadPA c m n s).trans ((if_pos h).trans e)
  obtain ⟨bound,getEq⟩:=basicOptSomePA (sShift c) (sZero c) _ m a r
  exact getEq ▸ basicGetMemPA (sUnshift c) (s.take n) ⟨m,bound⟩

theorem takeNilPA (c:Cert) {α:Type u} (n:Nat) : (Stream'.Seq.nil:Seq α).take n=[] := by
  apply basicExtOptPA (sShift c) (sZero c) (sLEShift c) (sLEUnshift c) _ _
  intro i _
  have h:=takeReadPA c i n (Stream'.Seq.nil:Seq α)
  change (Stream'.Seq.nil.take n).rotGetOpt i=(if i<n then @none α else none) at h
  rw [h];split_ifs <;> rfl

def seqOfListCF (c:Cert) {α:Type u} (l:List α) : Seq α := by
  refine ⟨l.rotGetOpt,?_⟩
  intro n h
  cases e:l.rotGetOpt (n+1) with
  | none=>rfl
  | some a=>
    obtain ⟨b,_⟩:=basicOptSomePA (sShift c) (sZero c) l (n+1) a e
    have hn:n<l.length:=Nat.lt_of_le_of_lt (Nat.le_succ n) b
    have eq:=rotGetSome l n hn
    rw [h] at eq;nomatch eq

theorem ofListEndPA (c:Cert) {α:Type u} (l:List α) : (seqOfListCF c l).TerminatedAt l.length := basicOptEndPA (sShift c) (sZero c) l

theorem ofListTerminatesPA (c:Cert) {α:Type u} (l:List α) : (seqOfListCF c l).Terminates := ⟨l.length,ofListEndPA c l⟩

theorem ofListInjPA (c:Cert) {α:Type u} : Function.Injective (seqOfListCF c (α:=α)) := by
  intro l r h
  apply basicExtOptPA (sShift c) (sZero c) (sLEShift c) (sLEUnshift c) l r
  intro i _
  exact congrArg (fun s:Seq α=>s.get? i) h
end Peanlib.SeqPrefix
