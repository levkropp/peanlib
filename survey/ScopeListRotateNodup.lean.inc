namespace Peanlib.ScopeListSum
universe u

theorem rotGetMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))

theorem rotNodupGetInjective {α:Type u} (l:List α) (hn:l.Nodup) (i j:Nat) (hi:i<l.length) (hj:j<l.length) (e:l.get ⟨i,hi⟩=l.get ⟨j,hj⟩) : i=j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases hn with
    | cons hall ht=>
      cases i with
      | zero=>
        cases j with
        | zero=>rfl
        | succ j=>exact False.elim (hall _ (rotGetMem l j (Nat.lt_of_succ_lt_succ hj)) e)
      | succ i=>
        cases j with
        | zero=>exact False.elim (hall _ (rotGetMem l i (Nat.lt_of_succ_lt_succ hi)) e.symm)
        | succ j=>exact congrArg Nat.succ (ih ht i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) e)

theorem rotNodupCongr {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (l:List α) (hd:l.Nodup) (hn:l≠[]) (i j:Nat) (e:l.rotate i=l.rotate j) :
    i%l.length=j%l.length := by
  have hlen:0<l.length:=by cases l with | nil=>exact False.elim (hn rfl) | cons a l=>exact Nat.succ_pos _
  have h1:i%l.length<l.length:=Nat.mod_lt _ hlen
  have h2:j%l.length<l.length:=Nat.mod_lt _ hlen
  have h: l.rotate (i%l.length)=l.rotate (j%l.length):=(rotModValue idem l i).trans (e.trans (rotModValue idem l j).symm)
  have eh:=congrArg List.head? h
  rw [rotHeadValue small red wrap l _ h1,rotHeadValue small red wrap l _ h2,rotGetSome l _ h1,rotGetSome l _ h2] at eh
  exact rotNodupGetInjective l hd _ _ h1 h2 (Option.some.inj eh)

theorem rotNodupCongrIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (part:RotPartition) (l:List α) (hd:l.Nodup) (i j:Nat) :
    l.rotate i=l.rotate j↔i%l.length=j%l.length∨l=[] := by
  cases l with
  | nil=>
    exact ⟨fun _=>Or.inr rfl,fun _=>((rotNilIff part [] i).mpr rfl).trans ((rotNilIff part [] j).mpr rfl).symm⟩
  | cons a l=>
    constructor
    · intro h
      exact Or.inl (rotNodupCongr small red wrap idem (a::l) hd (fun h=>by cases h) i j h)
    · intro h
      cases h with
      | inl h=>rw [←rotModValue idem (a::l) i,←rotModValue idem (a::l) j,h]
      | inr h=>exact nomatch h

theorem rotNodupSelfIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (part:RotPartition) (l:List α) (hd:l.Nodup) (n:Nat) :
    l.rotate n=l↔n%l.length=0∨l=[] := by
  cases l with
  | nil=>exact ⟨fun _=>Or.inr rfl,fun _=>(rotNilIff part [] n).mpr rfl⟩
  | cons a l=>
    have e:0%(a::l).length=0:=rotSmallValue small 0 _ (Nat.succ_pos _)
    have h:=rotNodupCongrIff small red wrap idem part (a::l) hd n 0
    rw [rotZeroValue small (a::l),e] at h
    exact h

theorem rotMemGet {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ i,∃ hi:i<l.length,l.get ⟨i,hi⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem rotNodupFromGet {α:Type u} (l:List α)
    (inj:∀ i j (hi:i<l.length) (hj:j<l.length),l.get ⟨i,hi⟩=l.get ⟨j,hj⟩→i=j) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    refine List.Pairwise.cons ?_ (ih ?_)
    · intro b hb e
      obtain ⟨j,hj,he⟩:=rotMemGet hb
      have eq:=inj 0 (j+1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (e.trans he.symm)
      exact Nat.noConfusion eq
    · intro i j hi hj h
      exact Nat.succ.inj (inj (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) h)
end Peanlib.ScopeListSum
