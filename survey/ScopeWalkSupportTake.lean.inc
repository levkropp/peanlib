namespace Peanlib.WalkSupportTake
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem minLeLeftPA (c:Cert) (a b:Nat) : min a b≤a := by
  cases Nat.le_total a b with
  | inl h=>rw [minLeftPA c h]
  | inr h=>rw [minRightPA c h];exact h
theorem minLeRightPA (c:Cert) (a b:Nat) : min a b≤b := by
  cases Nat.le_total a b with
  | inl h=>rw [minLeftPA c h];exact h
  | inr h=>rw [minRightPA c h]
theorem listTakeLenPA (c:Cert) {α:Type u} (l:List α) (n:Nat) : (l.take n).length=min n l.length := by
  induction l generalizing n with
  | nil=>cases n <;> exact (minRightPA c (Nat.zero_le _)).symm
  | cons a l ih=>
    cases n with
    | zero=>exact (minLeftPA c (Nat.zero_le _)).symm
    | succ n=>exact (congrArg Nat.succ (ih n)).trans (minSuccPA c n l.length).symm
theorem listTakeGetCF {α:Type u} (l:List α) (n i:Nat) (h:i<(l.take n).length) (h':i<l.length) :
    (l.take n).get ⟨i,h⟩=l.get ⟨i,h'⟩ := by
  induction l generalizing n i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h')
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ n=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih n i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem listExtGetCF {α:Type u} (l r:List α) (h:l.length=r.length)
    (H:∀ i,∀ e:i<l.length,∀ e':i<r.length,l.get ⟨i,e⟩=r.get ⟨i,e'⟩) : l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons b r=>nomatch h
  | cons a l ih=>
    cases r with
    | nil=>nomatch h
    | cons b r=>
      have he:a=b:=H 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hr:l=r:=ih r (Nat.succ.inj h) (fun i e e'=>H (i+1) (Nat.succ_lt_succ e) (Nat.succ_lt_succ e'))
      exact congrArg₂ List.cons he hr
theorem supportTakeLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).support.length=(p.support.take (n+1)).length := by
  calc
    _ = (p.take n).length+1 := walkSupportLengthPA (arithC c) _
    _ = min n p.length+1 := congrArg Nat.succ (walkTakeLenPA c p n)
    _ = min (n+1) (p.length+1) := (minSuccPA c n p.length).symm
    _ = min (n+1) p.support.length := congrArg (min (n+1)) (walkSupportLengthPA (arithC c) p).symm
    _ = _ := (listTakeLenPA c p.support (n+1)).symm
theorem supportTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).support=p.support.take (n+1) := by
  apply listExtGetCF _ _ (supportTakeLengthPA c p n)
  intro i h h'
  have hle':i<(p.take n).length+1:=Eq.mp (congrArg (fun k=>i<k) (walkSupportLengthPA (arithC c) (p.take n))) h
  have hle:i≤(p.take n).length:=Nat.le_of_lt_succ hle'
  have hm:i≤min n p.length:=walkTakeLenPA c p n ▸ hle
  have hn:i≤n:=Nat.le_trans hm (minLeLeftPA c n p.length)
  have hp:i≤p.length:=Nat.le_trans hm (minLeRightPA c n p.length)
  calc
    _ = (p.take n).getVert i := supportReverseGetPA c _ _ h
    _ = p.getVert (min n i) := walkTakeVertPA c p n i
    _ = p.getVert i := congrArg p.getVert (minRightPA c hn)
    _ = p.support.get ⟨i,supportBoundPA c p i hp⟩ := supportGetPA c p i hp
    _ = _ := (listTakeGetCF p.support (n+1) i h' (supportBoundPA c p i hp)).symm
end Peanlib.WalkSupportTake
