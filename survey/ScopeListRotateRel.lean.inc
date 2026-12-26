namespace Peanlib.ScopeListSum
universe u v

theorem rotAppendSinglePerm {α:Type u} (a:α) (l:List α) : List.Perm (l++[a]) (a::l) := by
  induction l with
  | nil=>exact List.Perm.refl _
  | cons b l ih=>exact List.Perm.trans (.cons b ih) (.swap a b l)

theorem rotSlowPerm {α:Type u} (l:List α) (n:Nat) : List.Perm (l.rotate' n) l := by
  induction n generalizing l with
  | zero=>cases l <;> exact List.Perm.refl _
  | succ n ih=>
    cases l with
    | nil=>exact List.Perm.nil
    | cons a l=>exact List.Perm.trans (ih (l++[a])) (rotAppendSinglePerm a l)

theorem rotPermValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (l:List α) (n:Nat) : List.Perm (l.rotate n) l := by
  rw [rotSlowEq small red wrap comp]
  exact rotSlowPerm l n

theorem rotPermMem {α:Type u} {l r:List α} (h:List.Perm l r) {a:α} (ha:a∈l) : a∈r := by
  induction h with
  | nil=>exact nomatch ha
  | cons b h ih=>
    cases ha with
    | head=>exact .head _
    | tail _ ha=>exact .tail _ (ih ha)
  | swap x y l=>
    cases ha with
    | head=>exact .tail _ (.head _)
    | tail _ ha=>
      cases ha with
      | head=>exact .head _
      | tail _ ha=>exact .tail _ (.tail _ ha)
  | trans _ _ ih₁ ih₂=>exact ih₂ (ih₁ ha)

theorem rotPermNodup {α:Type u} {l r:List α} (h:List.Perm l r) (hn:l.Nodup) : r.Nodup := by
  induction h with
  | nil=>exact List.Pairwise.nil
  | cons b h ih=>
    cases hn with
    | cons hb htail=>exact List.Pairwise.cons (fun z hz=>hb z (rotPermMem h.symm hz)) (ih htail)
  | swap x y l=>
    cases hn with
    | cons hy hx=>
      cases hx with
      | cons hx htail=>
        refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun z hz=>hy z (.tail _ hz)) htail)
        intro z hz
        cases hz with
        | head=>exact fun he=>hy x (.head _) he.symm
        | tail _ hz=>exact hx z hz
  | trans _ _ ih₁ ih₂=>exact ih₂ (ih₁ hn)

theorem rotIsRefl {α:Type u} (small:RotSmall) (l:List α) : l.IsRotated l := ⟨0,rotZeroValue small l⟩
theorem rotIsSymm {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) {l r:List α} (h:l.IsRotated r) : r.IsRotated l := by
  obtain ⟨n,e⟩:=h
  exact ⟨l.length-n%l.length,e ▸ rotInverseValue small red wrap comp inv l n⟩
theorem rotIsTrans {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) {l r t:List α} (h:l.IsRotated r) (h2:r.IsRotated t) : l.IsRotated t := by
  obtain ⟨n,e⟩:=h
  obtain ⟨m,e2⟩:=h2
  exact ⟨n+m,(rotComposeValue small red wrap comp l n m).symm.trans ((congrArg (fun l':List α=>l'.rotate m) e).trans e2)⟩
theorem rotIsPerm {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) {l r:List α} (h:l.IsRotated r) : List.Perm l r := by
  obtain ⟨n,e⟩:=h
  exact e ▸ (rotPermValue small red wrap comp l n).symm

theorem rotIsBound {α:Type u} (idem:RotIdem) (part:RotPartition) (l r:List α) :
    l.IsRotated r ↔ ∃ n,n≤l.length∧l.rotate n=r := by
  constructor
  · intro h
    obtain ⟨n,e⟩:=h
    cases l with
    | nil=>
      have hlen:r.length=0:=(congrArg List.length e).symm.trans (rotLengthPA part [] n)
      cases r with
      | nil=>exact ⟨0,Nat.le_refl _,rfl⟩
      | cons a r=>exact False.elim (Nat.noConfusion hlen)
    | cons a l=>exact ⟨n%(a::l).length,Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)),(rotModValue idem (a::l) n).trans e⟩
  · intro h
    obtain ⟨n,_,e⟩:=h
    exact ⟨n,e⟩

theorem rotIsNilIff {α:Type u} (small:RotSmall) (part:RotPartition) (l:List α) : l.IsRotated [] ↔ l=[] := by
  constructor
  · intro h; obtain ⟨n,e⟩:=h; exact (rotNilIff part l n).mp e
  · intro h; exact ⟨0,(rotZeroValue small l).trans h⟩

theorem rotIsSingleIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (multiple:RotMultiple) (l:List α) (a:α) : l.IsRotated [a] ↔ l=[a] := by
  constructor
  · intro h; obtain ⟨n,e⟩:=h; exact (rotSingleIff small red wrap comp inv multiple l a n).mp e
  · intro h; exact ⟨0,(rotZeroValue small l).trans h⟩

theorem rotFullDropMod {α:Type u} (small:RotSmall) (multiple:RotMultiple) (idem:RotIdem) (l:List α) (n:Nat) :
    l.rotate n=l.drop (n%l.length)++l.take (n%l.length) := by
  cases l with
  | nil=>exact rotForm [] n
  | cons a l=>
    let k:=n%(a::l).length
    have hk:k≤(a::l).length:=Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))
    exact (rotModValue idem (a::l) n).symm.trans (rotFullDropTake small multiple (a::l) k hk)
end Peanlib.ScopeListSum
