namespace Peanlib.ScopeListSum

def readBlock : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x::_,0 => x
  | _::l,i+1 => readBlock l i

theorem readBlockMap (f : List Nat → List Nat) (l : List (List Nat)) (i : Nat) (h : i<l.length) :
    readBlock (l.map f) i=f (readBlock l i) := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem rangesOuterLen (l : List Nat) : l.ranges.length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((l.ranges.map (List.map (a+·))).length+1)=l.length+1
    exact congrArg Nat.succ ((mapLen _ _).trans ih)

theorem rangeLoopMembership (n : Nat) (acc : List Nat) {x : Nat} (h : x∈List.range.loop n acc) :
    x<n ∨ x∈acc := by
  induction n generalizing acc with
  | zero => exact Or.inr h
  | succ n ih =>
    change x∈List.range.loop n (n::acc) at h
    cases ih (n::acc) h with
    | inl h => exact Or.inl (Nat.lt_trans h (Nat.lt_succ_self n))
    | inr h =>
      cases h with
      | head => exact Or.inl (Nat.lt_succ_self _)
      | tail _ h => exact Or.inr h

theorem rangeMemLt (n : Nat) {x : Nat} (h : x∈List.range n) : x<n := by
  cases rangeLoopMembership n [] h with
  | inl h => exact h
  | inr h => cases h

theorem mapMemOrigin (f : Nat → Nat) (l : List Nat) {x : Nat} (h : x∈l.map f) :
    ∃ y,y∈l ∧ x=f y := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨y,hy,e⟩ := ih h
      exact ⟨y,List.Mem.tail a hy,e⟩

theorem scanOffset (l : List Nat) (a i : Nat) : scan l a i=a+scan l 0 i := by
  induction i with
  | zero => exact (Nat.add_zero a).symm
  | succ i ih =>
    change scan l a i+readNat l i=a+(scan l 0 i+readNat l i)
    exact (congrArg (fun t=>t+readNat l i) ih).trans (Nat.add_assoc _ _ _)

theorem rangeBlockMember (l : List Nat) (i : Nat) (hi : i<l.length) (x : Nat)
    (hx : x∈readBlock l.ranges i) :
    ∃ k,k<readNat l i ∧ x=scan l 0 i+k := by
  induction l generalizing i x with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero =>
      exact ⟨x,rangeMemLt a hx,(Nat.zero_add x).symm⟩
    | succ i =>
      have il := Nat.lt_of_succ_lt_succ hi
      have live : i<l.ranges.length := (rangesOuterLen l).symm ▸ il
      change x∈readBlock (l.ranges.map (List.map (a+·))) i at hx
      rw [readBlockMap (List.map (a+·)) l.ranges i live] at hx
      obtain ⟨y,hy,ey⟩ := mapMemOrigin (a+·) (readBlock l.ranges i) hx
      obtain ⟨k,hk,ek⟩ := ih i il y hy
      have sc : scan (a::l) 0 (i+1)=a+scan l 0 i :=
        (scanCons a l 0 i).trans ((congrArg (fun v=>scan l v i) (Nat.zero_add a)).trans (scanOffset l a i))
      exact ⟨k,hk,ey.trans ((congrArg (fun t=>a+t) ek).trans ((Nat.add_assoc a _ k).symm.trans (congrArg (fun t=>t+k) sc.symm)))⟩

theorem indexOfBlockMem {l : List (List Nat)} {block : List Nat} (hm : block∈l) :
    ∃ j,j<l.length ∧ readBlock l j=block := by
  induction hm with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail x hm ih =>
    obtain ⟨j,hj,e⟩ := ih
    exact ⟨j+1,Nat.succ_lt_succ hj,e⟩

theorem rangesWithTwoTables (append : AppendLaw) (n : Nat) (f g : Nat → Nat)
    (k : ∀ a b c d, Table a b (n+1) f → Table c d (n+1) g → False) : False := by
  apply tableExists append f (n+1)
  intro a ax; apply ax; intro b tf
  apply tableExists append g (n+1)
  intro c cx; apply cx; intro d tg
  exact k a b c d tf tg
theorem pairwiseIndexed (l : List (List Nat))
    (h : ∀ i j, i<j → j<l.length → List.Disjoint (readBlock l i) (readBlock l j)) : l.Pairwise List.Disjoint := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    constructor
    · intro block hm
      obtain ⟨j,hj,e⟩ := indexOfBlockMem hm
      exact Eq.mp (congrArg (List.Disjoint a) e) (h 0 (j+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj))
    · exact ih (fun i j hij hj=>h (i+1) (j+1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))

abbrev PrefixStep (a b c d n : Nat) :=
  ∀ i x y, NLt i n → Cell a b i x → Cell c d i y → Cell a b (i+1) (x+y)

theorem rangePrefixStep (l : List Nat) (a b c d : Nat)
    (tf : Table a b (l.length+1) (scan l 0))
    (tg : Table c d (l.length+1) (readNat l)) : PrefixStep a b c d l.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have live := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i live)
  have ey := cellUnique hy (tg i live)
  cases ex; cases ey
  exact tf (i+1) fresh

abbrev RangeDisjointLaw := ∀ a b c d n i j x y z u w : Nat, NLe j n → NLt i j →
    Cell a b i x → Cell c d i y → Cell a b j z → PrefixStep a b c d n → NLt u y → x+u≠z+w

theorem rangesDisjointValue (app : AppendLaw) (claim : RangeDisjointLaw) (l : List Nat) :
    l.ranges.Pairwise List.Disjoint := by
  apply pairwiseIndexed
  intro i j hij hj
  have hj' : j<l.length := (rangesOuterLen l) ▸ hj
  have hi' := Nat.lt_trans hij hj'
  intro x hx hy
  obtain ⟨u,hu,eu⟩ := rangeBlockMember l i hi' x hx
  obtain ⟨w,_,ew⟩ := rangeBlockMember l j hj' x hy
  apply rangesWithTwoTables app l.length (scan l 0) (readNat l)
  intro a b c d tf tg
  have ilive := (nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))
  have jlive := (nLtIff _ _).mpr (Nat.lt_trans hj' (Nat.lt_succ_self _))
  exact claim a b c d l.length i j _ _ _ u w ((nLeIff _ _).mpr (Nat.le_of_lt hj'))
    ((nLtIff _ _).mpr hij) (tf i ilive) (tg i ilive) (tf j jlive) (rangePrefixStep l a b c d tf tg)
    ((nLtIff _ _).mpr hu) (eu.symm.trans ew)

end Peanlib.ScopeListSum
