namespace Peanlib.ScopeListSum
universe u v
theorem sortInsertNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) :
    List.orderedInsert r a []=[a] :=
  (sortInsertAt shift zero r a []).trans rfl
theorem sortInsertConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a b:α) (l:List α) :
    List.orderedInsert r a (b::l)=if r a b then a::b::l else b::List.orderedInsert r a l := by
  rw [sortInsertAt shift zero r a (b::l)]
  by_cases h:r a b
  · rw [if_pos h]
    change (b::l).insertIdx (if r a b then 0 else sortInsertPos r a l+1) a=_
    rw [if_pos h];rfl
  · rw [if_neg h]
    change (b::l).insertIdx (if r a b then 0 else sortInsertPos r a l+1) a=_
    rw [if_neg h]
    exact congrArg (List.cons b) (sortInsertAt shift zero r a l).symm
theorem sortSortNilPA {α:Type u} (len:VecLenUnique) (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] :
    List.insertionSort r ([]:List α)=[] := by
  have h:=sortLenPA len shift zero r ([]:List α)
  generalize e:List.insertionSort r ([]:List α)=l at h ⊢
  cases l with
  | nil=>rfl
  | cons a l=>exact False.elim (Nat.noConfusion h)
theorem sortSortConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    List.insertionSort r (a::l)=List.orderedInsert r a (List.insertionSort r l) :=
  let h:=sortInsertAt shift zero r a (List.insertionSort r l)
  h.trans h.symm
theorem sortNativeInsertMap {α:Type u} {β:Type v} (f:α→β) (a:α) (l:List α) (i:Nat) (hi:i≤l.length) :
    (l.insertIdx i a).map f=(l.map f).insertIdx i (f a) := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons (f b)) (ih i (Nat.le_of_succ_le_succ hi))
theorem sortInsertMapPosition {α:Type u} {β:Type v} (r:α→α→Prop) [DecidableRel r] (s:β→β→Prop) [DecidableRel s]
    (f:α→β) (l:List α) (x:α) (h:∀ a∈l,r x a↔s (f x) (f a)) :
    sortInsertPos r x l=sortInsertPos s (f x) (l.map f) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (if r x a then 0 else sortInsertPos r x l+1)=(if s (f x) (f a) then 0 else sortInsertPos s (f x) (l.map f)+1)
    by_cases hr:r x a
    · rw [if_pos hr,if_pos ((h a (List.Mem.head _)).mp hr)]
    · rw [if_neg hr,if_neg (fun hs=>hr ((h a (List.Mem.head _)).mpr hs))]
      exact congrArg Nat.succ (ih (fun b hb=>h b (List.Mem.tail _ hb)))
theorem sortInsertMapPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (s:β→β→Prop) [DecidableRel s]
    (f:α→β) (l:List α) (x:α) (h:∀ a∈l,r x a↔s (f x) (f a)) :
    (List.orderedInsert r x l).map f=List.orderedInsert s (f x) (l.map f) := by
  rw [sortInsertAt shift zero r x l,sortInsertAt shift zero s (f x) (l.map f)]
  exact (sortNativeInsertMap f x l _ (sortInsertPosBound shift zero r x l)).trans
    (congrArg (fun k=>(l.map f).insertIdx k (f x)) (sortInsertMapPosition r s f l x h))
theorem sortMapPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (s:β→β→Prop) [DecidableRel s]
    (f:α→β) (l:List α) (h:∀ a∈l,∀ b∈l,r a b↔s (f a) (f b)) :
    (List.insertionSort r l).map f=List.insertionSort s (l.map f) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (List.orderedInsert r a (List.insertionSort r l)).map f=List.orderedInsert s (f a) (List.insertionSort s (l.map f))
    have he:=sortInsertMapPA shift zero r s f (List.insertionSort r l) a
      (fun b hb=>h a (List.Mem.head _) b (List.Mem.tail _ ((sortMemPA shift zero r b l).mp hb)))
    exact he.trans (congrArg (List.orderedInsert s (f a)) (ih (fun b hb c hc=>h b (List.Mem.tail _ hb) c (List.Mem.tail _ hc))))
theorem sortDecideFalse (p:Prop) [d:Decidable p] (h:¬p) : @decide p d=false := by
  cases d with
  | isTrue hp=>exact False.elim (h hp)
  | isFalse hp=>rfl
theorem sortDecideTrue (p:Prop) [d:Decidable p] (h:p) : @decide p d=true := by
  cases d with
  | isTrue hp=>rfl
  | isFalse hp=>exact False.elim (hp h)
theorem sortInsertTakePos {α:Type u} (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    l.takeWhile (fun b=>decide (¬ r a b))=l.take (sortInsertPos r a l) := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    change (match decide (¬r a b) with | true=>b::l.takeWhile (fun b=>decide (¬r a b)) | false=>[])=(b::l).take (if r a b then 0 else sortInsertPos r a l+1)
    by_cases h:r a b
    · rw [if_pos h]
      have hd:decide (¬r a b)=false:=sortDecideFalse _ (fun hn=>hn h)
      rw [hd];rfl
    · rw [if_neg h]
      have hd:decide (¬r a b)=true:=sortDecideTrue _ h
      rw [hd]
      exact congrArg (List.cons b) ih
theorem sortInsertDropPos {α:Type u} (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    l.dropWhile (fun b=>decide (¬r a b))=l.drop (sortInsertPos r a l) := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    change (match decide (¬r a b) with | true=>l.dropWhile (fun b=>decide (¬r a b)) | false=>b::l)=(b::l).drop (if r a b then 0 else sortInsertPos r a l+1)
    by_cases h:r a b
    · rw [if_pos h]
      have hd:decide (¬r a b)=false:=sortDecideFalse _ (fun hn=>hn h)
      rw [hd];rfl
    · rw [if_neg h]
      have hd:decide (¬r a b)=true:=sortDecideTrue _ h
      rw [hd];exact ih
theorem sortNativeInsertSplit {α:Type u} (a:α) (l:List α) (i:Nat) (hi:i≤l.length) :
    l.insertIdx i a=l.take i++a::l.drop i := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons b) (ih i (Nat.le_of_succ_le_succ hi))
theorem sortInsertTakeDropPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α→α→Prop) [DecidableRel r] (a:α) (l:List α) :
    List.orderedInsert r a l=(l.takeWhile fun b=>decide (¬r a b))++a::(l.dropWhile fun b=>decide (¬r a b)) := by
  rw [sortInsertAt shift zero r a l,sortInsertTakePos,sortInsertDropPos]
  exact sortNativeInsertSplit a l _ (sortInsertPosBound shift zero r a l)
end Peanlib.ScopeListSum
