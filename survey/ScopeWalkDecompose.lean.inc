namespace Peanlib.WalkDecompose
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportHeadCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.support.head?=some a := by cases p <;> rfl
theorem walkExtSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (e:p.support=q.support) : p=q := by
  have len: p.length=q.length:=Nat.succ.inj ((walkSupportLengthPA (arithC c) p).symm.trans ((congrArg List.length e).trans (walkSupportLengthPA (arithC c) q)))
  induction p with
  | nil=>
    cases q with
    | nil=>rfl
    | cons h q=>nomatch len
  | cons h p ih=>
    cases q with
    | nil=>nomatch len
    | cons h' q=>
      have et:p.support=q.support:=(List.cons.inj e).2
      have ee:=congrArg List.head? et
      rw [supportHeadCF p,supportHeadCF q] at ee
      have he:=Option.some.inj ee
      cases he
      have ep:=ih q et (Nat.succ.inj len)
      cases ep
      rfl
theorem supportCopyCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (h:a=d) (h':b=e) :
    (p.copy h h').support=p.support := by cases h;cases h';rfl
theorem takeAllCF {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.take n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))
theorem nestedTakeLeftCF {α:Type u} (l:List α) (n m:Nat) (h:m≤n) : (l.take n).take m=l.take m := by
  induction l generalizing n m with
  | nil=>cases n <;> cases m <;> rfl
  | cons a l ih=>
    cases m with
    | zero=>rfl
    | succ m=>
      cases n with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
      | succ n=>exact congrArg (List.cons a) (ih n m (Nat.le_of_succ_le_succ h))
theorem nestedTakePA (c:Cert) {α:Type u} (l:List α) (n m:Nat) : (l.take n).take m=l.take (min n m) := by
  cases Nat.le_total n m with
  | inl h=>
    rw [minLeftPA c h]
    apply takeAllCF
    rw [listTakeLenPA c l n]
    exact Nat.le_trans (minLeLeftPA c n l.length) h
  | inr h=>rw [minRightPA c h];exact nestedTakeLeftCF l n m h
theorem takeAllWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) (h:p.length≤n) :
    p.take n=p.copy rfl (walkEndpointPA c p n h).symm := by
  apply walkExtSupportPA c
  rw [supportTakePA c p n,supportCopyCF]
  apply takeAllCF
  rw [walkSupportLengthPA (arithC c) p]
  exact Nat.succ_le_succ h
theorem takeTakeWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    (p.take n).take m=(p.take (min n m)).copy rfl (walkTakeVertPA c p n m).symm := by
  apply walkExtSupportPA c
  rw [supportCopyCF,supportTakePA c (p.take n) m,supportTakePA c p n,supportTakePA c p (min n m),nestedTakePA c, minSuccPA c n m]
theorem listTakeDropCF {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons a) (ih n)
theorem appendTakeDropWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n:Nat) :
    (p.take n).append (p.drop n)=p := by
  apply walkExtSupportPA c
  rw [supportAppendDropLastPA c,supportDropLastTakePA c,supportTakePA c,walkTakeLenPA c,supportDropPA c]
  have h:min n p.length≤n+1:=Nat.le_trans (minLeLeftPA c n p.length) (Nat.le_succ _)
  rw [nestedTakeLeftCF _ _ _ h]
  exact listTakeDropCF p.support (min n p.length)
theorem listDropDropPA (c:Cert) {α:Type u} (l:List α) (n m:Nat) : (l.drop n).drop m=l.drop (n+m) := by
  induction l generalizing n with
  | nil=>cases n <;> cases m <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>
      rw [addLeftZeroPA (arithC c) m]
      rfl
    | succ n=>
      rw [addLeftStepPA (arithC c) n m]
      exact ih n
theorem minAddPA (c:Cert) (n m l:Nat) : min n l + min m (l-n)=min (n+m) l := by
  cases Nat.le_total n l with
  | inl h=>
    rw [minLeftPA c h]
    have e:n+(l-n)=l:=itSubAddPA (subC c) h
    cases Nat.le_total m (l-n) with
    | inl hm=>
      rw [minLeftPA c hm]
      have he:n+m≤l:=e ▸ Nat.add_le_add_left hm n
      rw [minLeftPA c he]
    | inr hm=>
      rw [minRightPA c hm,e]
      have he:l≤n+m:=e ▸ Nat.add_le_add_left hm n
      rw [minRightPA c he]
  | inr h=>
    rw [minRightPA c h,itSubZeroPA (subC c) h,minRightPA c (Nat.zero_le m),addZero (arithC c)]
    exact (minRightPA c (Nat.le_trans h (leAddBoundCF n m))).symm
theorem dropDropSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    ((p.drop n).drop m).support=(p.drop (n+m)).support := by
  rw [supportDropPA c (p.drop n) m,supportDropPA c p n,supportDropPA c p (n+m),walkDropLenPA c,listDropDropPA c,minAddPA c]
theorem dropDropWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    (p.drop n).drop m=(p.drop (n+m)).copy (walkDropVertPA c p n m).symm rfl := by
  apply walkExtSupportPA c
  rw [supportCopyCF]
  exact dropDropSupportPA c p n m
theorem dropAddWalkPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (n m:Nat) :
    p.drop (n+m)=((p.drop n).drop m).copy (walkDropVertPA c p n m) rfl := by
  apply walkExtSupportPA c
  rw [supportCopyCF]
  exact (dropDropSupportPA c p n m).symm
end Peanlib.WalkDecompose
