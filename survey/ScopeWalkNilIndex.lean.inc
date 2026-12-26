namespace Peanlib.WalkNilIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem lenNilCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) : p.length=0↔p.Nil := by
  cases p with
  | nil=>exact ⟨fun _=>Walk.Nil.nil,fun _=>rfl⟩
  | cons h p=>exact ⟨fun e=>(nomatch e),fun h=>(nomatch h)⟩
theorem positiveLenCF {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) : 1≤p.length := by
  cases p with
  | nil=>exact False.elim (h Walk.Nil.nil)
  | cons e p=>exact Nat.succ_le_succ (Nat.zero_le _)
theorem subZeroIffPA (c:Cert) (a b:Nat) : a-b=0↔a≤b := by
  refine ⟨?_,itSubZeroPA (subC c)⟩
  intro h
  cases Nat.le_total a b with
  | inl h'=>exact h'
  | inr h'=>
    have e:=itSubAddPA (subC c) h'
    rw [h,addZero (arithC c)] at e
    exact Nat.le_of_eq e.symm
theorem minZeroIffPA (c:Cert) (a b:Nat) : min a b=0↔b=0∨a=0 := by
  constructor
  · intro h
    cases Nat.le_total a b with
    | inl e=>exact Or.inr ((minLeftPA c e).symm.trans h)
    | inr e=>exact Or.inl ((minRightPA c e).symm.trans h)
  · intro h
    cases h with
    | inl h=>exact (minRightPA c (h.symm ▸ Nat.zero_le a)).trans h
    | inr h=>exact (minLeftPA c (h.symm ▸ Nat.zero_le b)).trans h
theorem nilDropPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.drop n).Nil↔p.length≤n :=
  (lenNilCF (p.drop n)).symm.trans ⟨fun h=>(subZeroIffPA c _ _).mp ((walkDropLenPA c p n).symm.trans h),
    fun h=>(walkDropLenPA c p n).trans ((subZeroIffPA c _ _).mpr h)⟩
theorem nilTakePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (n:Nat) :
    (p.take n).Nil↔p.Nil∨n=0 := by
  constructor
  · intro h
    have e: min n p.length=0:=(walkTakeLenPA c p n).symm.trans ((lenNilCF _).mpr h)
    cases (minZeroIffPA c n p.length).mp e with
    | inl e=>exact Or.inl ((lenNilCF p).mp e)
    | inr e=>exact Or.inr e
  · intro h
    have e:p.length=0∨n=0:=match h with | .inl h=>Or.inl ((lenNilCF p).mpr h) | .inr h=>Or.inr h
    exact (lenNilCF _).mp ((walkTakeLenPA c p n).trans ((minZeroIffPA c n p.length).mpr e))
theorem subOneBoundCF (n:Nat) : n-1≤n := by
  cases n with
  | zero=>exact Nat.le_refl _
  | succ n=>exact Nat.le_succ n
theorem dropLastLenPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.dropLast.length=p.length-1 :=
  (walkTakeLenPA c p (p.length-1)).trans (minLeftPA c (subOneBoundCF p.length))
theorem tailLenOnePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) :
    p.tail.length+1=p.length :=
  (congrArg (fun z=>z+1) (walkDropLenPA c p 1)).trans ((addComm (arithC c) _ 1).trans (itSubAddPA (subC c) (positiveLenCF p h)))
theorem dropLastLenOnePA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) (h:¬p.Nil) :
    p.dropLast.length+1=p.length :=
  (congrArg (fun z=>z+1) (dropLastLenPA c p)).trans ((addComm (arithC c) _ 1).trans (itSubAddPA (subC c) (positiveLenCF p h)))
end Peanlib.WalkNilIndex
