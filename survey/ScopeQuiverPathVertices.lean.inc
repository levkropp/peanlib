namespace Peanlib.QuiverPath
open Quiver
universe u v

def pathRead {α:Type u} : List α→Nat→Option α
  | [],_=>none
  | a::_,0=>some a
  | _::l,i+1=>pathRead l i

theorem listConcat {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with
  | nil=>rfl
  | cons b l ih=>exact congrArg (List.cons b) ih

theorem listAppendNil {α:Type u} (l:List α) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem listAppendAssoc {α:Type u} (l r s:List α) : (l++r)++s=l++(r++s) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem listAppendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendReadLeft {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) : pathRead (l++r) i=pathRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem appendReadRight {α:Type u} (l r:List α) (i:Nat) : pathRead (l++r) (l.length+i)=pathRead r i := by
  induction l with
  | nil=>exact congrArg (pathRead r) (Nat.zero_add i)
  | cons a l ih=>change pathRead (a::(l++r)) (l.length.succ+i)=pathRead r i;rw [Nat.succ_add];exact ih

theorem readGet {α:Type u} (l:List α) (i:Nat) (h:i<l.length) : pathRead l i=some (l.get ⟨i,h⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem readMem {α:Type u} (l:List α) (i:Nat) (x:α) (h:pathRead l i=some x) : x∈l := by
  induction l generalizing i with
  | nil=>cases i <;> cases h
  | cons a l ih=>
    cases i with
    | zero=>exact (Option.some.inj h) ▸ List.Mem.head l
    | succ i=>exact List.Mem.tail a (ih i h)

theorem memRead {α:Type u} {l:List α} {x:α} (h:x∈l) : ∃ i,i<l.length∧pathRead l i=some x := by
  induction h with
  | head l=>exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail a _ ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem getLastRead (c:Cert) {α:Type u} (l:List α) (n:Nat) (hl:l.length=n+1) (h:l≠[]) :
    pathRead l n=some (l.getLast h) := by
  induction l generalizing n with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>have e:n=0:=Nat.succ.inj hl |>.symm;subst n;rfl
    | cons b l=>cases n with
      | zero=>exact False.elim (succNZ c _ (Nat.succ.inj hl))
      | succ n=>exact ih n (Nat.succ.inj hl) (List.cons_ne_nil _ _)

theorem dropLastLen (c:Cert) {α:Type u} (l:List α) (n:Nat) (h:l.length=n+1) : l.dropLast.length=n := by
  induction l generalizing n with
  | nil=>exact False.elim (succNZ c _ h.symm)
  | cons a l ih=>
    cases l with
    | nil=>exact (Nat.succ.inj h)
    | cons b l=>cases n with
      | zero=>exact False.elim (succNZ c _ (Nat.succ.inj h))
      | succ n=>exact congrArg Nat.succ (ih n (Nat.succ.inj h))

theorem dropLastRead (c:Cert) {α:Type u} (l:List α) (n:Nat) (x:α) (hl:l.length=n+1)
    (hr:pathRead l n=some x) : l.dropLast++[x]=l := by
  induction l generalizing n with
  | nil=>exact False.elim (succNZ c _ hl.symm)
  | cons a l ih=>
    cases l with
    | nil=>
      have hn:n=0:=(Nat.succ.inj hl).symm
      subst n
      exact congrArg (fun y=>[y]) (Option.some.inj hr).symm
    | cons b l=>cases n with
      | zero=>exact False.elim (succNZ c _ (Nat.succ.inj hl))
      | succ n=>exact congrArg (List.cons a) (ih n (Nat.succ.inj hl) hr)

variable {V:Type u} [Quiver.{v} V]

theorem verticesOnePlus (c:Cert) {a b:V} (p:Path a b) : p.vertices.length=1+p.length := by
  induction p with
  | nil=>rfl
  | @cons x y p e ih=>
    change (p.vertices.concat y).length=1+(p.length+1)
    rw [listConcat,listAppendLen]
    exact (congrArg Nat.succ ih).trans (addStep c 1 p.length).symm

theorem verticesLen (c:Cert) {a b:V} (p:Path a b) : p.vertices.length=p.length+1 :=
  (verticesOnePlus c p).trans (Nat.add_comm 1 p.length)

theorem verticesPos (c:Cert) {a b:V} (p:Path a b) : 0<p.vertices.length := by
  rw [verticesLen c]
  exact (Nat.zero_add p.length) ▸ endIndex c 0 p.length

theorem verticesNonNil (c:Cert) {a b:V} (p:Path a b) : p.vertices≠[] := by
  intro e
  have h:=verticesPos c p
  rw [e] at h
  exact Nat.not_lt_zero _ h

theorem vertexStartRead (c:Cert) {a b:V} (p:Path a b) : pathRead p.vertices 0=some a := by
  induction p with
  | nil=>rfl
  | @cons x y p e ih=>
    change pathRead (p.vertices.concat y) 0=some a
    rw [listConcat]
    exact (appendReadLeft _ _ _ (verticesPos c p)).trans ih

theorem vertexEndRead (c:Cert) {a b:V} (p:Path a b) : pathRead p.vertices p.length=some b := by
  induction p with
  | nil=>rfl
  | @cons x y p e ih=>
    change pathRead (p.vertices.concat y) (p.length+1)=some y
    rw [listConcat,←verticesLen c p]
    exact appendReadRight p.vertices [y] 0

theorem startMemPA (c:Cert) {a b:V} (p:Path a b) : a∈p.vertices :=
  readMem _ _ _ (vertexStartRead c p)

theorem endMemPA (c:Cert) {a b:V} (p:Path a b) : b∈p.vertices :=
  readMem _ _ _ (vertexEndRead c p)

theorem headOptPA (c:Cert) {a b:V} (p:Path a b) : p.vertices.head?=some a := by
  change (match p.vertices with | []=>none | x::_=>some x)=some a
  have h:=vertexStartRead c p
  generalize he:p.vertices=l at h ⊢
  cases l <;> exact h

theorem headPA (c:Cert) {a b:V} (p:Path a b) (h:p.vertices≠[]) : p.vertices.head h=a := by
  have hp:=vertexStartRead c p
  generalize he:p.vertices=l at h hp ⊢
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons x l=>exact Option.some.inj hp

theorem getZeroPA (c:Cert) {a b:V} (p:Path a b) (h:0<p.vertices.length) : p.vertices.get ⟨0,h⟩=a :=
  Option.some.inj ((readGet p.vertices 0 h).symm.trans (vertexStartRead c p))

theorem getLastPA (c:Cert) {a b:V} (p:Path a b) (h:p.vertices≠[]) : p.vertices.getLast h=b :=
  Option.some.inj ((getLastRead c p.vertices p.length (verticesLen c p) h).symm.trans (vertexEndRead c p))

theorem dropLastPA (c:Cert) {a b:V} (p:Path a b) : p.vertices.dropLast++[b]=p.vertices :=
  dropLastRead c _ _ _ (verticesLen c p) (vertexEndRead c p)

theorem verticesComp (c:Cert) {a b d:V} (p:Path a b) (q:Path b d) :
    (p.comp q).vertices=p.vertices.dropLast++q.vertices := by
  induction q with
  | nil=>exact (dropLastPA c p).symm
  | @cons x y q e ih=>
    change ((p.comp q).vertices.concat y)=p.vertices.dropLast++(q.vertices.concat y)
    rw [listConcat,listConcat,ih,listAppendAssoc]

theorem compVertexAt (c:Cert) {a b d:V} (p:Path a b) (q:Path b d)
    (h:p.length<(p.comp q).vertices.length) : (p.comp q).vertices.get ⟨p.length,h⟩=b := by
  apply Option.some.inj
  rw [←readGet]
  have hl:p.vertices.dropLast.length=p.length:=dropLastLen c _ _ (verticesLen c p)
  rw [verticesComp c,←hl]
  exact (appendReadRight _ _ 0).trans (vertexStartRead c q)

theorem splitAtVertex (c:Cert) {a b:V} (p:Path a b) (i:Nat) (hi:i<p.vertices.length) :
    ∃ (d:V) (p1:Path a d) (p2:Path d b),p=p1.comp p2∧p1.length=i∧d=p.vertices.get ⟨i,hi⟩ := by
  have h':i≤p.length:=ltSuccLe c (verticesLen c p ▸ hi)
  obtain ⟨d,p1,p2,hp,hl⟩:=splitPath c p h'
  subst p
  subst i
  exact ⟨d,p1,p2,rfl,rfl,(compVertexAt c p1 p2 hi).symm⟩

theorem splitAtMem (c:Cert) {a b d:V} (p:Path a b) (h:d∈p.vertices) :
    ∃ (p1:Path a d) (p2:Path d b),p=p1.comp p2 := by
  obtain ⟨i,hi,e⟩:=memRead h
  obtain ⟨x,p1,p2,hp,hl,he⟩:=splitAtVertex c p i hi
  have hd:d=p.vertices.get ⟨i,hi⟩:=Option.some.inj (e.symm.trans (readGet _ _ hi))
  have eq:x=d:=he.trans hd.symm
  cases eq
  exact ⟨p1,p2,hp⟩

theorem memVerticesCons (c:Cert) {a b d:V} (p:Path a b) (e:b ⟶ d) {x:V} :
    x∈(p.cons e).vertices↔x∈p.vertices∨x=d := by
  constructor
  · intro h
    obtain ⟨i,hi,hr⟩:=memRead h
    change i<(p.vertices.concat d).length at hi
    rw [listConcat,listAppendLen] at hi
    have hb:i≤p.vertices.length:=ltSuccLe c hi
    by_cases lt:i<p.vertices.length
    · apply Or.inl
      change pathRead (p.vertices.concat d) i=some x at hr
      rw [listConcat,appendReadLeft _ _ _ lt] at hr
      exact readMem _ _ _ hr
    · apply Or.inr
      have eq:i=p.vertices.length:=Nat.le_antisymm hb (Nat.le_of_not_gt lt)
      subst i
      change pathRead (p.vertices.concat d) p.vertices.length=some x at hr
      rw [listConcat] at hr
      exact Option.some.inj (hr.symm.trans (appendReadRight p.vertices [d] 0))
  · intro h
    cases h with
    | inr eq=>subst x;exact endMemPA c (p.cons e)
    | inl h=>
      obtain ⟨i,hi,hr⟩:=memRead h
      apply readMem _ i _
      change pathRead (p.vertices.concat d) i=some x
      rw [listConcat,appendReadLeft _ _ _ hi]
      exact hr
end Peanlib.QuiverPath
