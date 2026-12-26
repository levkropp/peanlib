namespace Peanlib.ScopeListSum
open BinaryTree
universe u

theorem binaryLeftAddLeCancel (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)
abbrev BinaryMetricRow := Nat×Nat×Nat

def binaryRowRead : List BinaryMetricRow→Nat→BinaryMetricRow
  | [],_ => (0,1,0)
  | a::_,0=>a
  | _::l,i+1=>binaryRowRead l i

theorem binaryRowLengthApp (l r:List BinaryMetricRow) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem binaryRowReadLeft (l r:List BinaryMetricRow) (i:Nat) (h:i<l.length) : binaryRowRead (l++r) i=binaryRowRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem binaryRowReadShift (l r:List BinaryMetricRow) (i:Nat) : binaryRowRead (l++r) (l.length+i)=binaryRowRead r i := by
  induction l with
  | nil=>change binaryRowRead r (0+i)=_; rw [Nat.zero_add]
  | cons a l ih=>change binaryRowRead (a::(l++r)) (l.length+1+i)=_; rw [Nat.succ_add]; exact ih

abbrev binaryRowJoin (a b:BinaryMetricRow) : BinaryMetricRow := (a.1+b.1+1,a.2.1+b.2.1,max a.2.2 b.2.2+1)
abbrev BinaryRowsValid (l:List BinaryMetricRow) := ∀ i:Nat,i<l.length→binaryRowRead l i=(0,1,0) ∨ ∃ j k:Nat,j<i ∧ k<i ∧ binaryRowRead l i=binaryRowJoin (binaryRowRead l j) (binaryRowRead l k)

theorem binaryRowsValidAppend (l r:List BinaryMetricRow) (hl:BinaryRowsValid l) (hr:BinaryRowsValid r) : BinaryRowsValid (l++r) := by
  intro i hi
  by_cases il:i<l.length
  · rw [binaryRowReadLeft l r i il]
    cases hl i il with
    | inl e=>exact Or.inl e
    | inr h=>
      obtain ⟨j,k,hj,hk,e⟩:=h
      refine Or.inr ⟨j,k,hj,hk,?_⟩
      rw [binaryRowReadLeft l r j (Nat.lt_trans hj il),binaryRowReadLeft l r k (Nat.lt_trans hk il)]
      exact e
  · let v:=i-l.length
    have e:l.length+v=i := addSub (Nat.le_of_not_gt il)
    have iv:v<r.length := by
      rw [binaryRowLengthApp,←e] at hi
      exact binaryLeftAddLeCancel l.length (v+1) r.length hi
    rw [←e,binaryRowReadShift]
    cases hr v iv with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨j,k,hj,hk,eq⟩:=h
      refine Or.inr ⟨l.length+j,l.length+k,Nat.add_lt_add_left hj _,Nat.add_lt_add_left hk _,?_⟩
      rw [binaryRowReadShift,binaryRowReadShift]
      exact eq

theorem binaryRowsValidSnoc (l:List BinaryMetricRow) (v:BinaryMetricRow) (hl:BinaryRowsValid l) (j k:Nat) (hj:j<l.length) (hk:k<l.length) (e:v=binaryRowJoin (binaryRowRead l j) (binaryRowRead l k)) : BinaryRowsValid (l++[v]) := by
  intro i hi
  by_cases il:i<l.length
  · rw [binaryRowReadLeft l [v] i il]
    cases hl i il with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨u,w,hu,hw,he⟩:=h
      refine Or.inr ⟨u,w,hu,hw,?_⟩
      rw [binaryRowReadLeft l [v] u (Nat.lt_trans hu il),binaryRowReadLeft l [v] w (Nat.lt_trans hw il)]
      exact he
  · have he:i=l.length := Nat.le_antisymm (Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt i) (binaryRowLengthApp l [v])) hi)) (Nat.le_of_not_gt il)
    rw [he]
    refine Or.inr ⟨j,k,hj,hk,?_⟩
    rw [binaryRowReadLeft l [v] j hj,binaryRowReadLeft l [v] k hk]
    exact (binaryRowReadShift l [v] 0).trans e

abbrev BinaryRowsWitness {α:Type u} (t:BinaryTree α) := ∃ l:List BinaryMetricRow,∃ n:Nat,l.length=n+1 ∧ BinaryRowsValid l ∧ binaryRowRead l n=(t.numNodes,t.numLeaves,t.height)

theorem binaryRowsLeaf {α:Type u} : BinaryRowsWitness (BinaryTree.nil : BinaryTree α) := by
  refine ⟨[(0,1,0)],0,rfl,?_,rfl⟩
  intro i hi
  cases i with
  | zero=>exact Or.inl rfl
  | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))

theorem binaryRowsJoin {α:Type u} (v:α) (a b:BinaryTree α) (wl:BinaryRowsWitness a) (wr:BinaryRowsWitness b) : BinaryRowsWitness (BinaryTree.node v a b) := by
  obtain ⟨l,n,ln,lv,le⟩:=wl
  obtain ⟨r,m,rm,rv,re⟩:=wr
  let rows:=l++r
  let t:=BinaryTree.node v a b
  let endRow:BinaryMetricRow:=(t.numNodes,t.numLeaves,t.height)
  have rl:rows.length=l.length+r.length := binaryRowLengthApp l r
  have nn:n<l.length := Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _)
  have mm:m<r.length := Eq.mpr (congrArg (Nat.lt m) rm) (Nat.lt_succ_self _)
  have nL:n<rows.length := Eq.mpr (congrArg (Nat.lt n) rl) (Nat.lt_of_lt_of_le nn (Nat.le_add_right _ _))
  have mL:l.length+m<rows.length := Eq.mpr (congrArg (Nat.lt (l.length+m)) rl) (Nat.add_lt_add_left mm _)
  have ej:binaryRowRead rows n=(a.numNodes,a.numLeaves,a.height) := (binaryRowReadLeft l r n nn).trans le
  have ek:binaryRowRead rows (l.length+m)=(b.numNodes,b.numLeaves,b.height) := (binaryRowReadShift l r m).trans re
  have er:endRow=binaryRowJoin (binaryRowRead rows n) (binaryRowRead rows (l.length+m)) := by rw [ej,ek]; rfl
  refine ⟨rows++[endRow],rows.length,binaryRowLengthApp rows [endRow],binaryRowsValidSnoc rows endRow (binaryRowsValidAppend l r lv rv) n (l.length+m) nL mL er,?_⟩
  exact binaryRowReadShift rows [endRow] 0

theorem binaryRowsWitness {α:Type u} (t:BinaryTree α) : BinaryRowsWitness t := by
  induction t with
  | nil=>exact binaryRowsLeaf
  | node v a b ih1 ih2=>exact binaryRowsJoin v a b ih1 ih2

abbrev BinaryMetricBranch (a b c d e f i u v w:Nat) := NEx fun j=>NEx fun k=>NEx fun n1=>NEx fun n2=>NEx fun l1=>NEx fun l2=>NEx fun h1=>NEx fun h2=>
    NPair (NLt j i) (NPair (NLt k i) (NPair (Cell a b j n1) (NPair (Cell a b k n2) (NPair (Cell c d j l1) (NPair (Cell c d k l2) (NPair (Cell e f j h1) (NPair (Cell e f k h2) (NPair (u=n1+n2+1) (NPair (v=l1+l2) ((w=h1+1→False)→w=h2+1))))))))))
abbrev BinaryMetricValid (a b c d e f L:Nat) := ∀ i u v w,NLe i L→Cell a b i u→Cell c d i v→Cell e f i w→(NPair (u=0) (NPair (v=1) (w=0))→False)→BinaryMetricBranch a b c d e f i u v w
abbrev BinaryMetricLaw := ∀ a b c d e f L u v w,BinaryMetricValid a b c d e f L→Cell a b L u→Cell c d L v→Cell e f L w→NPair (v=u+1) (NPair (NLt 0 v) (NLe w u))

theorem binPair {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q

theorem binEx {P:Nat→Prop} (i:Nat) (h:P i) : NEx P := fun no=>no i h

theorem binaryMetricsValue {α:Type u} (app:AppendLaw) (law:BinaryMetricLaw) (t:BinaryTree α) : t.numLeaves=t.numNodes+1 ∧ 0<t.numLeaves ∧ t.height≤t.numNodes := by
  obtain ⟨l,n,ln,lv,le⟩:=binaryRowsWitness t
  let A:=fun i=>(binaryRowRead l i).1
  let B:=fun i=>(binaryRowRead l i).2.1
  let C:=fun i=>(binaryRowRead l i).2.2
  apply Decidable.byContradiction; intro bad
  apply tableExists app A l.length
  intro a na; apply na; intro b atab
  apply tableExists app B l.length
  intro c nc; apply nc; intro d btab
  apply tableExists app C l.length
  intro e ne; apply ne; intro f ctab
  have nl:NLt n l.length := (nLtIff _ _).mpr (Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _))
  have xa:Cell a b n t.numNodes := Eq.mp (congrArg (Cell a b n) (congrArg Prod.fst le)) (atab n nl)
  have xb:Cell c d n t.numLeaves := Eq.mp (congrArg (Cell c d n) (congrArg (fun r:BinaryMetricRow=>r.2.1) le)) (btab n nl)
  have xc:Cell e f n t.height := Eq.mp (congrArg (Cell e f n) (congrArg (fun r:BinaryMetricRow=>r.2.2) le)) (ctab n nl)
  have valid:BinaryMetricValid a b c d e f n := by
    intro i u v w hi hu hv hw notLeaf
    have il:i<l.length := Eq.mpr (congrArg (Nat.lt i) ln) (Nat.lt_succ_of_le ((nLeIff _ _).mp hi))
    have ilp:NLt i l.length := (nLtIff _ _).mpr il
    have eu:=cellUnique hu (atab i ilp)
    have ev:=cellUnique hv (btab i ilp)
    have ew:=cellUnique hw (ctab i ilp)
    cases lv i il with
    | inl h=>exact False.elim (notLeaf (binPair (eu.trans (congrArg Prod.fst h)) (binPair (ev.trans (congrArg (fun r:BinaryMetricRow=>r.2.1) h)) (ew.trans (congrArg (fun r:BinaryMetricRow=>r.2.2) h)))))
    | inr h=>
      obtain ⟨j,k,hj,hk,r⟩:=h
      have jlp:NLt j l.length := (nLtIff _ _).mpr (Nat.lt_trans hj il)
      have klp:NLt k l.length := (nLtIff _ _).mpr (Nat.lt_trans hk il)
      refine binEx j ?_
      refine binEx k ?_
      refine binEx (A j) ?_
      refine binEx (A k) ?_
      refine binEx (B j) ?_
      refine binEx (B k) ?_
      refine binEx (C j) ?_
      refine binEx (C k) ?_
      refine binPair ((nLtIff _ _).mpr hj) ?_
      refine binPair ((nLtIff _ _).mpr hk) ?_
      refine binPair (atab j jlp) ?_
      refine binPair (atab k klp) ?_
      refine binPair (btab j jlp) ?_
      refine binPair (btab k klp) ?_
      refine binPair (ctab j jlp) ?_
      refine binPair (ctab k klp) ?_
      refine binPair (eu.trans (congrArg Prod.fst r)) ?_
      refine binPair (ev.trans (congrArg (fun r:BinaryMetricRow=>r.2.1) r)) ?_
      have he:w=max (C j) (C k)+1 := ew.trans (congrArg (fun r:BinaryMetricRow=>r.2.2) r)
      intro no
      by_cases h:C j≤C k
      · exact he.trans (congrArg Nat.succ (Nat.max_eq_right h))
      · have eq:max (C j) (C k)=C j := if_neg h
        exact False.elim (no (he.trans (congrArg Nat.succ eq)))
  exact law a b c d e f n _ _ _ valid xa xb xc (fun en rest=>rest (fun pos height=>bad ⟨en,(nLtIff _ _).mp pos,(nLeIff _ _).mp height⟩))
end Peanlib.ScopeListSum
