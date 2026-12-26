namespace Peanlib.QuiverPath
open Peanlib.ScopeListSum Quiver
universe u v
abbrev AppendCert := ∀ p q i:Nat, NLt i (p+q)→(NLt i p→False)→NEx fun j=>NPair (NLt j q) (i=p+j)
abbrev EdgeCert := NPair Cert AppendCert

theorem core (c:EdgeCert) : Cert := fun deny=>c (fun h _=>h deny)
theorem split (c:EdgeCert) : AppendCert := by
  intro p q i h no deny
  exact c (fun _ h' => h' p q i h no deny)

theorem addSubCancelCF (p j:Nat) : p+j-p=j := by
  induction p with
  | zero=>rw [Nat.zero_add,Nat.sub_zero]
  | succ p ih=>rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub];exact ih

theorem splitAppendPA (c:EdgeCert) (p q i:Nat) (h:i<p+q) : i<p∨(i=p+(i-p)∧i-p<q) := by
  by_cases hi:i<p
  · exact Or.inl hi
  · apply Or.inr
    apply Decidable.byContradiction
    intro no
    apply split c p q i ((nLtIff _ _).mpr h) (fun h=>hi ((nLtIff _ _).mp h))
    intro j hj
    apply hj
    intro hl eq
    have e:i-p=j:=by rw [eq,addSubCancelCF]
    exact no ⟨by rw [e];exact eq,e.symm ▸ ((nLtIff _ _).mp hl)⟩

theorem listExtLen {α:Type u} (a b:List α) (h:a.length=b.length)
    (e:∀ i,i<a.length→pathRead a i=pathRead b i) : a=b := by
  induction a generalizing b with
  | nil=>cases b with | nil=>rfl | cons b bs=>cases h
  | cons a as ih=>
    cases b with
    | nil=>cases h
    | cons b bs=>
      have hd:a=b:=Option.some.inj (e 0 (Nat.zero_lt_succ _))
      have ht:as=bs:=ih bs (Nat.succ.inj h) (fun i hi=>e (i+1) (Nat.succ_lt_succ hi))
      exact congrArg₂ List.cons hd ht

theorem appendLayoutPA (c:EdgeCert) {α:Type u} (l r s:List α)
    (hl:s.length=l.length+r.length)
    (pre:∀ i,i<l.length→pathRead s i=pathRead l i)
    (post:∀ j,j<r.length→pathRead s (l.length+j)=pathRead r j) :
    s=l++r := by
  apply listExtLen _ _ (hl.trans (listAppendLen _ _).symm)
  intro i hi
  have h:i<l.length+r.length:=hl ▸ hi
  cases splitAppendPA c l.length r.length i h with
  | inl bound=>exact (pre i bound).trans (appendReadLeft _ _ _ bound).symm
  | inr h' =>
    obtain ⟨ei,hj⟩:=h'
    rw [ei]
    exact (post _ hj).trans (appendReadRight _ _ _).symm

structure EdgeRow (V:Type u) [Quiver.{v} V] where
  src:V
  dst:V
  arrow:src ⟶ dst

def edgeRows {V:Type u} [Quiver.{v} V] {a:V} : {b:V}→Path a b→List (EdgeRow V)
  | _,.nil=>[]
  | d,@Path.cons _ _ _ b _ p e=>⟨b,d,e⟩::edgeRows p

theorem edgeLen {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) : (edgeRows p).length=p.length := by
  induction p with
  | nil=>rfl
  | cons p e ih=>exact congrArg Nat.succ ih

theorem edgeCompPre {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d)
    (i:Nat) (h:i<(edgeRows q).length) : pathRead (edgeRows (p.comp q)) i=pathRead (edgeRows q) i := by
  induction q generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons q e ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem edgeCompPost {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d) (j:Nat) :
    pathRead (edgeRows (p.comp q)) ((edgeRows q).length+j)=pathRead (edgeRows p) j := by
  induction q with
  | nil=>exact congrArg (pathRead (edgeRows p)) (Nat.zero_add j)
  | @cons x y q e ih=>
    change pathRead (⟨x,y,e⟩::edgeRows (p.comp q)) ((edgeRows q).length.succ+j)=_
    rw [Nat.succ_add]
    exact ih

theorem edgeCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d) :
    edgeRows (p.comp q)=edgeRows q++edgeRows p := by
  apply appendLayoutPA c
  · rw [edgeLen,edgeLen,edgeLen,lenComp (core c),Nat.add_comm]
  · exact edgeCompPre p q
  · intro j _
    exact edgeCompPost p q j

theorem edgesInjective (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p q:Path a b) (h:edgeRows p=edgeRows q) : p=q := by
  have hl:p.length=q.length:=(edgeLen p).symm.trans ((congrArg List.length h).trans (edgeLen q))
  induction p with
  | nil=>
    cases q with
    | nil=>rfl
    | cons q e=>exact False.elim (succNZ (core c) _ hl.symm)
  | @cons x y p e ih=>
    cases q with
    | nil=>exact False.elim (succNZ (core c) _ hl)
    | @cons z _ q f=>
      have hp:⟨x,y,e⟩ = (⟨z,y,f⟩ : EdgeRow V) := (List.cons.inj h).1
      have he:x=z:=congrArg EdgeRow.src hp
      subst z
      have hf:e=f:=eq_of_heq (EdgeRow.mk.inj hp).2.2
      have ht:p=q:=ih q (List.cons.inj h).2 (Nat.succ.inj hl)
      subst q
      subst f
      rfl

theorem nilCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    Path.nil.comp p=p := by
  apply edgesInjective c
  exact (edgeCompPA c Path.nil p).trans (listAppendNil _)

theorem assocCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b d e:V} (p:Path a b) (q:Path b d) (r:Path d e) :
    (p.comp q).comp r=p.comp (q.comp r) := by
  apply edgesInjective c
  rw [edgeCompPA c,edgeCompPA c,edgeCompPA c,edgeCompPA c,listAppendAssoc]

theorem listMapAppend {α:Type u} {β:Type v} (f:α→β) (l r:List α) :
    (l++r).map f=l.map f++r.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih

theorem toListEdges {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    (edgeRows p).map EdgeRow.src=p.toList := by
  induction p with | nil=>rfl | cons p e ih=>exact congrArg (List.cons _) ih

theorem toListCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d) :
    (p.comp q).toList=q.toList++p.toList := by
  rw [←toListEdges,edgeCompPA c,listMapAppend,toListEdges,toListEdges]

theorem toListLen {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) : p.toList.length=p.length := by
  induction p with | nil=>rfl | cons p e ih=>exact congrArg Nat.succ ih

theorem toListInjPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] [∀ a b:V,Subsingleton (a ⟶ b)]
    {a b:V} (p q:Path a b) (h:p.toList=q.toList) : p=q := by
  have hl:p.length=q.length:=(toListLen p).symm.trans ((congrArg List.length h).trans (toListLen q))
  induction p with
  | nil=>
    cases q with
    | nil=>rfl
    | cons q e=>exact False.elim (succNZ (core c) _ hl.symm)
  | @cons x y p e ih=>
    cases q with
    | nil=>exact False.elim (succNZ (core c) _ hl)
    | @cons z _ q f=>
      have hxy:x=z:=(List.cons.inj h).1
      subst z
      have hp:p=q:=ih q (List.cons.inj h).2 (Nat.succ.inj hl)
      subst q
      have hf:e=f:=Subsingleton.elim _ _
      subst f
      rfl
end Peanlib.QuiverPath
