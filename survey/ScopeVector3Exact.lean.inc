namespace Peanlib.ScopeListSum
universe u v
-- Specialize the dependent Fin2 eliminator to a constant result.
noncomputable def vec3ConsCF {α:Type u} {n:Nat} (a:α) (v:Vector3 α n) : Vector3 α (n+1) :=
  fun i=>Fin2.rec (motive:=fun n _=>match n with | 0=>α | k+1=>Vector3 α k→α)
    (fun {_} _=>a) (fun {_} i _ v=>v i) i v
def vec3HeadCF {α:Type u} {n:Nat} (v:Vector3 α (n+1)) : α := v Fin2.fz
def vec3TailCF {α:Type u} {n:Nat} (v:Vector3 α (n+1)) : Vector3 α n := fun i=>v (Fin2.fs i)
-- Actual Vector3.recOn uses dependent transport. When its motive is
-- independent of the vector, both equality transports are over a reflexive
-- type equality and erase by proof irrelevance.
noncomputable def vec3FoldBody {α:Type u} {C:Nat→Sort v} (h0:C 0) (hs:∀ n:Nat,α→Vector3 α n→C n→C (n+1)) (n:Nat)
    (b:Nat.below (motive:=fun n=>Vector3 α n→C n) n) (x:Vector3 α n) : C n :=
  (match (motive:=(n:Nat)→(_:Vector3 α n)→Nat.below (motive:=fun n=>Vector3 α n→C n) n→C n) n,x with
  | 0,_=>fun _=>h0
  | k+1,x=>fun b=>hs k (vec3HeadCF x) (vec3TailCF x) (b.1 (vec3TailCF x))) b
noncomputable def vec3FoldCF {α:Type u} {C:Nat→Sort v} (h0:C 0) (hs:∀ n:Nat,α→Vector3 α n→C n→C (n+1)) {n:Nat} (v:Vector3 α n) : C n :=
  Nat.brecOn (motive:=fun n=>Vector3 α n→C n) n (vec3FoldBody h0 hs) v
-- A clean computational append for potential later semantic use; no
-- whole native append definitional-equivalence claim is made here.
noncomputable def vec3AppendCF {α:Type u} {m n:Nat} (v:Vector3 α m) (w:Vector3 α n) : Vector3 α (n+m) :=
  vec3FoldCF (C:=fun m=>Vector3 α (n+m)) w (fun _ a _ t=>vec3ConsCF a t) v
noncomputable def vec3AllPCF {α:Type u} {n:Nat} (p:α→Prop) (v:Vector3 α n) : Prop :=
  vec3FoldCF (C:=fun _=>Prop) True (fun _ a v ih=>vec3FoldCF (C:=fun _=>Prop) (p a) (fun _ _ _ _=>p a ∧ ih) v) v
noncomputable def vec3ListCF {α:Type u} {n:Nat} (v:Vector3 α n) : List α := List.ofFn (fun i:Fin n=>v (f2OfCF i))
theorem vec3ListReadPA {α:Type u} (c:F2Cert) {n:Nat} (v:Vector3 α n) (i:Fin2 n) :
    (vec3ListCF v).rotGetOpt i.toNat=some (v i) := by
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have hi:=f2BoundPA c i
  have ef:f2OfCF (⟨i.toNat,hi⟩:Fin n)=i:=by
    have e:(⟨i.toNat,hi⟩:Fin n)=f2ToCF i:=Fin.eq_of_val_eq (f2ToValuePA c i).symm
    exact (congrArg f2OfCF e).trans (f2OfTo c i)
  exact (ofFnOptPA unshift n (fun i=>v (f2OfCF i)) i.toNat hi).trans (congrArg (fun x=>some (v x)) ef)
theorem vec3ListConsPA {α:Type u} (c:F2Cert) {n:Nat} (a:α) (v:Vector3 α n) : vec3ListCF (vec3ConsCF a v)=a::vec3ListCF v := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  change List.ofFn (fun i:Fin (n+1)=>vec3ConsCF a v (f2OfCF i)) = a::List.ofFn (fun i:Fin n=>v (f2OfCF i))
  rw [ofFnSuccCF]
  apply congrArg (List.cons a)
  apply ofFnPointwisePA shift unshift zero
  intro i
  have e:=f2OfSucc c i
  exact congrArg (vec3ConsCF a v) e
theorem vec3ConsZeroPA {α:Type u} (c:F2Cert) {n:Nat} (a:α) (v:Vector3 α n) : vec3ConsCF a v Fin2.fz=a := by
  have h:=vec3ListReadPA c (vec3ConsCF a v) Fin2.fz
  rw [vec3ListConsPA c] at h
  exact Option.some.inj h.symm
theorem vec3ConsSuccPA {α:Type u} (c:F2Cert) {n:Nat} (a:α) (v:Vector3 α n) (i:Fin2 n) : vec3ConsCF a v (Fin2.fs i)=v i := by
  have h:=vec3ListReadPA c (vec3ConsCF a v) (Fin2.fs i)
  rw [vec3ListConsPA c] at h
  exact Option.some.inj (h.symm.trans (vec3ListReadPA c v i))

theorem vec3ListHeadTailPA {α:Type u} (c:F2Cert) {n:Nat} (v:Vector3 α (n+1)) :
    vec3ListCF v=vec3HeadCF v::vec3ListCF (vec3TailCF v) := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  change List.ofFn (fun i:Fin (n+1)=>v (f2OfCF i))=vec3HeadCF v::List.ofFn (fun i:Fin n=>vec3TailCF v (f2OfCF i))
  rw [ofFnSuccCF]
  apply congrArg (List.cons (vec3HeadCF v))
  apply ofFnPointwisePA shift unshift zero
  intro i
  exact congrArg v (f2OfSucc c i)
theorem vec3AllPHeadTailCF {α:Type u} {n:Nat} (p:α→Prop) (v:Vector3 α (n+1)) :
    vec3AllPCF p v↔p (vec3HeadCF v) ∧ vec3AllPCF p (vec3TailCF v) := by
  cases n with
  | zero=>
    constructor
    · intro h;exact ⟨h,True.intro⟩
    · intro h;exact h.1
  | succ n=>exact Iff.rfl
theorem vec3AllPListPA {α:Type u} (c:F2Cert) {n:Nat} (p:α→Prop) (v:Vector3 α n) :
    vec3AllPCF p v↔∀ a∈vec3ListCF v,p a := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  induction n with
  | zero=>
    constructor
    · intro _ x hx;nomatch hx
    · intro _;exact True.intro
  | succ n ih=>
    rw [vec3ListHeadTailPA c]
    constructor
    · intro h a ha
      have e:=(vec3AllPHeadTailCF p v).mp h
      cases (basicConsMemPA shift unshift zero a (vec3HeadCF v) (vec3ListCF (vec3TailCF v))).mp ha with
      | inl e'=>exact e'.symm ▸ e.1
      | inr hmem=>exact (ih (vec3TailCF v)).mp e.2 a hmem
    · intro h
      exact (vec3AllPHeadTailCF p v).mpr ⟨h _ (List.Mem.head _),(ih _).mpr (fun a ha=>h a (List.Mem.tail _ ha))⟩
theorem vec3AllPPointPA {α:Type u} (c:F2Cert) {n:Nat} (p:α→Prop) (v:Vector3 α n) :
    vec3AllPCF p v↔∀ i:Fin2 n,p (v i) := by
  have shift:VecShift:=fun n i h=>(nLtIff _ _).mpr (f2Shift c ((nLtIff _ _).mp h))
  have unshift:VecUnshift:=fun n i h=>(nLtIff _ _).mpr (f2Unshift c ((nLtIff _ _).mp h))
  have zero:VecZero:=fun n=>(nLtIff _ _).mpr (f2Zero c n)
  have hlen:(vec3ListCF v).length=n:=ofFnLenCF _ _
  constructor
  · intro h i
    have hi:i.toNat<(vec3ListCF v).length:=hlen.symm ▸ f2BoundPA c i
    have e:(vec3ListCF v).get ⟨i.toNat,hi⟩=v i:=Option.some.inj ((rotGetSome _ _ hi).symm.trans (vec3ListReadPA c v i))
    exact e ▸ ((vec3AllPListPA c p v).mp h _ (basicGetMemPA unshift _ ⟨i.toNat,hi⟩))
  · intro h
    apply (vec3AllPListPA c p v).mpr
    intro a ha
    obtain ⟨i,e⟩:=basicMemGetPA shift zero ha
    have hi:i.val<n:=Eq.mp (congrArg (fun k=>i.val<k) hlen) i.isLt
    have ec:(vec3ListCF v).get i=v (f2OfCF ⟨i.val,hi⟩):=ofFnGetPA unshift n (fun i=>v (f2OfCF i)) i.val i.isLt hi
    exact (ec.symm.trans e) ▸ h (f2OfCF ⟨i.val,hi⟩)
theorem vec3AllPConsPA {α:Type u} (c:F2Cert) {n:Nat} (p:α→Prop) (a:α) (v:Vector3 α n) :
    vec3AllPCF p (vec3ConsCF a v)↔p a ∧ vec3AllPCF p v := by
  have h:=(vec3AllPListPA c p (vec3ConsCF a v))
  have g:=(vec3AllPListPA c p v)
  rw [vec3ListConsPA c] at h
  exact ⟨fun h'=>⟨h.mp h' a (List.Mem.head _),g.mpr (fun x hx=>h.mp h' x (List.Mem.tail a hx))⟩,fun hr=>h.mpr (fun x hx=>by cases hx with | head=>exact hr.1 | tail _ hx=>exact g.mp hr.2 x hx)⟩
theorem vec3AllPImpPA {α:Type u} (c:F2Cert) {n:Nat} {p q:α→Prop} (h:∀ x,p x→q x) {v:Vector3 α n} (hp:vec3AllPCF p v) :
    vec3AllPCF q v := (vec3AllPPointPA c q v).mpr (fun i=>h _ ((vec3AllPPointPA c p v).mp hp i))
end Peanlib.ScopeListSum
