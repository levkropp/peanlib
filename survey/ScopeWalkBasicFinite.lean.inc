namespace Peanlib.WalkBasicFinite
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkEndDarts Peanlib.WalkNilIndex Peanlib.WalkSupportRelations Peanlib.WalkDecompose Peanlib.WalkConstructInverse
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem walkZeroEndpointPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.length=0) : a=b :=
  p.getVert_zero.symm.trans (walkEndpointPA c p 0 (Eq.mpr (congrArg (fun n=>n≤0) h) (Nat.le_refl 0)))
theorem walkOneAdjPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:p.length=1) : G.Adj a b := by
  have h0:0<p.length:=Eq.mpr (congrArg (fun n=>0<n) h) (Nat.zero_lt_succ _)
  have he:=getVertAdjPA c p 0 h0
  have e0:p.getVert 0=a:=p.getVert_zero
  have e1:p.getVert 1=b:=walkEndpointPA c p 1 (Eq.mpr (congrArg (fun n=>n≤1) h) (Nat.le_refl 1))
  exact Eq.mp (congrArg (G.Adj a) e1) (Eq.mp (congrArg (fun x=>G.Adj x (p.getVert 1)) e0) he)
theorem walkExistsZeroPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} : (∃ p:G.Walk a b,p.length=0)↔a=b :=
  ⟨fun ⟨p,h⟩=>walkZeroEndpointPA c h,fun e=>by cases e;exact ⟨Walk.nil,rfl⟩⟩
theorem walkExistsOnePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} : (∃ p:G.Walk a b,p.length=1)↔G.Adj a b :=
  ⟨fun ⟨p,h⟩=>walkOneAdjPA c h,fun h=>⟨Walk.cons h Walk.nil,rfl⟩⟩
theorem walkExtIndexPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p q:G.Walk a b} (h:p.length=q.length)
    (he:∀ n,n≤p.length→p.getVert n=q.getVert n) : p=q := by
  apply walkExtSupportPA c
  apply listExtGetCF _ _ ((walkSupportLengthPA (arithC c) p).trans ((congrArg (fun n=>n+1) h).trans (walkSupportLengthPA (arithC c) q).symm))
  intro i hi hj
  have hp:i≤p.length:=Nat.le_of_lt_succ (Eq.mp (congrArg (fun n=>i<n) (walkSupportLengthPA (arithC c) p)) hi)
  exact (supportReverseGetPA c p i hi).trans ((he i hp).trans (supportReverseGetPA c q i hj).symm)
theorem noLengthShorterPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (e:∀ i,p.getVert i=q.getVert i) :
    ¬p.length<q.length := by
  intro h
  have ha:=getVertAdjPA c q p.length h
  have e1:q.getVert p.length=b:=(e p.length).symm.trans (walkEndpointPA c p p.length (Nat.le_refl _))
  have e2:q.getVert (p.length+1)=b:=(e (p.length+1)).symm.trans (walkEndpointPA c p _ (Nat.le_succ _))
  exact G.loopless.irrefl b (Eq.mp (congrArg (G.Adj b) e2) (Eq.mp (congrArg (fun x=>G.Adj x (q.getVert (p.length+1))) e1) ha))
theorem walkExtAllPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p q:G.Walk a b} (e:∀ i,p.getVert i=q.getVert i) : p=q :=
  walkExtIndexPA c (Nat.le_antisymm (Nat.le_of_not_lt (noLengthShorterPA c q p (fun i=>(e i).symm))) (Nat.le_of_not_lt (noLengthShorterPA c p q e))) (fun i _=>e i)
theorem smallClassCF (n:Nat) (h:n≤1) : n=0∨n=1 := by
  cases n with
  | zero=>exact Or.inl rfl
  | succ n=>cases n with
    | zero=>exact Or.inr rfl
    | succ n=>exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
theorem walkShortUniquePA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p q:G.Walk a b} (hp:p.length≤1) (hq:q.length≤1) : p=q := by
  have hlen:p.length=q.length:=by
    cases smallClassCF p.length hp with
    | inl ep=>
      cases smallClassCF q.length hq with
      | inl eq=>exact ep.trans eq.symm
      | inr eq=>
        have e:=walkZeroEndpointPA c ep
        exact False.elim (G.loopless.irrefl a (Eq.mpr (congrArg (G.Adj a) e) (walkOneAdjPA c eq)))
    | inr ep=>
      cases smallClassCF q.length hq with
      | inl eq=>
        have e:=walkZeroEndpointPA c eq
        exact False.elim (G.loopless.irrefl a (Eq.mpr (congrArg (G.Adj a) e) (walkOneAdjPA c ep)))
      | inr eq=>exact ep.trans eq.symm
  apply walkExtIndexPA c hlen
  intro i hi
  cases smallClassCF i (Nat.le_trans hi hp) with
  | inl eq=>cases eq;exact p.getVert_zero.trans q.getVert_zero.symm
  | inr eq=>cases eq;exact (walkEndpointPA c p 1 hp).trans (walkEndpointPA c q 1 hq).symm
theorem walkSupportNonNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.support≠[] := by
  intro e
  exact Nat.noConfusion ((walkSupportLengthPA (arithC c) p).symm.trans (congrArg List.length e))
theorem listLengthZeroCF {α:Type u} (l:List α) (h:l.length=0) : l=[] := by cases l with | nil=>rfl | cons a l=>cases h
theorem walkNilSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} : p.Nil↔p.support=[a] :=
  ⟨fun h=>by cases h;rfl,fun e=>(lenNilCF p).mp (Nat.succ.inj ((walkSupportLengthPA (arithC c) p).symm.trans (congrArg List.length e)))⟩
theorem walkDartsEmptyPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} : p.darts=[]↔p.Nil :=
  ⟨fun e=>(lenNilCF p).mp ((walkDartsLengthPA (arithC c) p).symm.trans (congrArg List.length e)),fun h=>by cases h;rfl⟩
theorem walkEdgesEmptyPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} : p.edges=[]↔p.Nil :=
  ⟨fun e=>(lenNilCF p).mp ((walkEdgesLengthPA (arithC c) p).symm.trans (congrArg List.length e)),fun h=>by cases h;rfl⟩
theorem walkExistsNilPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} : (∃ p:G.Walk a b,p.Nil)↔a=b :=
  ⟨fun ⟨p,h⟩=>walkZeroEndpointPA c ((lenNilCF p).mpr h),fun e=>by cases e;exact ⟨Walk.nil,Walk.Nil.nil⟩⟩
theorem walkStartMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : a∈p.support :=
  Eq.mp (congrArg (fun v=>v∈p.support) p.getVert_zero) (getVertMemPA c p 0)
theorem walkEndMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : b∈p.support :=
  Eq.mp (congrArg (fun v=>v∈p.support) (walkEndpointPA c p p.length (Nat.le_refl _))) (getVertMemPA c p p.length)
theorem walkEndTailMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) : b∈p.support.tail :=
  Eq.mp (congrArg (fun l=>b∈l) (supportTailPA c p h)) (walkEndMemPA c p.tail)
theorem walkSndTailMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) : p.snd∈p.support.tail :=
  Eq.mp (congrArg (fun l=>p.snd∈l) (supportTailPA c p h)) (walkStartMemPA c p.tail)
theorem walkPenultimateDropMemPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} {p:G.Walk a b} (h:¬p.Nil) :
    p.penultimate∈p.support.dropLast :=
  Eq.mp (congrArg (fun l=>p.penultimate∈l) (supportDropLastPA c p h)) (walkEndMemPA c p.dropLast)
end Peanlib.WalkBasicFinite
