namespace Peanlib.ComputationLength
open Computation Peanlib.FinPredicate Peanlib.NatFindClean Peanlib.NatFindPA
universe u
def marked {α:Type u} (s:Computation α) (n:Nat) : Prop := (s.val n).isSome
def markDec {α:Type u} (s:Computation α) (n:Nat) : Decidable (marked s n) := inferInstanceAs (Decidable ((s.val n).isSome=true))
theorem memMarkerCF {α:Type u} (s:Computation α) (a:α) (h:a∈s) : ∃ n,marked s n := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,by change (s.val n).isSome=true;change some a=s.val n at e;rw [←e];rfl⟩
theorem existsMarkerCF {α:Type u} (s:Computation α) (h:Terminates s) : ∃ n,marked s n :=
  let ⟨⟨a,ha⟩⟩:=h; memMarkerCF s a ha
noncomputable def lengthCF {α:Type u} (s:Computation α) (h:Terminates s) : Nat :=
  @Peanlib.NatFindClean.find (marked s) (markDec s) (existsMarkerCF s h)
theorem markerSpecPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : marked s (lengthCF s h) :=
  @Peanlib.NatFindPA.spec c (marked s) (markDec s) (existsMarkerCF s h)
theorem markerMinPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) (hn:n<lengthCF s h) : ¬marked s n :=
  @Peanlib.NatFindPA.min c (marked s) (markDec s) (existsMarkerCF s h) n hn
theorem markerBoundPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) (hn:marked s n) : lengthCF s h≤n :=
  @Peanlib.NatFindPA.leOfPos c (marked s) (markDec s) (existsMarkerCF s h) n hn
theorem markerEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : lengthCF s h=n↔marked s n∧∀ m<n,¬marked s m :=
  @Peanlib.NatFindPA.eqIff c (marked s) (markDec s) (existsMarkerCF s h) n
noncomputable def getCF (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : α := Option.get _ (markerSpecPA c s h)
theorem optionGetCF {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  cases o with
  | none=>nomatch h
  | some a=>rfl
theorem getAtPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : some (getCF c s h)=s.val (lengthCF s h) :=
  optionGetCF _ (markerSpecPA c s h)
theorem stableCF {α:Type u} (s:Computation α) {m n:Nat} (h:m≤n) {a:α} (e:s.val m=some a) : s.val n=some a := by
  induction h with
  | refl=>exact e
  | step _ ih=>exact s.property ih
theorem getMemPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : getCF c s h∈s := ⟨lengthCF s h,getAtPA c s h⟩
theorem getEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) {a:α} (ha:a∈s) : getCF c s h=a := by
  obtain ⟨n,e⟩:=ha
  have en:some a=s.val n:=e
  have hn:marked s n:=by change (s.val n).isSome=true;rw [←en];rfl
  exact Option.some.inj ((stableCF s (markerBoundPA c s h n hn) (getAtPA c s h).symm).symm.trans en.symm)
theorem memUniquePA (c:Cert) {α:Type u} (s:Computation α) {a b:α} (ha:a∈s) (hb:b∈s) : a=b := by
  let h:Terminates s:=⟨⟨a,ha⟩⟩
  exact (getEqPA c s h ha).symm.trans (getEqPA c s h hb)
theorem thinkMemCF {α:Type u} (s:Computation α) {a:α} (h:a∈s) : a∈think s := let ⟨n,e⟩:=h;⟨n+1,e⟩
theorem ofThinkMemCF {α:Type u} (s:Computation α) {a:α} (h:a∈think s) : a∈s := by
  obtain ⟨n,e⟩:=h
  cases n with
  | zero=>nomatch e
  | succ n=>exact ⟨n,e⟩
theorem thinkTermCF {α:Type u} (s:Computation α) (h:Terminates s) : Terminates (think s) :=
  let ⟨⟨a,ha⟩⟩:=h;⟨⟨a,thinkMemCF s ha⟩⟩
theorem pureTermCF {α:Type u} (a:α) : Terminates (Computation.pure a) := ⟨⟨a,0,rfl⟩⟩
theorem lengthPurePA (c:Cert) {α:Type u} (a:α) : lengthCF (Computation.pure a) (pureTermCF a)=0 :=
  (@Peanlib.NatFindPA.eqZero c (marked (Computation.pure a)) (markDec _) (existsMarkerCF _ (pureTermCF a))).mpr rfl
theorem lengthThinkPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : lengthCF (think s) (thinkTermCF s h)=lengthCF s h+1 := by
  apply (markerEqPA c _ _ _).mpr
  refine ⟨markerSpecPA c s h,?_⟩
  intro n hn
  cases n with
  | zero=>intro e;nomatch e
  | succ n=>exact markerMinPA c s h n (Nat.le_of_succ_le_succ hn)
theorem getThinkPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) :getCF c (think s) (thinkTermCF s h)=getCF c s h :=
  getEqPA c _ _ (thinkMemCF s (getMemPA c s h))
theorem getPurePA (c:Cert) {α:Type u} (a:α) : getCF c (Computation.pure a) (pureTermCF a)=a :=
  getEqPA c _ _ (show a∈Computation.pure a from ⟨0,rfl⟩)
end Peanlib.ComputationLength
