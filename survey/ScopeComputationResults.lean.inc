namespace Peanlib.ComputationResults
open Computation Peanlib.ComputationLength Peanlib.FinPredicate
universe u
def resultsCF {α:Type u} (s:Computation α) (a:α) (n:Nat) : Prop :=
  ∃ h:a∈s,lengthCF s (show Terminates s from ⟨⟨a,h⟩⟩)=n
theorem resultTermCF {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a n) : Terminates s :=
  let ⟨e,_⟩:=h;⟨⟨a,e⟩⟩
theorem resultGetPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : resultsCF s (getCF c s h) (lengthCF s h) :=
  ⟨getMemPA c s h,rfl⟩
theorem resultPurePA (c:Cert) {α:Type u} (a:α) : resultsCF (Computation.pure a) a 0 :=
  ⟨⟨0,rfl⟩,lengthPurePA c a⟩
theorem resultValUniquePA (c:Cert) {α:Type u} {s:Computation α} {a b:α} {m n:Nat} (ha:resultsCF s a m) (hb:resultsCF s b n) : a=b :=
  by obtain ⟨ha,_⟩:=ha;obtain ⟨hb,_⟩:=hb;exact memUniquePA c s ha hb
theorem resultThinkPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a n) : resultsCF (think s) a (n+1) := by
  obtain ⟨hm,hl⟩:=h
  let ht:Terminates s:=⟨⟨a,hm⟩⟩
  exact ⟨thinkMemCF s hm,(lengthThinkPA c s ht).trans (congrArg (fun k=>k+1) hl)⟩
theorem ofResultThinkPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF (think s) a n) : ∃ m,resultsCF s a m∧n=m+1 := by
  obtain ⟨hm,hl⟩:=h
  let hs:=ofThinkMemCF s hm
  let ht:Terminates s:=⟨⟨a,hs⟩⟩
  exact ⟨lengthCF s ht,⟨hs,rfl⟩,hl.symm.trans (lengthThinkPA c s ht)⟩
theorem resultThinkIffPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} : resultsCF (think s) a (n+1)↔resultsCF s a n := by
  refine ⟨?_,resultThinkPA c⟩
  intro h
  obtain ⟨m,hr,e⟩:=ofResultThinkPA c h
  exact (Nat.succ.inj e).symm ▸ hr
theorem thinkNMemCF {α:Type u} (s:Computation α) (n:Nat) {a:α} (h:a∈s) : a∈thinkN s n := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact thinkMemCF _ ih
theorem thinkNTermCF {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : Terminates (thinkN s n) :=
  let ⟨⟨a,ha⟩⟩:=h;⟨⟨a,thinkNMemCF s n ha⟩⟩
theorem lengthThinkNPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : lengthCF (thinkN s n) (thinkNTermCF s h n)=lengthCF s h+n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (lengthThinkPA c (thinkN s n) (thinkNTermCF s h n)).trans (congrArg (fun k=>k+1) ih)
theorem getThinkNPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : getCF c (thinkN s n) (thinkNTermCF s h n)=getCF c s h :=
  getEqPA c _ _ (thinkNMemCF s n (getMemPA c s h))
theorem resultThinkNPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {m:Nat} (n:Nat) (h:resultsCF s a m) : resultsCF (thinkN s n) a (m+n) := by
  obtain ⟨hm,hl⟩:=h
  exact ⟨thinkNMemCF s n hm,(lengthThinkNPA c s (show Terminates s from ⟨⟨a,hm⟩⟩) n).trans (congrArg (fun k=>k+n) hl)⟩
theorem resultThinkNPurePA (c:Cert) {α:Type u} (a:α) (n:Nat) : resultsCF (thinkN (Computation.pure a) n) a n :=
  by have h:=resultThinkNPA c n (resultPurePA c a);rw [Nat.zero_add] at h;exact h
end Peanlib.ComputationResults
