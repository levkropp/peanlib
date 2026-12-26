namespace Peanlib.ComputationBindResults
open Computation Peanlib.ComputationLength Peanlib.ComputationResults Peanlib.ComputationBindCore Peanlib.FinPredicate
universe u v
theorem resultReadPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a n) :
    s.val n=some a∧∀ m<n,s.val m=none := by
  obtain ⟨hm,hl⟩:=h
  let ht:Terminates s:=⟨⟨a,hm⟩⟩
  have ha:=getEqPA c s ht hm
  have he:=getAtPA c s ht
  change lengthCF s ht=n at hl
  rw [ha,hl] at he
  refine ⟨he.symm,?_⟩
  intro m hm
  have bad:=markerMinPA c s ht m (hl ▸ hm)
  cases e:s.val m with
  | none=>rfl
  | some x=>exact False.elim (bad (by change (s.val m).isSome=true;rw [e];rfl))
theorem resultFromReadPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat}
    (h:s.val n=some a) (hpre:∀ m<n,s.val m=none) : resultsCF s a n := by
  let hm:a∈s:=⟨n,h.symm⟩
  let ht:Terminates s:=⟨⟨a,hm⟩⟩
  refine ⟨hm,(markerEqPA c s ht n).mpr ⟨?_,?_⟩⟩
  · change (s.val n).isSome=true;rw [h];rfl
  · intro m hm
    change ¬(s.val m).isSome=true
    rw [hpre m hm]
    intro e;nomatch e
theorem resultTailPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a (n+1)) : resultsCF s.tail a n := by
  obtain ⟨he,hpre⟩:=resultReadPA c h
  exact resultFromReadPA c he (fun m hm=>hpre (m+1) (Nat.succ_lt_succ hm))
theorem resultStepPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:s.val 0=none) (hr:resultsCF s.tail a n) : resultsCF s a (n+1) := by
  obtain ⟨he,hpre⟩:=resultReadPA c hr
  refine resultFromReadPA c he ?_
  intro m hm
  cases m with
  | zero=>exact h
  | succ m=>exact hpre m (Nat.le_of_succ_le_succ hm)
theorem resultBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {a:α} {b:β} {m n:Nat}
    (h1:resultsCF s a m) (h2:resultsCF (f a) b n) : resultsCF (bindCF s f) b (n+m) := by
  induction m generalizing s with
  | zero=>
    obtain ⟨he,_⟩:=resultReadPA c h1
    obtain ⟨hb,hpre⟩:=resultReadPA c h2
    exact resultFromReadPA c ((bindSomeCF f s he n).trans hb) (fun j hj=>(bindSomeCF f s he j).trans (hpre j hj))
  | succ m ih=>
    obtain ⟨_,hpre⟩:=resultReadPA c h1
    have h0:=hpre 0 (Nat.succ_pos _)
    have hr:=ih (resultTailPA c h1)
    obtain ⟨he,hp⟩:=resultReadPA c hr
    exact resultFromReadPA c ((bindStepNoneCF f s h0 (n+m)).trans he) (fun j hj=>by
      cases j with
      | zero=>exact bindHeadNoneCF f s h0
      | succ j=>exact (bindStepNoneCF f s h0 j).trans (hp j (Nat.le_of_succ_le_succ hj)))
theorem ofResultBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {b:β} {k:Nat}
    (h:resultsCF (bindCF s f) b k) : ∃ a m n,resultsCF s a m∧resultsCF (f a) b n∧k=n+m := by
  induction k generalizing s with
  | zero=>
    obtain ⟨he,_⟩:=resultReadPA c h
    cases e:s.val 0 with
    | none=>rw [bindHeadNoneCF f s e] at he;nomatch he
    | some a=>
      have hr:resultsCF s a 0:=resultFromReadPA c e (fun j hj=>False.elim (Nat.not_lt_zero j hj))
      have hb:resultsCF (f a) b 0:=resultFromReadPA c ((bindSomeCF f s e 0).symm.trans he) (fun j hj=>False.elim (Nat.not_lt_zero j hj))
      exact ⟨a,0,0,hr,hb,rfl⟩
  | succ k ih=>
    obtain ⟨he,hp⟩:=resultReadPA c h
    cases e:s.val 0 with
    | some a=>
      have hr:resultsCF s a 0:=resultFromReadPA c e (fun j hj=>False.elim (Nat.not_lt_zero j hj))
      have hb:resultsCF (f a) b (k+1):=resultFromReadPA c ((bindSomeCF f s e _).symm.trans he) (fun j hj=>(bindSomeCF f s e _).symm.trans (hp j hj))
      exact ⟨a,0,k+1,hr,hb,rfl⟩
    | none=>
      have ht:resultsCF (bindCF s.tail f) b k:=resultFromReadPA c ((bindStepNoneCF f s e k).symm.trans he) (fun j hj=>(bindStepNoneCF f s e j).symm.trans (hp (j+1) (Nat.succ_lt_succ hj)))
      obtain ⟨a,m,n,ha,hb,ek⟩:=ih ht
      exact ⟨a,m+1,n,resultStepPA c e ha,hb,congrArg Nat.succ ek⟩
theorem memBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {a:α} {b:β}
    (ha:a∈s) (hb:b∈f a) : b∈bindCF s f := by
  have hr:=resultBindPA c (show resultsCF s a (lengthCF s ⟨⟨a,ha⟩⟩) from ⟨ha,rfl⟩)
      (show resultsCF (f a) b (lengthCF (f a) ⟨⟨b,hb⟩⟩) from ⟨hb,rfl⟩)
  obtain ⟨hm,_⟩:=hr
  exact hm
theorem memOfBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {b:β}
    (h:b∈bindCF s f) : ∃ a∈s,b∈f a := by
  obtain ⟨a,m,n,ha,hb,_⟩:=ofResultBindPA c (show resultsCF (bindCF s f) b (lengthCF (bindCF s f) ⟨⟨b,h⟩⟩) from ⟨h,rfl⟩)
  obtain ⟨hma,_⟩:=ha
  obtain ⟨hmb,_⟩:=hb
  exact ⟨a,hma,hmb⟩
theorem bindTermPA (c:Cert) {α:Type u} {β:Type v} (s:Computation α) (f:α→Computation β) (hs:Terminates s)
    (hf:Terminates (f (getCF c s hs))) : Terminates (bindCF s f) :=
  let ⟨⟨b,hb⟩⟩:=hf;⟨⟨b,memBindPA c (getMemPA c s hs) hb⟩⟩
theorem getBindPA (c:Cert) {α:Type u} {β:Type v} (s:Computation α) (f:α→Computation β) (hs:Terminates s)
    (hf:Terminates (f (getCF c s hs))) : getCF c (bindCF s f) (bindTermPA c s f hs hf)=getCF c (f (getCF c s hs)) hf :=
  getEqPA c _ _ (memBindPA c (getMemPA c s hs) (getMemPA c _ hf))
theorem lengthBindPA (c:Cert) {α:Type u} {β:Type v} (s:Computation α) (f:α→Computation β) (hs:Terminates s)
    (hf:Terminates (f (getCF c s hs))) : lengthCF (bindCF s f) (bindTermPA c s f hs hf)=lengthCF (f (getCF c s hs)) hf+lengthCF s hs := by
  obtain ⟨_,h⟩:=resultBindPA c (resultGetPA c s hs) (resultGetPA c _ hf)
  exact h
end Peanlib.ComputationBindResults
