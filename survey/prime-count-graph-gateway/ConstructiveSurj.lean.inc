namespace Peanlib.Compare
abbrev PrimeCountBoundStep := ∀ n x f : Nat, nPrimeCount n x → nTrace (fun i z=>i.succ*z) n f →
    nEx fun m => nPair (nle m.succ (f+3)) (nPrimeCount m x.succ)
abbrev PrimeCountSurjLaws := nPair (nPrimeCount 0 0) (nPair (nPrimeCount 1 0) PrimeCountBoundStep)
abbrev FactorialTotal := ∀ n, nEx (nTrace (fun i z=>i.succ*z) n)

theorem primeCountBaseBelow (cert : PrimeCountSurjLaws) : nPrimeCount 0 0 :=
  fun no => cert (fun z _ => z no)

theorem primeCountBaseLE (cert : PrimeCountSurjLaws) : nPrimeCount 1 0 :=
  fun no => cert (fun _ tail => tail (fun z _ => z no))

theorem primeCountStepBound (cert : PrimeCountSurjLaws) : PrimeCountBoundStep :=
  fun n x f h g no => cert (fun _ tail => tail (fun _ step => step n x f h g no))

theorem countBelowConstructiveSurj (total : PrimeCountTotal) (facTotal : FactorialTotal)
    (cert : PrimeCountSurjLaws) : ∀ r : Nat, ∃ n : Nat, countBelow n=r := by
  intro r
  induction r with
  | zero => exact ⟨0,((nPrimeBelowIff total 0 0).mp (primeCountBaseBelow cert)).symm⟩
  | succ r ih =>
    obtain ⟨n,e⟩ := ih
    let f := facNat n
    have h : nPrimeCount n r := (nPrimeBelowIff total n r).mpr e.symm
    have g : nTrace (fun i z=>i.succ*z) n f := (nFactorialIff facTotal n f).mpr rfl
    have search := primeCountStepBound cert n r f h g
    letI : Stable (∃ m : Nat, m<f+3 ∧ r.succ=countBelow m) :=
      @boundedStable (fun m => r.succ=countBelow m) (fun m => ⟨Decidable.em (r.succ=countBelow m)⟩) (f+3)
    have found : ∃ m : Nat, m<f+3 ∧ r.succ=countBelow m :=
      (nExistsIff (fun m => nAndIff (nltIff m (f+3)) (nPrimeBelowIff total m r.succ))).mp search
    obtain ⟨m,_,hm⟩ := found
    exact ⟨m,hm.symm⟩

theorem countLEConstructiveSurj (total : PrimeCountTotal) (facTotal : FactorialTotal)
    (cert : PrimeCountSurjLaws) : ∀ r : Nat, ∃ n : Nat, countLE n=r := by
  intro r
  obtain ⟨n,e⟩ := countBelowConstructiveSurj total facTotal cert r
  cases n with
  | zero =>
    have b : countBelow 0=0 := ((nPrimeBelowIff total 0 0).mp (primeCountBaseBelow cert)).symm
    have z : countLE 0=0 := ((nPrimeLEIff total 0 0).mp (primeCountBaseLE cert)).symm
    exact ⟨0,z.trans (b.symm.trans e)⟩
  | succ n => exact ⟨n,e⟩

end Peanlib.Compare

