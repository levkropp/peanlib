namespace Peanlib.ScopeListSum

theorem factorBeqFalse (x y : Nat) (h : x≠y) : x.beq y=false := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact False.elim (h rfl)
    | succ y => rfl
  | succ x ih =>
    cases y with
    | zero => rfl
    | succ y => exact ih y (fun eq=>h (congrArg Nat.succ eq))

theorem factorCountGo (p : Nat) (l : List Nat) (a : Nat) :
    List.countP.go (fun x : Nat=>x==p) l a=permCount p l+a := by
  induction l generalizing a with
  | nil => exact (Nat.zero_add a).symm
  | cons x l ih =>
    change (bif x==p then List.countP.go (fun x : Nat=>x==p) l (a+1) else List.countP.go (fun x : Nat=>x==p) l a)=
      (if p=x then permCount p l+1 else permCount p l)+a
    by_cases h : p=x
    · subst x
      rw [show (p==p)=true from decide_eq_true (rfl : p=p),if_pos rfl]
      exact (ih (a+1)).trans ((congrArg (permCount p l+·) (Nat.add_comm a 1)).trans (Nat.add_assoc _ _ _).symm)
    · rw [show (x==p)=false from decide_eq_false (fun e : x=p=>h e.symm),if_neg h]
      exact ih a

theorem factorCountActual (p : Nat) (l : List Nat) : l.count p=permCount p l :=
  (factorCountGo p l 0).trans (Nat.add_zero _)

def factorResidual (p : Nat) : List Nat → List Nat
  | [] => []
  | x::l => if p=x then factorResidual p l else x::factorResidual p l

theorem residualMember {p x : Nat} {l : List Nat} (h:x∈factorResidual p l) : x∈l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    change x∈(if p=a then factorResidual p l else a::factorResidual p l) at h
    by_cases e : p=a
    · exact List.Mem.tail a (ih (Eq.mp (congrArg (fun r=>x∈r) (if_pos e)) h))
    · have hm := Eq.mp (congrArg (fun r=>x∈r) (if_neg e)) h
      cases hm with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail a (ih hm)

theorem residualAbsent (p : Nat) (l : List Nat) : p∉factorResidual p l := by
  induction l with
  | nil => exact fun h=>nomatch h
  | cons a l ih =>
    intro h
    change p∈(if p=a then factorResidual p l else a::factorResidual p l) at h
    by_cases e : p=a
    · exact ih (Eq.mp (congrArg (fun r=>p∈r) (if_pos e)) h)
    · have hm := Eq.mp (congrArg (fun r=>p∈r) (if_neg e)) h
      cases hm with
      | head => exact e rfl
      | tail _ hm => exact ih hm

theorem countResidualProduct (p : Nat) (l : List Nat) :
    Nat.pow p (permCount p l)*prodNat (factorResidual p l)=prodNat l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change Nat.pow p (if p=x then permCount p l+1 else permCount p l)*prodNat
      (if p=x then factorResidual p l else x::factorResidual p l)=x*prodNat l
    by_cases h : p=x
    · rw [if_pos h,if_pos h]
      subst x
      change (Nat.pow p (permCount p l)*p)*prodNat (factorResidual p l)=p*prodNat l
      exact ((congrArg (· *prodNat (factorResidual p l)) (Nat.mul_comm _ _)).trans (mulAssoc p _ _)).trans (congrArg (p*·) ih)
    · rw [if_neg h,if_neg h]
      change Nat.pow p (permCount p l)*(x*prodNat (factorResidual p l))=x*prodNat l
      exact ((mulAssoc _ _ _).symm.trans ((congrArg (· *prodNat (factorResidual p l)) (Nat.mul_comm _ _)).trans (mulAssoc x _ _))).trans (congrArg (x*·) ih)

abbrev FactorPowerTotal := ∀ a n, Peanlib.Compare.nEx (Peanlib.Compare.nTrace (fun _ x=>x*a) n)
abbrev FactorJointUnique := ∀ p n e q f r : Nat, Peanlib.ValuationView.nJoint p n e q →
  Peanlib.ValuationView.nJoint p n f r → e=f

theorem factorCountValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (total : FactorPowerTotal) (unique : FactorJointUnique)
    (n p : Nat) : (cleanPrimeFactorsList n).count p=Peanlib.FactorizationView.scalarFactor n p := by
  have ce := factorCountActual p (cleanPrimeFactorsList n)
  let : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p
  by_cases hp : factorPrime p
  · have hp' : Peanlib.MathlibView.prime p := hp
    unfold Peanlib.FactorizationView.scalarFactor
    rw [if_pos hp']
    let e := permCount p (cleanPrimeFactorsList n)
    let q := if n=0 then 0 else prodNat (factorResidual p (cleanPrimeFactorsList n))
    have hc : Peanlib.ValuationView.PlainJoint p n e q := by
      refine ⟨fun h=>False.elim (Nat.not_lt_of_ge h (factorPrimeLower p hp)), ?_,?_,?_⟩
      · intro hn
        exact (congrArg (permCount p) (Eq.mp (congrArg (fun t=>cleanPrimeFactorsList t=[]) hn.symm) cleanFactorsZero))
      · by_cases hn : n=0
        · change Nat.pow p e*(if n=0 then 0 else prodNat (factorResidual p (cleanPrimeFactorsList n)))=n
          rw [if_pos hn]
          exact (Nat.mul_zero _).trans hn.symm
        · change Nat.pow p (permCount p (cleanPrimeFactorsList n))*(if n=0 then 0 else prodNat (factorResidual p (cleanPrimeFactorsList n)))=n
          rw [if_neg hn]
          exact (countResidualProduct p (cleanPrimeFactorsList n)).trans (cleanFactorsProductValue app product n hn)
      · intro lower hn
        change ¬ p∣(if n=0 then 0 else prodNat (factorResidual p (cleanPrimeFactorsList n)))
        rw [if_neg hn]
        intro hd
        exact residualAbsent p _ (primeProductOccurrenceValue app occurs _ p hp hd
          (fun x hx=>factorPrimeAtMember base evenLaw advance terminal leastPrime (residualMember hx)))
    have hraw := (Peanlib.ValuationView.nJointIff total _ _ _ _).mpr hc
    have hactual := (Peanlib.ValuationView.nJointIff total _ _ _ _).mpr (Peanlib.ValuationView.wholeSpec p n)
    exact ce.trans (unique p n e q _ _ hraw hactual)
  · have hp' : ¬ Peanlib.MathlibView.prime p := hp
    unfold Peanlib.FactorizationView.scalarFactor
    rw [if_neg hp']
    exact ce.trans (permCountZero p _ (fun h=>hp (factorPrimeAtMember base evenLaw advance terminal leastPrime h)))

end Peanlib.ScopeListSum

