namespace Peanlib.ScopeListSum

abbrev DoubleEvenGraph (n z : Nat) := RelProductGraph (fun i f=>f=2*(i+1)) n z
abbrev DoubleOddGraph (n z : Nat) := RelProductGraph (fun i f=>f=2*(i+1)+1) n z
structure DoubleFactorLaws where
  app : AppendLaw
  facTotal : ∀ n : Nat,NEx (FacRangeGraph n)
  powTotal : ∀ a n : Nat,NEx (Peanlib.Compare.nTrace (fun _ x=>x*a) n)
  evenTotal : ∀ n : Nat,NEx (DoubleEvenGraph n)
  oddTotal : ∀ n : Nat,NEx (DoubleOddGraph n)
  evenPow : ∀ n d p f : Nat,DoubleEvenGraph n d→PowRangeGraph n p→FacRangeGraph n f→d=p*f
  factOdd : ∀ n e o x : Nat,DoubleEvenGraph n e→DoubleOddGraph n o→FacRangeGraph (2*n+1) x→x=e*o
  factEven : ∀ n e o x : Nat,DoubleEvenGraph (n+1) e→DoubleOddGraph n o→FacRangeGraph (2*n+2) x→x=e*o
  parity : ∀ n : Nat,NEx (fun k=>(n=2*k→False)→n=2*k+1)

def doubleRangeNative : Nat→Nat
  | 0 => 1
  | 1 => 1
  | n+2 => (n+2)*doubleRangeNative n

theorem doubleEvenRangePure (n : Nat) : doubleRangeNative (2*n)=rangeProd (fun i=>2*(i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (congrArg doubleRangeNative (Nat.mul_succ 2 n)).trans ((congrArg₂ Nat.mul (Nat.mul_succ 2 n).symm ih).trans (factRangeProdStep (fun i=>2*(i+1)) n).symm)

theorem doubleOddRangePure (n : Nat) : doubleRangeNative (2*n+1)=rangeProd (fun i=>2*(i+1)+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2*(n+1)+1=(2*n+1)+2 := (congrArg (·+1) (Nat.mul_succ 2 n)).trans rfl
    exact (congrArg doubleRangeNative e).trans ((congrArg₂ Nat.mul e.symm ih).trans (factRangeProdStep (fun i=>2*(i+1)+1) n).symm)

theorem doubleEvenRead (n z : Nat) (h : DoubleEvenGraph n z) : z=doubleRangeNative (2*n) :=
  (relProductRead (fun i f=>f=2*(i+1)) (fun i=>2*(i+1)) (fun _=>rfl) n z h).trans (doubleEvenRangePure n).symm

theorem doubleOddRead (n z : Nat) (h : DoubleOddGraph n z) : z=doubleRangeNative (2*n+1) :=
  (relProductRead (fun i f=>f=2*(i+1)+1) (fun i=>2*(i+1)+1) (fun _=>rfl) n z h).trans (doubleOddRangePure n).symm

theorem doubleEvenRangeValue (L : DoubleFactorLaws) (n : Nat) : doubleRangeNative (2*n)=rangeProd (fun i=>2*(i+1)) n := by
  apply Decidable.byContradiction
  intro bad
  apply L.evenTotal n
  intro z h
  exact bad ((doubleEvenRead n z h).symm.trans (relProductRead (fun i f=>f=2*(i+1)) (fun i=>2*(i+1)) (fun _=>rfl) n z h))

theorem doubleOddRangeValue (L : DoubleFactorLaws) (n : Nat) : doubleRangeNative (2*n+1)=rangeProd (fun i=>2*(i+1)+1) n := by
  apply Decidable.byContradiction
  intro bad
  apply L.oddTotal n
  intro z h
  exact bad ((doubleOddRead n z h).symm.trans (relProductRead (fun i f=>f=2*(i+1)+1) (fun i=>2*(i+1)+1) (fun _=>rfl) n z h))

theorem doubleEvenPowValue (L : DoubleFactorLaws) (n : Nat) : doubleRangeNative (2*n)=Nat.pow 2 n*FacRangeNative n := by
  apply Decidable.byContradiction
  intro bad
  apply L.evenTotal n
  intro z h
  exact bad ((doubleEvenRead n z h).symm.trans (L.evenPow n z _ _ h ((Peanlib.Compare.nPowerIff L.powTotal 2 n _).mpr rfl) ((Peanlib.Compare.nFactorialIff L.facTotal n _).mpr rfl)))

theorem doubleOddFactorialValue (L : DoubleFactorLaws) (n : Nat) : FacRangeNative (2*n+1)=doubleRangeNative (2*n+1)*doubleRangeNative (2*n) := by
  apply Decidable.byContradiction
  intro bad
  apply L.evenTotal n
  intro e he
  apply L.oddTotal n
  intro o ho
  have eq := L.factOdd n e o _ he ho ((Peanlib.Compare.nFactorialIff L.facTotal (2*n+1) _).mpr rfl)
  exact bad (eq.trans ((congrArg₂ Nat.mul (doubleEvenRead n e he) (doubleOddRead n o ho)).trans (Nat.mul_comm _ _)))

theorem doubleEvenFactorialValue (L : DoubleFactorLaws) (n : Nat) : FacRangeNative (2*n+2)=doubleRangeNative (2*n+2)*doubleRangeNative (2*n+1) := by
  apply Decidable.byContradiction
  intro bad
  apply L.evenTotal (n+1)
  intro e he
  apply L.oddTotal n
  intro o ho
  have eq := L.factEven n e o _ he ho ((Peanlib.Compare.nFactorialIff L.facTotal (2*n+2) _).mpr rfl)
  have re := (doubleEvenRead (n+1) e he).trans (congrArg doubleRangeNative (Nat.mul_succ 2 n))
  exact bad (eq.trans (congrArg₂ Nat.mul re (doubleOddRead n o ho)))

theorem doubleFactorialValue (L : DoubleFactorLaws) (n : Nat) : FacRangeNative (n+1)=doubleRangeNative (n+1)*doubleRangeNative n := by
  apply Decidable.byContradiction
  intro bad
  apply L.parity n
  intro k h
  by_cases hn : n=2*k
  · exact bad (Eq.mpr (congrArg (fun n=>FacRangeNative (n+1)=doubleRangeNative (n+1)*doubleRangeNative n) hn) (doubleOddFactorialValue L k))
  · exact bad (Eq.mpr (congrArg (fun n=>FacRangeNative (n+1)=doubleRangeNative (n+1)*doubleRangeNative n) (h hn)) (doubleEvenFactorialValue L k))

theorem doubleProdPositive (f : Nat→Nat) (h : ∀ i,0<f i) (n : Nat) : 0<rangeProd f n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Eq.mpr (congrArg (Nat.lt 0) (factRangeProdStep f n)) (Nat.mul_pos (h n) ih)

theorem doublePositive (L : DoubleFactorLaws) (n : Nat) : 0<doubleRangeNative n := by
  apply Decidable.byContradiction
  intro bad
  apply L.parity n
  intro k h
  by_cases hn : n=2*k
  · have p := doubleProdPositive (fun i=>2*(i+1)) (fun i=>Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) k
    exact bad (Eq.mpr (congrArg (fun n=>0<doubleRangeNative n) hn) (Eq.mpr (congrArg (Nat.lt 0) (doubleEvenRangeValue L k)) p))
  · have p := doubleProdPositive (fun i=>2*(i+1)+1) (fun _=>Nat.succ_pos _) k
    exact bad (Eq.mpr (congrArg (fun n=>0<doubleRangeNative n) (h hn)) (Eq.mpr (congrArg (Nat.lt 0) (doubleOddRangeValue L k)) p))

theorem doubleLeFactorial (L : DoubleFactorLaws) (n : Nat) : doubleRangeNative n≤FacRangeNative n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    rw [doubleFactorialValue L n]
    exact Eq.mp (congrArg (·≤doubleRangeNative (n+1)*doubleRangeNative n) (Nat.mul_one _)) (Nat.mul_le_mul_left _ (doublePositive L n))
theorem rawDoubleRangeValue (n : Nat) : Nat.doubleFactorial n=doubleRangeNative n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change (n+2)*Nat.doubleFactorial n=(n+2)*doubleRangeNative n
        exact congrArg ((n+2)*·) (ih n (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)))

theorem rawFacRangeValue (n : Nat) : Nat.factorial n=FacRangeNative n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1)*Nat.factorial n=(n+1)*FacRangeNative n
    exact congrArg ((n+1)*·) ih
end Peanlib.ScopeListSum
