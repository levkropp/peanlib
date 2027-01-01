import NormDvdPort
namespace Peanlib.EDSRec
local instance (priority:=10000) parityIntEven : DecidablePred (fun n:Int=>Even n) := cleanIntDec
local instance (priority:=10000) parityNatEven : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec

theorem natEvenSuccC (n:Nat) : Even (n+1) ↔ ¬Even n := by
  constructor
  · intro e h
    have hn:2*(n/2)=n := evenHalfPA n h
    exact notEvenOddPA (n/2) ((congrArg (·+1) hn).symm ▸ e)
  · intro h
    have e:=oddHalfFromPA n h
    refine ⟨n/2+1,?_⟩
    calc
      n+1=(2*(n/2)+1)+1 := congrArg (·+1) e.symm
      _=2*(n/2+1) := rfl
      _=_ := Nat.two_mul _

theorem intEvenSuccC (n:Int):Even (n+1) ↔ ¬Even n := by
  cases n with
  | ofNat n =>
    change Even (Int.ofNat (n+1)) ↔ ¬Even (Int.ofNat n)
    exact ⟨fun h e=>(natEvenSuccC n).mp ((evenOfNatC _).mp h) ((evenOfNatC _).mp e),
      fun h=>(evenOfNatC _).mpr ((natEvenSuccC n).mpr (fun e=>h ((evenOfNatC _).mpr e)))⟩
  | negSucc n =>
    cases n with
    | zero =>
      change Even (Int.ofNat 0) ↔ ¬Even (Int.negSucc 0)
      exact ⟨fun _ h=>(negSuccEvenC 0).mp h ⟨0,rfl⟩,fun _=>⟨0,rfl⟩⟩
    | succ n =>
      change Even (Int.negSucc n) ↔ ¬Even (Int.negSucc (n+1))
      constructor
      · intro h e
        exact (negSuccEvenC (n+1)).mp e ((natEvenSuccC n).mpr ((negSuccEvenC n).mp h))
      · intro h
        apply (negSuccEvenC n).mpr
        intro en
        apply h
        exact (negSuccEvenC (n+1)).mpr (fun es=>(natEvenSuccC n).mp es en)
private theorem intAddTwoC (n:Int):(n+1)+1=n+2 := by
  cases n with
  | ofNat n=>rfl
  | negSucc n=>cases n with | zero=>rfl | succ n=>cases n <;> rfl
private theorem intSubAddOneC (n:Int):(n-1)+1=n := by
  cases n with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ n=>rw [show Int.ofNat (n+1)-1=Int.ofNat n from ofNatSubC n 1];rfl
  | negSucc n=>rfl
private theorem intSubAddTwoC (n:Int):(n-2)+2=n := by
  cases n with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ n=>
      cases n with
      | zero=>rfl
      | succ n=>rw [show Int.ofNat (n+1+1)-2=Int.ofNat n from ofNatSubC n 2];rfl
  | negSucc n=>rfl

theorem intEvenAddTwoC (n:Int):Even (n+2) ↔ Even n := by
  constructor
  · intro e
    apply Decidable.byContradiction
    intro hn
    exact (intEvenSuccC (n+1)).mp ((intAddTwoC n).symm ▸ e) ((intEvenSuccC n).mpr hn)
  · intro e
    exact (intAddTwoC n) ▸ (intEvenSuccC (n+1)).mpr (fun h=>(intEvenSuccC n).mp h e)

theorem intEvenSubOneC (n:Int):Even (n-1) ↔ ¬Even n := by
  constructor
  · intro h e
    exact (intEvenSuccC (n-1)).mp ((intSubAddOneC n).symm ▸ e) h
  · intro h
    apply Decidable.byContradiction
    intro hn
    exact h ((intSubAddOneC n) ▸ (intEvenSuccC (n-1)).mpr hn)
theorem intEvenSubTwoC (n:Int):Even (n-2) ↔ Even n :=
  ⟨fun h=>(intSubAddTwoC n) ▸ (intEvenAddTwoC (n-2)).mpr h,
   fun h=>(intEvenAddTwoC (n-2)).mp ((intSubAddTwoC n).symm ▸ h)⟩
variable {R:Type u} [CommRing R]
private theorem mrc (a b c:R):(a*b)*c=(a*c)*b :=
  (mul_assoc a b c).trans ((congrArg (fun z:R=>a*z) (mul_comm b c)).trans (mul_assoc a c b).symm)
private theorem sqMul (a b:R):(a*b)^2=a^2*b^2 := by
  rw [pow_succ,pow_one,pow_succ,pow_one,pow_succ,pow_one]
  calc
    (a*b)*(a*b)=a*(b*(a*b)) := mul_assoc _ _ _
    _=a*((b*a)*b) := congrArg (fun z:R=>a*z) (mul_assoc b a b).symm
    _=a*((a*b)*b) := congrArg (fun z:R=>a*(z*b)) (mul_comm b a)
    _=a*(a*(b*b)) := congrArg (fun z:R=>a*z) (mul_assoc a b b)
    _=(a*a)*(b*b) := (mul_assoc a a (b*b)).symm
private theorem moveTwo (a c b:R):a*c*b*b=(a*b^2)*c := by
  rw [pow_succ,pow_one]
  calc
    a*c*b*b=(a*c)*(b*b) := mul_assoc _ _ _
    _=(a*(b*b))*c := mrc _ _ _
private theorem rightTwo (a c b:R):a*c*b*b=a*(c*b^2) := by
  rw [pow_succ,pow_one]
  exact (mul_assoc (a*c) b b).trans (mul_assoc a c (b*b))

theorem exactComplMulB (b c d:R)(k:Int) :
    complTwoCF b c d k*b =
      normCF b c d (k-1)^2*normCF b c d (k+2) -
        normCF b c d (k-2)*normCF b c d (k+1)^2 := by
  unfold complTwoCF normCF
  by_cases h:Even k
  · have h1:¬Even (k-1):=fun e=>(intEvenSubOneC k).mp e h
    have h2:Even (k+2):=(intEvenAddTwoC k).mpr h
    have h3:Even (k-2):=(intEvenSubTwoC k).mpr h
    have h4:¬Even (k+1):=fun e=>(intEvenSuccC k).mp e h
    repeat first | rw [if_pos h] | rw [if_neg h1] | rw [if_pos h2] | rw [if_pos h3] | rw [if_neg h4]
    repeat rw [mul_one]
    rw [sub_mul,mul_assoc,mrc _ _ b]
  · have h1:Even (k-1):=(intEvenSubOneC k).mpr h
    have h2:¬Even (k+2):=fun e=>h ((intEvenAddTwoC k).mp e)
    have h3:¬Even (k-2):=fun e=>h ((intEvenSubTwoC k).mp e)
    have h4:Even (k+1):=(intEvenSuccC k).mpr h
    repeat first | rw [if_neg h] | rw [if_pos h1] | rw [if_neg h2] | rw [if_neg h3] | rw [if_pos h4]
    repeat rw [mul_one]
    rw [sub_mul,sub_mul,sqMul,sqMul]
    exact congrArg₂ (·-·) (moveTwo _ _ _) (rightTwo _ _ _)

private theorem mulCenterC (m a c:R):m*(a*c)=(a*m)*c :=
 (mul_assoc m a c).symm.trans (congrArg (fun z:R=>z*c) (mul_comm m a))

theorem exactNormEven (b c d:R)(k:Int):
    normCF b c d (2*k)*b =
      normCF b c d (k-1)^2*normCF b c d k*normCF b c d (k+2) -
        normCF b c d (k-2)*normCF b c d k*normCF b c d (k+1)^2 := by
  rw [←exactNormMulCompl,mul_assoc,exactComplMulB,mul_sub]
  exact congrArg₂ (·-·) (mulCenterC _ _ _) (mulCenterC _ _ _)

private theorem powMulC (a b:R)(n:Nat):(a*b)^n=a^n*b^n := by
  induction n with
  | zero=>rw [pow_zero,pow_zero,pow_zero,mul_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,ih]
    calc
      (a^n*b^n)*(a*b)=((a^n*b^n)*a)*b := (mul_assoc _ _ _).symm
      _=((a^n*a)*b^n)*b := congrArg (fun z:R=>z*b) (mrc _ _ _)
      _=(a^n*a)*(b^n*b) := mul_assoc _ _ _
private theorem cubeFactor (a c b:R):(a*b)*(c*b)^3=(a*c^3)*b^4 := by
  rw [powMulC,pow_succ b 3]
  calc
    (a*b)*(c^3*b^3)=((a*b)*c^3)*b^3 := (mul_assoc _ _ _).symm
    _=((a*c^3)*b)*b^3 := congrArg (fun z:R=>z*b^3) (mrc _ _ _)
    _=(a*c^3)*(b*b^3) := mul_assoc _ _ _
    _=(a*c^3)*(b^3*b) := congrArg (fun z:R=>(a*c^3)*z) (mul_comm _ _)
private theorem intDoubleD (a:Int):2*a=a+a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.two_mul n)
  | negSucc n =>
    change -(Int.ofNat (2*(n+1))) = Int.negSucc (n+n+1)
    rw [Nat.two_mul,Nat.add_succ,Nat.succ_add]
    rfl

theorem exactNormOdd (b c d:R)(k:Int) :
    normCF b c d (2*k+1) =
      normCF b c d (k+2)*normCF b c d k^3 -
        normCF b c d (k-1)*normCF b c d (k+1)^3 := by
  unfold normCF
  have hodd:¬Even (2*k+1):=fun h=>(intEvenSuccC (2*k)).mp h ⟨k,intDoubleD k⟩
  rw [if_neg hodd,mul_one,exactPreOddSigned]
  by_cases h:Even k
  · have h1:¬Even (k-1):=fun e=>(intEvenSubOneC k).mp e h
    have h2:Even (k+2):=(intEvenAddTwoC k).mpr h
    have h4:¬Even (k+1):=fun e=>(intEvenSuccC k).mp e h
    repeat first | rw [if_pos h] | rw [if_neg h1] | rw [if_pos h2] | rw [if_neg h4]
    repeat rw [mul_one]
    rw [cubeFactor]
  · have h1:Even (k-1):=(intEvenSubOneC k).mpr h
    have h2:¬Even (k+2):=fun e=>h ((intEvenAddTwoC k).mp e)
    have h4:Even (k+1):=(intEvenSuccC k).mpr h
    repeat first | rw [if_neg h] | rw [if_pos h1] | rw [if_neg h2] | rw [if_pos h4]
    repeat rw [mul_one]
    rw [cubeFactor]
#print axioms exactComplMulB
#print axioms exactNormEven
#print axioms exactNormOdd
#print axioms natEvenSuccC
#print axioms intEvenSuccC
#print axioms intEvenAddTwoC
#print axioms intEvenSubOneC
#print axioms intEvenSubTwoC
end Peanlib.EDSRec
