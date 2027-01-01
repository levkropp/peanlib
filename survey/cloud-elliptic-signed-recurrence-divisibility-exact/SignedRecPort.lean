import MapNormPort
namespace Peanlib.EDSRec
open Peanlib.Compare
variable {R:Type u} [inst:CommRing R]
abbrev rnegC (a:R):R := @Neg.neg R ((Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=inst))).toNeg) a
theorem negAddC (a:R):rnegC a+a=0 := @AddGroup.neg_add_cancel R (AddGroupWithOne.toAddGroup (self:=Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=inst)))) a
theorem eqNegC {x y:R} (h:x+y=0) : x=rnegC y := by
  calc
    x = x+0 := (add_zero x).symm
    _ = x+(y+rnegC y) := congrArg (fun z:R=>x+z) ((add_comm y (rnegC y)).trans (negAddC y)).symm
    _ = (x+y)+rnegC y := (add_assoc x y (rnegC y)).symm
    _ = 0+rnegC y := congrArg (fun z:R=>z+rnegC y) h
    _ = _ := zero_add _
theorem negNegC (x:R):rnegC (rnegC x)=x := (eqNegC ((add_comm x (rnegC x)).trans (negAddC x))).symm
theorem negZeroC : rnegC (0:R)=0 := eqNegC (add_zero 0) |>.symm
theorem mulNegC (x y:R):x*rnegC y=rnegC (x*y) :=
  eqNegC (((mul_add x (rnegC y) y).symm.trans (congrArg (fun z:R=>x*z) (negAddC y))).trans (mul_zero x))
theorem negMulC (x y:R):rnegC x*y=rnegC (x*y) :=
  (mul_comm _ _).trans ((mulNegC y x).trans (congrArg rnegC (mul_comm _ _)))
theorem negMulNegC (x y:R):rnegC x*rnegC y=x*y :=
  (mulNegC (rnegC x) y).trans ((congrArg rnegC (negMulC x y)).trans (negNegC _))
theorem subZeroC (x:R):x-0=x := add_right_cancel ((sub_add_cancel x 0).trans (add_zero x).symm)
theorem zeroSubC (x:R):0-x=rnegC x := add_right_cancel ((sub_add_cancel 0 x).trans (negAddC x).symm)
theorem negSubC (a b:R):rnegC (a-b)=b-a := by
  apply (eqNegC (x:=b-a) (y:=a-b) ?_).symm
  calc
    (b-a)+(a-b) = (b-a)+(a+ rnegC b) := congrArg (fun z:R=>(b-a)+z) (sub_eq_add_neg a b)
    _ = ((b-a)+a)+rnegC b := (add_assoc _ _ _).symm
    _ = b+rnegC b := congrArg (fun z:R=>z+rnegC b) (sub_add_cancel b a)
    _ = _ := (add_comm b _).trans (negAddC b)
private theorem castZC : (IntCast.intCast (Int.ofNat 0):R)=0 := (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero
private theorem castMC : (IntCast.intCast (Int.negSucc 0):R)=rnegC (1:R) :=
  (AddGroupWithOne.intCast_negSucc 0).trans (congrArg rnegC Nat.cast_one)
theorem preZeroC (b c d:R):preNormCF b c d 0=0 := (fixStep b c d 0).trans rfl
theorem preOneC (b c d:R):preNormCF b c d 1=1 := (fixStep b c d 1).trans rfl
theorem preTwoC (b c d:R):preNormCF b c d 2=1 := (fixStep b c d 2).trans rfl
theorem preThreeC (b c d:R):preNormCF b c d 3=c := (fixStep b c d 3).trans rfl
theorem preFourC (b c d:R):preNormCF b c d 4=d := (fixStep b c d 4).trans rfl

theorem prePosC (b c d:R)(n:Nat):preNormIntCF b c d (Int.ofNat n)=preNormCF b c d n := by
  cases n with
  | zero =>
    change (IntCast.intCast (Int.ofNat 0):R)*preNormCF b c d 0=preNormCF b c d 0
    rw [castZC,preZeroC,zero_mul]
  | succ n =>
    change ((1:Int):R)*preNormCF b c d n.succ=preNormCF b c d n.succ
    rw [Int.cast_one,one_mul]

theorem preNegSuccC (b c d:R)(n:Nat):preNormIntCF b c d (Int.negSucc n)=rnegC (preNormCF b c d (n+1)) := by
  change (IntCast.intCast (Int.negSucc 0):R)*preNormCF b c d (n+1)=rnegC (preNormCF b c d (n+1))
  rw [castMC,negMulC,one_mul]

theorem preNegC (b c d:R)(z:Int):preNormIntCF b c d (Int.neg z)=rnegC (preNormIntCF b c d z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => change preNormIntCF b c d (Int.ofNat 0)=rnegC (preNormIntCF b c d (Int.ofNat 0));rw [prePosC,preZeroC,negZeroC]
    | succ n => change preNormIntCF b c d (Int.negSucc n)=rnegC (preNormIntCF b c d (Int.ofNat n.succ));rw [preNegSuccC,prePosC]
  | negSucc n =>
    change preNormIntCF b c d (Int.ofNat n.succ)=rnegC (preNormIntCF b c d (Int.negSucc n))
    rw [prePosC,preNegSuccC,negNegC]

private theorem sqC (a:R):a^2=a*a := by rw [pow_succ,pow_one]
private theorem negSqC (a:R):(rnegC a)^2=a^2 := by rw [sqC,sqC,negMulNegC]

theorem ofNatSubC (n k:Nat):Int.ofNat (n+k)-Int.ofNat k=Int.ofNat n := by
  cases k with
  | zero => rfl
  | succ k =>
    change Int.subNatNat (n+(k+1)) (k+1) = Int.ofNat n
    have h0:(k+1)-(n+(k+1))=0 := subZero (Nat.le_add_left _ _)
    have h1:n+(k+1)-(k+1)=n := (readSub (Nat.add_comm (k+1) n)).symm
    unfold Int.subNatNat
    rw [h0,h1]
#print axioms ofNatSubC
theorem preEvenPosC (b c d:R)(m:Nat) :
    preNormIntCF b c d (2*(Int.ofNat m)) =
    preNormIntCF b c d (Int.ofNat m-1)^2*preNormIntCF b c d (Int.ofNat m)*preNormIntCF b c d (Int.ofNat m+2) -
      preNormIntCF b c d (Int.ofNat m-2)*preNormIntCF b c d (Int.ofNat m)*preNormIntCF b c d (Int.ofNat m+1)^2 := by
  rcases m with _|_|_|m
  · change preNormIntCF b c d (Int.ofNat 0) =
      preNormIntCF b c d (Int.negSucc 0)^2*preNormIntCF b c d (Int.ofNat 0)*preNormIntCF b c d (Int.ofNat 2) -
        preNormIntCF b c d (Int.negSucc 1)*preNormIntCF b c d (Int.ofNat 0)*preNormIntCF b c d (Int.ofNat 1)^2
    repeat rw [prePosC,preZeroC]
    repeat rw [mul_zero,zero_mul]
    rw [sub_self]
  · change preNormIntCF b c d (Int.ofNat 2) =
      preNormIntCF b c d (Int.ofNat 0)^2*preNormIntCF b c d (Int.ofNat 1)*preNormIntCF b c d (Int.ofNat 3) -
        preNormIntCF b c d (Int.negSucc 0)*preNormIntCF b c d (Int.ofNat 1)*preNormIntCF b c d (Int.ofNat 2)^2
    repeat rw [prePosC]
    repeat first | rw [preNegSuccC] | rw [preZeroC] | rw [preOneC] | rw [preTwoC] | rw [preThreeC]
    rw [sqC,sqC,zero_mul,zero_mul,zero_mul,mul_one,one_mul,mul_one,zeroSubC,negNegC]
  · change preNormIntCF b c d (Int.ofNat 4) =
      preNormIntCF b c d (Int.ofNat 1)^2*preNormIntCF b c d (Int.ofNat 2)*preNormIntCF b c d (Int.ofNat 4) -
        preNormIntCF b c d (Int.ofNat 0)*preNormIntCF b c d (Int.ofNat 2)*preNormIntCF b c d (Int.ofNat 3)^2
    repeat rw [prePosC]
    repeat rw [preZeroC,preOneC,preTwoC,preThreeC,preFourC]
    rw [sqC,one_mul,one_mul,one_mul,zero_mul,zero_mul,subZeroC]
  · rw [show Int.ofNat (m+1+1+1)-1=Int.ofNat (m+2) from ofNatSubC (m+2) 1,
        show Int.ofNat (m+1+1+1)-2=Int.ofNat (m+1) from ofNatSubC (m+1) 2]
    change preNormIntCF b c d (Int.ofNat (2*(m+3))) =
      preNormIntCF b c d (Int.ofNat (m+2))^2*preNormIntCF b c d (Int.ofNat (m+3))*preNormIntCF b c d (Int.ofNat (m+5)) -
        preNormIntCF b c d (Int.ofNat (m+1))*preNormIntCF b c d (Int.ofNat (m+3))*preNormIntCF b c d (Int.ofNat (m+4))^2
    repeat rw [prePosC]
    exact exactEven b c d m
private theorem signedSwapC (a b m c d:R) :
    rnegC (a^2*m*c-d*m*b^2) =
      (rnegC b)^2*rnegC m*rnegC d-rnegC c*rnegC m*(rnegC a)^2 := by
  rw [negSubC,negSqC,negSqC,mul_assoc (b^2) (rnegC m) (rnegC d),negMulNegC,negMulNegC]
  exact congrArg₂ (·-·)
    ((mul_comm (d*m) (b^2)).trans (congrArg (fun z:R=>b^2*z) (mul_comm d m)))
    ((mul_assoc (a^2) m c).trans ((mul_comm (a^2) (m*c)).trans (congrArg (fun z:R=>z*a^2) (mul_comm m c))))

theorem exactPreEvenSigned (b c d:R)(m:Int) :
  preNormIntCF b c d (2*m) =
    preNormIntCF b c d (m-1)^2 * preNormIntCF b c d m * preNormIntCF b c d (m+2) -
      preNormIntCF b c d (m-2) * preNormIntCF b c d m * preNormIntCF b c d (m+1)^2 := by
  cases m with
  | ofNat m => exact preEvenPosC b c d m
  | negSucc m =>
    rcases m with _|_|m
    · change preNormIntCF b c d (Int.negSucc 1) =
      preNormIntCF b c d (Int.negSucc 1)^2*preNormIntCF b c d (Int.negSucc 0)*preNormIntCF b c d (Int.ofNat 1) -
        preNormIntCF b c d (Int.negSucc 2)*preNormIntCF b c d (Int.negSucc 0)*preNormIntCF b c d (Int.ofNat 0)^2
      repeat rw [prePosC]
      repeat first | rw [preNegSuccC] | rw [preZeroC] | rw [preOneC] | rw [preTwoC] | rw [preThreeC]
      rw [negSqC,sqC,sqC,one_mul,mul_one,zero_mul,mul_zero,subZeroC]
      exact (one_mul _).symm
    · change preNormIntCF b c d (Int.negSucc 3) =
      preNormIntCF b c d (Int.negSucc 2)^2*preNormIntCF b c d (Int.negSucc 1)*preNormIntCF b c d (Int.ofNat 0) -
        preNormIntCF b c d (Int.negSucc 3)*preNormIntCF b c d (Int.negSucc 1)*preNormIntCF b c d (Int.negSucc 0)^2
      repeat rw [prePosC]
      repeat first | rw [preNegSuccC] | rw [preZeroC] | rw [preOneC] | rw [preTwoC] | rw [preThreeC] | rw [preFourC]
      rw [mul_zero,negSqC,sqC,negMulNegC,mul_one,mul_one,zeroSubC]
      exact congrArg rnegC (mul_one d).symm
    · change preNormIntCF b c d (Int.negSucc (2*(m+2)+1)) =
      preNormIntCF b c d (Int.negSucc (m+3))^2*preNormIntCF b c d (Int.negSucc (m+2))*preNormIntCF b c d (Int.negSucc m) -
        preNormIntCF b c d (Int.negSucc (m+4))*preNormIntCF b c d (Int.negSucc (m+2))*preNormIntCF b c d (Int.negSucc (m+1))^2
      repeat rw [preNegSuccC]
      change rnegC (preNormCF b c d (2*(m+3))) =
        (rnegC (preNormCF b c d (m+4)))^2*rnegC (preNormCF b c d (m+3))*rnegC (preNormCF b c d (m+1)) -
         rnegC (preNormCF b c d (m+5))*rnegC (preNormCF b c d (m+3))*(rnegC (preNormCF b c d (m+2)))^2
      rw [exactEven]
      exact signedSwapC _ _ _ _ _
private theorem cubeC (x:R):x^3=x*x*x := by rw [pow_succ,sqC]
private theorem negCubeC (x:R):(rnegC x)^3=rnegC (x^3) := by
  rw [cubeC,cubeC,negMulNegC,mulNegC]

theorem evenOfNatC (m:Nat): Even (Int.ofNat m) ↔ Even m := by
  constructor
  · intro h
    have e:(Int.ofNat m)%2=0 := (evenIntMod _).mpr h
    exact (evenModClean m).mp (Int.ofNat.inj e)
  · intro h
    exact (evenIntMod _).mp (congrArg Int.ofNat ((evenModClean m).mpr h))

local instance (priority:=10000) signedEvenInst : DecidablePred (fun n:Int=>Even n) := cleanIntDec
local instance (priority:=10000) signedNatEvenInst : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec

theorem preOddPosC (b c d:R)(m:Nat) :
    preNormIntCF b c d (2*(Int.ofNat m)+1) =
      preNormIntCF b c d (Int.ofNat m+2)*preNormIntCF b c d (Int.ofNat m)^3*(if Even (Int.ofNat m) then b else 1) -
       preNormIntCF b c d (Int.ofNat m-1)*preNormIntCF b c d (Int.ofNat m+1)^3*(if Even (Int.ofNat m) then 1 else b) := by
  rcases m with _|_|m
  · change preNormIntCF b c d (Int.ofNat 1) =
      preNormIntCF b c d (Int.ofNat 2)*preNormIntCF b c d (Int.ofNat 0)^3*(if Even (Int.ofNat 0) then b else 1) -
      preNormIntCF b c d (Int.negSucc 0)*preNormIntCF b c d (Int.ofNat 1)^3*(if Even (Int.ofNat 0) then 1 else b)
    have e:Even (Int.ofNat 0):=⟨0,rfl⟩
    repeat rw [if_pos e]
    repeat rw [prePosC]
    repeat first | rw [preNegSuccC] | rw [preZeroC] | rw [preOneC] | rw [preTwoC]
    repeat rw [cubeC]
    repeat first | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
    rw [zeroSubC,negNegC]
  · change preNormIntCF b c d (Int.ofNat 3) =
      preNormIntCF b c d (Int.ofNat 3)*preNormIntCF b c d (Int.ofNat 1)^3*(if Even (Int.ofNat 1) then b else 1) -
      preNormIntCF b c d (Int.ofNat 0)*preNormIntCF b c d (Int.ofNat 2)^3*(if Even (Int.ofNat 1) then 1 else b)
    have e:¬Even (Int.ofNat 1):=fun h=>notEvenOddPA 0 ((evenOfNatC 1).mp h)
    repeat rw [if_neg e]
    repeat rw [prePosC]
    repeat first | rw [preZeroC] | rw [preOneC] | rw [preTwoC] | rw [preThreeC]
    repeat rw [cubeC]
    repeat first | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
    rw [subZeroC]
  · rw [show Int.ofNat (m+1+1)-1=Int.ofNat (m+1) from ofNatSubC (m+1) 1]
    change preNormIntCF b c d (Int.ofNat (2*(m+2)+1)) =
      preNormIntCF b c d (Int.ofNat (m+4))*preNormIntCF b c d (Int.ofNat (m+2))^3*(if Even (Int.ofNat (m+2)) then b else 1) -
      preNormIntCF b c d (Int.ofNat (m+1))*preNormIntCF b c d (Int.ofNat (m+3))^3*(if Even (Int.ofNat (m+2)) then 1 else b)
    repeat rw [prePosC]
    have shift : Even (m+2) ↔ Even m := by
      constructor
      · intro e
        obtain ⟨r,hr⟩:=e
        cases r with
        | zero=>exact False.elim (Nat.noConfusion hr)
        | succ r=>
          have he : (r+1)+(r+1)=(r+r)+2 := by rw [Nat.add_succ,Nat.succ_add]
          exact ⟨r,Nat.succ.inj (Nat.succ.inj (hr.trans he))⟩
      · rintro ⟨r,hr⟩
        have he : (r+1)+(r+1)=(r+r)+2 := by rw [Nat.add_succ,Nat.succ_add]
        exact ⟨r+1,(congrArg (·+2) hr).trans he.symm⟩
    by_cases e : Even m
    · have e':Even (Int.ofNat (m+2)):=(evenOfNatC (m+2)).mpr (shift.mpr e)
      repeat rw [if_pos e']
      have h:=exactOdd b c d m
      repeat rw [if_pos e] at h
      exact h
    · have e':¬Even (Int.ofNat (m+2)):=fun h=>e (shift.mp ((evenOfNatC (m+2)).mp h))
      repeat rw [if_neg e']
      have h:=exactOdd b c d m
      repeat rw [if_neg e] at h
      exact h
theorem negSuccEvenC (m:Nat) : Even (Int.negSucc m) ↔ ¬Even m := by
  constructor
  · intro h h'
    have hz:m%2=0 := (evenModClean m).mpr h'
    have e:= (evenIntMod (Int.negSucc m)).mpr h
    change Int.subNatNat 2 (Nat.succ (m%2))=0 at e
    rw [hz] at e
    exact Nat.noConfusion (Int.ofNat.inj e)
  · intro h
    have hm:m%2=1 := by
      have hlt:m%2<2 := Nat.mod_lt m (by decide)
      cases e:m%2 with
      | zero=>exact False.elim (h ((evenModClean m).mp e))
      | succ r=>
        have e':r+1<2 := by rw [←e];exact hlt
        have h0:r=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ e'))
        rw [h0]
    apply (evenIntMod _).mp
    change Int.subNatNat 2 (Nat.succ (m%2))=0
    rw [hm]
    rfl

private theorem negSuccPlusTwo (m:Nat):Int.negSucc (m+1)+2=Int.neg (Int.ofNat m) := by
  cases m <;> rfl

theorem exactPreOddSigned (b c d:R)(m:Int) :
  preNormIntCF b c d (2*m+1) =
    preNormIntCF b c d (m+2)*preNormIntCF b c d m^3*(if Even m then b else 1) -
      preNormIntCF b c d (m-1)*preNormIntCF b c d (m+1)^3*(if Even m then 1 else b) := by
  cases m with
  | ofNat m => exact preOddPosC b c d m
  | negSucc m =>
    cases m with
    | zero =>
      change preNormIntCF b c d (Int.negSucc 0) =
        preNormIntCF b c d (Int.ofNat 1)*preNormIntCF b c d (Int.negSucc 0)^3*(if Even (Int.negSucc 0) then b else 1) -
        preNormIntCF b c d (Int.negSucc 1)*preNormIntCF b c d (Int.ofNat 0)^3*(if Even (Int.negSucc 0) then 1 else b)
      have e:¬Even (Int.negSucc 0) := fun h=>(negSuccEvenC 0).mp h ⟨0,rfl⟩
      repeat rw [if_neg e]
      repeat rw [prePosC]
      repeat first | rw [preNegSuccC] | rw [preZeroC] | rw [preOneC] | rw [preTwoC]
      rw [negCubeC]
      repeat rw [cubeC]
      repeat first | rw [zero_mul] | rw [mul_zero] | rw [one_mul] | rw [mul_one] | rw [subZeroC]
    | succ m =>
      rw [show Int.negSucc (m+1)+2=Int.neg (Int.ofNat m) from negSuccPlusTwo m]
      change preNormIntCF b c d (Int.neg (Int.ofNat (2*(m+1)+1))) =
        preNormIntCF b c d (Int.neg (Int.ofNat m))*preNormIntCF b c d (Int.neg (Int.ofNat (m+2)))^3*(if Even (Int.negSucc (m+1)) then b else 1) -
        preNormIntCF b c d (Int.neg (Int.ofNat (m+3)))*preNormIntCF b c d (Int.neg (Int.ofNat (m+1)))^3*(if Even (Int.negSucc (m+1)) then 1 else b)
      repeat rw [preNegC]
      repeat rw [prePosC]
      have hp:=preOddPosC b c d (m+1)
      rw [show Int.ofNat (m+1)-1=Int.ofNat m from ofNatSubC m 1] at hp
      change preNormIntCF b c d (Int.ofNat (2*(m+1)+1)) =
        preNormIntCF b c d (Int.ofNat (m+3))*preNormIntCF b c d (Int.ofNat (m+1))^3*(if Even (Int.ofNat (m+1)) then b else 1) -
        preNormIntCF b c d (Int.ofNat m)*preNormIntCF b c d (Int.ofNat (m+2))^3*(if Even (Int.ofNat (m+1)) then 1 else b) at hp
      repeat rw [prePosC] at hp
      by_cases he:Even (m+1)
      · have ep:Even (Int.ofNat (m+1)):=(evenOfNatC _).mpr he
        have en:¬Even (Int.negSucc (m+1)):=fun h=>(negSuccEvenC _).mp h he
        repeat rw [if_pos ep] at hp
        repeat rw [if_neg en]
        rw [hp,negSubC,negCubeC,negCubeC,negMulNegC,negMulNegC]
      · have ep:¬Even (Int.ofNat (m+1)):=fun h=>he ((evenOfNatC _).mp h)
        have en:Even (Int.negSucc (m+1)):=(negSuccEvenC _).mpr he
        repeat rw [if_neg ep] at hp
        repeat rw [if_pos en]
        rw [hp,negSubC,negCubeC,negCubeC,negMulNegC,negMulNegC]
#print axioms negSuccEvenC
#print axioms exactPreOddSigned
#print axioms evenOfNatC
#print axioms preOddPosC
#print axioms signedSwapC
#print axioms exactPreEvenSigned
#print axioms preEvenPosC
#print axioms negZeroC
#print axioms negSubC
#print axioms prePosC
#print axioms preNegSuccC
#print axioms preNegC
end Peanlib.EDSRec
