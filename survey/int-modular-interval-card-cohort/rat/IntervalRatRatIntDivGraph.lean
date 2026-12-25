import IntervalRatRatIntCongrBridge
set_option linter.deprecated false

namespace Peanlib.IntervalRatSignedDiv
open Peanlib.IntervalRatSignedEncoding Peanlib.IntervalRatSignedCongr Peanlib.IntervalRatCompare

theorem encodeNegNat (q:Nat) : encode (-(q:Int))=rawNeg (natCode q) := by
  cases q <;> rfl

private theorem cancelNat {a b:Nat} (c:Nat) : a+c=b+c → a=b := by
  induction c with
  | zero => exact id
  | succ c ih => intro h; exact ih (Nat.succ.inj h)

theorem addZeroCF (x:Int) : x+0=x := by
  cases x with
  | ofNat a => rfl
  | negSucc a => exact Peanis.Analysis.IntervalRatDifference.neg a

theorem intAddCancelLeft {a b c:Int} (h: a+b=a+c) : b=c := by
  let A:=encode a; let B:=encode b; let C:=encode c
  have H: Eqv (rawAdd A B) (rawAdd A C) :=
    (eqv_iff _ _).mpr ((add_correct _ _ (decode_encode _) (decode_encode _)).trans (h.trans (add_correct _ _ (decode_encode _) (decode_encode _)).symm))
  change (A.pos+B.pos)+(A.neg+C.neg)=(A.neg+B.neg)+(A.pos+C.pos) at H
  have K: Eqv B C := by
    change B.pos+C.neg=B.neg+C.pos
    apply cancelNat (A.pos+A.neg)
    calc
      _ = (A.pos+B.pos)+(A.neg+C.neg) := by
        rw [Nat.add_add_add_comm, Nat.add_comm B.pos A.pos, Nat.add_comm C.neg A.neg]
      _ = (A.neg+B.neg)+(A.pos+C.pos) := H
      _ = _ := by
        rw [Nat.add_add_add_comm, Nat.add_comm (A.neg+A.pos), Nat.add_comm A.neg A.pos]
  exact (decode_encode b).symm.trans (((eqv_iff _ _).mp K).trans (decode_encode c))

private theorem natMulCancel {m a b:Nat} (hm:0<m) (h:m*a=m*b) : a=b :=
  (splitUnique hm hm h).1

theorem mulCancelNatCode {m:Nat} (hm:0<m) (a b:Code)
    (h:Eqv (rawMul (natCode m) a) (rawMul (natCode m) b)) : Eqv a b := by
  change (m*a.pos+0*a.neg)+(0*b.pos+m*b.neg)=(0*a.pos+m*a.neg)+(m*b.pos+0*b.neg) at h
  rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero,←Nat.mul_add,←Nat.mul_add] at h
  exact natMulCancel hm h

theorem mulCancelNegNatCode {m:Nat} (hm:0<m) (a b:Code)
    (h:Eqv (rawMul (rawNeg (natCode m)) a) (rawMul (rawNeg (natCode m)) b)) : Eqv a b := by
  change (0*a.pos+m*a.neg)+(m*b.pos+0*b.neg)=(m*a.pos+0*a.neg)+(0*b.pos+m*b.neg) at h
  rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,←Nat.mul_add,←Nat.mul_add] at h
  exact (natMulCancel hm h).symm

theorem intMulCancelLeft {m a b:Int} (hm:m≠0) (h:m*a=m*b) : a=b := by
  let A:=encode a; let B:=encode b
  have H: Eqv (rawMul (encode m) A) (rawMul (encode m) B) :=
    (eqv_iff _ _).mpr ((mul_correct _ _ (decode_encode _) (decode_encode _)).trans (h.trans (mul_correct _ _ (decode_encode _) (decode_encode _)).symm))
  have K : Eqv A B := by
    cases m with
    | ofNat m =>
      cases m with
      | zero => exact False.elim (hm rfl)
      | succ m => exact mulCancelNatCode (Nat.succ_pos _) _ _ H
    | negSucc m => exact mulCancelNegNatCode (Nat.succ_pos _) _ _ H
  exact (decode_encode a).symm.trans (((eqv_iff _ _).mp K).trans (decode_encode b))

theorem negativeSplitNat (a m:Nat) (hm:0<m) :
    m*(a/m+1) = (a+1)+(m-(a%m+1)) := by
  let r:=m-(a%m+1)
  have hr : (a%m+1)+r=m := addSub (Nat.mod_lt a hm)
  have hq:=splitNat hm a
  rw [Nat.mul_add,Nat.mul_one]
  calc
    _ = (m*(a/m)+a%m)+(1+r) := by
      exact (congrArg (fun z => m*(a/m)+z) (hr.symm.trans (Nat.add_assoc _ _ _))).trans (Nat.add_assoc _ _ _).symm
    _ = a+(1+r) := congrArg (fun x => x+(1+r)) hq
    _ = _ := (Nat.add_assoc a 1 r).symm

theorem negRemAsNat (a m:Nat) (hm:0<m) :
  Int.subNatNat m (a%m+1)=Int.ofNat (m-(a%m+1)) :=
  Int.subNatNat_of_sub_eq_zero (subZero (Nat.mod_lt a hm))

theorem remDecomposition (x n:Int) :
    Eqv (encode x) (rawAdd (encode (x%n)) (rawMul (encode n) (encode (x/n)))) := by
  cases x with
  | ofNat a =>
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        change Eqv (natCode a) (rawAdd (natCode (a%0)) (rawMul (natCode 0) (natCode (a/0))))
        rw [modZero,byZero]
        change a+0=0+(a+(0*0+0*0))
        rw [Nat.add_zero,Nat.zero_add]
      | succ m =>
        let d:=m+1
        change Eqv (natCode a) (rawAdd (natCode (a%d)) (rawMul (natCode d) (natCode (a/d))))
        change a+(0+(0*(a/d)+d*0))=0+((a%d)+(d*(a/d)+0*0))
        rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.add_comm (a%d)]
        exact (splitNat (Nat.succ_pos m) a).symm
    | negSucc m =>
      let d:=m+1
      change Eqv (natCode a) (rawAdd (natCode (a%d)) (rawMul (rawNeg (natCode d)) (encode (-((a/d:Nat):Int)))))
      rw [encodeNegNat]
      change a+(0+(d*0+0*(a/d)))=0+((a%d)+(0*0+d*(a/d)))
      rw [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.add_comm (a%d)]
      exact (splitNat (Nat.succ_pos m) a).symm
  | negSucc a =>
    cases n with
    | ofNat m =>
      cases m with
      | zero =>
        change Eqv (rawNeg (natCode (a+1))) (rawAdd (encode (Int.subNatNat 0 (a%0+1))) (rawMul (natCode 0) (natCode 0)))
        have h : Int.subNatNat 0 (a+1)=Int.negSucc a := Peanis.Analysis.IntervalRatDifference.neg a
        rw [modZero,h]
        change 0+((a+1)+(0*0+0*0))=(a+1)+(0+(0*0+0*0))
        rw [Nat.zero_add,Nat.add_zero]
      | succ m =>
        let d:=m+1
        change Eqv (rawNeg (natCode (a+1))) (rawAdd (encode (Int.subNatNat d (a%d+1))) (rawMul (natCode d) (rawNeg (natCode (a/d+1)))))
        rw [negRemAsNat _ _ (Nat.succ_pos m)]
        change 0+(0+(0*0+d*(a/d+1)))=(a+1)+((d-(a%d+1))+(d*0+0*(a/d+1)))
        rw [Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
        exact negativeSplitNat a d (Nat.succ_pos m)
    | negSucc m =>
      let d:=m+1
      change Eqv (rawNeg (natCode (a+1))) (rawAdd (encode (Int.subNatNat d (a%d+1))) (rawMul (rawNeg (natCode d)) (natCode (a/d+1))))
      rw [negRemAsNat _ _ (Nat.succ_pos m)]
      change 0+(0+(d*(a/d+1)+0*0))=(a+1)+((d-(a%d+1))+(0*(a/d+1)+d*0))
      rw [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.zero_add,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
      exact negativeSplitNat a d (Nat.succ_pos m)

theorem edivDecompose (x n:Int) : x=x%n+n*(x/n) := by
  have H:= (eqv_iff _ _).mp (remDecomposition x n)
  exact (decode_encode x).symm.trans (H.trans (add_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _))))

theorem zeroRem (n:Int) : (0:Int)%n=0 := rfl

theorem dvdRemZero (n x:Int) (h:n∣x) : x%n=0 := by
  have D:= (dvdBridge (encode n) (encode x) (decode_encode _) (decode_encode _)).mpr h
  have M:= (modEqBridge (encode n) (encode x) (natCode 0) (decode_encode _) (decode_encode _) (natCode_correct 0)).mp D
  change x%n=0%n at M
  exact M.trans (zeroRem n)

theorem edivExact (n x:Int) (h:n∣x) : x=n*(x/n) :=
  (edivDecompose x n).trans ((congrArg (fun r => r+n*(x/n)) (dvdRemZero n x h)).trans (zeroAddCF _))

theorem quotientUniqueExact {n x q:Int} (hn:n≠0) (h:x=n*q) : x/n=q := by
  exact intMulCancelLeft hn ((edivExact n x ⟨q,h⟩).symm.trans h)

theorem divZero (x:Int) : x/0=0 := by
  cases x with
  | ofNat a => exact congrArg Int.ofNat (byZero a)
  | negSucc a => rfl

private theorem magPos (n:Int) (h:n≠0) : 0<n.natAbs := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact False.elim (h rfl)
    | succ m => exact Nat.succ_pos _
  | negSucc m => exact Nat.succ_pos _

theorem modSmallCF {r m:Nat} (h:r<m) : r%m=r := by
  cases r with
  | zero => rfl
  | succ r =>
    change (if m≤r.succ then Nat.modCore r.succ m else r.succ)=r.succ
    exact if_neg (Nat.not_le_of_lt h)

theorem intNatLt {a b:Nat} : (a:Int)<(b:Int) ↔ a<b := by
  rw [←natCode_correct a,←natCode_correct b]
  exact (rawLtIff (natCode a) (natCode b)).symm.trans (by
    change a+0 < 0+b ↔ a<b
    rw [Nat.add_zero,Nat.zero_add])

theorem intRemBound (x n:Int) (h:n≠0) :
    0≤x%n ∧ x%n < (n.natAbs:Int) := by
  obtain ⟨r,e,hr,_⟩:=remRep x n (magPos n h)
  refine ⟨?_,?_⟩
  · rw [e]
    exact Int.ofNat_nonneg _
  · rw [e]
    exact intNatLt.mpr hr

theorem remFixed {n r:Int} (hr:0≤r) (h:r<(n.natAbs:Int)) : r%n=r := by
  cases r with
  | negSucc r =>
    change (Int.negSucc r).NonNeg at hr
    cases hr
  | ofNat r =>
    have hn := intNatLt.mp h
    change Int.ofNat (r%n.natAbs)=Int.ofNat r
    exact congrArg Int.ofNat (modSmallCF hn)

theorem intCongrOfDecomp (x n q r:Int) (h:x=r+n*q) : Int.ModEq n x r := by
  have H := rawModEq (encode n) (encode x) (encode r)
  rw [decode_encode,decode_encode,decode_encode] at H
  apply H.mp
  apply (rawCongrDecode _ _ _).mpr
  refine ⟨q,?_⟩
  rw [decode_encode,decode_encode,decode_encode]
  exact h

theorem quotientRemainderUnique {x n q r:Int} (hn:n≠0)
    (hd:x=r+n*q) (hr:0≤r) (h:r<(n.natAbs:Int)) :
    q=x/n ∧ r=x%n := by
  have e := intCongrOfDecomp x n q r hd
  change x%n=r%n at e
  have er : r=x%n := (remFixed hr h).symm.trans e.symm
  have eq : r+n*q = r+n*(x/n) := hd.symm.trans ((edivDecompose x n).trans (congrArg (fun z => z+n*(x/n)) er.symm))
  exact ⟨intMulCancelLeft hn (intAddCancelLeft eq),er⟩

/-- Total graph, with Euclidean remainder and Lean's zero-divisor convention. -/
def quotientRemainder (x n q r:Int) : Prop :=
  (n=0 → q=0 ∧ r=x) ∧
  (n≠0 → x=r+n*q ∧ 0≤r ∧ r<(n.natAbs:Int))

theorem quotientRemainderIff (x n q r:Int) :
    quotientRemainder x n q r ↔ q=x/n ∧ r=x%n := by
  constructor
  · intro H
    by_cases hn:n=0
    · obtain ⟨hq,hr⟩:=H.1 hn
      subst n
      exact ⟨hq.trans (divZero x).symm,hr.trans (remZero x 0 rfl).symm⟩
    · obtain ⟨hd,hr,hu⟩:=H.2 hn
      exact quotientRemainderUnique hn hd hr hu
  · rintro ⟨hq,hr⟩
    subst q
    subst r
    constructor
    · intro hn; subst n
      exact ⟨divZero _,remZero _ _ rfl⟩
    · intro hn
      exact ⟨edivDecompose _ _,intRemBound _ _ hn⟩

theorem signedLeBridge (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    (¬∀ w : Nat, (x.pos+y.neg)+w=x.neg+y.pos → False) ↔ a≤b := by
  refine (negLeIff _ _).trans ((le_iff x y).trans ?_)
  constructor
  · intro H; rw [← h,← k]; exact H
  · intro H; rw [h,k]; exact H


end Peanlib.IntervalRatSignedDiv

#print axioms Peanlib.IntervalRatSignedDiv.encodeNegNat
#print axioms Peanlib.IntervalRatSignedDiv.addZeroCF
#print axioms Peanlib.IntervalRatSignedDiv.intAddCancelLeft
#print axioms Peanlib.IntervalRatSignedDiv.mulCancelNatCode
#print axioms Peanlib.IntervalRatSignedDiv.mulCancelNegNatCode
#print axioms Peanlib.IntervalRatSignedDiv.intMulCancelLeft
#print axioms Peanlib.IntervalRatSignedDiv.negativeSplitNat
#print axioms Peanlib.IntervalRatSignedDiv.negRemAsNat
#print axioms Peanlib.IntervalRatSignedDiv.remDecomposition
#print axioms Peanlib.IntervalRatSignedDiv.edivDecompose
#print axioms Peanlib.IntervalRatSignedDiv.zeroRem
#print axioms Peanlib.IntervalRatSignedDiv.dvdRemZero
#print axioms Peanlib.IntervalRatSignedDiv.edivExact
#print axioms Peanlib.IntervalRatSignedDiv.quotientUniqueExact

#print axioms Peanlib.IntervalRatSignedDiv.divZero
#print axioms Peanlib.IntervalRatSignedDiv.modSmallCF
#print axioms Peanlib.IntervalRatSignedDiv.intNatLt
#print axioms Peanlib.IntervalRatSignedDiv.intRemBound
#print axioms Peanlib.IntervalRatSignedDiv.remFixed
#print axioms Peanlib.IntervalRatSignedDiv.intCongrOfDecomp
#print axioms Peanlib.IntervalRatSignedDiv.quotientRemainderUnique
#print axioms Peanlib.IntervalRatSignedDiv.quotientRemainderIff

#print axioms Peanlib.IntervalRatSignedDiv.signedLeBridge
