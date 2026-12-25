import Mathlib.Data.Int.Interval
import IntIntervalTrace
import IntNormalizeSupport
import IntParityFourSupport
namespace Peanlib.IntInterval
open Peanlib.IntIntervalTrace Peanlib.IntNormalize Peanlib.IntParityFour Peanlib.IntFibRec Peanlib.IntSqrt Peanlib.SignedBits Peanlib.SignedDiv Peanlib.SignedEncoding
def ConstClaim : Prop := ∀ a b m n z:Nat,Cell a b 0 0→Cell a b m z→(∀ i x:Nat,NLt i m→Cell a b i x→Cell a b (i+1) (x+n))→z=m*n
def CountCert : Prop := NPair AppendLaw ConstClaim
theorem sumConstCF (H:CountCert) (m n:Nat) : sumNat (List.replicate m n)=m*n := by
  apply Decidable.byContradiction
  intro bad
  apply H
  intro app claim
  apply tableExists app (constScan n) (m+1)
  intro a na
  apply na
  intro b cells
  have first:Cell a b 0 0:=cells 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ m))
  have last:Cell a b m (constScan n m):=cells m ((nLtIff _ _).mpr (Nat.lt_succ_self m))
  have step:∀ i x:Nat,NLt i m→Cell a b i x→Cell a b (i+1) (x+n):=by
    intro i x hi hx
    have live:=(nLtIff _ _).mp hi
    have e:=cellUnique hx (cells i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self m))))
    cases e
    exact cells (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
  have result:=claim a b m n (constScan n m) first last step
  exact bad ((constScanEnd n m).symm.trans result)
theorem sumOnesLenCF {α:Type} (xs:List α) : sumNat (xs.map (fun _=>1))=xs.length := by
  induction xs with
  | nil=>rfl
  | cons a l ih=>
    change 1+sumNat (l.map (fun _=>1))=l.length.succ
    rw [ih,Nat.one_add]
theorem repOneAppendCF (n:Nat) (l:List Nat) : List.replicate n 1 ++ (1::l)=List.replicate n.succ 1++l := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (1::(List.replicate n 1 ++ (1::l)))=(1::(List.replicate n.succ 1++l));exact congrArg (List.cons 1) ih
theorem rangeLoopOnesCF (n:Nat) (acc:List Nat) : (List.range.loop n acc).map (fun _=>1)=List.replicate n 1++acc.map (fun _=>1) := by
  induction n generalizing acc with
  | zero=>rfl
  | succ n ih=>
    change (List.range.loop n (n::acc)).map (fun _=>1)=List.replicate n.succ 1++acc.map (fun _=>1)
    rw [ih]
    exact repOneAppendCF n _
theorem appendNilCF {α:Type} (l:List α) : l++[]=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem rangeOnesCF (n:Nat) : (List.range n).map (fun _=>1)=List.replicate n 1 := by
  exact (rangeLoopOnesCF n []).trans (appendNilCF _)
theorem rangeLenPA (H:CountCert) (n:Nat) : (List.range n).length=n :=
  (sumOnesLenCF (List.range n)).symm.trans ((congrArg sumNat (rangeOnesCF n)).trans ((sumConstCF H n 1).trans (Nat.mul_one n)))
theorem mapLenCF {α β:Type} (f:α→β) (xs:List α) : (xs.map f).length=xs.length := by
  induction xs with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih
def intervalLen (a:Int) (n:Nat) : Nat := ((List.range n).map (fun k=>a+Int.ofNat k)).length
def cardIcc (a b:Int) : Nat := intervalLen a (b+1-a).toNat
def cardIco (a b:Int) : Nat := intervalLen a (b-a).toNat
def cardIoc (a b:Int) : Nat := intervalLen (a+1) (b-a).toNat
def cardIoo (a b:Int) : Nat := intervalLen (a+1) (b-a-1).toNat
def cardUIcc (a b:Int) : Nat := intervalLen (min a b) (max a b+1-min a b).toNat
theorem intervalLenCF (H:CountCert) (a:Int) (n:Nat) : intervalLen a n=n :=
  (mapLenCF (fun k:Nat=>a+Int.ofNat k) (List.range n)).trans (rangeLenPA H n)
theorem cardIccCF (H:CountCert) (a b:Int) : cardIcc a b=(b+1-a).toNat := intervalLenCF H _ _
theorem cardIcoCF (H:CountCert) (a b:Int) : cardIco a b=(b-a).toNat := intervalLenCF H _ _
theorem cardIocCF (H:CountCert) (a b:Int) : cardIoc a b=(b-a).toNat := intervalLenCF H _ _
theorem cardIooCF (H:CountCert) (a b:Int) : cardIoo a b=(b-a-1).toNat := intervalLenCF H _ _
theorem nonnegToNatCF {z:Int} (h:0≤z) : Int.ofNat z.toNat=z := by
  cases z with
  | ofNat n=>rfl
  | negSucc n=>exact False.elim (Peanlib.IntFib.negSuccNonnegFalse n h)
theorem cardIccLeCF (H:CountCert) (a b:Int) (h:a≤b+1) : Int.ofNat (cardIcc a b)=b+1-a := by
  rw [cardIccCF H]
  apply nonnegToNatCF
  change ((b+1-a)+0).NonNeg
  rw [addZeroCF]
  exact h
theorem cardIcoLeCF (H:CountCert) (a b:Int) (h:a≤b) : Int.ofNat (cardIco a b)=b-a := by
  rw [cardIcoCF H]
  apply nonnegToNatCF
  change ((b-a)+0).NonNeg
  rw [addZeroCF]
  exact h
theorem cardIocLeCF (H:CountCert) (a b:Int) (h:a≤b) : Int.ofNat (cardIoc a b)=b-a := by
  rw [cardIocCF H]
  apply nonnegToNatCF
  change ((b-a)+0).NonNeg
  rw [addZeroCF]
  exact h
theorem cardIooLtCF (H:CountCert) (a b:Int) (h:a<b) : Int.ofNat (cardIoo a b)=b-a-1 := by
  rw [cardIooCF H]
  apply nonnegToNatCF
  have eq:b-a-1=b-(a+1):=by
    apply intAddCancelLeft (a:=a+1)
    have L:(a+1)+(b-a-1)=b:=by
      calc
        _=(b-a-1)+(a+1):=intAddCommCF _ _
        _=(b-a-1)+(1+a):=congrArg (fun z:Int=>(b-a-1)+z) (intAddCommCF _ _)
        _=((b-a-1)+1)+a:=(intAddAssocCF _ _ _).symm
        _=b:= (congrArg (fun z:Int=>z+a) (intSubAddCF (b-a) 1)).trans (intSubAddCF b a)
    exact L.trans ((intAddCommCF _ _).trans (intSubAddCF b (a+1))).symm
  rw [eq]
  change ((b-(a+1))+0).NonNeg
  rw [addZeroCF]
  exact h

theorem intLeTotalCF (a b:Int) : a≤b∨b≤a := by
  let A:=encode a;let B:=encode b
  have e:=Nat.le_total (A.pos+B.neg) (A.neg+B.pos)
  cases e with
  | inl he=>exact Or.inl ((le_iff A B).mp he |> fun h=>(decode_encode a) ▸ (decode_encode b) ▸ h)
  | inr he=>
    have h:Le B A:=by change B.pos+A.neg≤B.neg+A.pos;rw [Nat.add_comm B.pos A.neg,Nat.add_comm B.neg A.pos];exact he
    have h' := (le_iff B A).mp h
    rw [decode_encode,decode_encode] at h'
    exact Or.inr h'
theorem intNegAddCF (a b:Int) : -(a+b)=(-a)+(-b) := by
  let A:=encode a;let B:=encode b
  have H:rawNeg (rawAdd A B)=rawAdd (rawNeg A) (rawNeg B):=rfl
  exact (neg_correct _ (add_correct _ _ (decode_encode a) (decode_encode b))).symm.trans ((congrArg decode H).trans (add_correct _ _ (neg_correct _ (decode_encode a)) (neg_correct _ (decode_encode b))))
theorem intNegNegCF (a:Int) : -(-a)=a := by cases a with | ofNat a=>cases a <;> rfl | negSucc a=>rfl
theorem intSubNegCF (a b:Int) : a-b=-(b-a) := by
  change a+(-b)=-(b+(-a))
  rw [intNegAddCF,intNegNegCF,intAddCommCF]
theorem distanceSuccCF (a b:Int) : b+1-a=(b-a)+1 := by
  change (b+1)+(-a)=(b+(-a))+1
  exact (intAddAssocCF _ _ _).trans ((congrArg (fun z:Int=>b+z) (intAddCommCF 1 (-a))).trans (intAddAssocCF _ _ _).symm)
theorem distNonnegCF {a b:Int} (h:a≤b) : 0≤b-a := by
  change ((b-a)+0).NonNeg
  rw [addZeroCF];exact h
theorem distanceCountCF {a b:Int} (h:a≤b) : (b+1-a).toNat=(b-a).natAbs+1 := by
  rw [distanceSuccCF]
  have he: Int.ofNat (b-a).natAbs=b-a:=Peanlib.SignedEncoding.natAbs_cast_nonneg_cf (distNonnegCF h)
  rw [←he]
  rfl
theorem cardUIccCF (H:CountCert) (a b:Int) : cardUIcc a b=(b-a).natAbs+1 := by
  unfold cardUIcc
  rw [intervalLenCF H]
  by_cases h:a≤b
  · change ((if a≤b then b else a)+1-(if a≤b then a else b)).toNat=(b-a).natAbs+1
    rw [if_pos h,if_pos h]
    exact distanceCountCF h
  · have hb:b≤a:=(intLeTotalCF a b).elim (fun h'=>False.elim (h h')) id
    change ((if a≤b then b else a)+1-(if a≤b then a else b)).toNat=(b-a).natAbs+1
    rw [if_neg h,if_neg h,distanceCountCF hb]
    rw [intSubNegCF a b,Peanlib.IntUnit.intNatAbsNegCF]

def intervalList (a:Int) (n:Nat) : List Int := (List.range n).map (fun k=>a+Int.ofNat k)
theorem loopMemRangeCF {n k:Nat} {acc:List Nat} (h:k∈List.range.loop n acc) : k<n∨k∈acc := by
  induction n generalizing acc with
  | zero=>exact Or.inr h
  | succ n ih=>
    have h':k∈List.range.loop n (n::acc):=h
    cases ih h' with
    | inl hl=>exact Or.inl (Nat.lt_trans hl (Nat.lt_succ_self n))
    | inr hm=>cases hm with
      | head=>exact Or.inl (Nat.lt_succ_self _)
      | tail _ ht=>exact Or.inr ht
theorem memRangeCF {n k:Nat} (h:k∈List.range n) : k<n :=
  (loopMemRangeCF (acc:=[]) h).elim id (fun h=>by cases h)
theorem mapMemExistsCF {α β:Type} (f:α→β) (l:List α) {b:β} (h:b∈l.map f) : ∃ a:α,a∈l∧f a=b := by
  induction l with
  | nil=>cases h
  | cons a l ih=>
    change b∈(f a)::l.map f at h
    cases h with
    | head=>exact ⟨a,.head _,rfl⟩
    | tail _ ht=>obtain ⟨x,hx,he⟩:=ih ht;exact ⟨x,.tail _ hx,he⟩
theorem addLeNatCF (a:Int) {m n:Nat} (h:m≤n) : a+Int.ofNat m≤a+Int.ofNat n := by
  let A:=encode a
  have e:Le (rawAdd A (natCode m)) (rawAdd A (natCode n)):=by
    change (A.pos+m)+(A.neg+0)≤(A.neg+0)+(A.pos+n)
    rw [Nat.add_zero,Nat.add_right_comm A.pos m A.neg,Nat.add_comm A.neg (A.pos+n),Nat.add_right_comm A.pos n A.neg]
    exact Nat.add_le_add_left h _
  have he:=(le_iff _ _).mp e
  rw [add_correct _ _ (decode_encode a) (natCode_correct m),add_correct _ _ (decode_encode a) (natCode_correct n)] at he
  exact he
theorem addLtNatCF (a:Int) {m n:Nat} (h:m<n) : a+Int.ofNat m<a+Int.ofNat n := by
  change (a+Int.ofNat m)+1≤a+Int.ofNat n
  rw [intAddAssocCF]
  exact addLeNatCF a h
theorem toNatPosCastCF {z:Int} (h:0<z.toNat) : Int.ofNat z.toNat=z := by
  cases z with
  | ofNat n=>rfl
  | negSucc n=>exact False.elim (Nat.not_lt_zero 0 h)
theorem intervalMemCF (a b:Int) {x:Int} (h:x∈intervalList a (b-a).toNat) : a≤x∧x<b := by
  obtain ⟨k,hk,e⟩:=mapMemExistsCF (fun k:Nat=>a+Int.ofNat k) (List.range (b-a).toNat) h
  have hlt:=memRangeCF hk
  have dpos:0<(b-a).toNat:=Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have he:Int.ofNat (b-a).toNat=b-a:=toNatPosCastCF dpos
  have top:a+Int.ofNat (b-a).toNat=b:=(congrArg (fun z:Int=>a+z) he).trans ((intAddCommCF _ _).trans (intSubAddCF b a))
  have lo:a+Int.ofNat 0≤a+Int.ofNat k:=addLeNatCF a (Nat.zero_le k)
  rw [show a+Int.ofNat 0=a from addZeroCF a,e] at lo
  have hi:=addLtNatCF a hlt
  rw [e,top] at hi
  exact ⟨lo,hi⟩
theorem intSubSubCF (a b c:Int) : (a-b)-c=a-(b+c) := by
  change (a+(-b))+(-c)=a+(-(b+c))
  rw [intNegAddCF,intAddAssocCF]
theorem intSubAddBothCF (a b c:Int) : (a+c)-(b+c)=a-b := by
  change (a+c)+(-(b+c))=a+(-b)
  rw [intNegAddCF,intAddAssocCF a c]
  have h:c+((-b)+(-c))=(-b):=by
    have e:c+(-c)=0:=by
      cases c with
      | ofNat n=>cases n with
        | zero=>rfl
        | succ n=>
          change Int.subNatNat n.succ n.succ=0
          exact Int.subNatNat_self _
      | negSucc n=>
        change Int.subNatNat n.succ n.succ=0
        exact Int.subNatNat_self _
    calc
      _=(c+(-b))+(-c):=(intAddAssocCF _ _ _).symm
      _=((-b)+c)+(-c):=congrArg (fun z:Int=>z+(-c)) (intAddCommCF _ _)
      _=(-b)+(c+(-c)):=intAddAssocCF _ _ _
      _=(-b)+0:=congrArg (fun z:Int=>-b+z) e
      _=-b:=addZeroCF _
  exact congrArg (fun z:Int=>a+z) h
theorem ltAddOneLeCF {a b:Int} (h:a<b+1) : a≤b := by
  change ((b+1)-(a+1)).NonNeg at h
  rw [intSubAddBothCF] at h
  exact h
theorem succLeLtCF {a b:Int} (h:a+1≤b) : a<b := h
theorem intervalIccMemCF (a b:Int) {x:Int} (h:x∈intervalList a (b+1-a).toNat) : a≤x∧x≤b :=
  ⟨(intervalMemCF a (b+1) h).1,ltAddOneLeCF (intervalMemCF a (b+1) h).2⟩
theorem intervalIocMemCF (a b:Int) {x:Int} (h:x∈intervalList (a+1) (b-a).toNat) : a<x∧x≤b := by
  have h':x∈intervalList (a+1) ((b+1)-(a+1)).toNat := by rw [intSubAddBothCF];exact h
  exact ⟨succLeLtCF (intervalMemCF (a+1) (b+1) h').1,ltAddOneLeCF (intervalMemCF (a+1) (b+1) h').2⟩
theorem intervalIooMemCF (a b:Int) {x:Int} (h:x∈intervalList (a+1) (b-a-1).toNat) : a<x∧x<b := by
  have h':x∈intervalList (a+1) (b-(a+1)).toNat:=by rw [←intSubSubCF];exact h
  exact ⟨succLeLtCF (intervalMemCF (a+1) b h').1,(intervalMemCF (a+1) b h').2⟩
def fcardIcc (a b:Int) : Nat := ((intervalList a (b+1-a).toNat).pmap (fun x h=> (⟨x,h⟩ : {x:Int // a≤x∧x≤b})) (fun _ h=>intervalIccMemCF a b h)).length
def fcardIco (a b:Int) : Nat := ((intervalList a (b-a).toNat).pmap (fun x h=> (⟨x,h⟩ : {x:Int // a≤x∧x<b})) (fun _ h=>intervalMemCF a b h)).length
def fcardIoc (a b:Int) : Nat := ((intervalList (a+1) (b-a).toNat).pmap (fun x h=> (⟨x,h⟩ : {x:Int // a<x∧x≤b})) (fun _ h=>intervalIocMemCF a b h)).length
def fcardIoo (a b:Int) : Nat := ((intervalList (a+1) (b-a-1).toNat).pmap (fun x h=> (⟨x,h⟩ : {x:Int // a<x∧x<b})) (fun _ h=>intervalIooMemCF a b h)).length
theorem pmapLenCF {α β:Type} {p:α→Prop} (f:(x:α)→p x→β) (l:List α) (H:∀ x∈l,p x) : (l.pmap f H).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (fun x h=>H x (.tail a h)))
theorem fcardIccCF (H:CountCert) (a b:Int) (h:a≤b+1) : Int.ofNat (fcardIcc a b)=b+1-a := by
  unfold fcardIcc
  rw [pmapLenCF]
  exact cardIccLeCF H a b h
theorem fcardIcoCF (H:CountCert) (a b:Int) (h:a≤b) : Int.ofNat (fcardIco a b)=b-a := by
  unfold fcardIco
  rw [pmapLenCF]
  exact cardIcoLeCF H a b h
theorem fcardIocCF (H:CountCert) (a b:Int) (h:a≤b) : Int.ofNat (fcardIoc a b)=b-a := by
  unfold fcardIoc
  rw [pmapLenCF]
  exact cardIocLeCF H a b h
theorem fcardIooCF (H:CountCert) (a b:Int) (h:a<b) : Int.ofNat (fcardIoo a b)=b-a-1 := by
  unfold fcardIoo
  rw [pmapLenCF]
  exact cardIooLtCF H a b h
end Peanlib.IntInterval
#print axioms Peanlib.IntInterval.sumConstCF
#print axioms Peanlib.IntInterval.rangeLenPA
#print axioms Peanlib.IntInterval.cardIccCF
#print axioms Peanlib.IntInterval.cardIooLtCF

#print axioms Peanlib.IntInterval.intLeTotalCF
#print axioms Peanlib.IntInterval.intNegAddCF
#print axioms Peanlib.IntInterval.distanceCountCF
#print axioms Peanlib.IntInterval.cardUIccCF

#print axioms Peanlib.IntInterval.intervalMemCF
#print axioms Peanlib.IntInterval.intervalIccMemCF
#print axioms Peanlib.IntInterval.intervalIocMemCF
#print axioms Peanlib.IntInterval.intervalIooMemCF
#print axioms Peanlib.IntInterval.fcardIccCF
#print axioms Peanlib.IntInterval.fcardIcoCF
#print axioms Peanlib.IntInterval.fcardIocCF
#print axioms Peanlib.IntInterval.fcardIooCF
