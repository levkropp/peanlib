import ChooseView
import Mathlib.Data.Nat.Factorial.BigOperators
namespace Peanlib.SignedFactorialInterval
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ascend (n:Nat):Nat→Nat
 | 0=>1
 | k+1=>(n+k)*ascend n k
def descend (n:Nat):Nat→Nat
 | 0=>1
 | k+1=>(n-k)*descend n k

theorem ascendSplit (r k:Nat) : facNat r*ascend (r+1) k=facNat (r+k) := by
  induction k with
  | zero=>rw [ascend,Nat.mul_one,Nat.add_zero]
  | succ k ih=>rw [ascend,Nat.succ_add,Peanlib.Compare.mulSwap,ih,Nat.add_succ,facNat]
theorem descendSplit (n k r:Nat)(gap:k+r=n) : facNat r*descend n k=facNat n := by
  induction k generalizing r with
  | zero=>rw [Nat.zero_add] at gap;subst r;rw [descend,Nat.mul_one]
  | succ k ih=>
    have step:k+r.succ=n:=(Nat.add_succ _ _).trans ((Nat.succ_add _ _).symm.trans gap)
    have e:n-k=r.succ:=(Peanlib.Compare.readSub step).symm
    rw [descend,e,←Peanlib.Compare.mulAssoc,Nat.mul_comm _ r.succ,←facNat.eq_2,ih r.succ step]
theorem descendEmpty {n k:Nat}(h:n<k) : descend n k=0 := by
  induction k with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih=>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e=>subst n;rw [descend,Peanlib.Compare.subZero (Nat.le_refl k),Nat.zero_mul]
    | inr h0=>rw [descend,ih h0,Nat.mul_zero]
theorem descendValue (n k:Nat) : descend n k=facNat k*chooseNat n k := by
  by_cases h:k≤n
  · obtain ⟨r,e⟩:=Nat.le.dest h
    apply Peanlib.Compare.mulCancel (facPos r)
    rw [descendSplit _ _ _ e,←Peanlib.Compare.mulAssoc,Nat.mul_comm (facNat r),facSplit _ _ _ e]
  · have h0:=Nat.lt_of_not_ge h
    rw [descendEmpty h0,chooseEmpty h0,Nat.mul_zero]
theorem ascendZero (k:Nat) : ascend 0 (k+1)=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [ascend,ih,Nat.mul_zero]
theorem ascendValue (n k:Nat) : ascend n k=facNat k*chooseNat (n+k-1) k := by
  cases n with
  | zero=>
    cases k with
    | zero=>rfl
    | succ k=>rw [ascendZero,Nat.zero_add];change 0=facNat (k+1)*chooseNat k (k+1);rw [chooseEmpty (Nat.lt_succ_self k),Nat.mul_zero]
  | succ n=>
    rw [Nat.succ_add]
    change ascend (n+1) k=facNat k*chooseNat (n+k) k
    apply Peanlib.Compare.mulCancel (facPos n)
    rw [ascendSplit,←Peanlib.Compare.mulAssoc,Nat.mul_comm (facNat n),facSplit _ _ _ (Nat.add_comm k n)]

abbrev SubPA (a b z:Nat) := NPair (NLe b a→b+z=a) (NLe a b→z=0)
abbrev MultiPA (n k y:Nat) := NEx fun r=>NPair (SubPA (n+k) 1 r) (ChoosePA r k y)
abbrev AscPA (n k x:Nat) := NEx fun f=>NEx fun y=>NPair (FacPA k f) (NPair (MultiPA n k y) (x=f*y))
abbrev DescPA (n k x:Nat) := NEx fun f=>NEx fun y=>NPair (FacPA k f) (NPair (ChoosePA n k y) (x=f*y))
abbrev ND (p x:Nat) := NEx fun y=>p*y=x
abbrev MagPA (p q k x:Nat) := NPair (q=0→AscPA p k x) (NPair (NLt 0 q→NLe k q→DescPA q k x) (NLt 0 q→NLt q k→x=0))
abbrev FullLaw := ∀ p q k f x:Nat,FacPA k f→MagPA p q k x→ND f x
abbrev Bundle := NPair AppendLaw FullLaw

theorem multiWitness (app:AppendLaw)(n k:Nat) : MultiPA n k (chooseNat (n+k-1) k) := by
  intro deny;apply deny (n+k-1);intro h;apply h
  · exact (nsubIff _ _ _).mpr rfl
  · exact chooseWitness app _ _
theorem ascWitness (app:AppendLaw)(n k:Nat) : AscPA n k (ascend n k) := by
  intro deny;apply deny (facNat k);intro q;apply q (chooseNat (n+k-1) k);intro h;apply h
  · exact facWitness app k
  · intro h;exact h (multiWitness app n k) (ascendValue n k)
theorem descWitness (app:AppendLaw)(n k:Nat) : DescPA n k (descend n k) := by
  intro deny;apply deny (facNat k);intro q;apply q (chooseNat n k);intro h;apply h
  · exact facWitness app k
  · intro h;exact h (chooseWitness app n k) (descendValue n k)

/-- The actual signed range product; magnitude uses native signed constructors only. -/
def prodRange (n:Int)(k:Nat):Int := ((List.range k).map (fun i=>Int.add n (Int.ofNat i))).foldr Int.mul (Int.ofNat 1)
def magRec (n:Int):Nat→Nat
 | 0=>1
 | k+1=>(Int.add n (Int.ofNat k)).natAbs*magRec n k

theorem natAbsNegOfNatCF (a:Nat): (Int.neg (Int.ofNat a)).natAbs=a := by cases a <;> rfl
theorem natAbsMulCF (a b:Int) : (Int.mul a b).natAbs=a.natAbs*b.natAbs := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>rfl
    | negSucc b=>change (Int.neg (Int.ofNat (a*(b+1)))).natAbs=a*(b+1);exact natAbsNegOfNatCF _
  | negSucc a=>
    cases b with
    | ofNat b=>change (Int.neg (Int.ofNat ((a+1)*b))).natAbs=(a+1)*b;exact natAbsNegOfNatCF _
    | negSucc b=>rfl

theorem appendAssocCF {A:Type}(l r t:List A) : (l++r)++t=l++(r++t) := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih
theorem rangeLoopAppend (n:Nat)(acc:List Nat):List.range.loop n acc=List.range.loop n []++acc := by
  induction n generalizing acc with
  | zero=>rfl
  | succ n ih=>change List.range.loop n (n::acc)=List.range.loop n [n]++acc;exact (ih (n::acc)).trans ((appendAssocCF (List.range.loop n []) [n] acc).symm.trans (congrArg (·++acc) (ih [n])).symm)
theorem rangeSuccCF (n:Nat):List.range (n+1)=List.range n++[n]:=rangeLoopAppend n [n]
theorem mapAppendCF {A B:Type}(f:A→B)(l r:List A):(l++r).map f=l.map f++r.map f := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (f a::·) ih
theorem natProdSnocCF (l:List Nat)(x:Nat):(l++[x]).foldr Nat.mul 1=x*l.foldr Nat.mul 1 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (congrArg (a*·) ih).trans ((Peanlib.Compare.mulAssoc a x _).symm.trans ((congrArg (·*l.foldr Nat.mul 1) (Nat.mul_comm a x)).trans (Peanlib.Compare.mulAssoc x a _)))
theorem listAbsProd (l:List Int) : (l.foldr Int.mul (Int.ofNat 1)).natAbs=(l.map Int.natAbs).foldr Nat.mul 1 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (natAbsMulCF a (l.foldr Int.mul (Int.ofNat 1))).trans (congrArg (a.natAbs*·) ih)
theorem prodMagnitude (n:Int)(k:Nat) : (prodRange n k).natAbs=magRec n k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    unfold prodRange at ⊢ ih
    rw [rangeSuccCF,mapAppendCF,listAbsProd,mapAppendCF]
    change (((List.range k).map (fun i=>Int.add n (Int.ofNat i))).map Int.natAbs++[(Int.add n (Int.ofNat k)).natAbs]).foldr Nat.mul 1=magRec n (k+1)
    rw [natProdSnocCF,←listAbsProd]
    exact congrArg ((Int.add n (Int.ofNat k)).natAbs*·) ih

theorem magOfNat (p k:Nat) : magRec (Int.ofNat p) k=ascend p k := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact congrArg ((p+k)*·) ih

theorem negativeTerm (a i:Nat)(hi:i≤a+1) : (Int.add (Int.negSucc a) (Int.ofNat i)).natAbs=(a+1)-i := by
  change (Int.subNatNat i (a+1)).natAbs=(a+1)-i
  unfold Int.subNatNat
  cases e:(a+1)-i with
  | zero=>change i-(a+1)=0;exact Peanlib.Compare.subZero hi
  | succ r=>rfl

theorem magNegative (a k:Nat)(hk:k≤a+1):magRec (Int.negSucc a) k=descend (a+1) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have h0:k≤a+1:=Nat.le_trans (Nat.le_succ k) hk
    change (Int.add (Int.negSucc a) (Int.ofNat k)).natAbs*magRec (Int.negSucc a) k=((a+1)-k)*descend (a+1) k
    exact (congrArg (·*magRec (Int.negSucc a) k) (negativeTerm a k h0)).trans (congrArg (((a+1)-k)*·) (ih h0))
theorem magCrossZero (a k:Nat)(hk:a+1<k):magRec (Int.negSucc a) k=0 := by
  induction k with
  | zero=>exact False.elim (Nat.not_lt_zero _ hk)
  | succ k ih=>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl e=>
      change (Int.add (Int.negSucc a) (Int.ofNat k)).natAbs*magRec (Int.negSucc a) k=0
      have ht:(Int.add (Int.negSucc a) (Int.ofNat k)).natAbs=0:=(negativeTerm a k (Nat.le_of_eq e.symm)).trans (Peanlib.Compare.subZero (Nat.le_of_eq e))
      exact (congrArg (·*magRec (Int.negSucc a) k) ht).trans (Nat.zero_mul _)
    | inr h=>exact (congrArg ((Int.add (Int.negSucc a) (Int.ofNat k)).natAbs*·) (ih h)).trans (Nat.mul_zero _)

def spos : Int→Nat | .ofNat a=>a | .negSucc _=>0
def sneg : Int→Nat | .ofNat _=>0 | .negSucc a=>a+1

theorem magWitness (app:AppendLaw)(n:Int)(k:Nat) : MagPA (spos n) (sneg n) k (magRec n k) := by
  cases n with
  | ofNat a=>
    intro deny;apply deny
    · intro _;exact (magOfNat a k).symm ▸ ascWitness app a k
    · intro no; apply no
      · intro h _;exact False.elim (Nat.not_lt_zero 0 ((nLtIff _ _).mp h))
      · intro h _;exact False.elim (Nat.not_lt_zero 0 ((nLtIff _ _).mp h))
  | negSucc a=>
    intro deny;apply deny
    · intro e;exact False.elim (Nat.noConfusion e)
    · intro no;apply no
      · intro _ hk;exact (magNegative a k ((nLeIff _ _).mp hk)).symm ▸ descWitness app (a+1) k
      · intro _ hk;exact magCrossZero a k ((nLtIff _ _).mp hk)

theorem signedDvdFromMag {m:Nat}{z:Int}(h:m∣z.natAbs):Int.ofNat m∣z := by
  cases z with
  | ofNat z=>obtain ⟨q,e⟩:=h;exact ⟨Int.ofNat q,congrArg Int.ofNat e⟩
  | negSucc z=>
    obtain ⟨q,e⟩:=h
    cases q with
    | zero=>exact False.elim (Nat.noConfusion (e.trans (Nat.mul_zero m)))
    | succ q=>
      refine ⟨Int.negSucc q,?_⟩
      change Int.negSucc z=Int.neg (Int.ofNat (m*(q+1)))
      exact congrArg (fun v:Nat=>Int.neg (Int.ofNat v)) e

end Peanlib.SignedFactorialInterval
#print axioms Peanlib.SignedFactorialInterval.ascWitness
#print axioms Peanlib.SignedFactorialInterval.descWitness
#print axioms Peanlib.SignedFactorialInterval.prodMagnitude
#print axioms Peanlib.SignedFactorialInterval.magWitness
#print axioms Peanlib.SignedFactorialInterval.signedDvdFromMag


