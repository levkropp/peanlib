import Mathlib.Algebra.Ring.Int.Parity
import IntFibRecSupport
import IntXgcdSupport
import IntUnitSupport
import SignedBoddPort_cf5130c66e05c95b
import ZModUnitSupport
namespace Peanlib.IntParity
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.IntXgcd Peanlib.IntUnit Peanlib.SignedBits Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.ZModInt Peanlib.Compare
theorem iffPairCF {A B C D:Prop} (ab:A↔B) (cd:C↔D) : (A↔C)↔(B↔D) :=
  ⟨fun h=>ab.symm.trans (h.trans cd),fun h=>ab.trans (h.trans cd.symm)⟩
theorem iffNotCF {A B:Prop} (ab:A↔B) : (¬A)↔¬B :=
  ⟨fun h b=>h (ab.mpr b),fun h a=>h (ab.mp a)⟩
theorem iffAndCF {A B C D:Prop} (ab:A↔B) (cd:C↔D) : (A∧C)↔(B∧D) :=
  ⟨fun h=>⟨ab.mp h.1,cd.mp h.2⟩,fun h=>⟨ab.mpr h.1,cd.mpr h.2⟩⟩
theorem iffOrCF {A B C D:Prop} (ab:A↔B) (cd:C↔D) : (A∨C)↔(B∨D) :=
  ⟨fun h=>h.elim (fun a=>Or.inl (ab.mp a)) (fun c=>Or.inr (cd.mp c)),fun h=>h.elim (fun b=>Or.inl (ab.mpr b)) (fun d=>Or.inr (cd.mpr d))⟩
theorem digitEqCF (H:NatParityCert) (z:Int) (b:Bool) : ibodd z=b ↔ z%2=Int.ofNat b.toNat := by
  have e:=signedBoddRemCF H z
  constructor
  · intro h;exact e.symm.trans (congrArg (fun q:Bool=>Int.ofNat q.toNat) h)
  · intro h;exact boolFromNatCF (Int.ofNat.inj (e.trans h))
theorem evenFromCF (H:NatParityCert) (z:Int) : Even z↔ibodd z=false :=
  (evenIffCF z).trans (digitEqCF H z false).symm
theorem oddIffCF (z:Int) : iOdd z↔z%2=1 := by
  constructor
  · exact oddRemCF
  · intro h
    exact ⟨z/2,(edivDecompose z 2).trans ((congrArg (fun t:Int=>t+2*(z/2)) h).trans (intAddCommCF _ _))⟩
theorem oddFromCF (H:NatParityCert) (z:Int) : iOdd z↔ibodd z=true :=
  (oddIffCF z).trans (digitEqCF H z true).symm
theorem evenOrOddCF (H:NatParityCert) (z:Int) : Even z∨iOdd z := by
  cases h:ibodd z with
  | false=>exact Or.inl ((evenFromCF H z).mpr h)
  | true=>exact Or.inr ((oddFromCF H z).mpr h)
theorem evenNotOddCF (H:NatParityCert) (z:Int) : ¬iOdd z↔Even z := by
  constructor
  · intro h;exact (evenOrOddCF H z).elim id (fun o=>False.elim (h o))
  · intro h o;exact oddNotEvenCF o h
theorem oddNotEvenIffCF (H:NatParityCert) (z:Int) : ¬Even z↔iOdd z := by
  constructor
  · intro h;exact (evenOrOddCF H z).elim (fun e=>False.elim (h e)) id
  · exact oddNotEvenCF
theorem emodNeOneCF (H:NatParityCert) (z:Int) : z%2≠1↔z%2=0 :=
  (iffNotCF (oddIffCF z).symm).trans ((evenNotOddCF H z).trans (evenIffCF z))
theorem emodNeZeroCF (H:NatParityCert) (z:Int) : z%2≠0↔z%2=1 :=
  (iffNotCF (evenIffCF z).symm).trans ((oddNotEvenIffCF H z).trans (oddIffCF z))
theorem notEvenOneCF (H:NatParityCert) : ¬Even (1:Int) :=
  (oddNotEvenIffCF H 1).mpr ((oddIffCF 1).mpr rfl)
theorem notOddZeroCF (H:NatParityCert) : ¬iOdd (0:Int) :=
  (evenNotOddCF H 0).mpr ((evenIffCF 0).mpr rfl)
theorem twoDvdNeZeroCF (H:NatParityCert) (z:Int) : ¬((2:Int)∣z)↔z%2=1 := by
  have hd: (2:Int)∣z↔z%2=0 := ⟨dvdRemZero 2 z,fun e=>⟨z/2,(edivDecompose z 2).trans ((congrArg (fun r:Int=>r+2*(z/2)) e).trans (zeroAddCF _))⟩⟩
  exact (iffNotCF hd).trans (emodNeZeroCF H z)
theorem evenOrOddQuotCF (H:NatParityCert) (z:Int) : ∃ k:Int,z=2*k∨z=2*k+1 := by
  cases evenOrOddCF H z with
  | inl h=>obtain ⟨k,e⟩:=h;exact ⟨k,Or.inl (e.trans (twoMulCF k).symm)⟩
  | inr h=>obtain ⟨k,e⟩:=h;exact ⟨k,Or.inr e⟩
theorem xorFalseCF (a b:Bool) : (xor a b=false)↔(a=false↔b=false) := by cases a <;> cases b <;> decide
theorem xorFalseOddCF (a b:Bool) : (xor a b=false)↔(a=true↔b=true) := by cases a <;> cases b <;> decide
theorem xorTrueCF (a b:Bool) : (xor a b=true)↔(a=true↔b=false) := by cases a <;> cases b <;> decide
theorem xorTrueRevCF (a b:Bool) : (xor a b=true)↔(b=true↔a=false) := by cases a <;> cases b <;> decide
theorem andFalseCF (a b:Bool) : ((a&&b)=false)↔(a=false∨b=false) := by cases a <;> cases b <;> decide
theorem andTrueCF (a b:Bool) : ((a&&b)=true)↔(a=true∧b=true) := by cases a <;> cases b <;> decide
theorem paritySubGeneralCF (a b:Int) : ibodd (a-b)=xor (ibodd a) (ibodd b) := by
  rw [Int.sub_eq_add_neg,sbodd_auto_int_bodd_add,sbodd_auto_int_bodd_neg]
theorem evenAddCF (H:NatParityCert) (a b:Int) : Even (a+b)↔(Even a↔Even b) :=
  (evenFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=false) (sbodd_auto_int_bodd_add a b))).trans ((xorFalseCF _ _).trans (iffPairCF (evenFromCF H a).symm (evenFromCF H b).symm)))
theorem evenAddOddCF (H:NatParityCert) (a b:Int) : Even (a+b)↔(iOdd a↔iOdd b) :=
  (evenFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=false) (sbodd_auto_int_bodd_add a b))).trans ((xorFalseOddCF _ _).trans (iffPairCF (oddFromCF H a).symm (oddFromCF H b).symm)))
theorem evenSubCF (H:NatParityCert) (a b:Int) : Even (a-b)↔(Even a↔Even b) :=
  (evenFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=false) (paritySubGeneralCF a b))).trans ((xorFalseCF _ _).trans (iffPairCF (evenFromCF H a).symm (evenFromCF H b).symm)))
theorem evenSubOddCF (H:NatParityCert) (a b:Int) : Even (a-b)↔(iOdd a↔iOdd b) :=
  (evenFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=false) (paritySubGeneralCF a b))).trans ((xorFalseOddCF _ _).trans (iffPairCF (oddFromCF H a).symm (oddFromCF H b).symm)))
theorem oddAddCF (H:NatParityCert) (a b:Int) : iOdd (a+b)↔(iOdd a↔Even b) :=
  (oddFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=true) (sbodd_auto_int_bodd_add a b))).trans ((xorTrueCF _ _).trans (iffPairCF (oddFromCF H a).symm (evenFromCF H b).symm)))
theorem oddAddRevCF (H:NatParityCert) (a b:Int) : iOdd (a+b)↔(iOdd b↔Even a) :=
  (oddFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=true) (sbodd_auto_int_bodd_add a b))).trans ((xorTrueRevCF _ _).trans (iffPairCF (oddFromCF H b).symm (evenFromCF H a).symm)))
theorem oddSubCF (H:NatParityCert) (a b:Int) : iOdd (a-b)↔(iOdd a↔Even b) :=
  (oddFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=true) (paritySubGeneralCF a b))).trans ((xorTrueCF _ _).trans (iffPairCF (oddFromCF H a).symm (evenFromCF H b).symm)))
theorem oddSubRevCF (H:NatParityCert) (a b:Int) : iOdd (a-b)↔(iOdd b↔Even a) :=
  (oddFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=true) (paritySubGeneralCF a b))).trans ((xorTrueRevCF _ _).trans (iffPairCF (oddFromCF H b).symm (evenFromCF H a).symm)))
theorem evenMulCF (H:NatParityCert) (a b:Int) : Even (a*b)↔Even a∨Even b :=
  (evenFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=false) (sbodd_auto_int_bodd_mul a b))).trans ((andFalseCF _ _).trans (iffOrCF (evenFromCF H a).symm (evenFromCF H b).symm)))
theorem oddMulCF (H:NatParityCert) (a b:Int) : iOdd (a*b)↔iOdd a∧iOdd b :=
  (oddFromCF H _).trans ((iff_of_eq (congrArg (fun q:Bool=>q=true) (sbodd_auto_int_bodd_mul a b))).trans ((andTrueCF _ _).trans (iffAndCF (oddFromCF H a).symm (oddFromCF H b).symm)))
theorem evenNextCF (H:NatParityCert) (z:Int) : Even (z+1)↔¬Even z :=
  (evenAddCF H z 1).trans ⟨fun h e=>notEvenOneCF H (h.mp e),fun h=>⟨fun e=>False.elim (h e),fun e=>False.elim (notEvenOneCF H e)⟩⟩
theorem evenPrevCF (H:NatParityCert) (z:Int) : Even (z-1)↔¬Even z :=
  (evenSubCF H z 1).trans ⟨fun h e=>notEvenOneCF H (h.mp e),fun h=>⟨fun e=>False.elim (h e),fun e=>False.elim (notEvenOneCF H e)⟩⟩
theorem oddAddNeCF (H:NatParityCert) {a b:Int} (h:iOdd (a+b)) : a≠b := by
  intro e;subst b
  cases evenOrOddCF H a with
  | inl he=>exact oddNotEvenCF ((oddAddCF H a a).mp h |>.mpr he) he
  | inr ho=>exact oddNotEvenCF ho ((oddAddCF H a a).mp h |>.mp ho)
theorem evenMulNextCF (H:NatParityCert) (a:Int) : Even (a*(a+1)) := by
  apply (evenMulCF H _ _).mpr
  cases evenOrOddCF H a with
  | inl h=>exact Or.inl h
  | inr h=>exact Or.inr ((evenNextCF H a).mpr (oddNotEvenCF h))
theorem evenMulPrevCF (H:NatParityCert) (a:Int) : Even (a*(a-1)) := by
  apply (evenMulCF H _ _).mpr
  cases evenOrOddCF H a with
  | inl h=>exact Or.inl h
  | inr h=>exact Or.inr ((evenPrevCF H a).mpr (oddNotEvenCF h))
theorem evenQuotCF (H:NatParityCert) {a:Int} (h:Even a) : 2*(a/2)=a := by
  have e: (2:Int)∣a:=⟨a/2,(edivDecompose a 2).trans ((congrArg (fun z:Int=>z+2*(a/2)) ((digitEqCF H a false).mp ((evenFromCF H a).mp h))).trans (zeroAddCF _))⟩
  exact (edivExact 2 a e).symm
theorem evenQuotRevCF (H:NatParityCert) {a:Int} (h:Even a) : a/2*2=a :=
  (intMulCommXCF _ _).trans (evenQuotCF H h)
theorem oddQuotCF (H:NatParityCert) {a:Int} (h:iOdd a) : 2*(a/2)+1=a :=
  (intAddCommCF _ _).trans ((congrArg (fun z:Int=>z+2*(a/2)) ((digitEqCF H a true).mp ((oddFromCF H a).mp h)).symm).trans (edivDecompose a 2).symm)
theorem oddQuotRevCF (H:NatParityCert) {a:Int} (h:iOdd a) : a/2*2+1=a :=
  (congrArg (fun z:Int=>z+1) (intMulCommXCF _ _)).trans (oddQuotCF H h)
theorem oddQuotAddCF (H:NatParityCert) {a:Int} (h:iOdd a) : 1+a/2*2=a :=
  (intAddCommCF _ _).trans (oddQuotRevCF H h)
theorem oddQuotSubCF (H:NatParityCert) {a:Int} (h:iOdd a) : 2*(a/2)=a-1 :=
  ((congrArg (fun z:Int=>z-1) (oddQuotCF H h)).symm.trans (signedSubSumRightCF _ _)).symm

theorem evenIffViaCF (H:NatParityCert) (z:Int) : Even z↔z%2=0 :=
  (evenFromCF H z).trans (digitEqCF H z false)
theorem oddIffViaCF (H:NatParityCert) (z:Int) : iOdd z↔z%2=1 :=
  (oddFromCF H z).trans (digitEqCF H z true)
theorem twoMulNatParityCF (a:Nat) : 2*a=a+a :=
  (Nat.succ_mul 1 a).trans (congrArg (fun x=>x+a) (Nat.one_mul a))
theorem natEvenModCF (n:Nat) : Even n↔n%2=0 := by
  change (∃ a:Nat,n=a+a)↔n%2=0
  constructor
  · rintro ⟨a,ha⟩
    exact (dvdMod 2 n).mp ⟨a,ha.trans (twoMulNatParityCF a).symm⟩
  · intro h
    have e:=splitNat (Nat.succ_pos 1) n
    rw [h,Nat.add_zero,twoMulNatParityCF] at e
    exact ⟨n/2,e.symm⟩
def nOdd (n:Nat) : Prop := ∃ a:Nat,n=2*a+1
theorem natOddModCF (n:Nat) : nOdd n↔n%2=1 := by
  constructor
  · rintro ⟨a,ha⟩
    have e:2*(n/2)+n%2=2*a+1:=(splitNat (Nat.succ_pos 1) n).trans ha
    exact (splitUnique (Nat.mod_lt _ (Nat.succ_pos 1)) (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) e).2
  · intro h
    have e:=splitNat (Nat.succ_pos 1) n
    rw [h] at e
    exact ⟨n/2,e.symm⟩
theorem evenCastCF (H:NatParityCert) (n:Nat) : Even (Int.ofNat n)↔Even n :=
  (evenIffViaCF H _).trans ((show Int.ofNat (n%2)=Int.ofNat 0↔n%2=0 from ⟨Int.ofNat.inj,congrArg Int.ofNat⟩).trans (natEvenModCF n).symm)
theorem oddCastCF (H:NatParityCert) (n:Nat) : iOdd (Int.ofNat n)↔nOdd n :=
  (oddIffViaCF H _).trans ((show Int.ofNat (n%2)=Int.ofNat 1↔n%2=1 from ⟨Int.ofNat.inj,congrArg Int.ofNat⟩).trans (natOddModCF n).symm)
theorem evenAbsCF (H:NatParityCert) (z:Int) : Even z.natAbs↔Even z := by
  cases z with
  | ofNat n=>exact (evenCastCF H n).symm
  | negSucc n=>exact (evenCastCF H n.succ).symm.trans (evenNegCF (Int.ofNat n.succ)).symm
theorem oddNegCF (H:NatParityCert) (z:Int) : iOdd (-z)↔iOdd z :=
  (oddNotEvenIffCF H _).symm.trans ((iffNotCF (evenNegCF z)).trans (oddNotEvenIffCF H z))
theorem oddAbsCF (H:NatParityCert) (z:Int) : nOdd z.natAbs↔iOdd z := by
  cases z with
  | ofNat n=>exact (oddCastCF H n).symm
  | negSucc n=>exact (oddCastCF H n.succ).symm.trans (oddNegCF H (Int.ofNat n.succ)).symm
theorem evenMulSuccDvdCF (H:NatParityCert) (z:Int) : (2:Int)∣z*(z+1) :=
  ⟨(z*(z+1))/2,(evenQuotCF H (evenMulNextCF H z)).symm⟩
theorem notEvenOddFormCF (H:NatParityCert) (z:Int) : ¬Even (2*z+1) :=
  (oddNotEvenIffCF H _).mpr ⟨z,rfl⟩
theorem notDvdOddFormCF (H:NatParityCert) (z:Int) : ¬(2:Int)∣(2*z+1) :=
  (twoDvdNeZeroCF H _).mpr (oddRemCF ⟨z,rfl⟩)
theorem intPowParityCF (S:NatSplitCert) (z:Int) (n:Nat) : ibodd (Int.pow z n)=if n=0 then true else ibodd z := by
  induction n with
  | zero=>rw [intPowZeroCF];rfl
  | succ n ih=>
    rw [intPowSuccCF S,sbodd_auto_int_bodd_mul,ih]
    cases n with
    | zero=>rfl
    | succ n=>
      rw [if_neg ((fun e: n.succ=0=>Nat.noConfusion e)),if_neg ((fun e: n.succ.succ=0=>Nat.noConfusion e))]
      cases ibodd z <;> rfl
theorem evenPowCF (H:NatParityCert) (S:NatSplitCert) (z:Int) (n:Nat) : Even (Int.pow z n)↔Even z∧n≠0 := by
  cases n with
  | zero=>
    rw [intPowZeroCF]
    exact ⟨fun h=>False.elim (notEvenOneCF H h),fun h=>False.elim (h.2 rfl)⟩
  | succ n=>
    have e:ibodd (Int.pow z n.succ)=ibodd z:=(intPowParityCF S z n.succ).trans (if_neg ((fun e=>Nat.noConfusion e)))
    exact (evenFromCF H _).trans ((iff_of_eq (congrArg (fun b:Bool=>b=false) e)).trans ((evenFromCF H z).symm.trans ⟨fun h=>⟨h,(fun e=>Nat.noConfusion e)⟩,And.left⟩))
theorem oddPowCF (H:NatParityCert) (S:NatSplitCert) (z:Int) (n:Nat) : iOdd (Int.pow z n)↔iOdd z∨n=0 := by
  cases n with
  | zero=>
    rw [intPowZeroCF]
    exact ⟨fun _=>Or.inr rfl,fun _=>⟨0,rfl⟩⟩
  | succ n=>
    have e:ibodd (Int.pow z n.succ)=ibodd z:=(intPowParityCF S z n.succ).trans (if_neg ((fun e=>Nat.noConfusion e)))
    exact (oddFromCF H _).trans ((iff_of_eq (congrArg (fun b:Bool=>b=true) e)).trans ((oddFromCF H z).symm.trans ⟨Or.inl,fun h=>h.elim id (fun h=>False.elim ((Nat.noConfusion h)))⟩))
theorem evenPowNonzeroCF (H:NatParityCert) (S:NatSplitCert) (z:Int) {n:Nat} (hn:n≠0) : Even (Int.pow z n)↔Even z :=
  (evenPowCF H S z n).trans ⟨And.left,fun h=>⟨h,hn⟩⟩
theorem oddPowNonzeroCF (H:NatParityCert) (S:NatSplitCert) (z:Int) {n:Nat} (hn:n≠0) : iOdd (Int.pow z n)↔iOdd z :=
  (oddPowCF H S z n).trans ⟨fun h=>h.elim id (fun h=>False.elim (hn h)),Or.inl⟩

def parityXor (P Q:Prop) : Prop := (P∧¬Q)∨(Q∧¬P)
theorem evenXorOddCF (H:NatParityCert) (z:Int) : parityXor (Even z) (iOdd z) :=
  (evenOrOddCF H z).elim (fun h=>Or.inl ⟨h,(evenNotOddCF H z).mpr h⟩) (fun h=>Or.inr ⟨h,oddNotEvenCF h⟩)
theorem evenXorOddQuotCF (H:NatParityCert) (z:Int) : ∃ k:Int,parityXor (z=2*k) (z=2*k+1) := by
  cases evenOrOddQuotCF H z with
  | intro k h=>
    refine ⟨k,?_⟩
    cases h with
    | inl h=>exact Or.inl ⟨h,fun o=>oddNotEvenCF (show iOdd z from ⟨k,o⟩) ⟨k,h.trans (twoMulCF k)⟩⟩
    | inr h=>exact Or.inr ⟨h,fun e=>oddNotEvenCF (show iOdd z from ⟨k,h⟩) ⟨k,e.trans (twoMulCF k)⟩⟩
theorem evenSignCF (H:NatParityCert) (z:Int) : Even z.sign↔z=0 := by
  cases z with
  | ofNat n=>
    cases n with
    | zero=>exact ⟨fun _=>rfl,fun _=>(evenIffViaCF H 0).mpr rfl⟩
    | succ n=>exact ⟨fun h=>False.elim (notEvenOneCF H h),fun h=>by cases h⟩
  | negSucc n=>
    have h:¬Even (-1:Int):=oddNotEvenCF ((oddIffViaCF H (-1)).mpr rfl)
    exact ⟨fun e=>False.elim (h e),fun h=>by cases h⟩
theorem oddSignCF (H:NatParityCert) (z:Int) : iOdd z.sign↔z≠0 :=
  (oddNotEvenIffCF H _).symm.trans (iffNotCF (evenSignCF H z))
def iSquare (z:Int) : Prop := ∃ r:Int,z=r*r
theorem iSquareSignCF (R:Peanlib.IntSqrt.RootSquareCert) (z:Int) : iSquare z.sign↔0≤z := by
  cases z with
  | ofNat n=>
    constructor
    · intro _;exact Int.NonNeg.mk _
    · intro _
      cases n with
      | zero=>exact ⟨0,rfl⟩
      | succ n=>exact ⟨1,rfl⟩
  | negSucc n=>
    constructor
    · rintro ⟨r,e⟩
      have h:Peanlib.IntSqrt.iRoot (-1)*Peanlib.IntSqrt.iRoot (-1)=(-1:Int):=(Peanlib.IntSqrt.iRootExistsSquareCF R (-1)).mp ⟨r,e.symm⟩
      cases h
    · intro h;exact False.elim (negSuccNonnegFalse n h)
def nSquare (n:Nat) : Prop := ∃ r:Nat,n=r*r
theorem iSquareCastCF (R:Peanlib.IntSqrt.RootSquareCert) (n:Nat) : iSquare (Int.ofNat n)↔nSquare n := by
  constructor
  · rintro ⟨r,e⟩
    have h:Peanlib.IntSqrt.iRoot (Int.ofNat n)*Peanlib.IntSqrt.iRoot (Int.ofNat n)=Int.ofNat n:=(Peanlib.IntSqrt.iRootExistsSquareCF R (Int.ofNat n)).mp ⟨r,e.symm⟩
    exact ⟨n.sqrt,(Int.ofNat.inj h).symm⟩
  · rintro ⟨r,e⟩
    exact ⟨Int.ofNat r,congrArg Int.ofNat e⟩
theorem castPowPredCF (H:Peanlib.ENatPow.PosCert) (b p:Nat) (hb:0<b) :
    Int.ofNat (Nat.pow b p-1)=Int.pow (Int.ofNat b) p-1 := by
  change Int.ofNat (Nat.pow b p-1)=Int.ofNat (Nat.pow b p)-Int.ofNat 1
  exact (Peanlib.FinSigned.intSubNatOfLeCF _ _ (Peanlib.ENatPow.natPos H hb)).symm
end Peanlib.IntParity
#print axioms Peanlib.IntParity.evenOrOddCF
#print axioms Peanlib.IntParity.evenAddCF
#print axioms Peanlib.IntParity.oddSubCF
#print axioms Peanlib.IntParity.evenMulCF
#print axioms Peanlib.IntParity.evenNextCF
#print axioms Peanlib.IntParity.oddAddNeCF
#print axioms Peanlib.IntParity.oddQuotSubCF

#print axioms Peanlib.IntParity.natEvenModCF
#print axioms Peanlib.IntParity.natOddModCF
#print axioms Peanlib.IntParity.evenAbsCF
#print axioms Peanlib.IntParity.oddAbsCF
#print axioms Peanlib.IntParity.intPowParityCF
#print axioms Peanlib.IntParity.evenPowCF
#print axioms Peanlib.IntParity.oddPowCF

#print axioms Peanlib.IntParity.evenXorOddCF
#print axioms Peanlib.IntParity.evenXorOddQuotCF
#print axioms Peanlib.IntParity.evenSignCF
#print axioms Peanlib.IntParity.oddSignCF
#print axioms Peanlib.IntParity.iSquareSignCF
#print axioms Peanlib.IntParity.iSquareCastCF
#print axioms Peanlib.IntParity.castPowPredCF
