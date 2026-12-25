import Mathlib.Data.Int.NatPrime
import IntScalarSupport
import ZModMinAbsSupport
namespace Peanlib.IntInitPrime
open Peanlib.IntPrime Peanlib.IntScalar Peanlib.IntModEqCompletion Peanlib.ZModInt Peanlib.SignedMagnitude Peanlib.SignedDiv Peanlib.SignedBits Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.Compare Peanlib.IntXgcd

theorem notPrimeMulCF (S:NatSplitCert) (C:XgcdStepCert) {a b:Int} {c:Nat} (ha:a.natAbs≠1) (hb:b.natAbs≠1) (he:a*b=Int.ofNat c) : ¬znatPrime c := by
  intro P
  have E:c=a.natAbs*b.natAbs:=(congrArg Int.natAbs he).symm.trans (natAbsMulCF a b)
  have P0:iPrime (Int.ofNat c):=(intPrimeIffCF S C _).mpr P
  have D:Int.ofNat c∣a*b:=⟨1,he.trans (intMulOneCF _).symm⟩
  have cn:c≠0:=Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) (znatPrimeLowerCF c P))
  have an:a.natAbs≠0:=fun z=>cn (E.trans (by rw [z,Nat.zero_mul]))
  have bn:b.natAbs≠0:=fun z=>cn (E.trans (by rw [z,Nat.mul_zero]))
  cases P0.2.2 _ _ D with
  | inl da=>
    have L:c=a.natAbs:=Nat.le_antisymm (dvdSmaller ((castAbsDvdCF c a).mpr da) an) (dvdSmaller ⟨b.natAbs,E⟩ cn)
    exact hb (mulCancel (Nat.pos_of_ne_zero an) ((L.symm.trans E).symm.trans (Nat.mul_one _).symm))
  | inr db=>
    have G:c=b.natAbs*a.natAbs:=E.trans (Nat.mul_comm _ _)
    have L:c=b.natAbs:=Nat.le_antisymm (dvdSmaller ((castAbsDvdCF c b).mpr db) bn) (dvdSmaller ⟨a.natAbs,G⟩ cn)
    exact ha (mulCancel (Nat.pos_of_ne_zero bn) ((L.symm.trans G).symm.trans (Nat.mul_one _).symm))

theorem natPowAddCF (p k l:Nat) : Nat.pow p (k+l)=Nat.pow p k*Nat.pow p l := by
  induction l with
  | zero=>rw [Nat.add_zero];change Nat.pow p k=Nat.pow p k*1;exact (Nat.mul_one _).symm
  | succ l ih=>
    change Nat.pow p (k+l)*p=Nat.pow p k*(Nat.pow p l*p)
    rw [ih,Peanlib.Compare.mulAssoc]

theorem natSuccDvdSplitCF (S:NatSplitCert) (C:XgcdStepCert) {p:Nat} (hp:znatPrime p) {m n k l:Nat}
    (hm:Nat.pow p k∣m) (hn:Nat.pow p l∣n) (hmn:Nat.pow p (k+l+1)∣m*n) :
    Nat.pow p (k+1)∣m∨Nat.pow p (l+1)∣n := by
  obtain ⟨x,hx⟩:=hm
  obtain ⟨y,hy⟩:=hn
  obtain ⟨z,hz⟩:=hmn
  have E:(Nat.pow p k*Nat.pow p l)*(x*y)=(Nat.pow p k*Nat.pow p l)*(p*z):=by
    calc
      _=(Nat.pow p k*x)*(Nat.pow p l*y):=by
        rw [Peanlib.Compare.mulAssoc,Peanlib.Compare.mulAssoc]
        apply congrArg (Nat.mul (Nat.pow p k))
        rw [←Peanlib.Compare.mulAssoc (Nat.pow p l) x y,Nat.mul_comm (Nat.pow p l) x,Peanlib.Compare.mulAssoc]
      _=m*n:=congrArg₂ Nat.mul hx.symm hy.symm
      _=Nat.pow p (k+l+1)*z:=hz
      _=_:=by change (Nat.pow p (k+l)*p)*z=_;rw [natPowAddCF,Peanlib.Compare.mulAssoc]
  have hp0:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (znatPrimeLowerCF p hp)
  have d:p∣x*y:=⟨z,mulCancel (Nat.mul_pos (powPosCF p hp0 k) (powPosCF p hp0 l)) E⟩
  cases primeDvdMulXCF S C p x y hp d with
  | inl h=>obtain ⟨q,hq⟩:=h;exact Or.inl ⟨q,hx.trans ((congrArg (Nat.mul (Nat.pow p k)) hq).trans ((Peanlib.Compare.mulAssoc _ _ _).symm))⟩
  | inr h=>obtain ⟨q,hq⟩:=h;exact Or.inr ⟨q,hy.trans ((congrArg (Nat.mul (Nat.pow p l)) hq).trans ((Peanlib.Compare.mulAssoc _ _ _).symm))⟩

theorem succDvdSplitCF (S:NatSplitCert) (C:XgcdStepCert) {p:Nat} (hp:znatPrime p) {m n:Int} {k l:Nat}
    (hm:Int.ofNat (Nat.pow p k)∣m) (hn:Int.ofNat (Nat.pow p l)∣n) (hmn:Int.ofNat (Nat.pow p (k+l+1))∣m*n) :
    Int.ofNat (Nat.pow p (k+1))∣m∨Int.ofNat (Nat.pow p (l+1))∣n := by
  have d:=(castAbsDvdCF _ _).mpr hmn
  rw [natAbsMulCF] at d
  exact (natSuccDvdSplitCF S C hp ((castAbsDvdCF _ _).mpr hm) ((castAbsDvdCF _ _).mpr hn) d).elim
    (fun e=>Or.inl ((castAbsDvdCF _ _).mp e)) (fun e=>Or.inr ((castAbsDvdCF _ _).mp e))

theorem remFixedPACF (S:NatSplitCert) {m:Nat} {r:Int} (hr:0≤r) (hlt:r<Int.ofNat m) : r%Int.ofNat m=r := by
  cases r with
  | negSucc n=>cases hr
  | ofNat n=>
    change Int.ofNat (n%m)=Int.ofNat n
    exact congrArg Int.ofNat (smallModPACF S m n (intNatLt.mp hlt))

theorem qRemUniquePACF (S:NatSplitCert) {x q r:Int} {m:Nat} (hm:m≠0)
    (hd:x=r+Int.ofNat m*q) (hr:0≤r) (hlt:r<Int.ofNat m) : q=x/Int.ofNat m ∧ r=x%Int.ofNat m := by
  have e:=intCongrOfDecomp x (Int.ofNat m) q r hd
  change x%Int.ofNat m=r%Int.ofNat m at e
  have er:r=x%Int.ofNat m:=(remFixedPACF S hr hlt).symm.trans e.symm
  have eq:r+Int.ofNat m*q=r+Int.ofNat m*(x/Int.ofNat m):=hd.symm.trans ((edivDecompose x (Int.ofNat m)).trans (congrArg (fun z=>z+Int.ofNat m*(x/Int.ofNat m)) er.symm))
  exact ⟨intMulCancelLeft (fun h=>hm (Int.ofNat.inj h)) (intAddCancelLeft eq),er⟩

theorem natCastDivModCF (S:NatSplitCert) (a m:Nat) :
    Int.ofNat (a/m)=Int.ofNat a/Int.ofNat m ∧ Int.ofNat (a%m)=Int.ofNat a%Int.ofNat m := by
  cases m with
  | zero=>rw [Peanlib.Compare.byZero,modZero]; exact ⟨(divZero (Int.ofNat a)).symm,(remZero (Int.ofNat a) 0 rfl).symm⟩
  | succ m=>
    apply qRemUniquePACF S Nat.noConfusion
    · change Int.ofNat a=Int.ofNat (a%m.succ+m.succ*(a/m.succ))
      exact congrArg Int.ofNat ((splitNat (Nat.succ_pos m) a).symm.trans (Nat.add_comm _ _))
    · exact Int.ofNat_nonneg _
    · exact intNatLt.mpr (Nat.mod_lt _ (Nat.succ_pos m))


theorem natModLtCF (S:NatSplitCert) {x:Int} {m:Nat} (hm:m≠0) : (x%Int.ofNat m).toNat<m := by
  have hp:0<m:=Nat.pos_of_ne_zero hm
  cases x with
  | ofNat a=>
    have E:=(natCastDivModCF S a m).2
    rw [←E]
    exact Nat.mod_lt a hp
  | negSucc a=>
    let r:=m-(a%m+1)
    have hsum:(a%m+1)+r=m:=addSub (Nat.mod_lt a hp)
    have hr:r<m:=by
      have le:1+r≤(a%m+1)+r:=Nat.add_le_add_right (Nat.succ_pos (a%m)) r
      rw [hsum,Nat.one_add] at le
      exact le
    have H:Eqv (encode (Int.negSucc a)) (rawAdd (encode (Int.ofNat r)) (rawMul (encode (Int.ofNat m)) (encode (Int.negSucc (a/m))))) := by
      change 0+(0+(0*0+m*(a/m+1)))=(a+1)+(r+(m*0+0*(a/m+1)))
      rw [Nat.zero_mul,Nat.zero_add,Nat.zero_add,Nat.zero_add,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
      exact negativeSplitNat a m hp
    have e:Int.negSucc a=Int.ofNat r+Int.ofNat m*Int.negSucc (a/m):=
      ((decode_encode _).symm.trans ((eqv_iff _ _).mp H)).trans (add_correct _ _ (decode_encode _) (mul_correct _ _ (decode_encode _) (decode_encode _)))
    have E:=(qRemUniquePACF S hm e (Int.ofNat_nonneg _) (intNatLt.mpr hr)).2
    rw [←E]
    exact hr

theorem remNatRepCF (x:Int) (m:Nat) (hm:m≠0) : ∃ r:Nat,x%Int.ofNat m=Int.ofNat r∧r<m := by
  have B:=intRemBound x (Int.ofNat m) (fun h=>hm (Int.ofNat.inj h))
  cases E:x%Int.ofNat m with
  | negSucc r=>rw [E] at B;cases B.1
  | ofNat r=>rw [E] at B;exact ⟨r,rfl,intNatLt.mp B.2⟩

theorem zeroNatDivCF (n:Nat) : 0/n=0 := by
  cases n with
  | zero=>rfl
  | succ n=>cases e:0/n.succ with
    | zero=>rfl
    | succ q=>
      have H:=splitNat (Nat.succ_pos n) 0
      rw [e] at H
      have L:=Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos q)) (Nat.le_add_right (n.succ*q.succ) (0%n.succ))
      rw [H] at L
      exact False.elim (Nat.not_lt_zero _ L)

theorem edivCompNatCF (S:NatSplitCert) (x:Int) (n k:Nat) : (x/Int.ofNat n)/Int.ofNat k=x/Int.ofNat (n*k) := by
  cases n with
  | zero=>
    rw [Nat.zero_mul,show x/Int.ofNat 0=0 from divZero x]
    change Int.ofNat (0/k)=0
    exact congrArg Int.ofNat (zeroNatDivCF k)
  | succ n=>
    cases k with
    | zero=>rw [Nat.mul_zero];exact (divZero _).trans (divZero _).symm
    | succ k=>
      let g:=x/Int.ofNat n.succ
      let q:=g/Int.ofNat k.succ
      obtain ⟨r,hr,rlt⟩:=remNatRepCF x n.succ Nat.noConfusion
      obtain ⟨s,hs,slt⟩:=remNatRepCF g k.succ Nat.noConfusion
      have e1:x=Int.ofNat r+Int.ofNat n.succ*g:=(edivDecompose x _).trans (congrArg (fun u:Int=>u+Int.ofNat n.succ*g) hr)
      have e2:g=Int.ofNat s+Int.ofNat k.succ*q:=(edivDecompose g _).trans (congrArg (fun u:Int=>u+Int.ofNat k.succ*q) hs)
      have hd:x=Int.ofNat (r+n.succ*s)+Int.ofNat (n.succ*k.succ)*q:=by
        calc
          _=Int.ofNat r+Int.ofNat n.succ*g:=e1
          _=Int.ofNat r+Int.ofNat n.succ*(Int.ofNat s+Int.ofNat k.succ*q):=congrArg (fun u:Int=>Int.ofNat r+Int.ofNat n.succ*u) e2
          _=(Int.ofNat r+Int.ofNat n.succ*Int.ofNat s)+(Int.ofNat n.succ*Int.ofNat k.succ)*q:=by
            rw [Peanlib.IntParityFour.intMulAddCF,←Peanlib.IntParityFour.intAddAssocCF,←intMulAssocCF]
          _=_:=rfl
      have B:r+n.succ*s<n.succ*k.succ:=Nat.lt_of_lt_of_le
        ((Nat.add_lt_add_right rlt (n.succ*s)).trans_eq (Nat.add_comm _ _))
        (Nat.mul_le_mul_left n.succ slt)
      exact (qRemUniquePACF S (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos k))) hd (Int.ofNat_nonneg _) (intNatLt.mpr B)).1

theorem fdivOfNatCF (x:Int) (m:Nat) : Int.fdiv x (Int.ofNat m)=x/Int.ofNat m := by
  cases x with
  | ofNat x=>cases x with
    | zero=>exact (congrArg Int.ofNat (zeroNatDivCF m)).symm
    | succ x=>rfl
  | negSucc x=>cases m <;> rfl

theorem fdivCompCF (S:NatSplitCert) (x:Int) {n k:Int} (hn:0≤n) (hk:0≤k) : Int.fdiv (Int.fdiv x n) k=Int.fdiv x (n*k) := by
  cases n with
  | negSucc a=>cases hn
  | ofNat a=>cases k with
    | negSucc b=>cases hk
    | ofNat b=>
      change Int.fdiv (Int.fdiv x (Int.ofNat a)) (Int.ofNat b)=Int.fdiv x (Int.ofNat (a*b))
      rw [fdivOfNatCF,fdivOfNatCF,fdivOfNatCF]
      exact edivCompNatCF S x a b

theorem mulEdivLeCF (S:NatSplitCert) (a c:Nat) (b:Int) :
    Int.ofNat a*(b/Int.ofNat c)≤(Int.ofNat a*b)/Int.ofNat c := by
  cases c with
  | zero=>
    rw [show b/Int.ofNat 0=0 from divZero b,show (Int.ofNat a*b)/Int.ofNat 0=0 from divZero _]
    change Int.ofNat (a*0)≤0
    rw [Nat.mul_zero]
    exact (Int.ofNat_nonneg 0)
  | succ c=>
    let q:=b/Int.ofNat c.succ
    obtain ⟨r,hr,rlt⟩:=remNatRepCF b c.succ Nat.noConfusion
    let v:=(a*r)/c.succ
    let s:=(a*r)%c.succ
    have e1:b=Int.ofNat r+Int.ofNat c.succ*q:=(edivDecompose b _).trans (congrArg (fun u:Int=>u+Int.ofNat c.succ*q) hr)
    have e2:Int.ofNat (a*r)=Int.ofNat s+Int.ofNat c.succ*Int.ofNat v:=congrArg Int.ofNat ((splitNat (Nat.succ_pos c) (a*r)).symm.trans (Nat.add_comm _ _))
    have hd:Int.ofNat a*b=Int.ofNat s+Int.ofNat c.succ*(Int.ofNat v+Int.ofNat a*q):=by
      calc
        _=Int.ofNat a*(Int.ofNat r+Int.ofNat c.succ*q):=congrArg (Int.mul (Int.ofNat a)) e1
        _=Int.ofNat (a*r)+Int.ofNat c.succ*(Int.ofNat a*q):=by
          rw [Peanlib.IntParityFour.intMulAddCF,←intMulAssocCF,intMulCommXCF (Int.ofNat a) (Int.ofNat c.succ),intMulAssocCF]
          rfl
        _=(Int.ofNat s+Int.ofNat c.succ*Int.ofNat v)+Int.ofNat c.succ*(Int.ofNat a*q):=congrArg (fun u:Int=>u+Int.ofNat c.succ*(Int.ofNat a*q)) e2
        _=_:=by rw [Peanlib.IntParityFour.intMulAddCF,Peanlib.IntParityFour.intAddAssocCF]
    have E:=(qRemUniquePACF S Nat.noConfusion hd (Int.ofNat_nonneg s) (intNatLt.mpr (Nat.mod_lt (a*r) (Nat.succ_pos c)))).1
    have L:=Peanlib.IntInterval.addLeNatCF (Int.ofNat a*q) (Nat.zero_le v)
    rw [show Int.ofNat a*q+Int.ofNat 0=Int.ofNat a*q from addZeroCF _,intAddCommCF (Int.ofNat a*q) (Int.ofNat v),E] at L
    exact L

theorem mulEdivLeSignedCF (S:NatSplitCert) {a:Int} (ha:0≤a) (b:Int) {c:Int} (hc:0≤c) :
    a*(b/c)≤(a*b)/c := by
  cases a with
  | negSucc a=>cases ha
  | ofNat a=>cases c with
    | negSucc c=>cases hc
    | ofNat c=>exact mulEdivLeCF S a c b

theorem ltAddBothCF (a b c:Int) : a+c<b+c↔a<b := by
  change ((b+c)-((a+c)+1)).NonNeg↔(b-(a+1)).NonNeg
  have e:(a+c)+1=(a+1)+c:=(Peanlib.IntParityFour.intAddAssocCF _ _ _).trans ((congrArg (Int.add a) (intAddCommCF c 1)).trans (Peanlib.IntParityFour.intAddAssocCF _ _ _).symm)
  rw [e,Peanlib.IntInterval.intSubAddBothCF]

theorem intSubSelfCF (a:Int) : a-a=0 := by
  cases a with
  | ofNat a=>cases a with
    | zero=>rfl
    | succ a=>change Int.subNatNat a.succ a.succ=0;exact Int.subNatNat_self _
  | negSucc a=>change Int.subNatNat a.succ a.succ=0;exact Int.subNatNat_self _

theorem betweenNonDvdCF (S:NatSplitCert) (x:Int) {d:Int} (hd:0<d) :
    (∃ k:Int,d*k<x∧x<d*(k+1))↔¬d∣x := by
  cases d with
  | negSucc m=>cases hd
  | ofNat m=>
    have hp:0<m:=intNatLt.mp hd
    have hm:=Nat.ne_of_gt hp
    constructor
    · rintro ⟨k,hl,hu⟩ hdvd
      let t:=x-Int.ofNat m*k
      have L:= (ltAddBothCF (Int.ofNat m*k) x (-(Int.ofNat m*k))).mpr hl
      change Int.ofNat m*k-Int.ofNat m*k<t at L
      rw [intSubSelfCF] at L
      have U:=(ltAddBothCF x (Int.ofNat m*(k+1)) (-(Int.ofNat m*k))).mpr hu
      rw [Peanlib.IntParityFour.intMulAddCF,intMulOneCF] at U
      change t<(Int.ofNat m*k+Int.ofNat m)-Int.ofNat m*k at U
      rw [Peanlib.IntFibRec.signedSubSumLeftCF] at U
      have tNonneg:0≤t:=by
        cases ht:t with
        | negSucc a=>rw [ht] at L;cases L
        | ofNat a=>exact Int.ofNat_nonneg _
      have E:= (qRemUniquePACF S hm (Peanlib.IntParityFour.intSubAddCF x (Int.ofNat m*k)).symm tNonneg U).2
      rw [dvdRemZero _ _ hdvd] at E
      change t=0 at E
      rw [E] at L
      exact (by cases L)
    · intro h
      let k:=x/Int.ofNat m
      obtain ⟨r,hr,rlt⟩:=remNatRepCF x m hm
      have E:x=Int.ofNat r+Int.ofNat m*k:=(edivDecompose x _).trans (congrArg (fun u:Int=>u+Int.ofNat m*k) hr)
      have rz:r≠0:=by
        intro z
        rw [z] at E
        change x=0+Int.ofNat m*k at E
        rw [zeroAddCF] at E
        exact h ⟨k,E⟩
      refine ⟨k,?_,?_⟩
      · have H:=Peanlib.IntInterval.addLtNatCF (Int.ofNat m*k) (Nat.pos_of_ne_zero rz)
        rw [show Int.ofNat m*k+Int.ofNat 0=Int.ofNat m*k from addZeroCF _,intAddCommCF (Int.ofNat m*k) (Int.ofNat r),←E] at H
        exact H
      · have H:=Peanlib.IntInterval.addLtNatCF (Int.ofNat m*k) rlt
        have W:Int.ofNat m*k+Int.ofNat m=Int.ofNat m*(k+1):=
          (congrArg (fun u:Int=>Int.ofNat m*k+u) (intMulOneCF (Int.ofNat m)).symm).trans (Peanlib.IntParityFour.intMulAddCF (Int.ofNat m) k 1).symm
        rw [intAddCommCF (Int.ofNat m*k) (Int.ofNat r),←E,W] at H
        exact H
end Peanlib.IntInitPrime
#print axioms Peanlib.IntInitPrime.notPrimeMulCF
#print axioms Peanlib.IntInitPrime.succDvdSplitCF
#print axioms Peanlib.IntInitPrime.natCastDivModCF
#print axioms Peanlib.IntInitPrime.natPowAddCF
#print axioms Peanlib.IntInitPrime.natSuccDvdSplitCF
#print axioms Peanlib.Compare.mulAssoc
#print axioms Nat.mul_comm
#print axioms Nat.mul_pos
#print axioms Nat.pow
#print axioms Nat.instDvd

#print axioms Peanlib.IntInitPrime.natModLtCF

#print axioms Peanlib.IntInitPrime.fdivCompCF

#print axioms Peanlib.IntInitPrime.mulEdivLeSignedCF

#print axioms Peanlib.IntInitPrime.betweenNonDvdCF
