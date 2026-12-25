import ZModXgcdSupport
import IntFibRecSupport
import DivFinalSupport
import IntXgcdReplay_gcd_zero_left
namespace Peanlib.IntXgcd
open Peanlib.ZModInt Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.IntFibRec Peanlib.SignedMagnitude
def gcdGraph (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d,nDvd d a→nDvd d b→nDvd d g))
def GcdZeroCert : Prop := ∀ b:Nat,gcdGraph 0 b b
def GcdStepCert : Prop := ∀ a b r g:Nat,nRem b a r→gcdGraph r a g→gcdGraph a b g
def GcdGreatestCert : Prop := ∀ a b c:Nat,nDvd c a→nDvd c b→(∀ d,nDvd d a→nDvd d b→nDvd d c)→∀ g,gcdGraph a b g→c=g
def GcdScaleCert : Prop := ∀ a b g k:Nat,gcdGraph a b g→gcdGraph (k*a) (k*b) (k*g)
theorem xrunGcdCF (H:GcdStepCert) (B:GcdZeroCert) (fuel r:Nat) (h:r<fuel) (s t:Int) (b:Nat) (u v:Int) :
    gcdGraph r b (xrun fuel r h s t b u v).1 := by
  induction fuel generalizing r s t b u v with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih=>
    cases r with
    | zero=>exact B b
    | succ r=>
      have lt:=Nat.lt_of_lt_of_le (Nat.mod_lt b (Nat.succ_pos r)) (Nat.le_of_lt_succ h)
      exact H r.succ b (b%r.succ) _ ((nmodIff _ _ _).mpr rfl) (ih (b%r.succ) lt (u-(b/r.succ:Int)*s) (v-(b/r.succ:Int)*t) r.succ s t)
theorem xgcdFirstCF (H:GcdStepCert) (B:GcdZeroCert) (x y:Nat) (s t u v:Int) : (Nat.xgcdAux x s t y u v).1=Nat.gcd x y := by
  rw [xgcdRunEq]
  exact (nGcdIff _ _ _).mp (xrunGcdCF H B _ _ _ _ _ _ _ _)
theorem signedBezoutCF (H:XgcdStepCert) (x y:Int) : Int.ofNat (Int.gcd x y)=x*Int.gcdA x y+y*Int.gcdB x y := by
  cases x with
  | ofNat x=>cases y with
    | ofNat y=>exact intGcdBezoutCF H x y
    | negSucc y=>
      change Int.ofNat (Nat.gcd x y.succ)=Int.ofNat x*Nat.gcdA x y.succ+(-Int.ofNat y.succ)*(-Nat.gcdB x y.succ)
      rw [negPairMulNatCF]
      exact intGcdBezoutCF H x y.succ
  | negSucc x=>cases y with
    | ofNat y=>
      change Int.ofNat (Nat.gcd x.succ y)=(-Int.ofNat x.succ)*(-Nat.gcdA x.succ y)+Int.ofNat y*Nat.gcdB x.succ y
      rw [negPairMulNatCF]
      exact intGcdBezoutCF H x.succ y
    | negSucc y=>
      change Int.ofNat (Nat.gcd x.succ y.succ)=(-Int.ofNat x.succ)*(-Nat.gcdA x.succ y.succ)+(-Int.ofNat y.succ)*(-Nat.gcdB x.succ y.succ)
      rw [negPairMulNatCF,negPairMulNatCF]
      exact intGcdBezoutCF H x.succ y.succ
theorem castAbsDvdCF (n:Nat) (a:Int) : n∣a.natAbs↔(n:Int)∣a :=
  ⟨absDvdBackwardCF (a:=Int.ofNat n) (b:=a),absDvdForwardCF (a:=Int.ofNat n) (b:=a)⟩
theorem gcdDvdLeftCF (a b:Int) : (Int.gcd a b:Int)∣a :=
  (castAbsDvdCF _ _).mp (gcdGreatest a.natAbs b.natAbs).1
theorem gcdDvdRightCF (a b:Int) : (Int.gcd a b:Int)∣b :=
  (castAbsDvdCF _ _).mp (gcdGreatest a.natAbs b.natAbs).2.1
theorem gcdGreatestSignedCF (H:GcdGreatestCert) {a b d:Int} (h0:0≤d) (ha:d∣a) (hb:d∣b)
    (h:∀ e:Int,e∣a→e∣b→e∣d) : d=Int.ofNat (Int.gcd a b) := by
  have ha0:=absDvdForwardCF ha
  have hb0:=absDvdForwardCF hb
  have hd:∀ n:Nat,nDvd n a.natAbs→nDvd n b.natAbs→nDvd n d.natAbs := by
    intro n na nb
    exact (nDvdIff _ _).mpr ((castAbsDvdCF n d).mpr (h (n:Int) ((castAbsDvdCF _ _).mp ((nDvdIff _ _).mp na)) ((castAbsDvdCF _ _).mp ((nDvdIff _ _).mp nb))))
  have eq:=H a.natAbs b.natAbs d.natAbs ((nDvdIff _ _).mpr ha0) ((nDvdIff _ _).mpr hb0) hd _ ((nGcdIff _ _ _).mpr rfl)
  exact (natAbs_cast_nonneg_cf h0).symm.trans (congrArg Int.ofNat eq)
theorem natAddMulCF (a b c:Nat) : (a+b)*c=a*c+b*c := by
  induction c with
  | zero=>rfl
  | succ c ih=>rw [Nat.mul_succ,Nat.mul_succ a,Nat.mul_succ b,ih];exact Nat.add_add_add_comm _ _ _ _
theorem rawAddMulCF (a b c:Code) : rawMul (rawAdd a b) c=rawAdd (rawMul a c) (rawMul b c) := by
  cases a with | mk ap an=>
  cases b with | mk bp bn=>
  cases c with | mk cp cn=>
  unfold rawAdd rawMul
  apply congrArg₂ Code.mk <;>
    rw [natAddMulCF,natAddMulCF] <;> exact Nat.add_add_add_comm _ _ _ _
theorem intAddMulCF (a b c:Int) : (a+b)*c=a*c+b*c := by
  let A:=encode a;let B:=encode b;let C:=encode c
  exact (mul_correct _ _ (add_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).symm.trans
    ((congrArg decode (rawAddMulCF A B C)).trans (add_correct _ _ (mul_correct _ _ (decode_encode a) (decode_encode c)) (mul_correct _ _ (decode_encode b) (decode_encode c))))
theorem addDvdCF {d a b:Int} (ha:d∣a) (hb:d∣b) : d∣a+b := by
  obtain ⟨u,hu⟩:=ha
  obtain ⟨v,hv⟩:=hb
  exact ⟨u+v,(congrArg₂ (fun x y:Int=>x+y) hu hv).trans ((intMulCommXCF d (u+v)).trans ((intAddMulCF u v d).trans (congrArg₂ (fun x y:Int=>x+y) (intMulCommXCF u d) (intMulCommXCF v d)))).symm⟩
theorem dvdMulRightCF {d a:Int} (ha:d∣a) (b:Int) : d∣a*b := by
  obtain ⟨u,h⟩:=ha
  exact ⟨u*b,(congrArg (fun x:Int=>x*b) h).trans (intMulAssocCF _ _ _)⟩
theorem gcdDvdLinearCF (H:XgcdStepCert) {a b:Int} {n:Nat} : Int.gcd a b∣n↔∃ x y:Int,Int.ofNat n=a*x+b*y := by
  constructor
  · intro h;obtain ⟨k,hk⟩:=h
    refine ⟨Int.gcdA a b*Int.ofNat k,Int.gcdB a b*Int.ofNat k,?_⟩
    exact (congrArg Int.ofNat hk).trans ((congrArg (fun z:Int=>z*Int.ofNat k) (signedBezoutCF H a b)).trans ((intAddMulCF _ _ _).trans (congrArg₂ (fun x y:Int=>x+y) (intMulAssocCF _ _ _) (intMulAssocCF _ _ _))))
  · rintro ⟨x,y,h⟩
    exact absDvdForwardCF (h.symm ▸ addDvdCF (dvdMulRightCF (gcdDvdLeftCF a b) x) (dvdMulRightCF (gcdDvdRightCF a b) y))

theorem gcdScaleCF (H:GcdScaleCert) (a b k:Nat) : Nat.gcd (k*a) (k*b)=k*Nat.gcd a b :=
  ((nGcdIff _ _ _).mp (H a b _ k ((nGcdIff _ _ _).mpr rfl))).symm
theorem existsGcdOneCF (H:GcdScaleCert) {a b:Int} (hg:0<Int.gcd a b) :
    ∃ m n:Int,Int.gcd m n=1 ∧ a=m*Int.ofNat (Int.gcd a b) ∧ b=n*Int.ofNat (Int.gcd a b) := by
  let g:=Int.gcd a b
  let m:=a/(g:Int)
  let n:=b/(g:Int)
  have ha:a=(g:Int)*m:=edivExact _ _ (gcdDvdLeftCF a b)
  have hb:b=(g:Int)*n:=edivExact _ _ (gcdDvdRightCF a b)
  have aa:a.natAbs=g*m.natAbs:=(congrArg Int.natAbs ha).trans (natAbsMulCF _ _)
  have ab:b.natAbs=g*n.natAbs:=(congrArg Int.natAbs hb).trans (natAbsMulCF _ _)
  have gq:g=g*Int.gcd m n:=by
    change Nat.gcd a.natAbs b.natAbs=g*Nat.gcd m.natAbs n.natAbs
    rw [aa,ab,gcdScaleCF H]
  have h1:g*Int.gcd m n=g*1:=gq.symm.trans (Nat.mul_one g).symm
  exact ⟨m,n,mulCancel hg h1,ha.trans (intMulCommXCF _ _),hb.trans (intMulCommXCF _ _)⟩
theorem existsGcdOnePrimeCF (H:GcdScaleCert) {a b:Int} (hg:0<Int.gcd a b) :
    ∃ (g:Nat) (m n:Int),0<g ∧ Int.gcd m n=1 ∧ a=m*(g:Int) ∧ b=n*(g:Int) := by
  obtain ⟨m,n,hm,ha,hb⟩:=existsGcdOneCF H hg
  exact ⟨Int.gcd a b,m,n,hg,hm,ha,hb⟩
theorem gcdPosOfLeftCF {a:Int} (b:Int) (ha:a≠0) : 0<Int.gcd a b := by
  cases h:Int.gcd a b with
  | zero=>
    have d:0∣a.natAbs:=h ▸ (gcdGreatest a.natAbs b.natAbs).1
    obtain ⟨k,hk⟩:=d
    exact False.elim (ha ((natAbsZeroCF a).mp (hk.trans (Nat.zero_mul _))))
  | succ n=>exact Nat.zero_lt_succ _
theorem gcdNonzeroCF (H:GcdZeroCert) {a b:Int} (h:Int.gcd a b≠0) : a≠0∨b≠0 := by
  by_cases ha:a=0
  · subst a
    apply Or.inr
    intro hb;subst b
    exact h (((nGcdIff 0 0 0).mp (H 0)).symm)
  · exact Or.inl ha
def linearPos (a b:Int) (n:Nat) : Prop := 0<n ∧ ∃ x y:Int,Int.ofNat n=a*x+b*y
theorem gcdLeastLinearCF (H:XgcdStepCert) {a b:Int} (ha:a≠0) :
    linearPos a b (Int.gcd a b) ∧ ∀ n:Nat,linearPos a b n→Int.gcd a b≤n := by
  constructor
  · exact ⟨gcdPosOfLeftCF b ha,⟨Int.gcdA a b,Int.gcdB a b,signedBezoutCF H a b⟩⟩
  · rintro n ⟨hn,hxy⟩
    exact dvdSmaller ((gcdDvdLinearCF H).mpr hxy) (Nat.ne_of_gt hn)
end Peanlib.IntXgcd
#print axioms Peanlib.IntXgcd.xrunGcdCF
#print axioms Peanlib.IntXgcd.xgcdFirstCF
#print axioms Peanlib.IntXgcd.signedBezoutCF
#print axioms Peanlib.IntXgcd.gcdGreatestSignedCF
#print axioms Peanlib.IntXgcd.gcdDvdLinearCF

#print axioms Peanlib.IntXgcd.rawAddMulCF
#print axioms Peanlib.IntXgcd.intAddMulCF
#print axioms Peanlib.IntXgcd.addDvdCF
#print axioms Peanlib.IntXgcd.dvdMulRightCF

#print axioms Peanlib.IntXgcd.existsGcdOneCF
#print axioms Peanlib.IntXgcd.existsGcdOnePrimeCF
#print axioms Peanlib.IntXgcd.gcdNonzeroCF
#print axioms Peanlib.IntXgcd.gcdLeastLinearCF
