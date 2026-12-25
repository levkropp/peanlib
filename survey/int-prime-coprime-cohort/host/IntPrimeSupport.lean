import Mathlib.RingTheory.Int.Basic
import IntXgcdSupport
import IntUnitSupport
import ZModFactorSupport
import ZModMapSupport
import IntParitySupport
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
namespace Peanlib.IntPrime
open Peanlib.ZModInt Peanlib.SignedMagnitude Peanlib.SignedBits Peanlib.SignedDiv Peanlib.IntUnit Peanlib.IntXgcd Peanlib.Compare Peanlib.IntParity

def iPrime (p:Int) : Prop := p≠0 ∧ ¬iUnit p ∧ ∀ a b:Int,p∣a*b→p∣a∨p∣b

theorem absPowCF (S:NatSplitCert) (a:Int) (k:Nat) : (Int.pow a k).natAbs=Nat.pow a.natAbs k := by
  induction k with
  | zero=>rw [intPowZeroCF];rfl
  | succ k ih=>rw [intPowSuccCF S,natAbsMulCF,ih];rfl

theorem primeDvdPowNatCF (S:NatSplitCert) (C:XgcdStepCert) (p n k:Nat) (hp:znatPrime p) (h:p∣Nat.pow n k) : p∣n := by
  induction k with
  | zero=>
    have le:p≤1:=dvdSmaller h Nat.noConfusion
    exact False.elim (Nat.not_lt_of_ge le (znatPrimeLowerCF p hp))
  | succ k ih=>
    change p∣Nat.pow n k*n at h
    cases primeDvdMulXCF S C p _ _ hp h with
    | inl h=>exact ih h
    | inr h=>exact h

theorem primeDvdMulSignedCF (S:NatSplitCert) (C:XgcdStepCert) {m n:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣m*n) : p∣m.natAbs∨p∣n.natAbs := by
  have E:= (castAbsDvdCF p (m*n)).mpr h
  rw [natAbsMulCF] at E
  exact primeDvdMulXCF S C p _ _ hp E

theorem primeDvdMulSignedCastCF (S:NatSplitCert) (C:XgcdStepCert) {m n:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣m*n) : Int.ofNat p∣m∨Int.ofNat p∣n :=
  (primeDvdMulSignedCF S C hp h).elim (fun h=>Or.inl ((castAbsDvdCF p m).mp h)) (fun h=>Or.inr ((castAbsDvdCF p n).mp h))

theorem primeDvdPowSignedCF (S:NatSplitCert) (C:XgcdStepCert) {n:Int} {k p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣Int.pow n k) : p∣n.natAbs := by
  have E:=(castAbsDvdCF p (Int.pow n k)).mpr h
  rw [absPowCF S] at E
  exact primeDvdPowNatCF S C p n.natAbs k hp E

theorem primeDvdPowSignedCastCF (S:NatSplitCert) (C:XgcdStepCert) {n:Int} {k p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣Int.pow n k) : Int.ofNat p∣n :=
  (castAbsDvdCF p n).mp (primeDvdPowSignedCF S C hp h)

theorem primeTwoOrCF (S:NatSplitCert) (C:XgcdStepCert) {m:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣2*Int.pow m 2) : p=2∨p∣m.natAbs := by
  cases primeDvdMulSignedCF S C hp h with
  | inl h2=>exact Or.inl (Nat.le_antisymm (dvdSmaller h2 Nat.noConfusion) (znatPrimeLowerCF p hp))
  | inr hm=>
    rw [absPowCF S] at hm
    exact Or.inr (primeDvdPowNatCF S C p m.natAbs 2 hp hm)

theorem coprimeGcdSignedCF (C:XgcdStepCert) (a b:Int) : icoprimeX a b↔Nat.gcd a.natAbs b.natAbs=1 := by
  constructor
  · rintro ⟨u,v,h⟩
    have e:1=a*u+b*v:=h.symm.trans (congrArg₂ (fun x y:Int=>x+y) (intMulCommXCF u a) (intMulCommXCF v b))
    obtain ⟨q,hq⟩:=(gcdDvdLinearCF C (a:=a) (b:=b) (n:=1)).mpr ⟨u,v,e⟩
    exact (znatUnitOneCF _).mp ⟨⟨_,q,hq.symm,(Nat.mul_comm _ _).trans hq.symm⟩,rfl⟩
  · intro h
    have E:=signedBezoutCF C a b
    change Int.ofNat (Nat.gcd a.natAbs b.natAbs)=_ at E
    rw [h] at E
    exact ⟨Int.gcdA a b,Int.gcdB a b,(congrArg₂ (fun x y:Int=>x+y) (intMulCommXCF _ _) (intMulCommXCF _ _)).trans E.symm⟩

theorem intPrimeIffCF (S:NatSplitCert) (C:XgcdStepCert) (p:Int) : iPrime p↔znatPrime p.natAbs := by
  constructor
  · intro h
    refine ⟨fun u=>h.2.1 ((intUnitMagCF S C p).mpr ((znatUnitOneCF _).mp u)),?_⟩
    intro a b e
    have nz:p.natAbs≠0:=fun e=>h.1 ((natAbsZeroCF _).mp e)
    have an:a≠0:=fun z=>nz (e.trans (by rw [z,Nat.zero_mul]))
    have bn:b≠0:=fun z=>nz (e.trans (by rw [z,Nat.mul_zero]))
    have D:p∣Int.ofNat a*Int.ofNat b:= (dvdMagnitudeCF p _).mpr (e ▸ dvdSelf (a*b))
    cases h.2.2 _ _ D with
    | inl ha=>
      have G:p.natAbs∣a:=(dvdMagnitudeCF p (Int.ofNat a)).mp ha
      have L:p.natAbs=a:=Nat.le_antisymm (dvdSmaller G an) (dvdSmaller ⟨b,e⟩ nz)
      have B:b=1:=mulCancel (Nat.pos_of_ne_zero an) ((L.symm.trans e).symm.trans (Nat.mul_one a).symm)
      exact Or.inr ((znatUnitOneCF b).mpr B)
    | inr hb=>
      have G:p.natAbs∣b:=(dvdMagnitudeCF p (Int.ofNat b)).mp hb
      have eb:p.natAbs=b*a:=e.trans (Nat.mul_comm _ _)
      have L:p.natAbs=b:=Nat.le_antisymm (dvdSmaller G bn) (dvdSmaller ⟨a,eb⟩ nz)
      have A:a=1:=mulCancel (Nat.pos_of_ne_zero bn) ((L.symm.trans eb).symm.trans (Nat.mul_one b).symm)
      exact Or.inl ((znatUnitOneCF a).mpr A)
  · intro h
    refine ⟨?_,fun u=>h.not_isUnit ((znatUnitOneCF _).mpr ((intUnitMagCF S C p).mp u)),?_⟩
    · intro e
      have z:p.natAbs=0:=congrArg Int.natAbs e
      exact Nat.not_lt_of_ge (Nat.le_of_eq z) (Nat.lt_trans (Nat.zero_lt_succ _) (znatPrimeLowerCF _ h))
    · intro a b d
      have E:=(dvdMagnitudeCF p (a*b)).mp d
      rw [natAbsMulCF] at E
      exact (primeDvdMulXCF S C _ _ _ h E).elim (fun e=>Or.inl ((dvdMagnitudeCF p a).mpr e)) (fun e=>Or.inr ((dvdMagnitudeCF p b).mpr e))

theorem existsPrimeSignedCF (S:NatSplitCert) (C:XgcdStepCert) {n:Int} (hn:n.natAbs≠1) : ∃ p:Int,iPrime p∧p∣n := by
  cases h:n.natAbs with
  | zero=>
    have P:znatPrime 2:=primeFromNoSmallXCF 2 (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) (by
      rintro ⟨d,hd,hd1,_⟩
      exact Nat.not_lt_of_ge hd1 hd)
    exact ⟨2,(intPrimeIffCF S C 2).mpr P,(castAbsDvdCF 2 n).mp (h ▸ dvdToZero 2)⟩
  | succ m=>
    cases m with
    | zero=>exact False.elim (hn h)
    | succ k=>
      obtain ⟨p,hp,hd⟩:=primeDivisorExistsXCF k.succ.succ (Nat.succ_lt_succ (Nat.succ_pos k))
      exact ⟨Int.ofNat p,(intPrimeIffCF S C _).mpr hp,(castAbsDvdCF p n).mp (h ▸ hd)⟩

theorem natPrimeExistsNotOneCF {n:Nat} (hn:n≠1) : ∃ p:Nat, znatPrime p∧p∣n := by
  cases n with
  | zero=>
    exact ⟨2,primeFromNoSmallXCF 2 (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) (by rintro ⟨d,hl,hm,_⟩;exact Nat.not_lt_of_ge hm hl),dvdToZero 2⟩
  | succ n=>cases n with
    | zero=>exact False.elim (hn rfl)
    | succ n=>exact primeDivisorExistsXCF _ (Nat.succ_lt_succ (Nat.succ_pos n))

theorem natDvdOneCF {a:Nat} (h:a∣1) : a=1 := by
  obtain ⟨q,e⟩:=h
  exact (znatUnitOneCF _).mp ⟨⟨_,q,e.symm,(Nat.mul_comm _ _).trans e.symm⟩,rfl⟩

theorem gcdNeOneMulCF (S:NatSplitCert) (C:XgcdStepCert) {a:Int} {m n:Nat} :
  Int.gcd a (Int.ofNat m*Int.ofNat n)≠1↔Int.gcd a (Int.ofNat m)≠1∨Int.gcd a (Int.ofNat n)≠1 := by
  change Nat.gcd a.natAbs (m*n)≠1↔Nat.gcd a.natAbs m≠1∨Nat.gcd a.natAbs n≠1
  constructor
  · intro h
    obtain ⟨p,hp,d⟩:=natPrimeExistsNotOneCF h
    have G:=gcdGreatest a.natAbs (m*n)
    have da:=dvdComposes d G.1
    have dm:=dvdComposes d G.2.1
    cases primeDvdMulXCF S C p m n hp dm with
    | inl hm=>
      exact Or.inl (fun e=>Nat.not_lt_of_ge (dvdSmaller (e ▸ (gcdGreatest a.natAbs m).2.2 p da hm) Nat.noConfusion) (znatPrimeLowerCF p hp))
    | inr hn=>
      exact Or.inr (fun e=>Nat.not_lt_of_ge (dvdSmaller (e ▸ (gcdGreatest a.natAbs n).2.2 p da hn) Nat.noConfusion) (znatPrimeLowerCF p hp))
  · intro h e
    cases h with
    | inl h=>
      have G:=gcdGreatest a.natAbs m
      have d:Nat.gcd a.natAbs m∣m*n:=dvdComposes G.2.1 ⟨n,rfl⟩
      exact h (natDvdOneCF (e ▸ (gcdGreatest a.natAbs (m*n)).2.2 _ G.1 d))
    | inr h=>
      have G:=gcdGreatest a.natAbs n
      have d:Nat.gcd a.natAbs n∣m*n:=dvdComposes G.2.1 ⟨m,Nat.mul_comm _ _⟩
      exact h (natDvdOneCF (e ▸ (gcdGreatest a.natAbs (m*n)).2.2 _ G.1 d))

theorem negOddRemainderCF (n:Nat) : (¬∀ k:Nat,n=2*k+1→False) ↔ n%2=1 :=
  ⟨fun h=>Decidable.byContradiction (fun no=>h (fun k e=>no ((natOddModCF n).mp ⟨k,e⟩))),fun h no=>let ⟨k,e⟩:=(natOddModCF n).mpr h;no k e⟩
end Peanlib.IntPrime
#print axioms Peanlib.IntPrime.iPrime
#print axioms Peanlib.IntPrime.primeDvdMulSignedCF
#print axioms Peanlib.IntPrime.primeDvdPowSignedCF
#print axioms Peanlib.IntPrime.primeTwoOrCF
#print axioms Peanlib.IntPrime.coprimeGcdSignedCF
#print axioms Peanlib.IntPrime.intPrimeIffCF
#print axioms Peanlib.IntPrime.existsPrimeSignedCF

#print axioms Peanlib.IntPrime.gcdNeOneMulCF
#print axioms Peanlib.IntPrime.negOddRemainderCF
