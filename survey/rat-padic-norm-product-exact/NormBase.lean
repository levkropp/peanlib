import NormBasicReplay
import ZPowSupport
import Mathlib.NumberTheory.Padics.PadicNorm
import Lean.Elab.Command
namespace Peanlib.PadicNormExact
open Peanlib.Compare Peanlib.RatValuation
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Pow (a n x:Nat) := nTrace (fun _ x=>x*a) n x
abbrev Total := ∀ a n:Nat,nEx (Pow a n)
abbrev OneLaw := ∀ p e:Nat,Peanlib.ValuationView.nVal p 1 e→e=0
abbrev SelfLaw := ∀ p:Nat,nle 2 p→∀ e:Nat,Peanlib.ValuationView.nVal p p e→e=1
abbrev DistinctLaw := ∀ p q:Nat,nPrime p→nPrime q→p≠q→∀ e:Nat,Peanlib.ValuationView.nVal p q e→e=0
abbrev SmallLaw := ∀ p n:Nat,nle p 1→∀ e:Nat,Peanlib.ValuationView.nVal p n e→e=0
abbrev PosLaw := ∀ p:Nat,nle 1 p→∀ n x:Nat,Pow p n x→nle 1 x
abbrev MonoLaw := ∀ p n m x y:Nat,nle 1 p→nle n m→Pow p n x→Pow p m y→nle x y
abbrev StrictLaw := ∀ p n m x y:Nat,nle 2 p→nle n.succ m→Pow p n x→Pow p m y→nle x.succ y
abbrev PowDiv (p n k:Nat) := ∀ x:Nat,Pow p k x→nDvd x n
abbrev ValLow (p n k:Nat) := ∀ e:Nat,Peanlib.ValuationView.nVal p n e→nle k e
abbrev DvdLaw := ∀ p n k:Nat,nPrime p→n≠0→nPair (PowDiv p n k→ValLow p n k) (ValLow p n k→PowDiv p n k)
abbrev Bundle:=nPair Total (nPair OneLaw (nPair SelfLaw (nPair DistinctLaw (nPair SmallLaw (nPair PosLaw (nPair MonoLaw (nPair StrictLaw DvdLaw)))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `NormBasicReplay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.PadicNormExact.Bundle
  let expanded ← Lean.Meta.whnf ty
  let .ok true := Kernel.isDefEq env {} raw.type expanded | throwError "norm arithmetic PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PadicNormExact.laws,levelParams:=[],type:=ty,value:=mkConst `NormBasicReplay.exportedNegative})

theorem total : Total := fun a n no=>laws (fun f _=>f a n no)
theorem valGraph (p n:Nat) : Peanlib.ValuationView.nVal p n (V p n) := (Peanlib.ValuationView.nValIff total p n _).mpr rfl
theorem powGraph (p n:Nat) : Pow p n (Nat.pow p n) := (nPowerIff total p n _).mpr rfl
abbrev Prime := Peanlib.MathlibView.prime
theorem primeGraph (p:Nat) (hp:Prime p) : nPrime p := (nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp)
theorem primeLower (p:Nat) (hp:Prime p) : 1<p := Peanlib.MathlibView.lower p hp

theorem vOne (p:Nat) : V p 1=0 := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ r;apply r;intro v _;exact bad (v p _ (valGraph p 1))
theorem vSelf {p:Nat} (hp:1<p) : V p p=1 := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ r;apply r;intro _ r;apply r;intro v _;exact bad (v p ((nltIff _ _).mpr hp) _ (valGraph p p))
theorem vDistinct {p q:Nat} (hp:Prime p) (hq:Prime q) (hne:p≠q) : V p q=0 := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro v _;exact bad (v p q (primeGraph p hp) (primeGraph q hq) hne _ (valGraph p q))
theorem vSmall {p:Nat} (hp:p≤1) (n:Nat) : V p n=0 := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro v _;exact bad (v p n ((nleIff _ _).mpr hp) _ (valGraph p n))
theorem powPosPA {p:Nat} (hp:0<p) (n:Nat):0<Nat.pow p n := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro v _;exact bad ((nltIff _ _).mp (v p ((nltIff _ _).mpr hp) n _ (powGraph p n)))
theorem powMonoPA {p n m:Nat} (hp:0<p) (h:n≤m):Nat.pow p n≤Nat.pow p m := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro v _;exact bad ((nleIff _ _).mp (v p n m _ _ ((nltIff _ _).mpr hp) ((nleIff _ _).mpr h) (powGraph p n) (powGraph p m)))
theorem powStrictPA {p n m:Nat} (hp:1<p) (h:n<m):Nat.pow p n<Nat.pow p m := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro v _;exact bad ((nltIff _ _).mp (v p n m _ _ ((nltIff _ _).mpr hp) ((nltIff _ _).mpr h) (powGraph p n) (powGraph p m)))
theorem powDvdVal {p n k:Nat} (hp:Prime p) (hn:n≠0) : Nat.pow p k ∣ n ↔ k≤V p n := by
  constructor
  · intro h
    have gp : PowDiv p n k := fun x hx=>(nDvdIff _ _).mpr (((nPowerIff total _ _ _).mp hx).symm ▸ h)
    apply Decidable.byContradiction;intro bad
    apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ v
    apply v p n k (primeGraph p hp) hn;intro f _
    exact bad ((nleIff _ _).mp (f gp _ (valGraph p n)))
  · intro h
    have vl : ValLow p n k := fun e he=>(nleIff _ _).mpr (((Peanlib.ValuationView.nValIff total p n e).mp he).symm ▸ h)
    apply (nDvdIff _ _).mp;intro no
    apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ v
    apply v p n k (primeGraph p hp) hn;intro _ f
    exact f vl _ (powGraph p k) no

abbrev rzero := rnat 0
abbrev rone := rnat 1
abbrev rlt (x y:Rat):Prop := x.blt y=true
abbrev rle (x y:Rat):Prop := y.blt x=false

def norm (p:Nat) (q:Rat) : Rat := if q=rzero then rzero else rzpow (rnat p) (Int.neg (R p q))

theorem intCastNonzero {z:Int} (hz:z≠0) : rint z≠rzero := fun h=>hz (congrArg Rat.num h)
theorem powNatFields (p n:Nat) : rpow (rnat p) n=rnat (Nat.pow p n) := by
  apply ratFields
  · exact ofNatPow p n
  · change Nat.pow 1 n=1
    exact Nat.one_pow _
theorem invNatFields {a:Nat} (ha:0<a) : (rinv (rnat a)).num=Int.ofNat 1 ∧ (rinv (rnat a)).den=a := by
  cases a with
  | zero=>exact False.elim (Nat.not_lt_zero _ ha)
  | succ a=>
    unfold rinv
    have hneg : ¬(rnat (a+1)).num<0 := intNatNotNeg _
    have hpos : 0<(rnat (a+1)).num := intNatPos _
    rw [dif_neg hneg,dif_pos hpos]
    exact ⟨rfl,rfl⟩
theorem invOne : rinv rone=rone := by apply ratFields <;> rfl

theorem valInt (p:Nat) (z:Int) : R p (rint z)=Int.ofNat (V p z.natAbs) := by
  unfold R;change Int.ofNat (V p z.natAbs)-Int.ofNat (V p 1)=Int.ofNat (V p z.natAbs)
  rw [vOne];exact intOfNatSubZero _

theorem normInt {p:Nat} {z:Int} (hz:z≠0) : norm p (rint z)=rinv (rnat (Nat.pow p (V p z.natAbs))) := by
  unfold norm;rw [if_neg (intCastNonzero hz),valInt]
  cases h : V p z.natAbs with
  | zero=>
    change rpow (rnat p) 0=rinv (rnat (Nat.pow p 0))
    rw [powNatFields]
    exact invOne.symm
  | succ k=>
    change rinv (rpow (rnat p) (k+1))=rinv (rnat (Nat.pow p (k+1)))
    rw [powNatFields]

theorem normNat {p n:Nat} (hn:n≠0) : norm p (rnat n)=rinv (rnat (Nat.pow p (V p n))) := normInt (p:=p) (z:=Int.ofNat n) (fun e=>hn (Int.ofNat.inj e))

theorem exactOne : ∀ p:Nat,norm p rone=rone := by
  intro p
  rw [normNat (p:=p) (n:=1) (Nat.noConfusion),vOne]
  exact invOne

theorem exactSelf : ∀ {p:Nat},1<p→norm p (rnat p)=rinv (rnat p) := by
  intro p hp
  have zp : Int.ofNat p≠0 := fun h=>Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) hp) (Int.ofNat.inj h)
  rw [normNat (p:=p) (n:=p) (Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) hp)),vSelf hp]
  exact congrArg (fun n=>rinv (rnat n)) (Nat.one_mul p)

theorem exactSelfPrime : ∀ {p:Nat} [_hp:Fact (Prime p)],norm p (rnat p)=rinv (rnat p) := by intro p hp; exact exactSelf (primeLower p hp.out)

theorem exactDistinct : ∀ {p q:Nat} [_hp:Fact (Prime p)] [_hq:Fact (Prime q)],p≠q→norm p (rnat q)=rone := by
  intro p q hp hq h
  have zq : Int.ofNat q≠0 := fun e=>Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) (primeLower q hq.out)) (Int.ofNat.inj e)
  rw [normNat (p:=p) (n:=q) (Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) (primeLower q hq.out))),vDistinct hp.out hq.out h]
  exact invOne

-- Compare a positive reciprocal against one by its canonical numerator/denominator.
theorem natIntLt (a b:Nat) : Int.ofNat a < Int.ofNat b ↔ a<b := by
  change (Int.subNatNat b (a+1)).NonNeg ↔ a+1≤b
  constructor
  · intro h
    by_cases ord:a+1≤b
    · exact ord
    · have lt:=Nat.lt_of_not_ge ord
      obtain ⟨d,e⟩ := Nat.le.dest (Nat.le_of_lt lt)
      cases d with
      | zero=>
        have equal : b=a+1 := (Nat.add_zero b).symm.trans e
        exact False.elim (ord (Nat.le_of_eq equal.symm))
      | succ d=>
        have hdiff : a+1-b=d+1 := (readSub e).symm
        unfold Int.subNatNat at h
        rw [hdiff] at h
        cases h
  · intro h
    unfold Int.subNatNat
    rw [subZero h]
    exact Int.NonNeg.mk _
theorem invLtOne {a:Nat} (ha:0<a) : rlt (rinv (rnat a)) rone ↔ 1<a := by
  have fields := invNatFields ha
  unfold rlt Rat.blt
  rw [fields.1,fields.2]
  change decide (Int.ofNat 1 < Int.ofNat (1*a))=true ↔ 1<a
  rw [Nat.one_mul]
  exact ⟨fun h=>(natIntLt _ _).mp (of_decide_eq_true h),fun h=>decide_eq_true ((natIntLt _ _).mpr h)⟩
theorem invLeOne {a:Nat} (ha:0<a) : rle (rinv (rnat a)) rone := by
  have fields := invNatFields ha
  unfold rle Rat.blt
  rw [fields.1,fields.2]
  change decide (Int.ofNat (1*a) < Int.ofNat 1)=false
  rw [Nat.one_mul]
  exact decide_eq_false (fun h=>Nat.not_lt_of_ge ha ((natIntLt _ _).mp h))
theorem invEqOne {a:Nat} (ha:0<a) : rinv (rnat a)=rone↔a=1 := by
  constructor
  · intro h;exact (invNatFields ha).2.symm.trans (congrArg Rat.den h)
  · intro e;rw [e];exact invOne

theorem exactSelfLt : ∀ {p:Nat},1<p→ rlt (norm p (rnat p)) rone := by
  intro p hp
  rw [exactSelf hp]
  exact (invLtOne (Nat.lt_trans (Nat.succ_pos 0) hp)).mpr hp
theorem exactSelfLtPrime : ∀ {p:Nat} [_hp:Fact (Prime p)],rlt (norm p (rnat p)) rone := by intro p hp; exact exactSelfLt (primeLower p hp.out)
end Peanlib.PadicNormExact
#print axioms Peanlib.PadicNormExact.exactOne
#print axioms Peanlib.PadicNormExact.exactSelf
#print axioms Peanlib.PadicNormExact.exactSelfPrime
#print axioms Peanlib.PadicNormExact.exactDistinct
#print axioms Peanlib.PadicNormExact.exactSelfLt
#print axioms Peanlib.PadicNormExact.exactSelfLtPrime
#print axioms Peanlib.PadicNormExact.powDvdVal
#print axioms Int.ofNat_lt
#print axioms Peanlib.PadicNormExact.invLtOne
#print axioms Peanlib.PadicNormExact.invLeOne
