import NormInteger
import NNRatIntegerSupport
import PValueReplay
import Mathlib.NumberTheory.Padics.PadicNumbers
import Lean.Util.CollectAxioms
namespace Peanlib.PadicValueExact
open Peanlib.PadicNormExact Peanlib.RatValuation Peanlib.Compare
open Peanis.Analysis.Difference
abbrev PPrime := Peanlib.PadicNormExact.Prime
abbrev VV := Peanlib.ValuationView.nVal
abbrev NCo (a b:Nat) := ∀ d,nDvd d a→nDvd d b→d=1
abbrev TagGraph (n t:Nat) := nPair (n=0→t=0) (n≠0→t=1)
abbrev TagLaw := ∀ n t, TagGraph n t→nPair (t=0→n=0) (n=0→t=0)
abbrev ZeroDenLaw := ∀ d:Nat,NCo 0 d→d=1
abbrev DenLaw := ∀ p n d a b, nPrime p→n≠0→d≠0→NCo n d→VV p n a→VV p d b→nPair (nle b a→¬nDvd p d) (¬nDvd p d→nle b a)
abbrev DvdPosLaw := ∀ p d b,nPrime p→d≠0→VV p d b→nDvd p d→nle 1 b
abbrev PowerLaw := ∀ p k:Nat,nle 2 p→∀ x e:Nat,Pow p k x→VV p x e→e=k
abbrev OneLaw := ∀ p e:Nat,VV p 1 e→e=0
abbrev SelfLaw := ∀ p:Nat,nle 2 p→∀ e:Nat,VV p p e→e=1
abbrev NoDvdLaw := ∀ p n:Nat,¬nDvd p n→∀ e:Nat,VV p n e→e=0
abbrev Bundle := nPair TagLaw (nPair ZeroDenLaw (nPair DenLaw (nPair DvdPosLaw (nPair PowerLaw (nPair OneLaw (nPair SelfLaw NoDvdLaw))))))
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo raw) := env.find? `PValueReplay.exportedNegative | throwError "actual PA valuation tag bundle missing"
 let ty:=mkConst `Peanlib.PadicValueExact.Bundle
 let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA valuation tag bundle mismatch"
 addDecl (.thmDecl {name:=`Peanlib.PadicValueExact.certified,levelParams:=[],type:=ty,value:=mkConst `PValueReplay.exportedNegative})
theorem tagIff (n t:Nat) (h:TagGraph n t) : t=0↔n=0 := by
 constructor
 · intro ht;apply Decidable.byContradiction;intro bad;exact certified (fun tag _=>tag n t h (fun f _=>bad (f ht)))
 · intro hn;apply Decidable.byContradiction;intro bad;exact certified (fun tag _=>tag n t h (fun _ f=>bad (f hn)))
theorem zeroDen (d:Nat) (h:NCo 0 d) : d=1 := by
 apply Decidable.byContradiction;intro bad;exact certified (fun _ rest=>rest (fun law _=>bad (law d h)))
theorem denOrder (p n d:Nat) (hp:PPrime p) (hn:n≠0) (hd:d≠0) (hc:Nat.Coprime n d) : V p d≤V p n↔¬p∣d := by
 have gp:=primeGraph p hp
 have cp: NCo n d := (nCoprimeIff n d).mpr hc
 have va:=valGraph p n;have vb:=valGraph p d
 constructor
 · intro h dvd
   apply certified;intro _ rest;apply rest;intro _ rest;apply rest;intro l _
   exact l p n d _ _ gp hn hd cp va vb (fun f _=>f ((nleIff _ _).mpr h) ((nDvdIff _ _).mpr dvd))
 · intro h;apply Decidable.byContradiction;intro bad
   apply certified;intro _ rest;apply rest;intro _ rest;apply rest;intro l _
   exact l p n d _ _ gp hn hd cp va vb (fun _ f=>bad ((nleIff _ _).mp (f (fun hD=>h ((nDvdIff _ _).mp hD)))))
theorem dvdPos (p n:Nat) (hp:PPrime p) (hn:n≠0) (h:p∣n) : 1≤V p n := by
 apply Decidable.byContradiction;intro bad
 apply certified;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _
 exact bad ((nleIff _ _).mp (law p n _ (primeGraph p hp) hn (valGraph p n) ((nDvdIff _ _).mpr h)))
theorem valPow (p k:Nat) (hp:1<p) : V p (Nat.pow p k)=k := by
 apply Decidable.byContradiction;intro bad
 apply certified;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _
 exact bad (law p k ((nleIff _ _).mpr hp) _ _ (powGraph p k) (valGraph p _))
theorem valOne (p:Nat) : V p 1=0 := by
 apply Decidable.byContradiction;intro bad
 apply certified;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _
 exact bad (law p _ (valGraph p 1))
theorem valSelf (p:Nat) (hp:1<p) : V p p=1 := by
 apply Decidable.byContradiction;intro bad
 apply certified;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _
 exact bad (law p ((nleIff _ _).mpr hp) _ (valGraph p p))
theorem valNoDvd (p n:Nat) (h:¬p∣n) : V p n=0 := by
 apply Decidable.byContradiction;intro bad
 apply certified;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ law
 exact bad (law p n (fun hh=>h ((nDvdIff _ _).mp hh)) _ (valGraph p n))
theorem dvdPosIff (p n:Nat) (hp:PPrime p) (hn:n≠0) : p∣n↔0<V p n := by
 constructor
 · exact dvdPos p n hp hn
 · intro hv;let : Decidable (p∣n) := Peanlib.ValuationView.cleanDvd p n
   apply Decidable.byContradiction;intro no
   exact Nat.not_lt_zero 0 (valNoDvd p n no ▸ hv)
def rv (p:Nat) (q:Rat) : Option Int := if q=rzero then none else some (Int.neg (R p q))
def iv (p:Nat) (z:Int) : Option Int := rv p (rint z)
abbrev leV (u v:Option Int) := @WithBot.LE Int ⟨Int.le⟩ u v
abbrev ltV (u v:Option Int) := @WithBot.LT Int ⟨Int.lt⟩ u v
def tagCode : Option Int→Nat | none=>0 | some _=>1
theorem ratZeroIffNum (q:Rat) : q=rzero↔q.num.natAbs=0 := by
 constructor
 · intro h;exact congrArg (fun q:Rat=>q.num.natAbs) h
 · intro h
   have c : NCo q.num.natAbs q.den := (nCoprimeIff _ _).mpr q.reduced
   have d: q.den=1 := zeroDen q.den (Eq.mp (congrArg (fun n=>NCo n q.den) h) c)
   exact ratFields ((absZero q.num).mp h) d
theorem tagZeroIff (t:Option Int) : tagCode t=0↔t=none := by
 cases t with
 | none=>exact ⟨fun _=>rfl,fun _=>rfl⟩
 | some t=>exact ⟨fun h=>False.elim (Nat.noConfusion h),fun h=>nomatch h⟩
theorem tagGraph (p:Nat) (q:Rat) : TagGraph q.num.natAbs (tagCode (rv p q)) := by
 intro go;apply go
 · intro h;unfold rv;rw [if_pos ((ratZeroIffNum q).mpr h)];rfl
 · intro h;unfold rv;rw [if_neg (fun hq=>h ((ratZeroIffNum q).mp hq))];rfl
theorem rZero : ∀ {p:Nat} [_hp:Fact (PPrime p)] {x:Rat},rv p x=none↔x=rzero := by
 intro p hp x
 exact (tagZeroIff (rv p x)).symm.trans ((tagIff _ _ (tagGraph p x)).trans (ratZeroIffNum x).symm)
theorem iZero : ∀ {p:Nat} [_hp:Fact (PPrime p)] {x:Int},iv p x=none↔x=0 := by
 intro p hp x;change rv p (rint x)=none↔x=0
 exact (rZero (p:=p) (x:=rint x)).trans ⟨fun h=>congrArg Rat.num h,fun h=>h ▸ rfl⟩
theorem intNonzeroVal (p:Nat) {z:Int} (hz:z≠0) : iv p z=some (Int.neg (Int.ofNat (V p z.natAbs))) := by
 unfold iv rv; rw [if_neg (intCastNonzero hz),valInt]
theorem iSelf : ∀ (p:Nat) [_hp:Fact (PPrime p)],iv p (Int.ofNat p)=some (-1) := by
 intro p hp
 have hl:=primeLower p hp.out
 have hn : Int.ofNat p≠0 := fun e=>Nat.not_lt_zero _ (Int.ofNat.inj e ▸ hl)
 rw [intNonzeroVal p hn]
 change some (Int.neg (Int.ofNat (V p p)))=some (-1)
 rw [valSelf p hl]
 rfl
theorem rSelf : ∀ (p:Nat) [_hp:Fact (PPrime p)],rv p (rnat p)=some (-1) := by
 intro p hp;exact iSelf p
theorem someLe (a b:Int) : leV (some a) (some b)↔a≤b := by
 constructor
 · intro h;cases h with | coe_le_coe h=>exact h
 · exact WithBot.LE.coe_le_coe
theorem someLt (a b:Int) : ltV (some a) (some b)↔a<b := by
 constructor
 · intro h;cases h with | coe_lt_coe h=>exact h
 · exact WithBot.LT.coe_lt_coe
theorem negDiffLe (a b:Nat) : Int.neg (Int.ofNat a-Int.ofNat b)≤0↔b≤a := by
 have e : Int.neg (Int.ofNat a-Int.ofNat b)=value b a := (congrArg Int.neg (as_sub a b).symm).trans (flip a b).symm
 have d : b+0≤a+0 ↔ b≤a := Iff.rfl
 have f : Int.neg (Int.ofNat a-Int.ofNat b)≤0 ↔ value b a≤value 0 0 := by
   constructor
   · intro h;exact Eq.mp (congrArg (fun z:Int=>z≤0) e) h
   · intro h;exact Eq.mpr (congrArg (fun z:Int=>z≤0) e) h
 exact f.trans ((Peanis.Analysis.Difference.le b a 0 0).trans d)
theorem negNatLe (a:Nat) : Int.neg (Int.ofNat a)≤0 :=
 Eq.mp (congrArg (fun z:Int=>z≤0) (congrArg Int.neg (intOfNatSubZero a))) ((negDiffLe a 0).mpr (Nat.zero_le a))
theorem negNatLt (a:Nat) : Int.neg (Int.ofNat a)<0↔0<a := by
 cases a with
 | zero=>
   constructor
   · intro h
     change value 1 0≤value 0 0 at h
     exact False.elim (Nat.not_succ_le_zero 0 ((Peanis.Analysis.Difference.le 1 0 0 0).mp h))
   · intro h;exact False.elim (Nat.not_lt_zero _ h)
 | succ a=>
   constructor
   · intro _;exact Nat.succ_pos _
   · intro _
     change value 1 (a+1)≤value 0 0
     exact (Peanis.Analysis.Difference.le 1 (a+1) 0 0).mpr (Nat.succ_le_succ (Nat.zero_le a))
theorem negNatEqZero (a:Nat) : Int.neg (Int.ofNat a)=0↔a=0 := by
 cases a with
 | zero=>exact ⟨fun _=>rfl,fun _=>rfl⟩
 | succ a=>exact ⟨fun h=>False.elim (Int.noConfusion h),fun h=>False.elim (Nat.noConfusion h)⟩
theorem iLe : ∀ (p:Nat) [_hp:Fact (PPrime p)] (x:Int),leV (iv p x) (some 0) := by
 intro p hp x
 by_cases hx:x=0
 · subst x;have h:= (iZero (p:=p) (x:=0)).mpr rfl;rw [h];exact WithBot.LE.bot_le _
 · rw [intNonzeroVal p hx];exact (someLe _ _).mpr (negNatLe _)
theorem iLt : ∀ {p:Nat} [_hp:Fact (PPrime p)] {x:Int},ltV (iv p x) (some 0)↔Int.ofNat p∣x := by
 intro p hp x
 by_cases hx:x=0
 · subst x;rw [(iZero (p:=p) (x:=0)).mpr rfl]
   exact ⟨fun _=>⟨0,(Int.mul_zero _).symm⟩,fun _=>WithBot.LT.bot_lt _⟩
 · rw [intNonzeroVal p hx]
   exact (someLt _ _).trans ((negNatLt _).trans ((dvdPosIff p x.natAbs hp.out (absNonzero hx)).symm.trans (dvdAbs p x).symm))
theorem iEq : ∀ {p:Nat} [_hp:Fact (PPrime p)] {x:Int},iv p x=some 0↔¬Int.ofNat p∣x := by
 intro p hp x
 by_cases hx:x=0
 · subst x;rw [(iZero (p:=p) (x:=0)).mpr rfl]
   constructor
   · intro h;cases h
   · intro h;exact False.elim (h ⟨0,(Int.mul_zero _).symm⟩)
 · rw [intNonzeroVal p hx]
   constructor
   · intro h dvd
     have hv: V p x.natAbs=0 := (negNatEqZero _).mp (Option.some.inj h)
     exact Nat.not_succ_le_zero _ (hv ▸ dvdPos p x.natAbs hp.out (absNonzero hx) ((dvdAbs p x).mp dvd))
   · intro h
     have hv:=valNoDvd p x.natAbs (fun d=>h ((dvdAbs p x).mpr d))
     rw [hv]
     rfl
theorem rLe : ∀ {p:Nat} [_hp:Fact (PPrime p)] {x:Rat},leV (rv p x) (some 0)↔¬p∣x.den := by
 intro p hp x
 by_cases hx:x=rzero
 · subst x;rw [(rZero (p:=p) (x:=rzero)).mpr rfl]
   constructor
   · intro _ h
     have v:=dvdPos p 1 hp.out (by decide:1≠0) h
     exact Nat.not_succ_le_zero _ (valOne p ▸ v)
   · intro _;exact WithBot.LE.bot_le _
 · unfold rv;rw [if_neg hx]
   have hn : x.num.natAbs≠0 := fun h=>hx ((ratZeroIffNum x).mpr h)
   have ho := denOrder p x.num.natAbs x.den hp.out hn x.den_nz x.reduced
   exact (someLe _ _).trans ((negDiffLe _ _).trans ho)
theorem rSurj : ∀ (p:Nat) [_hp:Fact (PPrime p)] (v:Option Int),∃ x:Rat,rv p x=v := by
 intro p hp v
 have hl:=primeLower p hp.out
 have pp:=Nat.lt_trans (Nat.succ_pos 0) hl
 cases v with
 | none=>exact ⟨rzero,if_pos rfl⟩
 | some z=>
   cases z with
   | ofNat k=>
     let w:=rinv (rnat (Nat.pow p k))
     have hn := invNatFields (powPosPA pp k)
     have nw:w≠rzero := fun e=>Nat.noConfusion (Int.ofNat.inj (hn.1.symm.trans (congrArg Rat.num e)))
     refine ⟨w,?_⟩
     unfold rv;rw [if_neg nw]
     have ev : R p w=Int.ofNat 0-Int.ofNat k := by
       unfold R I
       rw [show w.num=Int.ofNat 1 from hn.1,show w.den=Nat.pow p k from hn.2]
       change Int.ofNat (V p 1)-Int.ofNat (V p (Nat.pow p k))=_
       rw [valOne,valPow p k hl]
     rw [ev]
     exact congrArg some ((congrArg Int.neg (as_sub 0 k).symm).trans ((flip 0 k).symm.trans (pos k)))
   | negSucc k=>
     let w:=rnat (Nat.pow p (k+1))
     have hn: Int.ofNat (Nat.pow p (k+1))≠0 := fun e=>Nat.not_lt_zero _ (Int.ofNat.inj e ▸ powPosPA pp (k+1))
     refine ⟨w,?_⟩
     change iv p (Int.ofNat (Nat.pow p (k+1)))=some (Int.negSucc k)
     rw [intNonzeroVal p hn]
     change some (Int.neg (Int.ofNat (V p (Nat.pow p (k+1)))))=_
     rw [valPow p (k+1) hl]
     rfl
#print axioms dvdPosIff
#print axioms negNatLt
#print axioms negNatLe
#print axioms someLe
#print axioms someLt
#print axioms ratZeroIffNum
#print axioms valNoDvd
#print axioms certified
#print axioms tagIff
#print axioms denOrder
#print axioms rZero
#print axioms iZero
#print axioms iSelf
#print axioms rSelf
#print axioms iLe
#print axioms iLt
#print axioms iEq
#print axioms rLe
#print axioms rSurj
end Peanlib.PadicValueExact
