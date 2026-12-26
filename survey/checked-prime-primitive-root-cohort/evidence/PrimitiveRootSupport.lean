import LucasSupport
import ZModMapSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.PrimitiveRootSupport
open Peanlib.LucasSupport Peanlib.CyclicSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ENatPow Peanlib.Compare Peanlib.SignedBits
abbrev NEx (P : Nat→Prop) := (∀ x, P x→False)→False
theorem natPowVal (m k:Nat) (a:zunits m.succ) : (uNatPow m.succ k a).val.val=Nat.pow a.val.val k%m.succ :=
  zmodPowValCF splitCert m.succ k a.val (fun h=>Nat.noConfusion h)
abbrev ReachG (p g n x:Nat) : Prop := NEx fun k=>NEx fun z=>nPair (nle k.succ n) (nPair (PowG g k z) (M p z x))
abbrev ReachAll (p g n:Nat) := ∀ x:Nat,nle 1 x→nle x.succ p→ReachG p g n x
abbrev GenG (p n:Nat) := NEx fun g=>nPair (nle 1 g) (nPair (nle g.succ p) (nPair (Period p g n) (nPair (NoReduced p g n) (ReachAll p g n))))
abbrev PrimCert := ∀ n:Nat,NPr n.succ→GenG n.succ n
abbrev FullCert : Prop := nPair PrimCert Cert
theorem extractPrim (F:FullCert) : PrimCert := by
  intro n h no
  exact F (fun prim _=>prim n h no)
theorem extractLucas (F:FullCert) : Cert := by
  intro m a n e h per red failPr
  exact F (fun _ lucas=>lucas m a n e h per red failPr)
def allBoundDec (P:Nat→Prop) (D:∀ n,Decidable (P n)) (b:Nat) : Decidable (∀ n:Nat,n<b→P n) :=
  match boundedExDec (fun n=>¬P n) (fun n=>match D n with | isTrue h=>isFalse (fun no=>no h) | isFalse h=>isTrue h) b with
  | isTrue h => isFalse fun good=>let ⟨n,hn,bad⟩:=h; bad (good n hn)
  | isFalse h => isTrue fun n hn=>match D n with | isTrue yes=>yes | isFalse bad=>False.elim (h ⟨n,hn,bad⟩)
def checkPrimeDiv (m g q:Nat) := znatPrime q→q∣m→Nat.pow g (m/q)%m.succ≠1%m.succ
def checkReach (m g x:Nat) := 0<x→∃ k:Nat,k<m∧Nat.pow g k%m.succ=x%m.succ
def good (m g:Nat) : Prop := 0<g ∧ Nat.pow g m%m.succ=1%m.succ ∧ (∀ q:Nat,q<m.succ→checkPrimeDiv m g q) ∧ (∀ x:Nat,x<m.succ→checkReach m g x)
def decPrimeDiv (m g q:Nat) : Decidable (checkPrimeDiv m g q) := by
  unfold checkPrimeDiv
  letI := primeDecMap q
  letI := dvdDecMap q m
  exact inferInstance
def decReach (m g x:Nat) : Decidable (checkReach m g x) := by
  unfold checkReach
  letI := boundedExDec (fun k=>Nat.pow g k%m.succ=x%m.succ) (fun _=>inferInstance) m
  exact inferInstance
def decGood (m g:Nat) : Decidable (good m g) := by
  unfold good
  letI := allBoundDec (checkPrimeDiv m g) (decPrimeDiv m g) m.succ
  letI := allBoundDec (checkReach m g) (decReach m g) m.succ
  exact inferInstance
theorem perActual (m g:Nat) (h:Period m.succ g m) : Nat.pow g m%m.succ=1%m.succ := by
  cases Nat.decEq (Nat.pow g m%m.succ) (1%m.succ) with
  | isTrue yes => exact yes
  | isFalse no =>
    exfalso
    apply h
    intro z hz
    apply hz
    intro hp hm
    have E := (powGraph _ _ _).mp hp
    exact no ((congrArg (·%m.succ) E.symm).trans ((nModEqIff _ _ _).mp hm))
theorem reducedActual (m g:Nat) (h:NoReduced m.succ g m) : ∀ q:Nat,q<m.succ→checkPrimeDiv m g q := by
  intro q _ hp hd e
  exact h q (m/q) (Nat.pow g (m/q)) (prToGraph q hp) ((nDvdIff _ _).mpr hd)
    ((ndivIff _ _ _).mpr rfl) (powReal _ _) ((nModEqIff _ _ _).mpr e)
theorem reachActual (m g:Nat) (h:ReachAll m.succ g m) : ∀ x:Nat,x<m.succ→checkReach m g x := by
  intro x hx hpos
  cases boundedExDec (fun k=>Nat.pow g k%m.succ=x%m.succ) (fun _=>inferInstance) m with
  | isTrue yes => exact yes
  | isFalse no =>
    exfalso
    apply h x ((nleIff _ _).mpr hpos) ((nltIff _ _).mpr hx)
    intro k hk
    apply hk
    intro z hz
    apply hz
    intro kb rest
    apply rest
    intro hp hm
    have E := (powGraph _ _ _).mp hp
    exact no ⟨k,(nltIff _ _).mp kb,(congrArg (·%m.succ) E.symm).trans ((nModEqIff _ _ _).mp hm)⟩
theorem genActual (F:FullCert) (m:Nat) (hp:znatPrime m.succ) : ∃ g:Nat,g<m.succ∧good m g := by
  cases boundedExDec (good m) (decGood m) m.succ with
  | isTrue yes => exact yes
  | isFalse no =>
    exfalso
    apply extractPrim F m (prToGraph _ hp)
    intro g hg
    apply hg
    intro gp rest
    apply rest
    intro gl rest
    apply rest
    intro hper rest
    apply rest
    intro hred hreach
    exact no ⟨g,(nltIff _ _).mp gl,(nleIff _ _).mp gp,perActual m g hper,reducedActual m g hred,reachActual m g hreach⟩
theorem primeModPositive (m:Nat) (hp:znatPrime m.succ) : 0<m := Nat.le_of_succ_le_succ (znatPrimeLowerCF _ hp)
theorem lucasReverse (F:FullCert) (p:Nat) (hp:znatPrime p) :
    ∃ a:ZMod p,zpow p (p-1) a=zone p∧∀ q:Nat,znatPrime q→q∣p-1→zpow p ((p-1)/q) a≠zone p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (znatPrimeLowerCF _ hp))
  | succ m =>
    obtain ⟨g,hg,hpos,hper,hred,hreach⟩:=genActual F m hp
    let a : ZMod m.succ := (⟨g,hg⟩ : Fin m.succ)
    refine ⟨a,(powResidue m m a).mpr hper,?_⟩
    intro q hq hd e
    have qle:q≤m := dvdSmaller hd (Nat.ne_of_gt (primeModPositive m hp))
    exact hred q (Nat.lt_succ_of_le qle) hq hd ((powResidue m (m/q) a).mp e)
theorem predSuccCF (m:Nat) (h:0<m) : (m-1).succ=m := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k => rfl
theorem cyclicPrime (F:FullCert) {p:Nat} (hp:znatPrime p) : cleanCyclic p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (znatPrimeLowerCF _ hp))
  | succ m =>
    obtain ⟨g,hg,hpos,hper,hred,hreach⟩:=genActual F m hp
    let a : ZMod m.succ := (⟨g,hg⟩ : Fin m.succ)
    have eqOne : zpow m.succ m a=zone m.succ := (powResidue m m a).mpr hper
    have hM : 0<m := primeModPositive m hp
    let ainv : ZMod m.succ := zpow m.succ (m-1) a
    have hv : zmul m.succ ainv a=zone m.succ :=
      (zpowSuccCF m.succ (m-1) a).symm.trans ((congrArg (fun k=>zpow m.succ k a) (predSuccCF m hM)).trans eqOne)
    let gen : zunits m.succ := ⟨a,ainv,(zmulCommCF _ _ _).trans hv,hv⟩
    refine @IsCyclic.mk (zunits m.succ) (cleanUnitPow m.succ) ⟨gen,?_⟩
    intro u
    have uPos : 0<u.val.val := by
      apply Nat.pos_of_ne_zero
      intro hz
      have E : (u.val.val*u.inv.val)%m.succ=1%m.succ := congrArg Fin.val u.val_inv
      rw [hz,Nat.zero_mul] at E
      have oneSmall : 1<m.succ := znatPrimeLowerCF _ hp
      exact Nat.noConfusion ((smallModPACF splitCert _ _ (Nat.succ_pos m)).symm.trans (E.trans (smallModPACF splitCert _ _ oneSmall)))
    obtain ⟨k,hk,eq⟩:=hreach u.val.val u.val.isLt uPos
    refine ⟨Int.ofNat k,unitExt (finEqCF _ _ ?_)⟩
    exact (natPowVal m k gen).trans (eq.trans (smallModPACF splitCert _ _ u.val.isLt))
theorem lucasIff (F:FullCert) (p:Nat) : znatPrime p ↔
    ∃ a:ZMod p,zpow p (p-1) a=zone p∧∀ q:Nat,znatPrime q→q∣p-1→zpow p ((p-1)/q) a≠zone p :=
  ⟨lucasReverse F p,fun ⟨a,ha,hd⟩=>lucasCF (extractLucas F) p a ha hd⟩
end Peanlib.PrimitiveRootSupport
#print axioms Peanlib.PrimitiveRootSupport.genActual
#print axioms Peanlib.PrimitiveRootSupport.lucasReverse
#print axioms Peanlib.PrimitiveRootSupport.cyclicPrime
#print axioms Peanlib.PrimitiveRootSupport.lucasIff
