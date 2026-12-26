import GaussAuxFormal
import EisensteinExact
import QRLegendreSemantic
namespace Peanlib.GaussAuxExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.LegendreGateway Peanlib.EisensteinExact
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000

abbrev GaussLaw := ∀ p a l b z k w:Nat,
  PrimePA p→nQuot p 2 l→p=b.succ→(DvdGraphPA p a→False)→PowerGraphPA a l z→CountGraph p a l l k→PowerGraphPA b k w→CongPA p z w
theorem checked : NPair AppendLaw GaussLaw := Peanlib.GaussAuxLinks.exportedNegative

def highCountInt (p : Nat) (a:Int) (l n:Nat) : Nat :=
  ((List.range' 1 n).filter (fun x=>decide (l < (zmul p (zint p a) (zcast p x)).val))).length

theorem castPred (p : Nat) (h : 1<p) : zcast p (p-1)=zneg p (zone p) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ p =>
    cases p with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ p =>
      have pp:0<p.succ.succ:=Nat.succ_pos _
      have r:1%p.succ.succ=1:=smallMod pp h
      apply Fin.ext
      change (p.succ.succ-1)%p.succ.succ=(p.succ.succ-(1%p.succ.succ))%p.succ.succ
      rw [r]

theorem countNormalize (p : Nat) (a:Int) (pp:0<p) (l n:Nat) :
    highCountInt p a l n = highCount p (zint p a).val l n := by
  unfold highCountInt highCount highPred
  rw [viaVal p pp (zint p a)]

theorem negOneSquare (p:Nat) (hp:1<p) : zmul p (zneg p (zone p)) (zneg p (zone p))=zone p := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) hp
  rw [←castPred p hp,←zcastProduct p _ _ pp,←zcastOne p]
  apply castEq.mpr
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ n =>
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ hp)
    | succ n =>
      apply Peanlib.Compare.readBalanced (u:=0) (v:=n)
      change n.succ*n.succ+n.succ.succ*0 = 1+n.succ.succ*n
      rw [Nat.mul_zero,Nat.add_zero,Nat.mul_succ,Nat.succ_mul n.succ n,Nat.succ_mul n n]
      exact (Nat.add_assoc (n*n+n) n 1).symm.trans (Nat.add_comm _ _)
theorem negOnePowCast (p:Nat) (hp:1<p) (k:Nat) :
    zpow p k (zneg p (zone p))=zint p (Int.pow (-1) k) := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) hp
  have doublePow : ∀ n:Nat, zpow p (n+n) (zneg p (zone p))=zone p := by
    intro n
    induction n with
    | zero => exact Peanlib.QuadraticUnits.powZero p pp _
    | succ n ih =>
      have e:n.succ+n.succ=(n+n+1)+1:=by rw [Nat.succ_add,Nat.add_succ]
      rw [e,Peanlib.QuadraticUnits.powSucc p pp,Peanlib.QuadraticUnits.powSucc p pp,ih,
        Peanlib.QuadraticUnits.oneMul p pp,negOneSquare p hp]
  have split:k=2*(k/2)+k%2 := (Peanlib.Compare.splitNat (show 0<2 from by decide) k).symm
  by_cases hz:k%2=0
  · have eq:k=(k/2)+(k/2) := by rw [hz,Nat.two_mul,Nat.add_zero] at split; exact split
    have ip:Int.pow (-1) k=1:=by
      change (if k%2=0 then Int.ofNat (Nat.pow 1 k) else -Int.ofNat (Nat.pow 1 k))=1
      rw [if_pos hz]
      exact congrArg Int.ofNat (Nat.one_pow k)
    rw [ip,eq,doublePow]
    cases p <;> rfl
  · have one:k%2=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (Nat.pos_of_ne_zero hz)
    have eq:k=(k/2)+(k/2)+1 := by rw [one,Nat.two_mul] at split; exact split
    have ip:Int.pow (-1) k=(-1):=by
      change (if k%2=0 then Int.ofNat (Nat.pow 1 k) else -Int.ofNat (Nat.pow 1 k))=(-1)
      rw [if_neg hz]
      exact congrArg (fun n=> -Int.ofNat n) (Nat.one_pow k)
    rw [ip,eq,Peanlib.QuadraticUnits.powSucc p pp,doublePow,Peanlib.QuadraticUnits.oneMul p pp]
    cases p <;> rfl

theorem gauss_lemma_aux (p:Nat) [hp:Fact (factorPrime p)] (a:Int) (ha:zint p a≠zzero p) :
    zpow p (p/2) (zint p a) = zint p (Int.pow (-1) (highCountInt p a (p/2) (p/2))) := by
  have lower:1<p := factorPrimeLower _ hp.out
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) lower
  let r := (zint p a).val
  let l := p/2
  let b := p-1
  let k := highCount p r l l
  have eqP:p=b.succ := ((Nat.add_comm (p-1) 1).trans (Peanlib.Compare.addSub (Nat.le_of_lt lower))).symm
  have notD:DvdGraphPA p r→False := fun h=>ha ((viaVal p pp (zint p a)).symm.trans
    (castZero.mpr ((Peanlib.Compare.dvdMod _ _).mp ((nDvdIff _ _).mp h))))
  apply Decidable.byContradiction
  intro bad
  apply checked
  intro app law
  have congr := law p r l b (Nat.pow r l) k (Nat.pow b k)
    (primePAFromValue p hp.out) ((ndivIff _ _ _).mpr rfl) eqP notD
    (powGraphPA app r l) (countGraph p r l l pp) (powGraphPA app b k)
  apply bad
  calc
    _ = zcast p (Nat.pow r l) :=
      (congrArg (zpow p l) (viaVal p pp (zint p a)).symm).trans (zpowCast p pp r l)
    _ = zcast p (Nat.pow b k) := castEq.mpr ((nModEqIff _ _ _).mp congr)
    _ = zpow p k (zcast p b) := (zpowCast p pp b k).symm
    _ = zpow p (highCountInt p a l l) (zneg p (zone p)) := congrArg₂ (zpow p) (countNormalize p a pp l l).symm (castPred p lower)
    _ = _ := negOnePowCast p lower _

end Peanlib.GaussAuxExact
#print axioms Peanlib.GaussAuxExact.checked
#print axioms Peanlib.GaussAuxExact.castPred
#print axioms Peanlib.GaussAuxExact.countNormalize
#print axioms Peanlib.GaussAuxExact.negOneSquare
#print axioms Peanlib.GaussAuxExact.negOnePowCast
#print axioms Peanlib.GaussAuxExact.gauss_lemma_aux
