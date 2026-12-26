import QREisensteinLinked
import QuadraticFormalLinks
import QuadraticHost
import Mathlib.Order.Interval.Finset.Nat
namespace Peanlib.EisensteinExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
theorem rangeSnoc (a n : Nat) : List.range' a (n+1) = List.range' a n ++ [a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a :: List.range' (a+1) (n+1) = (a :: List.range' (a+1) n) ++ [a+(n+1)]
    rw [ih (a+1)]
    exact congrArg (fun t=>a :: (List.range' (a+1) n ++ [t])) ((Nat.add_assoc a 1 n).trans (congrArg (fun t=>a+t) (Nat.add_comm 1 n)))

theorem filterSnocLength (p : Nat→Bool) (l : List Nat) (t : Nat) :
    ((l++[t]).filter p).length = if p t then (l.filter p).length+1 else (l.filter p).length := by
  induction l with
  | nil => cases h:p t <;> rw [List.nil_append,List.filter.eq_2,h] <;> rfl
  | cons x l ih =>
    change ((x::(l++[t])).filter p).length = _
    rw [List.filter.eq_2,List.filter.eq_2]
    cases h:p x
    · rw [ih]
    · cases ht:p t <;> rw [ht] at ih <;> exact congrArg Nat.succ ih

def highPred (p a l x : Nat) : Bool := decide (l < (zmul p (zcast p a) (zcast p x)).val)
def highCount (p a l n : Nat) : Nat := ((List.range' 1 n).filter (highPred p a l)).length
def floorSum (p a n : Nat) : Nat := sumNat ((List.range' 1 n).map (fun x=>x*a/p))

theorem sumSnoc (l : List Nat) (x : Nat) : sumNat (l++[x]) = sumNat l + x := by
  induction l with
  | nil => exact (Nat.add_zero _).trans (Nat.zero_add _).symm
  | cons a l ih =>
    change a+sumNat (l++[x]) = (a+sumNat l)+x
    rw [ih,Nat.add_assoc]

theorem floorStep (p a i : Nat) : floorSum p a (i+1)=floorSum p a i+i.succ*a/p := by
  unfold floorSum
  rw [rangeSnoc,mapAppend]
  change sumNat ((List.range' 1 i).map (fun x=>x*a/p) ++ [(1+i)*a/p]) = _
  rw [sumSnoc,Nat.add_comm 1 i]

theorem highStep (p a l i:Nat) :
    highCount p a l (i+1) = if highPred p a l i.succ then highCount p a l i+1 else highCount p a l i := by
  unfold highCount
  rw [rangeSnoc,filterSnocLength,Nat.add_comm 1 i]

abbrev High (p a l i:Nat) := NEx fun r=>NPair (nRem (a*i.succ) p r) (NLt l r)
abbrev CountGraph (p a l n z:Nat) := NEx fun c=>NEx fun d=>NPair (Cell c d 0 0)
  (NPair (∀ i x, NLt i n→Cell c d i x→NPair (High p a l i→Cell c d i.succ x.succ) ((High p a l i→False)→Cell c d i.succ x))
    (Cell c d n z))
abbrev FloorStepGraph (p a i x y:Nat) := NEx fun k=>NPair (nQuot (i.succ*a) p k) (y=x+k)
abbrev FloorGraph (p a n z:Nat) := NEx fun c=>NEx fun d=>NPair (Cell c d 0 0)
  (NPair (Cell c d n z) (∀ i x y, NLt i n→Cell c d i x→Cell c d i.succ y→FloorStepGraph p a i x y))
abbrev EisensteinLaw := ∀ p a l t z k:Nat, PrimePA p→p=(l+l).succ→(DvdGraphPA p a→False)→a=(t+t).succ→
    FloorGraph p a l z→CountGraph p a l l k→CongPA 2 z k

theorem checked : EisensteinLaw := QREisensteinLinked.exportedNegative

theorem appendLaw : AppendLaw := by
  intro a b n y reject
  apply Peanlib.QuadraticLinks.exportedNegative
  intro append _
  exact append a b n y reject

theorem highIff (p a l i : Nat) (pp:0<p) : High p a l i ↔ highPred p a l i.succ=true := by
  have e : (zmul p (zcast p a) (zcast p i.succ)).val = (a*i.succ)%p :=
    (congrArg (fun z : ZMod p=>z.val) (zcastProduct p a i.succ pp).symm).trans (castVal p (a*i.succ))
  unfold highPred
  constructor
  · intro h
    apply decide_eq_true
    rw [e]
    apply Decidable.byContradiction
    intro deny
    apply h
    intro r hr
    apply hr
    intro rem lr
    exact deny (((nmodIff _ _ _).mp rem) ▸ (nLtIff _ _).mp lr)
  · intro h reject
    apply reject ((a*i.succ)%p)
    intro deny
    apply deny ((nmodIff _ _ _).mpr rfl)
    apply (nLtIff _ _).mpr
    exact e ▸ of_decide_eq_true h

theorem countGraph (p a l n:Nat) (pp:0<p) : CountGraph p a l n (highCount p a l n) := by
  intro no
  apply tableExists appendLaw (highCount p a l) (n+1)
  intro c hc;apply hc
  intro d tbl
  apply no c;intro noD;apply noD d;intro deny
  apply deny (tbl 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _)))
  intro deny2
  apply deny2
  · intro i x hi hx reject
    have live:= (nLtIff _ _).mp hi
    have old := tbl i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _)))
    have fresh := tbl i.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
    have e := cellUnique hx old
    cases e
    apply reject
    · intro h
      have t := highStep p a l i
      rw [if_pos ((highIff p a l i pp).mp h)] at t
      exact Eq.mp (congrArg (Cell c d i.succ) t) fresh
    · intro h
      have t := highStep p a l i
      rw [if_neg (fun e=>h ((highIff p a l i pp).mpr e))] at t
      exact Eq.mp (congrArg (Cell c d i.succ) t) fresh
  · exact tbl n ((nLtIff _ _).mpr (Nat.lt_succ_self _))

theorem floorGraph (p a n:Nat) : FloorGraph p a n (floorSum p a n) := by
  intro no
  apply tableExists appendLaw (floorSum p a) (n+1)
  intro c hc;apply hc
  intro d tbl
  apply no c;intro noD;apply noD d;intro deny
  apply deny (tbl 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _)))
  intro deny2
  apply deny2 (tbl n ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
  intro i x y hi hx hy reject
  have live:= (nLtIff _ _).mp hi
  have old := tbl i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _)))
  have fresh := tbl i.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
  have ex := cellUnique hx old
  have ey := cellUnique hy fresh
  apply reject (i.succ*a/p)
  intro deny
  exact deny ((ndivIff _ _ _).mpr rfl) (ey.trans ((floorStep p a i).trans (congrArg (fun k=>k+i.succ*a/p) ex.symm)))

theorem oddHalf (a:Nat) (ha:a%2=1) : a=(a/2+a/2).succ := by
  have t:=Peanlib.Compare.splitNat (by decide : 0<2) a
  rw [ha,Nat.two_mul] at t
  exact t.symm

theorem eisenstein_lemma_aux (p:Nat) [hp:Fact (factorPrime p)] [hp2:Fact (p%2=1)] (a:Nat) (ha2:a%2=1)
    (hap:zcast p a≠zzero p) :
    Nat.ModEq 2 (highCount p a (p/2) (p/2)) (floorSum p a (p/2)) := by
  have pp:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have nd:DvdGraphPA p a→False := fun h=>hap (castZero.mpr ((Peanlib.Compare.dvdMod _ _).mp ((nDvdIff _ _).mp h)))
  exact ((nModEqIff _ _ _).mp (checked p a (p/2) (a/2) (floorSum p a (p/2)) (highCount p a (p/2) (p/2))
    (primePAFromValue p hp.out) (oddHalf p hp2.out) nd (oddHalf a ha2) (floorGraph p a (p/2)) (countGraph p a (p/2) (p/2) pp))).symm
end Peanlib.EisensteinExact
#print axioms Peanlib.EisensteinExact.rangeSnoc
#print axioms Peanlib.EisensteinExact.filterSnocLength
#print axioms Peanlib.EisensteinExact.sumSnoc
#print axioms Peanlib.EisensteinExact.floorStep
#print axioms Peanlib.EisensteinExact.highStep
#print axioms Peanlib.EisensteinExact.checked
#print axioms Peanlib.EisensteinExact.appendLaw
#print axioms Peanlib.EisensteinExact.highIff
#print axioms Peanlib.EisensteinExact.countGraph
#print axioms Peanlib.EisensteinExact.floorGraph
#print axioms Peanlib.EisensteinExact.oddHalf
#print axioms Peanlib.EisensteinExact.eisenstein_lemma_aux
