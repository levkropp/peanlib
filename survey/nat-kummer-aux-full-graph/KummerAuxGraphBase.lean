import KummerGraphBridgeBase
namespace Peanlib.KummerAuxGraphExact
open Peanlib.ScopeListSum Peanlib.DigitTelescopeExact Peanlib.LegendreExact Peanlib.KummerCarryExact Peanlib.KummerExact Peanlib.KummerGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev AuxStep (p n k l ac astr bc bs cc cs tc ts:Nat) :=
  ∀ i a b c t:Nat, NLt i l → Cell ac astr i a → Cell bc bs i b → Cell cc cs i c → Cell tc ts i t →
    NEx fun qa => NEx fun qb => NEx fun qc => NEx fun bit => NEx fun d => NEx fun ra => NEx fun rb => NEx fun rc =>
    NPair (PGraph p (i+1) d) (NPair (DGraph n d qa ra) (NPair (DGraph k d qb rb) (NPair (DGraph (n+k) d qc rc)
      (NPair (NLt (ra+rb) d → bit=0) (NPair (NLe d (ra+rb) → bit=1)
      (NPair (Cell ac astr (i+1) (a+qa)) (NPair (Cell bc bs (i+1) (b+qb))
        (NPair (Cell cc cs (i+1) (c+qc)) (Cell tc ts (i+1) (t+bit))))))))))
abbrev AuxLaw := ∀ p n k l A B C T ac astr bc bs cc cs tc ts:Nat,
  Cell ac astr 0 0 → Cell bc bs 0 0 → Cell cc cs 0 0 → Cell tc ts 0 0 →
  Cell ac astr l A → Cell bc bs l B → Cell cc cs l C → Cell tc ts l T →
  AuxStep p n k l ac astr bc bs cc cs tc ts → C=(A+B)+T

theorem auxStepLaw (p n k l ac astr bc bs cc cs tc ts:Nat) (hp:0<p)
    (ta:Table ac astr (l+1) (qsum p n)) (tb:Table bc bs (l+1) (qsum p k))
    (tc':Table cc cs (l+1) (qsum p (n+k))) (tt:Table tc ts (l+1) (countScan p n k)) :
    AuxStep p n k l ac astr bc bs cc cs tc ts := by
  intro i a b c t hi ea eb ec et reject
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have next := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have ea' := cellUnique ea (ta i old)
  have eb' := cellUnique eb (tb i old)
  have ec' := cellUnique ec (tc' i old)
  have et' := cellUnique et (tt i old)
  cases ea';cases eb';cases ec';cases et'
  let d:=Nat.pow p (i+1)
  have dp:0<d:=powPosCF p hp (i+1)
  apply reject (quotientScan p n (i+1)); intro r1
  apply r1 (quotientScan p k (i+1)); intro r2
  apply r2 (quotientScan p (n+k) (i+1)); intro r3
  apply r3 (bitAt p n k (i+1)); intro r4
  apply r4 d; intro r5
  apply r5 (n%d); intro r6
  apply r6 (k%d); intro r7
  apply r7 ((n+k)%d); intro r8
  apply r8 (powAt p (i+1)); intro r9
  have divAt (x:Nat):DGraph x d (quotientScan p x (i+1)) (x%d) := by
    intro reject
    apply reject ((nLtIff _ _).mpr (Nat.mod_lt x dp))
    exact Eq.mp (congrArg (fun q=>d*q+x%d=x) (quotPowCF p x hp (i+1)).symm) (splitNat dp x)
  apply r9 (divAt n); intro r10
  apply r10 (divAt k); intro r11
  apply r11 (divAt (n+k)); intro r12
  apply r12
  · intro no; exact if_neg (Nat.not_le_of_lt ((nLtIff _ _).mp no))
  intro r13
  apply r13
  · intro yes; exact if_pos ((nLeIff _ _).mp yes)
  intro r14
  apply r14 (ta (i+1) next); intro r15
  apply r15 (tb (i+1) next); intro r16
  exact r16 (tc' (i+1) next) (tt (i+1) next)

theorem auxSumGraph (claim:AuxLaw) (p n k b:Nat) (hp:0<p) :
    cleanIcoSum p (n+k) b=(cleanIcoSum p n b+cleanIcoSum p k b)+carryCount p n k b := by
  apply Decidable.byContradiction
  intro bad
  let l:=b-1
  let A:=qsum p n
  let B:=qsum p k
  let C:=qsum p (n+k)
  let T:=countScan p n k
  apply withThreeTables appendLaw l A B C
  intro ac astr bc bs cc cs ta tb tc
  apply tableExists appendLaw T (l+1)
  intro dc hd; apply hd; intro ds td
  have e:=claim p n k l (A l) (B l) (C l) (T l) ac astr bc bs cc cs dc ds
    (firstCell ta) (firstCell tb) (firstCell tc) (firstCell td) (lastCell ta) (lastCell tb) (lastCell tc) (lastCell td)
    (auxStepLaw p n k l ac astr bc bs cc cs dc ds hp ta tb tc td)
  have sumEq (x:Nat):qsum p x l=cleanIcoSum p x b := (qsumRangeCF p x hp l).trans (icoSumRange p x b).symm
  have countEq:T l=carryCount p n k b := countRange p n k l
  exact bad ((sumEq (n+k)).symm.trans (e.trans (congrArg₂ Nat.add (congrArg₂ Nat.add (sumEq n) (sumEq k)) countEq)))
end Peanlib.KummerAuxGraphExact
#print axioms Peanlib.KummerAuxGraphExact.auxStepLaw
#print axioms Peanlib.KummerAuxGraphExact.auxSumGraph
