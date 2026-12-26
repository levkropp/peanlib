import JacobiNativeFactors
import QRLegendreSemantic

namespace Peanlib.JacobiNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false

abbrev OddN (a : Nat) := ∃ k : Nat, a=k+k+1
abbrev LGraph (p a z : Nat) := NPair (DvdGraphPA p a→z=0)
  ((DvdGraphPA p a→False)→NPair (SquarePA p a→z=1) ((SquarePA p a→False)→z=2))
abbrev PGraph (n z : Nat) := NPair (EvenPA n→z=1) ((EvenPA n→False)→z=2)
abbrev EGraph (a b z : Nat) := NEx fun l=>NEx fun m=>NPair (nQuot a 2 l) (NPair (nQuot b 2 m) (PGraph (l*m) z))
abbrev ProductGraph (row : Nat → Nat → Prop) (n z : Nat) :=
  NEx fun a=>NEx fun b=>NPair (Cell a b 0 1) (NPair (Cell a b n z)
    (∀ i, NLt i n → NEx fun x=>NEx fun y=>NPair (Cell a b i x) (NPair (row i y) (Cell a b i.succ (x*y)))))
abbrev FGraph (c d n z : Nat) := ProductGraph (Cell c d) n z
abbrev JRow (a c d i z : Nat) := NEx fun p=>NPair (Cell c d i p) (LGraph p a z)
abbrev JGraph (a c d n z : Nat) := ProductGraph (JRow a c d) n z
abbrev GoodGraph (c d n : Nat) := ∀ i p, NLt i n→Cell c d i p→NPair (PrimePA p) (p≠2)

def signCode (a p : Nat) : Nat :=
  if hp : 0<p then
    if a%p=0 then 0 else
      @ite Nat (cleanSquare p (zcast p a)) (squareDecision p hp _) 1 2
  else 0
def epsCode (a b : Nat) : Nat := if (a/2*(b/2))%2=0 then 1 else 2
def decode3 (n : Nat) : Int := match n%3 with | 0 => 0 | 1 => 1 | _ => -1
def jacobiCode (a b : Nat) := prodNat ((cleanPrimeFactorsList b).map (signCode a))

theorem signGraph (p a : Nat) (hp : 0<p) : LGraph p a (signCode a p) := by
  unfold signCode
  rw [dif_pos hp]
  by_cases hz : a%p=0
  · rw [if_pos hz]
    intro reject
    apply reject (fun _=>rfl)
    intro h
    exact False.elim (h ((nDvdIff _ _).mpr ((Peanlib.Compare.dvdMod _ _).mpr hz)))
  · rw [if_neg hz]
    intro reject
    apply reject
    · intro h
      exact False.elim (hz ((Peanlib.Compare.dvdMod _ _).mp ((nDvdIff _ _).mp h)))
    · intro _ deny
      letI : Decidable (cleanSquare p (zcast p a)) := squareDecision p hp _
      by_cases hs : cleanSquare p (zcast p a)
      · rw [if_pos hs] at deny
        exact deny (fun _=>rfl) (fun no=>False.elim (no (squareNatTo p a hp hs)))
      · rw [if_neg hs] at deny
        exact deny (fun h=>False.elim (hs (squareNatFrom p a hp h))) (fun _=>rfl)

theorem epsGraph (a b : Nat) : EGraph a b (epsCode a b) := by
  intro reject
  apply reject (a/2)
  intro no
  apply no (b/2)
  intro h
  apply h
  · exact (ndivIff _ _ _).mpr rfl
  · intro deny
    apply deny ((ndivIff _ _ _).mpr rfl)
    intro deny'
    by_cases ev : (a/2*(b/2))%2=0
    · exact deny' (fun _=>if_pos ev) (fun h=>False.elim (h ((nEvenIff _).mpr ((evenDvd _).mpr ((Peanlib.Compare.dvdMod _ _).mpr ev)))))
    · exact deny' (fun h=>False.elim (ev ((Peanlib.Compare.dvdMod _ _).mp ((evenDvd _).mp ((nEvenIff _).mp h))))) (fun _=>if_neg ev)

theorem appendLaw : AppendLaw := by
  intro a b n y reject
  apply Peanlib.QuadraticLinks.exportedNegative
  intro append _
  exact append a b n y reject

theorem productFromRows (l : List Nat) (row : Nat→Nat→Prop)
    (rowSound : ∀ i, i<l.length → row i (readNat l i)) :
    ProductGraph row l.length (prodNat l) := by
  intro reject
  apply tableExists appendLaw (foldScan Nat.mul l 1) (l.length+1)
  intro a ha;apply ha
  intro b tbl
  apply reject a
  intro rejectB
  apply rejectB b
  intro deny
  apply deny (tbl 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _)))
  intro deny2
  have endEq : foldScan Nat.mul l 1 l.length=prodNat l := (foldEndMul l 1).trans (Nat.one_mul _)
  apply deny2 (endEq ▸ tbl l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
  intro i hi no
  have live:i<l.length := (nLtIff _ _).mp hi
  apply no (foldScan Nat.mul l 1 i)
  intro no2
  apply no2 (readNat l i)
  intro no3
  apply no3 (tbl i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
  intro no4
  exact no4 (rowSound i live) (tbl i.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ live)))

theorem listProductFromTable (l : List Nat) (c d : Nat) (tbl : Table c d l.length (readNat l)) :
    FGraph c d l.length (prodNat l) := productFromRows l (Cell c d) (fun i h=>tbl i ((nLtIff _ _).mpr h))

theorem oddNonzero {a : Nat} (h : OddN a) : a≠0 := by
  obtain ⟨k,hk⟩ := h
  intro e
  exact Nat.noConfusion (hk.symm.trans e)
theorem oddRemainder {a : Nat} (h : OddN a) : a%2=1 := by
  obtain ⟨k,hk⟩ := h
  have v : 2*k+1=a := ((congrArg (fun t=>t+1) ((Nat.two_mul k))).trans hk.symm)
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt a (by decide)) (by decide : 1<2) ((Peanlib.Compare.splitNat (by decide : 0<2) a).trans v.symm)).2

theorem memberDvdProduct (l : List Nat) (p : Nat) (h : p∈l) : p∣prodNat l := by
  induction l with
  | nil => exact nomatch h
  | cons a l ih =>
    cases h with
    | head => exact ⟨prodNat l,rfl⟩
    | tail _ h =>
      obtain ⟨q,e⟩ := ih h
      exact ⟨a*q, (congrArg (fun t=>a*t) e).trans ((Peanlib.ScopeListSum.mulAssoc a p q).symm.trans ((congrArg (fun t=>t*q) (Nat.mul_comm a p)).trans (Peanlib.ScopeListSum.mulAssoc p a q)))⟩

theorem goodFromTable (a c d : Nat) (ha : OddN a)
    (tbl : Table c d (cleanPrimeFactorsList a).length (readNat (cleanPrimeFactorsList a))) :
    GoodGraph c d (cleanPrimeFactorsList a).length := by
  intro i p hi cell reject
  have live:i<(cleanPrimeFactorsList a).length := (nLtIff _ _).mp hi
  have hEq : p=readNat (cleanPrimeFactorsList a) i := cellUnique cell (tbl i hi)
  have mem : p∈cleanPrimeFactorsList a := hEq.symm ▸ readNatMem _ i live
  apply reject (primePAFromValue p (factorMemberPrime mem))
  intro e
  have hdiv : p∣a := factorProduct (oddNonzero ha) ▸ memberDvdProduct _ p mem
  have hzero : a%2=0 := (Peanlib.Compare.dvdMod _ _).mp (e ▸ hdiv)
  exact Nat.noConfusion (hzero.symm.trans (oddRemainder ha))

theorem jacobiFromTable (a b c d : Nat)
    (tbl : Table c d (cleanPrimeFactorsList b).length (readNat (cleanPrimeFactorsList b))) :
    JGraph a c d (cleanPrimeFactorsList b).length (jacobiCode a b) := by
  let l := cleanPrimeFactorsList b
  have rowSound : ∀ i, i<(l.map (signCode a)).length → JRow a c d i (readNat (l.map (signCode a)) i) := by
    intro i hi
    have live:i<l.length := mapLen _ l ▸ hi
    let p := readNat l i
    have hp : factorPrime p := factorMemberPrime (readNatMem l i live)
    have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
    intro no
    apply no p
    intro deny
    apply deny (tbl i ((nLtIff _ _).mpr live))
    exact (readMap _ l i live).symm ▸ signGraph p a pp
  exact mapLen _ l ▸ productFromRows (l.map (signCode a)) (JRow a c d) rowSound

end Peanlib.JacobiNative
#print axioms Peanlib.JacobiNative.signGraph
#print axioms Peanlib.JacobiNative.epsGraph
#print axioms Peanlib.JacobiNative.appendLaw
#print axioms Peanlib.JacobiNative.productFromRows
#print axioms Peanlib.JacobiNative.listProductFromTable
#print axioms Peanlib.JacobiNative.oddNonzero
#print axioms Peanlib.JacobiNative.oddRemainder
#print axioms Peanlib.JacobiNative.memberDvdProduct
#print axioms Peanlib.JacobiNative.goodFromTable
#print axioms Peanlib.JacobiNative.jacobiFromTable
