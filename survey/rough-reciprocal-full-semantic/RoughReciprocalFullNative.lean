import RoughReciprocalFullGraph
import Mathlib.NumberTheory.SmoothNumbers
namespace Peanlib.RoughReciprocalFullNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothFilterPilot Peanlib.SmoothSubsetView
open Peanlib.RoughReciprocalFullGraph
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev Selected (k p:Nat) := k≤p∧factorPrime p
def selectDecision (k p:Nat) : Decidable (Selected k p) :=
  @instDecidableAnd _ _ (Nat.decLe _ _) (Peanlib.FactorizationView.primeDecision p)
theorem selectedIff (k p:Nat) : SelectedPA k p ↔ Selected k p := by
  constructor
  · intro h
    have hp : PrimePA p := pRight h
    exact ⟨(nLeIff _ _).mp (pLeft h),primePAValue p hp⟩
  · intro h
    exact pBoth ((nLeIff _ _).mpr h.1) (primePAFromValue p h.2)

theorem badIff (k n:Nat) : BadPA k n ↔ n∉Nat.smoothNumbers k := by
  constructor
  · intro hb hc
    have good := Nat.mem_smoothNumbers'.mp hc
    apply hb
    intro p data
    have sel := (selectedIff k p).mp (pLeft data)
    have pd := (nDvdIff _ _).mp (pRight data)
    exact Nat.not_lt_of_ge sel.1 (good p sel.2 pd)
  · intro hb no
    apply hb
    have source : n∈Nat.smoothNumbers k := by
      apply Nat.mem_smoothNumbers'.mpr
      intro p pr hd
      exact Nat.lt_of_not_ge (fun ge=>no p (pBoth ((selectedIff k p).mpr ⟨ge,pr⟩) ((nDvdIff _ _).mpr hd)))
    exact source

abbrev RoughCond (k n:Nat) := n≠0∧n∉Nat.smoothNumbers k
def roughCondDecision (k n:Nat) : Decidable (RoughCond k n) := inferInstance
theorem positiveBad (k i:Nat) : BadPA k (i+1) ↔ RoughCond k (i+1) :=
  (badIff k (i+1)).trans ⟨fun h=>⟨Nat.succ_ne_zero i,h⟩,fun h=>h.2⟩

def roughNext (k n x:Nat) : Nat := @ite Nat (RoughCond k n) (roughCondDecision k n) (x+1) x
def floorNext (k i p x:Nat) : Nat := @ite Nat (Selected k p) (selectDecision k p) (x+i/p) x
def denNext (k p d:Nat) : Nat := @ite Nat (Selected k p) (selectDecision k p) (p*d) d
def numNext (k p d w:Nat) : Nat := @ite Nat (Selected k p) (selectDecision k p) (d+p*w) w

def roughTrace (k:Nat) : Nat→Nat
  | 0=>0
  | i+1=>roughNext k (i+1) (roughTrace k i)
def floorTrace (k i:Nat) : Nat→Nat
  | 0=>0
  | p+1=>floorNext k i p (floorTrace k i p)
def denTrace (k:Nat) : Nat→Nat
  | 0=>1
  | p+1=>denNext k p (denTrace k p)
def numTrace (k:Nat) : Nat→Nat
  | 0=>0
  | p+1=>numNext k p (denTrace k p) (numTrace k p)

theorem countStepRealize (k i x:Nat) : CountStep k i x (roughNext k (i+1) x) := by
  apply pBoth
  · intro b; exact if_pos ((positiveBad k i).mp b)
  · intro no; exact if_neg (fun h=>no ((positiveBad k i).mpr h))

theorem countStepUnique {k i x y:Nat} (g:CountStep k i x y) : y=roughNext k (i+1) x := by
  let _ : Decidable (RoughCond k (i+1)) := roughCondDecision k (i+1)
  by_cases h:RoughCond k (i+1)
  · exact ((pLeft g) ((positiveBad k i).mpr h)).trans (if_pos h).symm
  · exact ((pRight g) (fun b=>h ((positiveBad k i).mp b))).trans (if_neg h).symm

theorem floorStepRealize (k i p x:Nat) : FloorStep k i p x (floorNext k i p x) := by
  apply pBoth
  · intro h no
    apply no (i/p)
    exact pBoth (quotGraphPA i p) (if_pos ((selectedIff k p).mp h))
  · intro h
    exact if_neg (fun s=>h ((selectedIff k p).mpr s))

theorem weightStepRealize (k p d w:Nat) : WeightStep k p d w (denNext k p d) (numNext k p d w) := by
  apply pBoth
  · intro h
    have yes := (selectedIff k p).mp h
    exact pBoth (if_pos yes) (if_pos yes)
  · intro h
    have no := fun s=>h ((selectedIff k p).mpr s)
    exact pBoth (if_neg no) (if_neg no)

theorem weightStepUnique {k p d w d1 w1:Nat} (g:WeightStep k p d w d1 w1) :
    d1=denNext k p d ∧ w1=numNext k p d w := by
  let _ : Decidable (Selected k p) := selectDecision k p
  by_cases h:Selected k p
  · have data := (pLeft g) ((selectedIff k p).mpr h)
    exact ⟨(pLeft data).trans (if_pos h).symm,(pRight data).trans (if_pos h).symm⟩
  · have data := (pRight g) (fun s=>h ((selectedIff k p).mp s))
    exact ⟨(pLeft data).trans (if_neg h).symm,(pRight data).trans (if_neg h).symm⟩

theorem countGraphTable (k N a b:Nat) (t:Table a b (N+1) (roughTrace k)) :
    CountGraph k N a b (roughTrace k N) := by
  apply pBoth (firstCell t)
  apply pBoth (lastCell t)
  intro i x y hi hx hy
  have hi' := (nLtIff _ _).mp hi
  have ex := cellUnique hx (t i ((nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))))
  have ey := cellUnique hy (t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi')))
  subst x; subst y
  exact countStepRealize k i _

theorem floorGraphTable (k i L a b:Nat) (t:Table a b (L+1) (floorTrace k i)) :
    FloorGraph k i L a b (floorTrace k i L) := by
  apply pBoth (firstCell t)
  apply pBoth (lastCell t)
  intro p x y hp hx hy
  have hp' := (nLtIff _ _).mp hp
  have ex := cellUnique hx (t p ((nLtIff _ _).mpr (Nat.lt_trans hp' (Nat.lt_succ_self _))))
  have ey := cellUnique hy (t (p+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hp')))
  subst x; subst y
  exact floorStepRealize k i p _

theorem floorExistsTrace (k i L:Nat) : FloorExists k i L (floorTrace k i L) := by
  intro no
  apply tableExists certAppend (floorTrace k i) (L+1)
  intro a ta; apply ta; intro b t
  exact no a (fun reject=>reject b (floorGraphTable k i L a b t))

theorem seriesGraphTable (k N a b:Nat) (t:Table a b (N+1) (fun i=>floorTrace k i (N+1))) :
    FloorSeries k N a b (floorTrace k N (N+1)) := by
  apply pBoth (lastCell t)
  intro i F hi hF
  have e:=cellUnique hF (t i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp hi))))
  subst F
  exact floorExistsTrace k i (N+1)

theorem weightGraphTable (k L a b c d:Nat) (td:Table a b (L+1) (denTrace k)) (tw:Table c d (L+1) (numTrace k)) :
    WeightGraph k L a b c d (denTrace k L) (numTrace k L) := by
  apply pBoth (firstCell td); apply pBoth (firstCell tw); apply pBoth (lastCell td); apply pBoth (lastCell tw)
  intro p u v u1 v1 hp hu hv hu1 hv1
  have hp' := (nLtIff _ _).mp hp
  have h0 := (nLtIff p (L+1)).mpr (Nat.lt_trans hp' (Nat.lt_succ_self _))
  have h1 := (nLtIff (p+1) (L+1)).mpr (Nat.succ_lt_succ hp')
  have eu:=cellUnique hu (td p h0)
  have ev:=cellUnique hv (tw p h0)
  have eu1:=cellUnique hu1 (td (p+1) h1)
  have ev1:=cellUnique hv1 (tw (p+1) h1)
  subst u; subst v; subst u1; subst v1
  exact weightStepRealize k p _ _

theorem countCorrect {k N a b R:Nat} (g:CountGraph k N a b R) : R=roughTrace k N := by
  have start:Cell a b 0 0 := pLeft g
  have rest : NPair (Cell a b N R) (CountSteps k N a b) := pRight g
  have finish : Cell a b N R := pLeft rest
  have step : CountSteps k N a b := pRight rest
  have agree : ∀ i:Nat,i≤N → readAt a b i=roughTrace k i := by
    intro i
    induction i with
    | zero=>intro _; exact cellUnique (readAtCell a b 0) start
    | succ i ih=>
      intro hi
      have prev:=ih (Nat.le_of_succ_le hi)
      have tr:=step i _ _ ((nLtIff _ _).mpr hi) (readAtCell a b i) (readAtCell a b (i+1))
      exact (countStepUnique tr).trans (congrArg (roughNext k (i+1)) prev)
  exact (cellUnique finish (readAtCell a b N)).trans (agree N (Nat.le_refl _))

theorem weightCorrect {k L a b c d D W:Nat} (g:WeightGraph k L a b c d D W) :
    D=denTrace k L∧W=numTrace k L := by
  have startD : Cell a b 0 1 := pLeft g
  have rest1 : NPair (Cell c d 0 0) (NPair (Cell a b L D) (NPair (Cell c d L W) (WeightSteps k L a b c d))) := pRight g
  have startW : Cell c d 0 0 := pLeft rest1
  have rest2 : NPair (Cell a b L D) (NPair (Cell c d L W) (WeightSteps k L a b c d)) := pRight rest1
  have finishD : Cell a b L D := pLeft rest2
  have rest3 : NPair (Cell c d L W) (WeightSteps k L a b c d) := pRight rest2
  have finishW : Cell c d L W := pLeft rest3
  have step : WeightSteps k L a b c d := pRight rest3
  have agree : ∀ i:Nat,i≤L → readAt a b i=denTrace k i∧readAt c d i=numTrace k i := by
    intro i
    induction i with
    | zero=>intro _; exact ⟨cellUnique (readAtCell a b 0) startD,cellUnique (readAtCell c d 0) startW⟩
    | succ i ih=>
      intro hi
      have prev:=ih (Nat.le_of_succ_le hi)
      have tr:=step i _ _ _ _ ((nLtIff _ _).mpr hi) (readAtCell a b i) (readAtCell c d i) (readAtCell a b (i+1)) (readAtCell c d (i+1))
      have eqs:=weightStepUnique tr
      exact ⟨eqs.1.trans (congrArg (denNext k i) prev.1),
        eqs.2.trans (congrArg₂ (numNext k i) prev.1 prev.2)⟩
  exact ⟨(cellUnique finishD (readAtCell a b L)).trans (agree L (Nat.le_refl _)).1,
    (cellUnique finishW (readAtCell c d L)).trans (agree L (Nat.le_refl _)).2⟩

abbrev NativeIneq : Prop := ∀ N k:Nat,
  roughTrace k N*denTrace k (N+1)≤N*numTrace k (N+1)

theorem graphToNative (H:FullTarget) : NativeIneq := by
  intro N k
  apply (nLeIff _ _).mp
  intro no
  apply tableExists certAppend (roughTrace k) (N+1)
  intro a ta; apply ta; intro b rt
  apply tableExists certAppend (fun i=>floorTrace k i (N+1)) (N+1)
  intro c tc; apply tc; intro d ft
  apply tableExists certAppend (denTrace k) ((N+1)+1)
  intro e te; apply te; intro f dt
  apply tableExists certAppend (numTrace k) ((N+1)+1)
  intro g tg; apply tg; intro h wt
  exact H k N a b (roughTrace k N) c d (floorTrace k N (N+1)) e f g h (denTrace k (N+1)) (numTrace k (N+1))
    (countGraphTable k N a b rt) (seriesGraphTable k N c d ft) (weightGraphTable k (N+1) e f g h dt wt) no

theorem nativeToGraph (H:NativeIneq) : FullTarget := by
  intro k N a b R c d F e f g h D W gr gf gw
  have rc := countCorrect gr
  have ww := weightCorrect gw
  apply (nLeIff _ _).mpr
  rw [rc,ww.1,ww.2]
  exact H N k

end Peanlib.RoughReciprocalFullNative
#print axioms Peanlib.RoughReciprocalFullNative.graphToNative
#print axioms Peanlib.RoughReciprocalFullNative.nativeToGraph
