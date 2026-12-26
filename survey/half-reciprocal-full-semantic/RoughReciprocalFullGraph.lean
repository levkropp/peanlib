import Replay
import SubsetView
namespace Peanlib.RoughReciprocalFullGraph
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev SelectedPA (k p:Nat) := NPair (NLe k p) (PrimePA p)
abbrev BadPA (k n:Nat) := NEx fun p=>NPair (SelectedPA k p) (DvdGraphPA p n)
abbrev CountStep (k i x y:Nat) :=
  NPair (BadPA k (i+1)→y=x+1) (¬BadPA k (i+1)→y=x)
abbrev CountSteps (k N a b:Nat) :=
  ∀ i x y:Nat, NLt i N→Cell a b i x→Cell a b (i+1) y→CountStep k i x y
abbrev CountGraph (k N a b R:Nat) :=
  NPair (Cell a b 0 0) (NPair (Cell a b N R) (CountSteps k N a b))

abbrev FloorStep (k i p x y:Nat) :=
  NPair (SelectedPA k p→NEx fun q=>NPair (QGraphPA i p q) (y=x+q))
    (¬SelectedPA k p→y=x)
abbrev FloorSteps (k i L a b:Nat) :=
  ∀ p x y:Nat, NLt p L→Cell a b p x→Cell a b (p+1) y→FloorStep k i p x y
abbrev FloorGraph (k i L a b F:Nat) :=
  NPair (Cell a b 0 0) (NPair (Cell a b L F) (FloorSteps k i L a b))
abbrev FloorExists (k i L F:Nat) := NEx fun a=>NEx fun b=>FloorGraph k i L a b F
abbrev FloorSeriesSteps (k N a b:Nat) :=
  ∀ i F:Nat, NLe i N→Cell a b i F→FloorExists k i (N+1) F
abbrev FloorSeries (k N a b F:Nat) :=
  NPair (Cell a b N F) (FloorSeriesSteps k N a b)

abbrev WeightStep (k p d w d1 w1:Nat) :=
  NPair (SelectedPA k p→NPair (d1=p*d) (w1=d+p*w))
    (¬SelectedPA k p→NPair (d1=d) (w1=w))
abbrev WeightSteps (k L a b c d:Nat) :=
  ∀ p u v u1 v1:Nat, NLt p L→Cell a b p u→Cell c d p v→
    Cell a b (p+1) u1→Cell c d (p+1) v1→WeightStep k p u v u1 v1
abbrev WeightGraph (k L a b c d D W:Nat) :=
  NPair (Cell a b 0 1) (NPair (Cell c d 0 0) (NPair (Cell a b L D)
    (NPair (Cell c d L W) (WeightSteps k L a b c d))))

-- The complete first-order object-language formula, with only representation
-- graph predicates as inputs. No presumed cardinal inequality occurs.
abbrev FullTarget : Prop :=
  ∀ k N a b R c d F e f g h D W:Nat,
    CountGraph k N a b R→FloorSeries k N c d F→WeightGraph k (N+1) e f g h D W→NLe (R*D) (N*W)

theorem codedFullRough : FullTarget := by
  intro k N a b R c d F e f g h D W gr gf gw no
  exact Replay.exportedNegative (fun _ rest=>rest (fun _ rest=>rest (fun proof _=>proof k N a b R c d F e f g h D W gr gf gw no)))

theorem certAppend : AppendLaw := by
  intro a b n y no
  exact Replay.exportedNegative (fun law _=>law a b n y no)

theorem pLeft {P Q:Prop} [Stable P] (h:NPair P Q) : P :=
  Stable.take (fun no=>h (fun p _=>no p))
theorem pRight {P Q:Prop} [Stable Q] (h:NPair P Q) : Q :=
  Stable.take (fun no=>h (fun _ q=>no q))
def pBoth {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q

def readAt (a b i:Nat) := a%modulus b i
theorem readAtCell (a b i:Nat) : Cell a b i (readAt a b i) := by
  intro no
  have pos : 0<modulus b i := Nat.succ_pos _
  apply no ((nLtIff _ _).mpr (Nat.mod_lt _ pos))
  intro reject
  have e : a=(a/(modulus b i))*(modulus b i)+a%(modulus b i) :=
    (Peanlib.ScopeListSum.splitNat pos a).symm.trans
      (congrArg (·+a%(modulus b i)) (Nat.mul_comm (modulus b i) (a/(modulus b i))))
  exact reject (a/(modulus b i)) e

end Peanlib.RoughReciprocalFullGraph
#print axioms Peanlib.RoughReciprocalFullGraph.codedFullRough
#print axioms Peanlib.RoughReciprocalFullGraph.certAppend

