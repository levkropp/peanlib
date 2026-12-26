import RoughReciprocalFullGraph
namespace Peanlib.HalfReciprocalFullGraph
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.RoughReciprocalFullGraph
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev SmoothPA (k n:Nat) := NPair (n≠0) (∀ p:Nat, PrimePA p→DvdGraphPA p n→NLt p k)
abbrev SquareFreePA (d:Nat) := ∀ q:Nat, DvdGraphPA (q*q) d→q=1
abbrev DecompLaw := ∀ n:Nat, NLt 0 n→NEx fun a=>NEx fun b=>
    NPair (NLt 0 a) (NPair (NLt 0 b) (NPair (b*b*a=n) (SquareFreePA a)))
theorem certDecomp : DecompLaw := by
  intro n hn no
  exact Replay.exportedNegative (fun _ rest=>rest (fun law _=>law n hn no))

abbrev EnumInj (a b n:Nat) := ∀ i j x:Nat, NLt i n→NLt j n→Cell a b i x→Cell a b j x→i=j
abbrev PrimeRange (k c a b:Nat) := ∀ i p:Nat, NLt i c→Cell a b i p→NPair (PrimePA p) (NLt p k)
abbrev PrimeCover (k c a b:Nat) := ∀ p:Nat, PrimePA p→NLt p k→NEx fun i=>NPair (NLt i c) (Cell a b i p)
abbrev PrimeEnum (k c a b:Nat) := NPair (PrimeRange k c a b) (NPair (PrimeCover k c a b) (EnumInj a b c))

abbrev MaskLocal (d p bit x y:Nat) :=
  NPair (NLt bit 2) (NPair (NPair (bit=1→DvdGraphPA p d) (DvdGraphPA p d→bit=1)) (y=x*2+bit))
abbrev MaskSteps (pa pb c d ma mb ba bb:Nat) :=
  ∀ i p bit x y:Nat, NLt i c→Cell pa pb i p→Cell ba bb i bit→Cell ma mb i x→Cell ma mb (i+1) y→MaskLocal d p bit x y
abbrev MaskGraph (pa pb c d ma mb ba bb M:Nat) :=
  NPair (Cell ma mb 0 0) (NPair (Cell ma mb c M) (MaskSteps pa pb c d ma mb ba bb))

abbrev SmoothRange (k N S a b:Nat) :=
  ∀ i n:Nat, NLt i S→Cell a b i n→NPair (NLt 0 n) (NPair (NLe n N) (SmoothPA k n))
abbrev SmoothCover (k N S a b:Nat) :=
  ∀ n:Nat, NLt 0 n→NLe n N→SmoothPA k n→NEx fun i=>NPair (NLt i S) (Cell a b i n)
abbrev SmoothEnum (k N S a b:Nat) :=
  NPair (SmoothRange k N S a b) (NPair (SmoothCover k N S a b) (EnumInj a b S))

abbrev SmoothCountStep (k i x y:Nat) :=
  NPair (SmoothPA k (i+1)→y=x+1) (¬SmoothPA k (i+1)→y=x)
abbrev SmoothCountSteps (k N a b:Nat) :=
  ∀ i x y:Nat, NLt i N→Cell a b i x→Cell a b (i+1) y→SmoothCountStep k i x y
abbrev SmoothCountGraph (k N a b S:Nat) :=
  NPair (Cell a b 0 0) (NPair (Cell a b N S) (SmoothCountSteps k N a b))

abbrev RankSpec (pa pb c n root x d r ma mb ba bb M:Nat) :=
  NPair (NLt 0 d) (NPair ((r+1)*(r+1)*d=n) (NPair (SquareFreePA d)
    (NPair (MaskGraph pa pb c d ma mb ba bb M) (x=M*root+r))))
abbrev RankExists (pa pb c n root x:Nat) :=
  NEx fun d=>NEx fun r=>NEx fun ma=>NEx fun mb=>NEx fun ba=>NEx fun bb=>NEx fun M=>
    RankSpec pa pb c n root x d r ma mb ba bb M
abbrev RankGraph (pa pb c ea eb S ra rb root:Nat) :=
  ∀ i n x:Nat, NLt i S→Cell ea eb i n→Cell ra rb i x→RankExists pa pb c n root x

abbrev FullHalfTarget : Prop :=
  ∀ k c pa pb M N root sa sb S ea eb ra rb qa qb R fa fb F da db wa wb D W:Nat,
    PrimeEnum k c pa pb→PowerGraphPA 2 c M→PowerGraphPA 4 (c+1) N→
    NPair (NLe (root*root) N) (NLt N (root.succ*root.succ))→
    SmoothCountGraph k N sa sb S→CountGraph k N qa qb R→SmoothEnum k N S ea eb→
    RankGraph pa pb c ea eb S ra rb root→FloorSeries k N fa fb F→WeightGraph k (N+1) da db wa wb D W→NLe D (W+W)

theorem codedFullHalf : FullHalfTarget := by
  intro k c pa pb M N root sa sb S ea eb ra rb qa qb R fa fb F da db wa wb D W
    pp pm pn hr sc rc se rk fl wt no
  apply Replay.exportedNegative
  intro _ rest; apply rest; intro _ rest; apply rest; intro _ proof
  exact proof k c pa pb M N root sa sb S ea eb ra rb qa qb R fa fb F da db wa wb D W pp pm pn hr sc rc se rk fl wt no
end Peanlib.HalfReciprocalFullGraph
#print axioms Peanlib.HalfReciprocalFullGraph.certDecomp
#print axioms Peanlib.HalfReciprocalFullGraph.codedFullHalf
