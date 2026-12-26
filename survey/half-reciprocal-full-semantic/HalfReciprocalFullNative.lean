import HalfMaskNative
namespace Peanlib.HalfReciprocalFullNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.RoughReciprocalFullGraph Peanlib.RoughReciprocalFullNative
open Peanlib.HalfReciprocalFullGraph Peanlib.HalfEnumNative Peanlib.HalfMaskNative
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
noncomputable section
def rawN (k:Nat) : Nat := Nat.pow 4 ((Nat.primesBelow k).card+1)
abbrev NativeHalfTarget : Prop := ∀ k:Nat,
    denTrace k (rawN k+1)≤numTrace k (rawN k+1)+numTrace k (rawN k+1)

-- The graph statement is applied to actual complete finite prime and smooth
-- enumerations, actual count traces, actual bounded decomposition/masks and
-- ranks, actual consecutive quotient sums, and exact rational weight folds.
theorem graphToNativeHalf (H:FullHalfTarget) : NativeHalfTarget := by
  intro k
  let c:=(primeNative k).length
  let M:=Nat.pow 2 c
  let N:=rawN k
  let root:=N.sqrt
  let S:=(smoothNative N k).length
  let R:=roughTrace k N
  let F:=floorTrace k N (N+1)
  let D:=denTrace k (N+1)
  let W:=numTrace k (N+1)
  have pN : PowerGraphPA 4 (c+1) N := by
    change PowerGraphPA 4 ((primeNative k).length+1) (rawN k)
    rw [primeNativeLen]
    exact powGraphPA certAppend _ _
  have rootCorrect := MinFacRoot.rootCorrect N
  have rootGraph : NPair (NLe (root*root) N) (NLt N (root.succ*root.succ)) :=
    pBoth ((nLeIff _ _).mpr rootCorrect.1) ((nLtIff _ _).mpr rootCorrect.2)
  apply (nLeIff _ _).mp
  intro no
  apply tableExists certAppend (readNat (primeNative k)) c
  intro pa ta; apply ta; intro pb pt
  apply tableExists certAppend (smoothTrace k) (N+1)
  intro sa tsa; apply tsa; intro sb st
  apply tableExists certAppend (readNat (smoothNative N k)) S
  intro ea tea; apply tea; intro eb et
  apply tableExists certAppend (rankTrace k N) S
  intro ra tra; apply tra; intro rb rt
  apply tableExists certAppend (roughTrace k) (N+1)
  intro qa tqa; apply tqa; intro qb qt
  apply tableExists certAppend (fun i=>floorTrace k i (N+1)) (N+1)
  intro fa tfa; apply tfa; intro fb ft
  apply tableExists certAppend (denTrace k) ((N+1)+1)
  intro da tda; apply tda; intro db dt
  apply tableExists certAppend (numTrace k) ((N+1)+1)
  intro wa twa; apply twa; intro wb wt
  have sc : SmoothCountGraph k N sa sb S :=
    Eq.mp (congrArg (SmoothCountGraph k N sa sb) (smoothTraceLength k N)) (smoothCountTable k N sa sb st)
  exact H k c pa pb M N root sa sb S ea eb ra rb qa qb R fa fb F da db wa wb D W (primeEnumTable k pa pb pt)
    (powGraphPA certAppend 2 c) pN rootGraph sc (countGraphTable k N qa qb qt)
    (smoothEnumTable k N ea eb et) (rankGraphTable k N pa pb ea eb ra rb pt et rt)
    (seriesGraphTable k N fa fb ft) (weightGraphTable k (N+1) da db wa wb dt wt) no

-- No appeal to the closed PA proof: every arbitrary correctly represented
-- graph has the actual original prime count, limit, numerator and denominator.
theorem nativeToGraphHalf (H:NativeHalfTarget) : FullHalfTarget := by
  intro k c pa pb M N root sa sb S ea eb ra rb qa qb R fa fb F da db wa wb D W
    pg pm pn hr sc rc se rk fl wt
  have ec := primeEnumCorrect pg
  have eN : N=rawN k := (powerGraphValue 4 (c+1) N pn).trans (congrArg (fun j=>Nat.pow 4 (j+1)) ec)
  have eqs:=weightCorrect wt
  apply (nLeIff _ _).mpr
  rw [eqs.1,eqs.2,eN]
  exact H k
end
end Peanlib.HalfReciprocalFullNative
#print axioms Peanlib.HalfReciprocalFullNative.graphToNativeHalf
#print axioms Peanlib.HalfReciprocalFullNative.nativeToGraphHalf
