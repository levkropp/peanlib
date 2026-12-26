import NormProductBase
namespace Peanlib.RatValuation
open Peanlib.Compare
open Peanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem mulExact : ∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] {q r : Rat}, q ≠ rint 0 → r ≠ rint 0 → Int.ofNat (V p (mn q r).natAbs) - Int.ofNat (V p (md q r)) = R p q + R p r := by
  intro p hp q r hq hr
  let a := q.num.natAbs
  let b := r.num.natAbs
  let c := q.den
  let d := r.den
  let g := g1 q r
  let h := g2 q r
  let A := a/g
  let B := b/h
  let C := c/h
  let D := d/g
  have pa : a≠0 := numeratorNonzero q hq
  have pb : b≠0 := numeratorNonzero r hr
  have pc : c≠0 := q.den_nz
  have pd : d≠0 := r.den_nz
  have pg : 0<g := gcdPos a d pd
  have ph : 0<h := gcdPos b c pc
  have ga : g ∣ a := (gcdGreatest a d).1
  have gd : g ∣ d := (gcdGreatest a d).2.1
  have hb : h ∣ b := (gcdGreatest b c).1
  have hc : h ∣ c := (gcdGreatest b c).2.1
  have pA : A≠0 := nonzeroOfPos (quotPos g a ga pa)
  have pB : B≠0 := nonzeroOfPos (quotPos h b hb pb)
  have pC : C≠0 := nonzeroOfPos (quotPos h c hc pc)
  have pD : D≠0 := nonzeroOfPos (quotPos g d gd pd)
  have primeP := (Peanlib.MathlibView.primeIff p).mpr hp.out
  have valMul (x y : Nat) (hx : x≠0) (hy : y≠0) : V p (x*y)=V p x+V p y := Peanlib.PadicNormProduct.valMul p x y primeP hx hy
  have nA : V p a = V p g+V p A := (congrArg (V p) (mulQuot ga)).symm.trans (valMul g A (nonzeroOfPos pg) pA)
  have nB : V p b = V p h+V p B := (congrArg (V p) (mulQuot hb)).symm.trans (valMul h B (nonzeroOfPos ph) pB)
  have nC : V p c = V p h+V p C := (congrArg (V p) (mulQuot hc)).symm.trans (valMul h C (nonzeroOfPos ph) pC)
  have nD : V p d = V p g+V p D := (congrArg (V p) (mulQuot gd)).symm.trans (valMul g D (nonzeroOfPos pg) pD)
  change Int.ofNat (V p ((zquot q.num g)*(zquot r.num h)).natAbs) - Int.ofNat (V p (C*D)) = Int.ofNat (V p a)-Int.ofNat (V p c) + (Int.ofNat (V p b)-Int.ofNat (V p d))
  rw [absMul,zquotAbs q.num g pg ga,zquotAbs r.num h ph hb]
  change Int.ofNat (V p (A*B)) - Int.ofNat (V p (C*D)) = Int.ofNat (V p a)-Int.ofNat (V p c) + (Int.ofNat (V p b)-Int.ofNat (V p d))
  rw [valMul A B pA pB,valMul C D pC pD,nA,nB,nC,nD]
  let x := V p A; let y := V p B; let z := V p C; let w := V p D; let s := V p g; let t := V p h
  change Int.ofNat (x+y)-Int.ofNat (z+w) = (Int.ofNat (s+x)-Int.ofNat (t+z))+(Int.ofNat (t+y)-Int.ofNat (s+w))
  have e1 : (s+x)+(t+y)=(x+y)+(s+t) := sumReorder s x t y
  have e2 : (t+z)+(s+w)=(z+w)+(s+t) := (sumReorder t z s w).trans (congrArg ((z+w)+·) (Nat.add_comm t s))
  calc
    Int.ofNat (x+y)-Int.ofNat (z+w) = value (x+y) (z+w) := (as_sub _ _).symm
    _ = value ((x+y)+(s+t)) ((z+w)+(s+t)) := (cancel_right _ _ _).symm
    _ = value ((s+x)+(t+y)) ((t+z)+(s+w)) := congrArg₂ value e1.symm e2.symm
    _ = value (s+x) (t+z)+value (t+y) (s+w) := add _ _ _ _
    _ = _ := congrArg₂ Int.add (as_sub _ _) (as_sub _ _)
end Peanlib.RatValuation
#print axioms Peanlib.RatValuation.mulExact
