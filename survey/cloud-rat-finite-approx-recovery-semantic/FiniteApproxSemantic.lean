import Replay
import Mathlib.NumberTheory.DiophantineApproximation.Basic
namespace Peanlib.CloudFiniteRatApproxRecovery
open Set
abbrev NEx (P:Nat→Prop) := (∀ x, P x→False)→False
abbrev NLe (a b:Nat) := NEx (fun k=>a+k=b)
abbrev NLt (a b:Nat) := NLe (a+1) b
abbrev NDvd (a b:Nat) := NEx (fun k=>a*k=b)
abbrev NCop (a b:Nat) := ∀ k,NDvd k a→NDvd k b→k=1
abbrev NP (p q:Prop) := (p→q→False)→False
def CodedTarget : Prop := ∀ a d, NLt 0 d → NCop a d → NEx (fun B=>∀ b e g, NLt 0 e → NCop b e → NLt (g*e) d →
 NP (a*e+g=b*d → NLe (b+e) B) (NP (b*d+g=a*e → NLe (b+e) B) (g=a*e+b*d → NLe (b+e) B)))
def OrdinaryTarget : Prop := ∀ a d:Nat, 0<d → Nat.Coprime a d → ∃ B:Nat,∀ b e g:Nat,0<e→Nat.Coprime b e→g*e < d→
 (a*e+g=b*d → b+e≤B) ∧ (b*d+g=a*e → b+e≤B) ∧ (g=a*e+b*d → b+e≤B)
def good (a b:Rat) : Prop := |a-b| < 1/(b.den:Rat)^2
def RawTarget : Prop := ∀ a:Rat,{b:Rat | good a b}.Finite
theorem negExIff (P:Nat→Prop) : NEx P ↔ ∃ k,P k := by
 classical
 exact ⟨fun h=>by_contra (fun hn=>h (fun k hk=>hn ⟨k,hk⟩)),fun ⟨k,hk⟩ hn=>hn k hk⟩
theorem nLeIff (a b:Nat) : NLe a b ↔ a≤b := by
 unfold NLe
 rw [negExIff]
 exact ⟨fun ⟨k,h⟩=>h▸Nat.le_add_right a k,fun h=>⟨b-a,Nat.add_sub_of_le h⟩⟩
theorem nLtIff (a b:Nat) : NLt a b ↔ a<b := nLeIff (a+1) b
theorem nDvdIff (a b:Nat) : NDvd a b ↔ a∣b := by
 unfold NDvd
 rw [negExIff]
 exact ⟨fun ⟨k,h⟩=>⟨k,h.symm⟩,fun ⟨k,h⟩=>⟨k,h.symm⟩⟩
theorem nCopIff (a b:Nat) : NCop a b ↔ Nat.Coprime a b := by
 constructor
 · intro h
   exact h (Nat.gcd a b) ((nDvdIff _ _).mpr (Nat.gcd_dvd_left a b)) ((nDvdIff _ _).mpr (Nat.gcd_dvd_right a b))
 · intro h k ha hb
   exact Nat.dvd_one.mp (h ▸ Nat.dvd_gcd ((nDvdIff _ _).mp ha) ((nDvdIff _ _).mp hb))
theorem nPairIff (p q:Prop) : NP p q ↔ p∧q := by
 classical
 exact ⟨fun h=>⟨by_contra (fun np=>h (fun hp _=>np hp)),by_contra (fun nq=>h (fun _ hq=>nq hq))⟩,fun ⟨hp,hq⟩ h=>h hp hq⟩
theorem existsAddIff (a b:Nat) : (∃ k:Nat,a+k=b) ↔ a≤b := (negExIff _).symm.trans (nLeIff a b)
theorem codedIffOrdinary : CodedTarget ↔ OrdinaryTarget := by
 unfold CodedTarget OrdinaryTarget
 simp only [nPairIff,nCopIff,negExIff,existsAddIff,Nat.zero_add,Nat.succ_le_iff]
theorem codedTarget : CodedTarget := Replay.exportedNegative
def gap (a b:Rat) : Nat := (a.num*(b.den:Int)-b.num*(a.den:Int)).natAbs
theorem goodIffGap (a b:Rat) : good a b ↔ gap a b*b.den < a.den := by
 have ad : (0:Rat)<a.den := Nat.cast_pos.mpr a.pos
 have bd : (0:Rat)<b.den := Nat.cast_pos.mpr b.pos
 let z:Int:=a.num*(b.den:Int)-b.num*(a.den:Int)
 have hdiff : a-b = (z:Rat)/((a.den:Rat)*(b.den:Rat)) := by
  calc
   a-b = (a.num:Rat)/(a.den:Rat)-(b.num:Rat)/(b.den:Rat) := congrArg₂ Sub.sub (Rat.num_div_den a).symm (Rat.num_div_den b).symm
   _ = _ := by dsimp [z]; push_cast; field_simp
 have ha : |(z:Rat)|=(z.natAbs:Rat) := by
  rw [←Int.cast_abs]
  exact (congrArg (fun w:Int=>(w:Rat)) (Int.natCast_natAbs z).symm).trans (Int.cast_natCast _)
 unfold good gap
 rw [hdiff,abs_div,abs_of_pos (mul_pos ad bd),ha]
 change (z.natAbs:Rat)/((a.den:Rat)*(b.den:Rat))<1/(b.den:Rat)^2 ↔ z.natAbs*b.den < a.den
 rw [div_lt_div_iff₀ (mul_pos ad bd) (pow_pos bd 2),one_mul,pow_two,←mul_assoc,mul_lt_mul_iff_left₀ bd,←Nat.cast_mul,Nat.cast_lt]
theorem gapCases (a b:Rat) :
 a.num.natAbs*b.den+gap a b=b.num.natAbs*a.den ∨
 b.num.natAbs*a.den+gap a b=a.num.natAbs*b.den ∨
 gap a b=a.num.natAbs*b.den+b.num.natAbs*a.den := by
 let z:Int:=a.num*(b.den:Int)-b.num*(a.den:Int)
 have hz:z.natAbs=gap a b:=rfl
 let A:Int:=a.num.natAbs
 let B:Int:=b.num.natAbs
 obtain ha | ha:=Int.natAbs_eq a.num <;> obtain hb | hb:=Int.natAbs_eq b.num
 · have hZ : z=A*b.den-B*a.den := congrArg₂ Sub.sub (congrArg (fun v:Int=>v*b.den) ha) (congrArg (fun v:Int=>v*a.den) hb)
   obtain h | h:=Int.natAbs_eq z
   · right;left
     rw [hz,hZ] at h
     have h' : B*a.den+(gap a b:Int)=A*b.den := by linarith
     dsimp [A,B] at h'; exact_mod_cast h'
   · left
     rw [hz,hZ] at h
     have h' : A*b.den+(gap a b:Int)=B*a.den := by linarith
     dsimp [A,B] at h'; exact_mod_cast h'
 · right;right
   have hZ : z=A*b.den+B*a.den := by
    calc
      z = A*b.den-(-B)*a.den := congrArg₂ Sub.sub (congrArg (fun v:Int=>v*b.den) ha) (congrArg (fun v:Int=>v*a.den) hb)
      _ = _ := by ring
   have hn : 0≤z := by rw [hZ];dsimp [A,B];positivity
   have e := (Int.ofNat_natAbs_of_nonneg hn).trans hZ
   rw [hz] at e
   dsimp [A,B] at e; exact_mod_cast e
 · right;right
   have hZ : z=-(A*b.den+B*a.den) := by
    calc
      z = (-A)*b.den-B*a.den := congrArg₂ Sub.sub (congrArg (fun v:Int=>v*b.den) ha) (congrArg (fun v:Int=>v*a.den) hb)
      _ = _ := by ring
   have hn : z≤0 := by rw [hZ];apply neg_nonpos.mpr;dsimp [A,B];positivity
   have e := (Int.ofNat_natAbs_of_nonpos hn).trans (congrArg Neg.neg hZ)
   rw [hz,neg_neg] at e
   dsimp [A,B] at e; exact_mod_cast e
 · have hZ : z=B*a.den-A*b.den := by
    calc
      z = (-A)*b.den-(-B)*a.den := congrArg₂ Sub.sub (congrArg (fun v:Int=>v*b.den) ha) (congrArg (fun v:Int=>v*a.den) hb)
      _ = _ := by ring
   obtain h | h:=Int.natAbs_eq z
   · left
     rw [hz,hZ] at h
     have h' : A*b.den+(gap a b:Int)=B*a.den := by linarith
     dsimp [A,B] at h'; exact_mod_cast h'
   · right;left
     rw [hz,hZ] at h
     have h' : B*a.den+(gap a b:Int)=A*b.den := by linarith
     dsimp [A,B] at h'; exact_mod_cast h'
theorem ordinaryToRaw (h:OrdinaryTarget) : RawTarget := by
 intro a
 obtain ⟨B,hB⟩:=h a.num.natAbs a.den a.pos a.reduced
 let S : Set Rat := {q|good a q}
 let f : Rat→Int×Nat := fun q=>(q.num,q.den)
 have H : f '' S ⊆ Set.Icc (-(B:Int)) (B:Int) ×ˢ Set.Icc (0:Nat) B := by
  rintro x ⟨q,hq,rfl⟩
  have hdist := (goodIffGap a q).mp hq
  have hh:=hB q.num.natAbs q.den (gap a q) q.pos q.reduced hdist
  have hbnd : q.num.natAbs+q.den≤B := by
   rcases gapCases a q with h1|h2|h3
   · exact hh.1 h1
   · exact hh.2.1 h2
   · exact hh.2.2 h3
  have hmag : q.num.natAbs≤B := by omega
  have hcast : (q.num.natAbs:Int)≤B := by exact_mod_cast hmag
  have hd : q.den≤B := by omega
  change (- (B:Int)≤q.num ∧ q.num≤(B:Int)) ∧ 0≤q.den ∧ q.den≤B
  refine ⟨?_,Nat.zero_le _,hd⟩
  rcases Int.natAbs_eq q.num with e|e <;> omega
 have hf : Set.Finite (f '' S) := ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset H
 exact hf.of_finite_image (fun x hx y hy e=>Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
theorem rawToOrdinary (h:RawTarget) : OrdinaryTarget := by
 intro a d hd hc
 let ξ : Rat := ⟨Int.ofNat a,d,Nat.ne_of_gt hd,hc⟩
 let S : Set Rat := {q|good ξ q}
 let mag : Rat→Nat := fun q=>q.num.natAbs+q.den
 have hs : S.Finite := h ξ
 have hs' : (mag '' S).Finite := hs.image mag
 obtain ⟨B,hB⟩:=hs'.bddAbove
 refine ⟨B,?_⟩
 intro b e g he hcop hgap
 let qp : Rat := ⟨Int.ofNat b,e,Nat.ne_of_gt he,hcop⟩
 let qn : Rat := ⟨-(Int.ofNat b),e,Nat.ne_of_gt he,by simpa using hcop⟩
 have posB (hq:gap ξ qp=g) : b+e≤B := by
  have hg : good ξ qp := (goodIffGap _ _).mpr (by rw [hq];exact hgap)
  exact hB ⟨qp,hg,rfl⟩
 have negB (hq:gap ξ qn=g) : b+e≤B := by
  have hg : good ξ qn := (goodIffGap _ _).mpr (by rw [hq];exact hgap)
  have hb:mag qn=b+e := by simp [mag,qn]
  exact hb ▸ hB ⟨qn,hg,rfl⟩
 refine ⟨?_,?_,?_⟩
 · intro hp
   apply posB
   have h' : (a:Int)*e + g = (b:Int)*d := by exact_mod_cast hp
   change ((a:Int)*e-(b:Int)*d).natAbs=g
   apply Int.natAbs_eq_iff.mpr
   exact Or.inr (by linarith)
 · intro hp
   apply posB
   have h' : (b:Int)*d + g = (a:Int)*e := by exact_mod_cast hp
   change ((a:Int)*e-(b:Int)*d).natAbs=g
   apply Int.natAbs_eq_iff.mpr
   exact Or.inl (by linarith)
 · intro hp
   apply negB
   have h' : (g:Int)=(a:Int)*e+(b:Int)*d := by exact_mod_cast hp
   change ((a:Int)*e-(-(b:Int))*d).natAbs=g
   apply Int.natAbs_eq_iff.mpr
   exact Or.inl (by linarith)
theorem rawToCoded : RawTarget→CodedTarget := fun h=>codedIffOrdinary.mpr (rawToOrdinary h)
theorem codedToRaw : CodedTarget→RawTarget := fun h=>ordinaryToRaw (codedIffOrdinary.mp h)
theorem semantic : RawTarget ↔ CodedTarget := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.CloudFiniteRatApproxRecovery
