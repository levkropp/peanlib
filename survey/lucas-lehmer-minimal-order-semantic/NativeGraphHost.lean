import LLStrictOrderHost
import Lean.Util.CollectAxioms
namespace Peanlib.LLOmegaHost
open Peanlib.ScopeListSum Peanlib.LLStrictOrderHost

def omega (q:Nat) : LucasLehmer.X q := (llZCast q 2,llZOne q)
def power (q n:Nat) : LucasLehmer.X q := @npowRec (LucasLehmer.X q) ⟨llXOne q⟩ ⟨llXMul q⟩ n (omega q)
def negOne (q:Nat) : LucasLehmer.X q := llXNeg q (llXOne q)
abbrev MGraph (q a b:Nat) := NEx fun u=>NEx fun w=>a+q*u=b+q*w
abbrev Step (q a b x y:Nat) := NPair (MGraph q (2*a+3*b) x) (MGraph q (a+2*b) y)
abbrev Bound (q x y:Nat) := NPair (NLt x q) (NLt y q)
abbrev PowerRule (q A B C D n:Nat) := ∀ i a b x y,NLt i n→Cell A B i a→Cell C D i b→Cell A B (i+1) x→Cell C D (i+1) y→NPair (Bound q x y) (Step q a b x y)
abbrev PTrace (q n x y:Nat) := NEx fun A=>NEx fun B=>NEx fun C=>NEx fun D=>NPair (Cell A B 0 1) (NPair (Cell C D 0 0) (NPair (PowerRule q A B C D n) (NPair (Cell A B n x) (Cell C D n y))))
abbrev UniqueLaw := ∀ q n x y u w, PTrace q n x y → PTrace q n u w → NPair (x=u) (y=w)
abbrev StepLaw := ∀ q a b r1 r2 r3 t1 t2 t3 t4 t5 x y, RGraphPA 1 q r1→RGraphPA 2 q r2→RGraphPA 3 q r3→RGraphPA (a*r2) q t1→RGraphPA (r3*b) q t2→RGraphPA (t2*r1) q t3→RGraphPA (t1+t3) q x→RGraphPA (a*r1) q t4→RGraphPA (b*r2) q t5→RGraphPA (t4+t5) q y→Step q a b x y
abbrev SelfLaw := ∀ q r : Nat, NLt 0 q → RGraphPA q q r → r=0
abbrev NativeGraphLaw := NPair UniqueLaw (NPair StepLaw SelfLaw)
abbrev HalfFullLaw := ∀ q m d k e pred, Peanlib.LucasMinFac.PrimePA q→NLt 2 q→DvdPA q m→NLe 2 m→LLSub m 2 d→LLPower k e→LTrace m d k 0→q=pred+1→NPair (PTrace q (4*e) 1 0) (PTrace q (2*e) pred 0)
abbrev negativeTarget := ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → power (llMinQ (p+2)) (Nat.pow 2 (p+1)) = negOne (llMinQ (p+2))
abbrev positiveTarget := ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → power (llMinQ (p+2)) (Nat.pow 2 (p+2)) = llXOne (llMinQ (p+2))

theorem stepValue (law:StepLaw) (m i:Nat) : Step (m+1) (power (m+1) i).1.val (power (m+1) i).2.val (power (m+1) (i+1)).1.val (power (m+1) (i+1)).2.val := by
  let q := m+1
  let a := (power (m+1) i).1.val
  let b := (power (m+1) i).2.val
  let r1 := 1%q
  let r2 := 2%q
  let r3 := 3%q
  let t1 := (a*r2)%q
  let t2 := (r3*b)%q
  let t3 := (t2*r1)%q
  let t4 := (a*r1)%q
  let t5 := (b*r2)%q
  change Step q a b ((t1+t3)%q) ((t4+t5)%q)
  exact law q a b r1 r2 r3 t1 t2 t3 t4 t5 _ _ (remGraphPA 1 q) (remGraphPA 2 q) (remGraphPA 3 q) (remGraphPA (a*r2) q) (remGraphPA (r3*b) q) (remGraphPA (t2*r1) q) (remGraphPA (t1+t3) q) (remGraphPA (a*r1) q) (remGraphPA (b*r2) q) (remGraphPA (t4+t5) q)

theorem traceValue (app:AppendLaw) (law:StepLaw) (small:LLSmallRem) (m n:Nat) (hq:1<m+1) : PTrace (m+1) n (power (m+1) n).1.val (power (m+1) n).2.val := by
  let f := fun i=>(power (m+1) i).1.val
  let g := fun i=>(power (m+1) i).2.val
  intro deny
  apply tableExists app f (n+1)
  intro A noA; apply noA; intro B tb
  apply tableExists app g (n+1)
  intro C noC; apply noC; intro D td
  have f0:f 0=1 := llSmallRemValue small 1 (m+1) hq
  have g0:g 0=0 := rfl
  have firstA : Cell A B 0 1 := f0 ▸ tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have firstC : Cell C D 0 0 := g0 ▸ td 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have lastA : Cell A B n (f n) := tb n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have lastC : Cell C D n (g n) := td n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have rule : PowerRule (m+1) A B C D n := by
    intro i a b x y hi ha hb hx hy
    have ilt:i<n := (nLtIff _ _).mp hi
    have i0:NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))
    have i1:NLt (i+1) (n+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ ilt)
    have ea:=cellUnique ha (tb i i0)
    have eb:=cellUnique hb (td i i0)
    have ex:=cellUnique hx (tb (i+1) i1)
    have ey:=cellUnique hy (td (i+1) i1)
    subst a; subst b; subst x; subst y
    exact fun no=>no (fun noB=>noB ((nLtIff _ _).mpr (power (m+1) (i+1)).1.isLt) ((nLtIff _ _).mpr (power (m+1) (i+1)).2.isLt)) (stepValue law m i)
  apply deny A; intro dA; apply dA B; intro dB; apply dB C; intro dC; apply dC D; intro dD
  exact dD firstA (fun no2=>no2 firstC (fun no3=>no3 rule (fun no4=>no4 lastA lastC)))

theorem powerValue (app:AppendLaw) (uniq:UniqueLaw) (step:StepLaw) (small:LLSmallRem) (q n x y:Nat) (hq:1<q) (hx:x<q) (hy:y<q) (trace:PTrace q n x y) : power q n=(llZCast q x,llZCast q y) := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hq)
  | succ m=>
    let : Decidable (power (m+1) n=(llZCast (m+1) x,llZCast (m+1) y)) := llXDecEq _ _ _
    apply Decidable.byContradiction
    intro bad
    apply uniq (m+1) n (power (m+1) n).1.val (power (m+1) n).2.val x y (traceValue app step small m n hq) trace
    intro e1 e2
    apply bad
    apply llXProdEq
    · apply llFinExt
      change (power (m+1) n).1.val=x%(m+1)
      exact e1.trans (llSmallRemValue small x _ hx).symm
    · apply llFinExt
      change (power (m+1) n).2.val=y%(m+1)
      exact e2.trans (llSmallRemValue small y _ hy).symm

theorem pairOne (small:LLSmallRem) (q:Nat) (hq:1<q) : (llZCast q 1,llZCast q 0) = llXOne q := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hq)
  | succ m=>
    apply llXProdEq
    · rfl
    · apply llFinExt
      change 0%(m+1)=0
      exact llSmallRemValue small 0 _ (Nat.zero_lt_succ _)

theorem pairNegOne (small:LLSmallRem) (self:SelfLaw) (q pred:Nat) (hq:1<q) (e:q=pred+1) : (llZCast q pred,llZCast q 0) = negOne q := by
  cases e
  apply llXProdEq
  · apply llFinExt
    change pred%(pred+1)=((pred+1)-(1%(pred+1)))%(pred+1)
    rw [llSmallRemValue small 1 _ hq]
    rfl
  · apply llFinExt
    change 0%(pred+1)=((pred+1)-0)%(pred+1)
    exact (llSmallRemValue small 0 _ (Nat.zero_lt_succ _)).trans (self _ _ ((nLtIff _ _).mpr (Nat.zero_lt_succ _)) (remGraphPA _ _)).symm
#print axioms stepValue
#print axioms traceValue
#print axioms powerValue
#print axioms pairOne
#print axioms pairNegOne

abbrev OmegaBundle := NPair HalfFullLaw NativeGraphLaw

theorem bothConditional (bundle : OmegaBundle) (p:Nat) (h:cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2))) :
    power (llMinQ (p+2)) (Nat.pow 2 (p+1)) = negOne (llMinQ (p+2)) ∧
    power (llMinQ (p+2)) (Nat.pow 2 (p+2)) = llXOne (llMinQ (p+2)) := by
  let q := llMinQ (p+2)
  let m := llQ (p+2)
  let e := Nat.pow 2 p
  let pred := q-1
  let : Decidable (power q (Nat.pow 2 (p+1)) = negOne q) := llXDecEq _ _ _
  let : Decidable (power q (Nat.pow 2 (p+2)) = llXOne q) := llXDecEq _ _ _
  apply Decidable.byContradiction
  intro deny
  apply bundle
  intro law graph
  apply graph
  intro unique rest
  apply rest
  intro step self
  apply LLStrictNativeResidueLinked.exportedNegative
  intro app rest; apply rest
  intro uniq rest; apply rest
  intro _pos rest; apply rest
  intro ge2 rest; apply rest
  intro _bound rest; apply rest
  intro _negBound rest; apply rest
  intro small rest; apply rest
  intro _shift rest; apply rest
  intro red rest; apply rest
  intro _sqr rest; apply rest
  intro _plain rest; apply rest
  intro ge3 _rem
  apply LLStrictNativeMinLinked.exportedNegative
  intro _app rest; apply rest
  intro search rest; apply rest
  intro big _rem2
  have hp : 2≤p+2 := Nat.le_add_left 2 p
  have hm : 2≤m := llQGe2Value app ge2 (p+2) hp
  have qm : 3≤m := llQGe3Value app ge3 (p+2) hp
  have mpos : 0<m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm
  have q2 : 2<q := llMinQGtValue app search big p
  have q1 : 1<q := Nat.lt_trans (Nat.lt_succ_self 1) q2
  have q0 : 0<q := Nat.lt_trans (Nat.zero_lt_succ 0) q1
  have predEq : q=pred+1 := (addSub (Nat.succ_le_of_lt q0)).symm.trans (Nat.add_comm _ _)
  have predLt : pred<q := predEq.symm ▸ Nat.lt_succ_self pred
  have eqZ : cleanLLZMod (p+2) p=llZCast m (cleanLLNat m p) := llZModNatValue app uniq small red m p qm
  have zh : llZCast m (cleanLLNat m p)=llZZero m := eqZ.symm.trans h
  have nz : cleanLLNat m p=0 := (zeroIff small m _ (llNatBound m p mpos)).mp zh
  have least : Peanlib.LucasMinFac.LeastFactorPA m q := Peanlib.LucasMinFac.leastFromSearch search m hm
  apply search
  intro _base more; apply more
  intro _even more; apply more
  intro _advance more; apply more
  intro _terminal prime
  apply least
  intro _lo more; apply more
  intro dvd _noSmall
  apply llTraceWitness app m (cleanLLNat m) (fun _=>rfl) p
  intro a b first steps last
  have last0 : Cell a b p 0 := nz ▸ last
  have trace : LTrace m (m-2) p 0 := by
    intro no
    apply no (4%m)
    intro noV; apply noV a
    intro noA; apply noA b
    intro noB
    exact noB (remGraphPA 4 m) (fun no1=>no1 first (fun no2=>no2 steps last0))
  apply law q m (m-2) p e pred (prime m q least) ((nLtIff _ _).mpr q2) dvd ((nLeIff _ _).mpr hm) (llSubWitness m 2) (powWitness app p) trace predEq
  intro full half
  have negPow := (powerValue app unique step small q (2*e) pred 0 q1 predLt q0 half).trans (pairNegOne small self q pred q1 predEq)
  have posPow := (powerValue app unique step small q (4*e) 1 0 q1 q1 q0 full).trans (pairOne small q q1)
  have halfEq : Nat.pow 2 (p+1)=2*e := Nat.mul_comm e 2
  have fullEq : Nat.pow 2 (p+2)=4*e := (mulAssoc e 2 2).trans (Nat.mul_comm e 4)
  exact deny ⟨halfEq.symm ▸ negPow,fullEq.symm ▸ posPow⟩

theorem negativeConditional (bundle:OmegaBundle) : negativeTarget := fun p h=>(bothConditional bundle p h).1
theorem positiveConditional (bundle:OmegaBundle) : positiveTarget := fun p h=>(bothConditional bundle p h).2
#print axioms bothConditional
#print axioms negativeConditional
#print axioms positiveConditional
end Peanlib.LLOmegaHost


