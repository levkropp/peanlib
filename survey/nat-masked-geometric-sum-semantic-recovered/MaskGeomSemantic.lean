import Mathlib.Algebra.Order.Ring.GeomSum
import Lean.Util.CollectAxioms
import GeomTableBase
import MaskGeomReplay
namespace Peanlib.MaskGeom
open Peanlib.ScopeListSum
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev MaskBound (a b n:Nat) := ∀ i r,NLt i n→Cell a b i r→NLe r 1
abbrev PowerStep (e f n m:Nat) := ∀ i y,NLt i n→Cell e f i y→Cell e f (i+1) (m*y)
abbrev SumStep (a b c d e f n:Nat) := ∀ i x y r,NLt i n→Cell c d i x→Cell e f i y→Cell a b i r→Cell c d (i+1) (x+r*y)
abbrev Law := ∀ a b c d e f n m z w:Nat,NLe 2 m→Cell c d 0 0→Cell e f 0 1→Cell c d n z→Cell e f n w→MaskBound a b n→PowerStep e f n m→SumStep a b c d e f n→NLt z w
abbrev Coded := NPair AppendLaw Law
abbrev Raw := ∀ {m n:Nat}{s:Finset Nat},2≤m→(∀ k∈s,k<n)→(∑ k∈s,m^k)<m^n
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "actual PA export missing"
  let ty := mkConst `Peanlib.MaskGeom.Coded
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "coded graph type differs from complete PA target"
  addDecl (.thmDecl {name:=`Peanlib.MaskGeom.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem appendTarget : AppendLaw := by
  intro a b n y no
  apply codedTarget
  intro app _
  exact app a b n y no

def read (a b i:Nat):Nat := a%modulus b i
theorem readCell (a b i:Nat):Cell a b i (read a b i) := by
  intro bad
  apply bad ((nLtIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  intro deny
  exact deny (a/modulus b i) (Nat.div_add_mod' a (modulus b i)).symm

def prefixNat (r:Nat→Nat)(m:Nat):Nat→Nat
  | 0=>0
  | i+1=>prefixNat r m i+r i*m^i
def maskSet (r:Nat→Nat)(n:Nat):Finset Nat := (Finset.range n).filter (fun i=>r i=1)

theorem prefixSum (r:Nat→Nat)(m n:Nat)(hb:∀ i<n,r i≤1):
    (∑ i∈maskSet r n,m^i)=prefixNat r m n := by
  induction n with
  | zero=>simp [maskSet,prefixNat]
  | succ n ih=>
    have old:=ih (fun i hi=>hb i (Nat.lt_succ_of_lt hi))
    have hn:n∉maskSet r n:=by simp [maskSet]
    by_cases h:r n=1
    · have e:maskSet r (n+1)=insert n (maskSet r n):=by
        ext i
        by_cases he:i=n
        · subst i;simp [maskSet,h]
        · simp [maskSet,he] <;> omega
      rw [e,Finset.sum_insert hn,old,prefixNat,h,Nat.one_mul,Nat.add_comm]
    · have hr:r n=0:=by have hle:=hb n (Nat.lt_succ_self n);omega
      have e:maskSet r (n+1)=maskSet r n:=by
        ext i
        by_cases he:i=n
        · subst i;simp [maskSet,h]
        · simp [maskSet,he] <;> omega
      rw [e,old,prefixNat,hr,Nat.zero_mul,Nat.add_zero]

theorem powerRead (e f n m:Nat)(h0:Cell e f 0 1)(h:PowerStep e f n m) :
    ∀ i≤n,Cell e f i (m^i) := by
  intro i
  induction i with
  | zero=>intro _;exact h0
  | succ i ih=>
    intro hi
    have prev:=ih (Nat.le_trans (Nat.le_succ i) hi)
    have next:=h i (m^i) ((nLtIff _ _).mpr hi) prev
    exact (show m*m^i=m^(i+1) by rw [Nat.pow_succ,Nat.mul_comm]) ▸ next

theorem sumRead (a b c d e f n m:Nat)(h0:Cell c d 0 0)(ph:∀ i≤n,Cell e f i (m^i))(h:SumStep a b c d e f n):
    ∀ i≤n,Cell c d i (prefixNat (read a b) m i) := by
  intro i
  induction i with
  | zero=>intro _;exact h0
  | succ i ih=>
    intro hi
    have old:=Nat.le_trans (Nat.le_succ i) hi
    exact h i _ _ _ ((nLtIff _ _).mpr hi) (ih old) (ph i old) (readCell a b i)

theorem rawToCoded : Raw→Coded := by
  intro raw h
  apply h appendTarget
  intro a b c d e f n m z w hm sz pz szn pzn bnd ps ss
  have hb:∀ i<n,read a b i≤1:=fun i hi=>(nLeIff _ _).mp (bnd i _ ((nLtIff _ _).mpr hi) (readCell a b i))
  have ph:=powerRead e f n m pz ps
  have sh:=sumRead a b c d e f n m sz ph ss
  have ez:=cellUnique szn (sh n (Nat.le_refl n))
  have ew:=cellUnique pzn (ph n (Nat.le_refl n))
  have hsub:∀ i∈maskSet (read a b) n,i<n:=by intro i hi;exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hlt:=raw (s:=maskSet (read a b) n) ((nLeIff _ _).mp hm) hsub
  rw [prefixSum _ _ _ hb] at hlt
  exact (nLtIff _ _).mpr (ez.symm ▸ ew.symm ▸ hlt)

theorem codedToRaw : Coded→Raw := by
  intro coded m n s hm hs
  apply Decidable.byContradiction
  intro deny
  apply coded
  intro app law
  let r:Nat→Nat := fun i=>if i∈s then 1 else 0
  have hb:∀ i<n,r i≤1:=by intro i _;unfold r;split <;> omega
  have es:maskSet r n=s:=by
    ext i
    by_cases hi:i∈s
    · have hlt:=hs i hi
      simp [maskSet,r,hi,hlt]
    · simp [maskSet,r,hi]
  have targetSum:prefixNat r m n = ∑ i∈s,m^i:=(prefixSum r m n hb).symm.trans (congrArg (fun t:Finset Nat=>∑ i∈t,m^i) (es.symm)).symm
  apply tableExists app r n;intro a na;apply na;intro b mask
  apply tableExists app (prefixNat r m) (n+1);intro c nc;apply nc;intro d sumtab
  apply tableExists app (fun i=>m^i) (n+1);intro e ne;apply ne;intro f powtab
  have bound:MaskBound a b n:=by
    intro i x hi hx
    exact (nLeIff _ _).mpr ((cellUnique hx (mask i hi)).symm ▸ hb i ((nLtIff _ _).mp hi))
  have powStep:PowerStep e f n m:=by
    intro i y hi hy
    have live:NLt i (n+1):=(nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))
    have hnext:NLt (i+1) (n+1):=(nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hi))
    have ey:=cellUnique hy (powtab i live)
    subst y
    exact (show m^(i+1)=m*m^i by rw [Nat.pow_succ,Nat.mul_comm]) ▸ powtab (i+1) hnext
  have sumStep:SumStep a b c d e f n:=by
    intro i x y v hi hx hy hv
    have live:NLt i (n+1):=(nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))
    have hnext:NLt (i+1) (n+1):=(nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hi))
    have ex:=cellUnique hx (sumtab i live)
    have ey:=cellUnique hy (powtab i live)
    have ev:=cellUnique hv (mask i hi)
    subst x;subst y;subst v
    exact sumtab (i+1) hnext
  have hz:=sumtab n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
  have hw:=powtab n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
  have h0:NLt 0 (n+1):=(nLtIff _ _).mpr (Nat.zero_lt_succ n)
  have e1:=law a b c d e f n m (prefixNat r m n) (m^n) ((nLeIff _ _).mpr hm) (sumtab 0 h0) (powtab 0 h0) hz hw bound powStep sumStep
  exact deny (targetSum ▸ (nLtIff _ _).mp e1)

theorem closedSemanticEquivalence : Raw↔Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.MaskGeom
#print axioms Peanlib.MaskGeom.codedTarget
#print axioms Peanlib.MaskGeom.rawToCoded
#print axioms Peanlib.MaskGeom.codedToRaw
#print axioms Peanlib.MaskGeom.closedSemanticEquivalence
