import Replay
import GraphBridge
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Command
import Lean.Util.CollectAxioms
universe u
namespace Peanlib.FactorProd
open Peanlib.Compare Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev F (n p e:Nat):=nPair (nPrime p→nVal p n e) ((nPrime p→False)→e=0)
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev InputNZ (n A B:Nat) := ∀ i x,nle i.succ n→nCell A B i x→x≠0
abbrev Rule (p n A B C D S T:Nat) := ∀ i v e x y a b,nle i.succ n→nCell A B i v→F v p e→nCell C D i x→nCell C D i.succ y→nCell S T i a→nCell S T i.succ b→nPair (y=x*v) (b=a+e)
abbrev Target := ∀ p n A B C D S T x y:Nat,InputNZ n A B→nCell C D 0 1→nCell S T 0 0→Rule p n A B C D S T→nCell C D n x→nCell S T n y→F x p y
abbrev AppendLaw := ∀ a b n y,nEx fun c=>nEx fun d=>nPair (nCell c d n y) (∀ i x,nle i.succ n→nCell a b i x→nCell c d i x)
abbrev Bundle := nPair Total (nPair Target AppendLaw)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.FactorProd.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full factorization product PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FactorProd.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun a k no=>certified (fun v _=>v a k no)
theorem codedTarget : Target := fun p n A B C D S T x y hn hc hs rule hx hy no=>certified (fun _ tail=>tail (fun v _=>v p n A B C D S T x y hn hc hs rule hx hy no))
theorem appendLaw : AppendLaw := fun a b n y no=>certified (fun _ tail=>tail (fun _ v=>v a b n y no))
theorem pairIff {a b:Prop}:nPair a b↔a∧b := by
  constructor
  · intro h;exact ⟨Classical.byContradiction (fun no=>h (fun x _=>no x)),Classical.byContradiction (fun no=>h (fun _ x=>no x))⟩
  · intro h no;exact no h.1 h.2

theorem orIff {a b:Prop}:((a→False)→b)↔a∨b := by
  constructor
  · intro h;by_cases ha:a;exact .inl ha;exact .inr (h ha)
  · intro h no;exact h.elim (fun r=>False.elim (no r)) id

theorem primeIff (p:Nat):nPrime p↔Nat.Prime p := by
  constructor
  · intro h;have hh:=pairIff.mp h
    exact Nat.prime_def.mpr ⟨(nleIff _ _).mp hh.1,fun d hd=>orIff.mp (hh.2 d ((nDvdIff _ _).mpr hd))⟩
  · intro h no;have hh:=Nat.prime_def.mp h
    exact no ((nleIff _ _).mpr hh.1) (fun d hd=>orIff.mpr (hh.2 d ((nDvdIff _ _).mp hd)))

theorem nativeValEq (p n:Nat):Peanlib.ValuationView.padicValNat p n=_root_.padicValNat p n := by with_unfolding_all rfl

theorem factorValue (n p e:Nat):F n p e↔e=Nat.factorization n p := by
  by_cases h:Nat.Prime p
  · rw [Nat.factorization_def _ h,←nativeValEq]
    constructor
    · intro he;exact (nValIff total p n e).mp ((pairIff.mp he).1 ((primeIff p).mpr h))
    · intro he no;exact no (fun _=>(nValIff total p n e).mpr he) (fun hn=>False.elim (hn ((primeIff p).mpr h)))
  · rw [Nat.factorization_eq_zero_of_not_prime _ h]
    constructor
    · intro he;exact (pairIff.mp he).2 (fun hp=>h ((primeIff p).mp hp))
    · intro he no;exact no (fun hp=>False.elim (h ((primeIff p).mp hp))) (fun _=>he)

theorem graphValue (n p:Nat):F n p (Nat.factorization n p) := (factorValue _ _ _).mpr rfl


abbrev Table (a b n:Nat) (f:Nat→Nat):=∀i,nle i.succ n→nCell a b i (f i)
theorem tableExists (f:Nat→Nat) (n:Nat):nEx fun a=>nEx fun b=>Table a b n f := by
  induction n with
  | zero =>
    intro no;apply no 0;intro no';apply no' 0;intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nltIff _ _).mp hi))
  | succ n ih =>
    intro no;apply ih;intro a ax;apply ax;intro b old
    apply appendLaw a b n (f n)
    intro c cx;apply cx;intro d both;apply both;intro last keep
    apply no c;intro no';apply no' d;intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have h : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nltIff _ _).mp hi)) e
      exact keep i (f i) ((nltIff _ _).mpr h) (old i ((nltIff _ _).mpr h))
def read (a b i:Nat):Nat := a%cellMod b i
theorem readCell (a b i:Nat):nCell a b i (read a b i) := by
  intro reject
  apply reject ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.zero_lt_succ _)))
  intro no
  apply no (a/cellMod b i)
  unfold read
  rw [Nat.mul_comm (a/cellMod b i),Nat.add_comm]
  exact (Nat.mod_add_div _ _).symm
def prefProd (n:Nat) (g:Nat→Nat):Nat := ∏ i∈Finset.range n,g i
def prefSum (p n:Nat) (g:Nat→Nat):Nat := ∑ i∈Finset.range n,Nat.factorization (g i) p
theorem prodSucc (n:Nat) (g:Nat→Nat):prefProd n.succ g=prefProd n g*g n := by exact Finset.prod_range_succ g n
theorem sumSucc (p n:Nat) (g:Nat→Nat):prefSum p n.succ g=prefSum p n g+Nat.factorization (g n) p := by exact Finset.sum_range_succ (fun i=>Nat.factorization (g i) p) n
theorem nativeTrace (p n A B C D S T x y:Nat)
 (hc:nCell C D 0 1) (hs:nCell S T 0 0) (rule:Rule p n A B C D S T) (hx:nCell C D n x) (hy:nCell S T n y):
 x=prefProd n (read A B) ∧ y=prefSum p n (read A B) := by
  have inv : ∀i,i≤n→ read C D i=prefProd i (read A B) ∧ read S T i=prefSum p i (read A B) := by
    intro i
    induction i with
    | zero=>intro _;exact ⟨singleCell (readCell _ _ _) hc,singleCell (readCell _ _ _) hs⟩
    | succ i ih=>
      intro hi
      have old:=ih (Nat.le_trans (Nat.le_succ _) hi)
      have step := pairIff.mp (rule i _ _ _ _ _ _ ((nltIff _ _).mpr hi)
        (readCell _ _ _) (graphValue _ _) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _))
      exact ⟨step.1.trans ((congrArg (·*read A B i) old.1).trans (prodSucc i _).symm),
        step.2.trans ((congrArg (·+Nat.factorization (read A B i) p) old.2).trans (sumSucc p i _).symm)⟩
  have he:=inv n (Nat.le_refl _)
  exact ⟨(singleCell hx (readCell _ _ _)).trans he.1,(singleCell hy (readCell _ _ _)).trans he.2⟩
theorem codeRange (h:Target) (p n:Nat) (f:Nat→Nat) (hf:∀i,i<n→f i≠0):
 Nat.factorization (prefProd n f) p=prefSum p n f := by
  classical
  by_contra no
  apply tableExists f n
  intro A ha;apply ha;intro B tab
  apply tableExists (fun i=>prefProd i f) (n+1)
  intro C hc;apply hc;intro D tp
  apply tableExists (fun i=>prefSum p i f) (n+1)
  intro S hs;apply hs;intro T ts
  have initial : nle 1 (n+1):=(nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le _))
  have prod0:nCell C D 0 1:=by simpa [prefProd] using tp 0 initial
  have sum0:nCell S T 0 0:=by simpa [prefSum] using ts 0 initial
  have inputNZ : InputNZ n A B := by
    intro i x hi hx
    exact (singleCell hx (tab i hi)).symm ▸ hf i ((nltIff _ _).mp hi)
  have rule : Rule p n A B C D S T := by
    intro i v e x y a b hi hv he hx hy ha hb reject
    have il := (nltIff _ _).mp hi
    have cur : nle i.succ (n+1):=(nleIff _ _).mpr (Nat.le_trans il (Nat.le_succ _))
    have nxt : nle i.succ.succ (n+1):=(nleIff _ _).mpr (Nat.succ_le_succ il)
    have ev:=singleCell hv (tab i hi)
    have ee: e=Nat.factorization (f i) p:=(factorValue _ _ _).mp he |>.trans (congrArg (fun z=>Nat.factorization z p) ev)
    have ex:=singleCell hx (tp i cur)
    have ey:=singleCell hy (tp i.succ nxt)
    have ea:=singleCell ha (ts i cur)
    have eb:=singleCell hb (ts i.succ nxt)
    apply reject
    · rw [ey,ex,ev];exact prodSucc _ _
    · rw [eb,ea,ee];exact sumSucc _ _ _
  have fin : nle n.succ (n+1):=(nleIff _ _).mpr (Nat.le_refl _)
  exact no ((factorValue _ _ _).mp (h p n A B C D S T _ _ inputNZ prod0 sum0 rule (tp n fin) (ts n fin))).symm
abbrev RawApply := ∀ {α:Type u} {p:Nat} {S:Finset α} {g:α→Nat},(∀x∈S,g x≠0)→Nat.factorization (S.prod g) p=S.sum fun x=>Nat.factorization (g x) p
abbrev RawProd := ∀ {α:Type u} {S:Finset α} {g:α→Nat},(∀x∈S,g x≠0)→(S.prod g).factorization=S.sum fun x=>(g x).factorization
theorem rawApplyToCoded (h:RawApply.{u}):Target := by
  intro p n A B C D S T x y hn hc hs rule hx hy
  have ⟨ex,ey⟩:=nativeTrace p n A B C D S T x y hc hs rule hx hy
  let up : Nat ↪ ULift.{u} Nat := ⟨ULift.up,fun _ _ he=>congrArg ULift.down he⟩
  let s : Finset (ULift.{u} Nat) := (Finset.range n).map up
  let f : ULift.{u} Nat→Nat := fun x=>read A B x.down
  have nonzero : ∀ x∈s,f x≠0 := by
    intro v hv
    obtain ⟨i,hi,eqv⟩:=Finset.mem_map.mp hv
    subst v
    exact hn i _ ((nltIff _ _).mpr (Finset.mem_range.mp hi)) (readCell _ _ _)
  have val:=h (α:=ULift.{u} Nat) (p:=p) (S:=s) (g:=f) nonzero
  apply (factorValue _ _ _).mpr
  rw [ex,ey]
  change Nat.factorization ((Finset.range n).map up |>.prod f) p = ((Finset.range n).map up |>.sum fun z=>Nat.factorization (f z) p) at val
  rw [Finset.prod_map,Finset.sum_map] at val
  change Nat.factorization (prefProd n (read A B)) p=prefSum p n (read A B) at val
  exact val.symm
theorem codedApplyToRaw (h:Target):RawApply.{u} := by
  classical
  intro α p S g hg
  let l:=S.toList
  let f (i:Nat):Nat := if hi:i<l.length then g l[i] else 1
  have hf : ∀ i,i<l.length→f i≠0 := by
    intro i hi
    change (if hi':i<l.length then g l[i] else 1)≠0
    rw [dif_pos hi]
    exact hg _ (Finset.mem_toList.mp (List.getElem_mem hi))
  have e := codeRange h p l.length f hf
  have prodEq : prefProd l.length f=S.prod g := by
    calc
      _ = ∏ i:Fin l.length, f i := (Fin.prod_univ_eq_prod_range _ _).symm
      _ = ∏ i:Fin l.length, g l[i.1] := by apply Finset.prod_congr rfl;intro i _;simp [f,i.isLt]
      _ = (l.map g).prod := Fin.prod_univ_fun_getElem _ _
      _ = _ := Finset.prod_map_toList S g
  have sumEq : prefSum p l.length f=S.sum (fun x=>Nat.factorization (g x) p) := by
    calc
      _ = ∑ i:Fin l.length, Nat.factorization (f i) p := (Fin.sum_univ_eq_sum_range _ _).symm
      _ = ∑ i:Fin l.length, Nat.factorization (g l[i.1]) p := by apply Finset.sum_congr rfl;intro i _;simp [f,i.isLt]
      _ = (l.map (fun x=>Nat.factorization (g x) p)).sum := Fin.sum_univ_fun_getElem l (fun x=>Nat.factorization (g x) p)
      _ = _ := Finset.sum_map_toList S _
  rw [prodEq,sumEq] at e
  exact e
theorem rawProdToCoded (h:RawProd.{u}):Target := by
  apply @rawApplyToCoded.{u}
  intro α p S g hg
  have eqv := congrArg (fun t:Nat→₀Nat=>t p) (h hg)
  rw [Finsupp.finsetSum_apply] at eqv
  exact eqv
theorem codedProdToRaw (h:Target):RawProd.{u} := by
  intro α S g hg
  apply Finsupp.ext;intro p
  rw [Finsupp.finsetSum_apply]
  exact codedApplyToRaw h hg
theorem semanticApply : RawApply.{u}↔Target := ⟨rawApplyToCoded, codedApplyToRaw⟩
theorem semanticProd : RawProd.{u}↔Target := ⟨rawProdToCoded, codedProdToRaw⟩
#print axioms certified
#print axioms total
#print axioms codedTarget
#print axioms tableExists
#print axioms nativeTrace
#print axioms codeRange
#print axioms rawApplyToCoded
#print axioms codedApplyToRaw
#print axioms rawProdToCoded
#print axioms codedProdToRaw
#print axioms semanticApply
#print axioms semanticProd
end Peanlib.FactorProd
