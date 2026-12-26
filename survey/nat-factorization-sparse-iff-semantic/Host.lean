import Replay
import GraphBridge
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Command
import Lean.Util.CollectAxioms
universe u
namespace Peanlib.SparseFactor
open Peanlib.Compare Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev F (n p e:Nat):=nPair (nPrime p→nVal p n e) ((nPrime p→False)→e=0)
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev Valid (n A B C D V W:Nat) := ∀i p k x,nle i.succ n→nCell A B i p→nCell C D i k→nCell V W i x→nPair (nPrime p) (nPair (nle 1 k) (Pow p k x))
abbrev Dist (n A B:Nat) := ∀i j p q,nle i.succ n→nle j.succ n→nCell A B i p→nCell A B j q→p=q→i=j
abbrev ProdRule (n V W U T:Nat) := ∀i v x y,nle i.succ n→nCell V W i v→nCell U T i x→nCell U T i.succ y→y=x*v
abbrev Present (n A B q:Nat) := nEx fun j=>nPair (nle j.succ n) (nCell A B j q)
abbrev Lookup (n A B C D q e:Nat) := nPair (∀j k,nle j.succ n→nCell A B j q→nCell C D j k→e=k) ((Present n A B q→False)→e=0)
abbrev Target := ∀n A B C D V W U T y q e:Nat,Valid n A B C D V W→Dist n A B→nCell U T 0 1→ProdRule n V W U T→nCell U T n y→F y q e→Lookup n A B C D q e
abbrev AppendLaw := ∀ a b n y,nEx fun c=>nEx fun d=>nPair (nCell c d n y) (∀ i x,nle i.succ n→nCell a b i x→nCell c d i x)
abbrev Bundle := nPair Total (nPair Target AppendLaw)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.SparseFactor.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "complete sparse factor product PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.SparseFactor.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun a k no=>certified (fun v _=>v a k no)
theorem codedTarget : Target := fun n A B C D V W U T y q e hv hd hz hr hy hf no=>certified (fun _ rest=>rest (fun v _=>v n A B C D V W U T y q e hv hd hz hr hy hf no))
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
theorem prodSucc (n:Nat) (g:Nat→Nat):prefProd n.succ g=prefProd n g*g n := by exact Finset.prod_range_succ g n
theorem nativeTrace (n V W U T y:Nat)(hz:nCell U T 0 1)(hr:ProdRule n V W U T)(hy:nCell U T n y):y=prefProd n (read V W) := by
  have inv : ∀i,i≤n → read U T i=prefProd i (read V W) := by
    intro i
    induction i with
    | zero=>intro _;exact singleCell (readCell _ _ _) hz
    | succ i ih=>
      intro hi
      have old:=ih (Nat.le_trans (Nat.le_succ _) hi)
      have step:=hr i _ _ _ ((nltIff _ _).mpr hi) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _)
      exact step.trans ((congrArg (·*read V W i) old).trans (prodSucc i _).symm)
  exact (singleCell hy (readCell _ _ _)).trans (inv n (Nat.le_refl _))
abbrev Raw := ∀ {f:Nat→₀Nat},(∀ p∈f.support,Nat.Prime p)→(f.prod (· ^ ·)).factorization=f

theorem codeRange (h:Target) (n:Nat) (p k:Nat→Nat) (hp:∀i,i<n→Nat.Prime (p i))
  (hk:∀i,i<n→0<k i) (hd:∀i j,i<n→j<n→p i=p j→i=j) (q:Nat):
  (∀ i,i<n→p i=q→Nat.factorization (prefProd n (fun i=>p i^k i)) q=k i) ∧
  ((¬∃i,i<n∧p i=q)→Nat.factorization (prefProd n (fun i=>p i^k i)) q=0) := by
  classical
  by_contra no
  apply tableExists p n
  intro A ha;apply ha;intro B tp
  apply tableExists k n
  intro C hc;apply hc;intro D tk
  let g i := p i ^ k i
  apply tableExists g n
  intro V hv;apply hv;intro W tg
  apply tableExists (fun i=>prefProd i g) (n+1)
  intro U hu;apply hu;intro T tf
  have valid : Valid n A B C D V W := by
    intro i a b x hi ha hb hx reject
    have hlt := (nltIff _ _).mp hi
    have ea:=singleCell ha (tp i hi)
    have eb:=singleCell hb (tk i hi)
    have ex:=singleCell hx (tg i hi)
    apply reject
    · exact ea.symm ▸ (primeIff _).mpr (hp i hlt)
    · intro bad;apply bad
      · exact eb.symm ▸ (nleIff _ _).mpr (hk i hlt)
      · apply (nPowerIff total _ _ _).mpr
        rw [ea,eb,ex]
  have distinct : Dist n A B := by
    intro i j a b hi hj ha hb he
    exact hd i j ((nltIff _ _).mp hi) ((nltIff _ _).mp hj) ((singleCell ha (tp i hi)).symm.trans (he.trans (singleCell hb (tp j hj))))
  have init : nCell U T 0 1 := by simpa [prefProd] using tf 0 ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le _)))
  have rule : ProdRule n V W U T := by
    intro i v x y hi hv hx hy
    have il := (nltIff _ _).mp hi
    have cur : nle i.succ (n+1) := (nleIff _ _).mpr (Nat.le_trans il (Nat.le_succ _))
    have nxt : nle i.succ.succ (n+1) := (nleIff _ _).mpr (Nat.succ_le_succ il)
    rw [singleCell hv (tg i hi),singleCell hx (tf i cur),singleCell hy (tf i.succ nxt)]
    exact prodSucc _ _
  have fin : nle n.succ (n+1) := (nleIff _ _).mpr (Nat.le_refl _)
  have result := pairIff.mp (h n A B C D V W U T _ q _ valid distinct init rule (tf n fin) (graphValue _ _))
  apply no
  constructor
  · intro i hi hq
    exact result.1 i _ ((nltIff _ _).mpr hi) (hq ▸ tp i ((nltIff _ _).mpr hi)) (tk i ((nltIff _ _).mpr hi))
  · intro absent;apply result.2
    intro present
    apply present
    intro j presentJ
    have found:=pairIff.mp presentJ
    have jlt := (nltIff _ _).mp found.1
    exact absent ⟨j,jlt,(singleCell (tp j found.1) found.2)⟩

theorem codedToRaw (h:Target):Raw := by
  classical
  intro f hf
  let l:=f.support.toList
  let p (i:Nat):Nat := if hi:i<l.length then l[i] else 0
  let k (i:Nat):Nat := f (p i)
  have memP : ∀i,i<l.length→p i∈f.support := by
    intro i hi
    change (if hi':i<l.length then l[i] else 0)∈f.support
    rw [dif_pos hi]
    exact Finset.mem_toList.mp (List.getElem_mem hi)
  have hp : ∀i,i<l.length→Nat.Prime (p i) := fun i hi=>hf _ (memP i hi)
  have hk : ∀i,i<l.length→0<k i := fun i hi=>Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (memP i hi))
  have hd : ∀i j,i<l.length→j<l.length→p i=p j→i=j := by
    intro i j hi hj he
    apply (Finset.nodup_toList f.support).getElem_inj_iff.mp
    simpa [p,hi,hj] using he
  have prodEq : prefProd l.length (fun i=>p i^k i) = f.prod (·^·) := by
    calc
      _ = ∏ i:Fin l.length,p i ^ k i := (Fin.prod_univ_eq_prod_range _ _).symm
      _ = ∏ i:Fin l.length,l[i.1] ^ f l[i.1] := by apply Finset.prod_congr rfl;intro i _;simp [p,k,i.isLt]
      _ = (l.map (fun p=>p^f p)).prod := Fin.prod_univ_fun_getElem l (fun p=>p^f p)
      _ = _ := Finset.prod_map_toList f.support _
  apply Finsupp.ext;intro q
  have val:=codeRange h l.length p k hp hk hd q
  rw [prodEq] at val
  by_cases hq:q∈f.support
  · have ql : q∈l := Finset.mem_toList.mpr hq
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ql
    have e : p i=q := by simpa [p,hi] using he
    rw [val.1 i hi e]
    exact congrArg f e
  · rw [val.2 (fun ⟨i,hi,he⟩=>hq (he ▸ memP i hi))]
    exact (Finsupp.notMem_support_iff.mp hq).symm

theorem rawToCoded (h:Raw):Target := by
  classical
  intro n A B C D V W U T y q e valid dist init rule hy he
  let p:=read A B
  let k:=read C D
  let S:Finset Nat := (Finset.range n).image p
  let g (q:Nat):Nat := if h:∃i,i<n∧p i=q then k (Classical.choose h) else 0
  have hd : ∀ i j,i<n→j<n→p i=p j→i=j := by
    intro i j hi hj he
    exact dist i j _ _ ((nltIff _ _).mpr hi) ((nltIff _ _).mpr hj) (readCell _ _ _) (readCell _ _ _) he
  have val : ∀i,i<n→Nat.Prime (p i) ∧ 0<k i ∧ read V W i=p i^k i := by
    intro i hi
    have v:=pairIff.mp (valid i _ _ _ ((nltIff _ _).mpr hi) (readCell _ _ _) (readCell _ _ _) (readCell _ _ _))
    have vv:=pairIff.mp v.2
    exact ⟨(primeIff _).mp v.1,(nleIff _ _).mp vv.1,(nPowerIff total _ _ _).mp vv.2⟩
  have gHit : ∀i,i<n→g (p i)=k i := by
    intro i hi
    let h : ∃j,j<n∧p j=p i := ⟨i,hi,rfl⟩
    change (if h':∃j,j<n∧p j=p i then k (Classical.choose h') else 0)=k i
    rw [dif_pos h]
    exact congrArg k (hd _ _ (Classical.choose_spec h).1 hi (Classical.choose_spec h).2)
  have gSupport : ∀q,g q≠0→q∈S := by
    intro q hg
    by_cases h:∃i,i<n∧p i=q
    · obtain ⟨i,hi,he⟩:=h;exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,he⟩
    · exact False.elim (hg (dif_neg h))
  let f : Nat→₀Nat := Finsupp.onFinset S g gSupport
  have fEq : ∀q,f q=g q := fun _=>Finsupp.onFinset_apply
  have supp : f.support=S := by
    ext q;constructor
    · intro hq;exact gSupport q (by simpa [fEq] using Finsupp.mem_support_iff.mp hq)
    · intro hq
      obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hq
      apply Finsupp.mem_support_iff.mpr;rw [←he,fEq,gHit i (Finset.mem_range.mp hi)]
      exact Nat.ne_of_gt (val i (Finset.mem_range.mp hi)).2.1
  have hf : ∀q∈f.support,Nat.Prime q := by
    intro q hq;rw [supp] at hq
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hq
    exact he ▸ (val i (Finset.mem_range.mp hi)).1
  have prodEq : f.prod (·^·)=prefProd n (read V W) := by
    rw [Finsupp.prod,supp]
    change ∏ q ∈ (Finset.range n).image p,q^f q = _
    rw [Finset.prod_image (fun i hi j hj he=>hd i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he)]
    apply Finset.prod_congr rfl;intro i hi
    rw [fEq,gHit i (Finset.mem_range.mp hi),(val i (Finset.mem_range.mp hi)).2.2]
  have final := nativeTrace n V W U T y init rule hy
  have matchVal : e=f q := by
    rw [(factorValue _ _ _).mp he,final,←prodEq,h hf]
  intro reject
  apply reject
  · intro i c hi hpi hki
    have hlt := (nltIff _ _).mp hi
    have hpq : p i=q := singleCell (readCell A B i) hpi
    rw [matchVal,←hpq,fEq,gHit _ hlt]
    exact singleCell (readCell C D i) hki
  · intro absent
    rw [matchVal,fEq]
    apply dif_neg
    intro found
    obtain ⟨i,hi,he⟩:=found
    apply absent;intro no;apply no i;intro bad;apply bad ((nltIff _ _).mpr hi) (he ▸ readCell A B i)

abbrev RawLe := ∀ {n:Nat} {f:Nat→₀Nat},f≤n.factorization→(f.prod (·^·)).factorization=f
theorem rawLeToCoded (h:RawLe):Target := by
  apply rawToCoded
  intro f hf
  let n := f.prod (·^·)
  have hn : n≠0 := f.prod_ne_zero_iff.mpr (fun p hp=>pow_ne_zero _ (hf p hp).ne_zero)
  have fle : f≤n.factorization := by
    intro p
    by_cases hp:p∈f.support
    · have prime:=hf p hp
      have hdiv : p^(f p)∣n := Finset.dvd_prod_of_mem (fun x=>x^f x) hp
      have hval := (Nat.factorization_le_iff_dvd (pow_ne_zero _ prime.ne_zero) hn).mpr hdiv p
      simpa [prime.factorization_pow] using hval
    · simp [(Finsupp.notMem_support_iff.mp hp)]
  exact h fle

theorem codedLeToRaw (h:Target):RawLe := by
  intro n f hf
  apply codedToRaw h
  intro p hp
  by_contra notPrime
  have nn:=Nat.factorization_eq_zero_of_not_prime n notPrime
  have lim:=hf p
  rw [nn] at lim
  exact Finsupp.mem_support_iff.mp hp (Nat.eq_zero_of_le_zero lim)

theorem semanticLe : RawLe ↔ Target := ⟨rawLeToCoded,codedLeToRaw⟩
abbrev RawIff := ∀ {n:Nat} {f:Nat→₀Nat},n≠0→(∀p∈f.support,Nat.Prime p)→(f=n.factorization↔f.prod (·^·)=n)
theorem rawIffToCoded (h:RawIff):Target := by
  apply rawToCoded
  intro f hf
  let n:=f.prod (·^·)
  have hn : n≠0 := f.prod_ne_zero_iff.mpr (fun p hp=>pow_ne_zero _ (hf p hp).ne_zero)
  exact ((h hn hf).mpr rfl).symm

theorem codedIffToRaw (h:Target):RawIff := by
  intro n f hn hf
  constructor
  · intro he;rw [he];exact Nat.prod_factorization_pow_eq_self hn
  · intro he;rw [←he];exact (codedToRaw h hf).symm

theorem semanticIff : RawIff ↔ Target := ⟨rawIffToCoded,codedIffToRaw⟩
theorem semantic : Raw ↔ Target := ⟨rawToCoded,codedToRaw⟩
#print axioms codedTarget
#print axioms semantic
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semanticLe
#print axioms rawLeToCoded
#print axioms codedLeToRaw
#print axioms semanticIff
#print axioms rawIffToCoded
#print axioms codedIffToRaw
end Peanlib.SparseFactor
