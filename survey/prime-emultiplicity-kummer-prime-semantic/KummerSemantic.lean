import Replay
import LTEPrimeView
import FinTableBase
import Mathlib.Data.Nat.Multiplicity
import Lean.Elab.Command
namespace Peanlib.KummerSemantic
open Peanlib.Compare Peanlib.ValuationView
open Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev PowerTotal:=∀ a n:Nat,nEx (nTrace (fun _ x=>x*a) n)
abbrev FacTotal:=∀ n:Nat,nEx (nFac n)
abbrev FactorPA (n p e:Nat) := nPair (nPrime p→nVal p n e) ((nPrime p→False)→e=0)
abbrev DGraph (n d q r:Nat) := nPair (nle r.succ d) (d*q+r=n)
abbrev PGraph (p i d:Nat) := nTrace (fun _ x=>x*p) i d
abbrev CGraph (n k c:Nat) := nChoose n k c
abbrev StepGraph (p n k l ac astr bc bs cc cs tc ts:Nat) :=
  ∀ i a b c t:Nat, nle i.succ l → nCell ac astr i a → nCell bc bs i b → nCell cc cs i c → nCell tc ts i t →
    nEx fun aa => nEx fun bb => nEx fun ccc => nEx fun bit => nEx fun d => nEx fun ra => nEx fun rb => nEx fun rc =>
    nPair (nQuot a p aa) (nPair (nQuot b p bb) (nPair (nQuot c p ccc)
      (nPair (PGraph p (i+1) d) (nPair (DGraph n d aa ra) (nPair (DGraph k d bb rb) (nPair (DGraph (n+k) d ccc rc)
      (nPair (nle (ra+rb).succ d → bit=0) (nPair (nle d (ra+rb) → bit=1)
      (nPair (nCell ac astr (i+1) aa) (nPair (nCell bc bs (i+1) bb)
      (nPair (nCell cc cs (i+1) ccc) (nCell tc ts (i+1) (t+bit)))))))))))))
abbrev GraphLaw := ∀ p n k l h coeff expo ac astr bc bs cc cs tc ts:Nat,
  nPrime p → CGraph (n+k) k coeff → FactorPA coeff p expo →
  nCell ac astr 0 n → nCell bc bs 0 k → nCell cc cs 0 (n+k) → nCell tc ts 0 0 →
  nCell ac astr l 0 → nCell bc bs l 0 → nCell cc cs l 0 → nCell tc ts l h →
  StepGraph p n k l ac astr bc bs cc cs tc ts → expo=h

abbrev Coded := ∀ p n k l h coeff expo ac astr bc bs cc cs tc ts:Nat,
  nPrime p→nle 1 l→CGraph (n+k) k coeff→FactorPA coeff p expo→
  nCell ac astr 0 n→nCell bc bs 0 k→nCell cc cs 0 (n+k)→nCell tc ts 0 0→
  nCell ac astr l 0→nCell bc bs l 0→nCell cc cs l 0→nCell tc ts l h→
  StepGraph p n k l ac astr bc bs cc cs tc ts→expo=h
abbrev Bundle:=nPair PowerTotal (nPair FacTotal (nPair Peanlib.FinTableBase.AppendLaw GraphLaw))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.KummerSemantic.Bundle
  let expanded ← Lean.Meta.whnf ty
  let .ok true := Kernel.isDefEq env {} raw.type expanded | throwError "extended multiplicity PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.KummerSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : PowerTotal := fun a n no=>laws (fun t _=>t a n no)
theorem facTotal : FacTotal := fun n no=>laws (fun _ r=>r (fun t _=>t n no))
theorem append : Peanlib.FinTableBase.AppendLaw := fun a b n y no=>laws (fun _ r=>r (fun _ r=>r (fun a' _=>a' a b n y no)))
theorem codedTarget : Coded := by
  intro p n k l h coeff expo ac astr bc bs cc cs tc ts hp _ ch fv a0 b0 c0 t0 al bl cl tl st
  apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro _ t
  exact bad (t p n k l h coeff expo ac astr bc bs cc cs tc ts hp ch fv a0 b0 c0 t0 al bl cl tl st)
abbrev RawValEq := ∀ p n:Nat, _root_.padicValNat p n=Peanlib.ValuationView.padicValNat p n
theorem cleanValRefl : ∀ p n:Nat,Peanlib.ValuationView.padicValNat p n=Peanlib.ValuationView.padicValNat p n := fun _ _=>rfl
abbrev RawPrimeEq := ∀ p:Nat,Nat.Prime p↔Peanlib.MathlibView.prime p
theorem cleanPrimeRefl : ∀ p:Nat,Peanlib.MathlibView.prime p↔Peanlib.MathlibView.prime p := fun _=>Iff.rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (cl,raw,out) in [(`Peanlib.KummerSemantic.cleanValRefl,`Peanlib.KummerSemantic.RawValEq,`Peanlib.KummerSemantic.rawValEq),(`Peanlib.KummerSemantic.cleanPrimeRefl,`Peanlib.KummerSemantic.RawPrimeEq,`Peanlib.KummerSemantic.rawPrimeEq)] do
    let some (.thmInfo h) := env.find? cl | throwError "missing clean theorem"
    let ty := mkConst raw
    let .ok true := Kernel.isDefEq env {} h.type ty | throwError "raw valuation or prime type mismatch"
    addDecl (.thmDecl {name:=out,levelParams:=[],type:=ty,value:=mkConst cl})

theorem primeIff (p:Nat) : Nat.Prime p↔nPrime p := (rawPrimeEq p).trans ((Peanlib.MathlibView.primeIff p).symm.trans (nPrimeIff p).symm)
theorem valIff (p n v:Nat) : nVal p n v↔v=_root_.padicValNat p n := (nValIff total p n v).trans ⟨fun h=>h.trans (rawValEq p n).symm,fun h=>h.trans (rawValEq p n)⟩

theorem nativeFac (n:Nat) : Nat.factorial n=facNat n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Nat.factorial_succ];exact congrArg (Nat.mul (n+1)) ih

theorem facIff (n z:Nat) : nFac n z↔z=Nat.factorial n := (nFactorialIff facTotal n z).trans ⟨fun e=>e.trans (nativeFac n).symm,fun e=>e.trans (nativeFac n)⟩

theorem finValue {p n:Nat} (hp:Nat.Prime p) (hn:n≠0) : emultiplicity p n=(_root_.padicValNat p n:ENat) :=
  (padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hn).symm

theorem facVal {p n:Nat} (hp:Nat.Prime p) : emultiplicity p (Nat.factorial n)=(_root_.padicValNat p (Nat.factorial n):ENat) := finValue hp (Nat.ne_of_gt (Nat.factorial_pos n))

def qscan (p n:Nat) : Nat→Nat
| 0=>n
| i+1=>qscan p n i / p

theorem qscanPow (p n i:Nat) : qscan p n i=n/p^i := by
  induction i with
  | zero=>simp [qscan]
  | succ i ih=>rw [qscan,ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem logBound {p n b:Nat} (hp:Nat.Prime p) (hb:1≤b) : qscan p n b=0↔Nat.log p n<b := by
  rw [qscanPow]
  constructor
  · intro hz
    have h := Nat.div_eq_zero_iff.mp hz
    cases h with
    | inl e=>exact False.elim ((Nat.ne_of_gt (Nat.pow_pos hp.pos)) e)
    | inr hlt=>exact Nat.log_lt_of_lt_pow' (Nat.ne_of_gt hb) hlt
  · intro h;exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt h)

theorem chooseNative (n k:Nat) : chooseNat n k=Nat.choose n k := by
  induction n generalizing k with
  | zero=>cases k <;> rfl
  | succ n ih=>
    cases k with
    | zero=>rfl
    | succ k=>rw [chooseNat,Nat.choose_succ_succ,ih,ih]

theorem chooseIff (n k x:Nat) : CGraph n k x↔x=Nat.choose n k := (nChooseIff facTotal n k x).trans ⟨fun e=>e.trans (chooseNative n k),fun e=>e.trans (chooseNative n k).symm⟩
theorem facValIff {p n e:Nat} (hp:nPrime p) : FactorPA n p e↔e=_root_.padicValNat p n := by
  classical
  constructor
  · intro h;apply Classical.byContradiction;intro deny;apply h;intro v _;exact deny ((valIff p n e).mp (v hp))
  · intro h no;exact no (fun _=>(valIff p n e).mpr h) (fun f=>False.elim (f hp))

def bitAt (p n k i:Nat) : Nat := if p^i≤k%p^i+n%p^i then 1 else 0
def countScan (p n k:Nat):Nat→Nat
| 0=>0
| i+1=>countScan p n k i+bitAt p n k (i+1)
def carry (p n k b:Nat):Nat := #{i ∈ Ico 1 b | p^i≤k%p^i+n%p^i}

theorem countSum (p n k i:Nat) : countScan p n k i=∑ j ∈ Ico 1 (i+1),bitAt p n k j := by
  induction i with
  | zero=>simp [countScan]
  | succ i ih=>rw [countScan,ih,Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le i))]

theorem finalBit {p n k b:Nat} (h:n+k<p^b) : bitAt p n k b=0 := by
  unfold bitAt
  have hn:n<p^b:=Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hk:k<p^b:=Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hk,Nat.add_comm]
  exact if_neg (Nat.not_le_of_lt h)

theorem countEnd (p n k b:Nat) (hb:1≤b) (h:n+k<p^b) : countScan p n k b=carry p n k b := by
  rw [countSum,Finset.sum_Ico_succ_top hb,finalBit h,Nat.add_zero]
  unfold bitAt carry
  exact Finset.sum_boole _ _

theorem splitRead {n d q r:Nat} (hp:0<d) (h:DGraph n d q r) : r=n%d := by
  apply Decidable.byContradiction;intro bad
  apply h;intro hr he
  exact bad (splitUnique ((nltIff _ _).mp hr) (Nat.mod_lt n hp) (he.trans (splitNat hp n).symm)).2

theorem readStep {p n k l ac astr bc bs cc cs tc ts:Nat} (hp:0<p)
    (st:StepGraph p n k l ac astr bc bs cc cs tc ts) {i:Nat} (hi:i<l)
    (qa:nCell ac astr i (qscan p n i)) (qb:nCell bc bs i (qscan p k i)) (qc:nCell cc cs i (qscan p (n+k) i)) (tt:nCell tc ts i (countScan p n k i)) :
    nCell ac astr i.succ (qscan p n i.succ)∧nCell bc bs i.succ (qscan p k i.succ)∧nCell cc cs i.succ (qscan p (n+k) i.succ)∧nCell tc ts i.succ (countScan p n k i.succ) := by
  classical
  apply Classical.byContradiction;intro bad
  apply st i _ _ _ _ ((nltIff _ _).mpr hi) qa qb qc tt
  intro aa h;apply h;intro bb h;apply h;intro cc' h;apply h;intro bit h;apply h;intro d h;apply h;intro ra h;apply h;intro rb h;apply h;intro rc h
  apply h;intro qA rest;apply rest;intro qB rest;apply rest;intro qC rest;apply rest;intro dp rest;apply rest;intro da rest;apply rest;intro db rest;apply rest;intro dc rest;apply rest;intro no rest;apply rest;intro yes rest;apply rest;intro ca rest;apply rest;intro cb rest;apply rest;intro ccc ct
  have eA : aa=qscan p n i.succ := (ndivIff _ _ _).mp qA
  have eB : bb=qscan p k i.succ := (ndivIff _ _ _).mp qB
  have eC : cc'=qscan p (n+k) i.succ := (ndivIff _ _ _).mp qC
  have ed := (nPowerIff total p (i+1) d).mp dp
  have dpos:0<d:=ed.symm ▸ Nat.pow_pos hp
  have era := splitRead dpos da
  have erb := splitRead dpos db
  have bitEq : bit=bitAt p n k (i+1) := by
    unfold bitAt
    by_cases h:p^(i+1)≤k%p^(i+1)+n%p^(i+1)
    · rw [if_pos h]
      apply yes ((nleIff _ _).mpr ?_)
      rw [era,erb,ed,Nat.add_comm (n%p^(i+1)) (k%p^(i+1))];exact h
    · rw [if_neg h]
      apply no ((nltIff _ _).mpr ?_)
      rw [era,erb,ed,Nat.add_comm (n%p^(i+1)) (k%p^(i+1))];exact Nat.lt_of_not_ge h
  have et : countScan p n k i+bit=countScan p n k i.succ := congrArg (countScan p n k i+·) bitEq
  exact bad ⟨eA ▸ ca,eB ▸ cb,eC ▸ ccc,Eq.mp (congrArg (nCell tc ts i.succ) et) ct⟩

theorem readAll {p n k l ac astr bc bs cc cs tc ts:Nat} (hp:0<p)
    (st:StepGraph p n k l ac astr bc bs cc cs tc ts)
    (a0:nCell ac astr 0 n) (b0:nCell bc bs 0 k) (c0:nCell cc cs 0 (n+k)) (t0:nCell tc ts 0 0) :
   ∀ i≤l,nCell ac astr i (qscan p n i)∧nCell bc bs i (qscan p k i)∧nCell cc cs i (qscan p (n+k) i)∧nCell tc ts i (countScan p n k i) := by
  intro i;induction i with
  | zero=>intro _;exact ⟨a0,b0,c0,t0⟩
  | succ i ih=>intro hi;have old:=ih (Nat.le_of_lt hi);exact readStep hp st hi old.1 old.2.1 old.2.2.1 old.2.2.2

theorem tableStep {p n k l ac astr bc bs cc cs tc ts:Nat} (hp:0<p)
    (ta:Peanlib.FinTableBase.Table ac astr (l+1) (qscan p n)) (tb:Peanlib.FinTableBase.Table bc bs (l+1) (qscan p k)) (tc':Peanlib.FinTableBase.Table cc cs (l+1) (qscan p (n+k))) (tt:Peanlib.FinTableBase.Table tc ts (l+1) (countScan p n k)) : StepGraph p n k l ac astr bc bs cc cs tc ts := by
  intro i a b c t hi ea eb ec et reject
  have live := (nltIff _ _).mp hi
  have old := (nltIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have next := (nltIff _ _).mpr (Nat.succ_lt_succ live)
  have ea' := singleCell ea (ta i old)
  have eb' := singleCell eb (tb i old)
  have ec' := singleCell ec (tc' i old)
  have et' := singleCell et (tt i old)
  cases ea';cases eb';cases ec';cases et'
  let d:=p^(i+1)
  have dp:0<d:=Nat.pow_pos hp
  apply reject (qscan p n (i+1)); intro r1
  apply r1 (qscan p k (i+1)); intro r2
  apply r2 (qscan p (n+k) (i+1)); intro r3
  apply r3 (bitAt p n k (i+1)); intro r4
  apply r4 d; intro r5
  apply r5 (n%d); intro r6
  apply r6 (k%d); intro r7
  apply r7 ((n+k)%d); intro r8
  apply r8 ((ndivIff _ _ _).mpr rfl); intro r9
  apply r9 ((ndivIff _ _ _).mpr rfl); intro r10
  apply r10 ((ndivIff _ _ _).mpr rfl); intro r11
  apply r11 ((nPowerIff total _ _ _).mpr rfl); intro r12
  have divAt (x:Nat):DGraph x d (qscan p x (i+1)) (x%d) := by
    intro reject
    apply reject ((nltIff _ _).mpr (Nat.mod_lt x dp))
    exact Eq.mp (congrArg (fun q=>d*q+x%d=x) (qscanPow p x (i+1)).symm) (splitNat dp x)
  apply r12 (divAt n); intro r13
  apply r13 (divAt k); intro r14
  apply r14 (divAt (n+k)); intro r15
  apply r15
  · intro no
    change (if d≤k%d+n%d then 1 else 0)=0
    rw [Nat.add_comm (k%d) (n%d)];exact if_neg (Nat.not_le_of_lt ((nltIff _ _).mp no))
  intro r16
  apply r16
  · intro yes
    change (if d≤k%d+n%d then 1 else 0)=1
    rw [Nat.add_comm (k%d) (n%d)];exact if_pos ((nleIff _ _).mp yes)
  intro r17
  apply r17 (ta (i+1) next); intro r18
  apply r18 (tb (i+1) next); intro r19
  exact r19 (tc' (i+1) next) (tt (i+1) next)

abbrev RawPrime := ∀ {p n k b:Nat},Nat.Prime p→Nat.log p (n+k)<b→emultiplicity p (Nat.choose (n+k) k)=(carry p n k b:ENat)
abbrev Raw := ∀ {p n k b:Nat},Nat.Prime p→k≤n→Nat.log p n<b→emultiplicity p (Nat.choose n k)=(carry p (n-k) k b:ENat)

theorem chooseFin {p n k:Nat} (hp:Nat.Prime p) : emultiplicity p (Nat.choose (n+k) k)=(_root_.padicValNat p (Nat.choose (n+k) k):ENat) := finValue hp (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left _ _)))

theorem rawPrimeToCoded (h:RawPrime) : Coded := by
  intro p n k l hcount coeff expo ac astr bc bs cc cs tc ts hp hb ch fv a0 b0 c0 t0 al bl cl tl st
  have prime:= (primeIff p).mpr hp
  have B := (nleIff _ _).mp hb
  have read := readAll prime.pos st a0 b0 c0 t0 l (Nat.le_refl _)
  have qzero := singleCell read.2.2.1 cl
  have log := (logBound prime B).mp qzero
  have powBound := Nat.lt_pow_of_log_lt prime.one_lt log
  have eq := h prime log
  rw [chooseFin prime,ENat.natCast_inj] at eq
  have v := (facValIff hp).mp fv
  rw [(chooseIff _ _ _).mp ch] at v
  exact v.trans (eq.trans ((countEnd p n k l B powBound).symm.trans (singleCell read.2.2.2 tl)))

theorem codedToRawPrime (h:Coded) : RawPrime := by
  classical
  intro p n k b hp hl
  have hb:1≤b:=Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  have bound := Nat.lt_pow_of_log_lt hp.one_lt hl
  have za : qscan p n b=0 := (qscanPow p n b).trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound))
  have zb : qscan p k b=0 := (qscanPow p k b).trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound))
  have zc : qscan p (n+k) b=0 := (logBound hp hb).mpr hl
  have hpPA := (primeIff p).mp hp
  rw [chooseFin hp,ENat.natCast_inj]
  apply Classical.byContradiction;intro bad
  apply Peanlib.FinTableBase.tableExists append (qscan p n) (b+1);intro ac ha;apply ha;intro astr ta
  apply Peanlib.FinTableBase.tableExists append (qscan p k) (b+1);intro bc hbb;apply hbb;intro bs tb
  apply Peanlib.FinTableBase.tableExists append (qscan p (n+k)) (b+1);intro cc hc;apply hc;intro cs tc'
  apply Peanlib.FinTableBase.tableExists append (countScan p n k) (b+1);intro tc hd;apply hd;intro ts tt
  have first := (nltIff 0 _).mpr (Nat.succ_pos b)
  have last := (nltIff b _).mpr (Nat.lt_succ_self _)
  have eq := h p n k b (countScan p n k b) (Nat.choose (n+k) k) (_root_.padicValNat p (Nat.choose (n+k) k)) ac astr bc bs cc cs tc ts hpPA ((nleIff _ _).mpr hb) ((chooseIff _ _ _).mpr rfl) ((facValIff hpPA).mpr rfl) (ta 0 first) (tb 0 first) (tc' 0 first) (tt 0 first) (za ▸ ta b last) (zb ▸ tb b last) (zc ▸ tc' b last) (tt b last) (tableStep hp.pos ta tb tc' tt)
  exact bad (eq.trans (countEnd p n k b hb bound))

theorem rawToCoded (h:Raw) : Coded := by
  apply rawPrimeToCoded
  intro p n k b hp hl
  have e := h (n:=n+k) (k:=k) hp (Nat.le_add_left _ _) hl
  rw [Nat.add_sub_cancel_right] at e;exact e

theorem codedToRaw (h:Coded) : Raw := by
  intro p n k b hp hk hl
  have e:(n-k)+k=n := Nat.sub_add_cancel hk
  have he : Nat.log p ((n-k)+k)<b := e.symm ▸ hl
  have val := codedToRawPrime h (n:=n-k) (k:=k) hp he
  rw [e] at val;exact val

theorem semanticPrime : RawPrime↔Coded := ⟨rawPrimeToCoded,codedToRawPrime⟩
theorem semantic : Raw↔Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.KummerSemantic
#print axioms Peanlib.KummerSemantic.semanticPrime
#print axioms Peanlib.KummerSemantic.semantic
#print axioms Peanlib.KummerSemantic.codedTarget