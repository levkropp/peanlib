import Replay
import LTEPrimeView
import FinTableBase
import Mathlib.Data.Nat.Multiplicity
import Lean.Elab.Command
namespace Peanlib.LegendreSemantic
open Peanlib.Compare Peanlib.ValuationView
open Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev PowerTotal:=∀ a n:Nat,nEx (nTrace (fun _ x=>x*a) n)
abbrev FacTotal:=∀ n:Nat,nEx (nFac n)
abbrev FactorPA (n p e:Nat) := nPair (nPrime p→nVal p n e) ((nPrime p→False)→e=0)
abbrev FF (n p e:Nat) := nEx fun x=>nPair (nFac n x) (FactorPA x p e)
abbrev Step (a c d f p b:Nat) := ∀ i u v q r:Nat,nle i.succ b→nCell a c i u→nCell a c i.succ v→nCell d f i q→nCell d f i.succ r→nPair (nQuot u p v) (r=q+v)
abbrev TraceLaw := ∀ p n b e z a c d f:Nat,nPrime p→FF n p e→nCell a c 0 n→nCell d f 0 0→nCell a c b 0→nCell d f b z→Step a c d f p b→e=z
abbrev Coded := ∀ p n b e z a c d f:Nat,nPrime p→nle 1 b→FF n p e→nCell a c 0 n→nCell d f 0 0→nCell a c b 0→nCell d f b z→Step a c d f p b→e=z
abbrev Bundle:=nPair PowerTotal (nPair FacTotal (nPair Peanlib.FinTableBase.AppendLaw TraceLaw))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.LegendreSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "extended multiplicity PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.LegendreSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : PowerTotal := fun a n no=>laws (fun t _=>t a n no)
theorem facTotal : FacTotal := fun n no=>laws (fun _ r=>r (fun t _=>t n no))
theorem append : Peanlib.FinTableBase.AppendLaw := fun a b n y no=>laws (fun _ r=>r (fun _ r=>r (fun a' _=>a' a b n y no)))
theorem codedTarget : Coded := by
  intro p n b e z a c d f hp _ ff q0 s0 qb sb step
  apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro _ t
  exact bad (t p n b e z a c d f hp ff q0 s0 qb sb step)
abbrev RawValEq := ∀ p n:Nat, _root_.padicValNat p n=Peanlib.ValuationView.padicValNat p n
theorem cleanValRefl : ∀ p n:Nat,Peanlib.ValuationView.padicValNat p n=Peanlib.ValuationView.padicValNat p n := fun _ _=>rfl
abbrev RawPrimeEq := ∀ p:Nat,Nat.Prime p↔Peanlib.MathlibView.prime p
theorem cleanPrimeRefl : ∀ p:Nat,Peanlib.MathlibView.prime p↔Peanlib.MathlibView.prime p := fun _=>Iff.rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (cl,raw,out) in [(`Peanlib.LegendreSemantic.cleanValRefl,`Peanlib.LegendreSemantic.RawValEq,`Peanlib.LegendreSemantic.rawValEq),(`Peanlib.LegendreSemantic.cleanPrimeRefl,`Peanlib.LegendreSemantic.RawPrimeEq,`Peanlib.LegendreSemantic.rawPrimeEq)] do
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

theorem ffIff {p n e:Nat} (hp:nPrime p) : FF n p e↔e=_root_.padicValNat p (Nat.factorial n) := by
  classical
  constructor
  · intro h;apply Classical.byContradiction;intro bad
    apply h;intro x h;apply h;intro fac fact
    apply fact;intro nv _
    exact bad (((valIff p x e).mp (nv hp)).trans (congrArg (_root_.padicValNat p) ((facIff n x).mp fac)))
  · intro h no
    apply no (Nat.factorial n);intro deny
    exact deny ((facIff n _).mpr rfl) (fun fail=>fail (fun _=>(valIff p _ e).mpr h) (fun np=>False.elim (np hp)))

def qscan (p n:Nat) : Nat→Nat
| 0=>n
| i+1=>qscan p n i / p

def sscan (p n:Nat) : Nat→Nat
| 0=>0
| i+1=>sscan p n i+qscan p n (i+1)

theorem qscanPow (p n i:Nat) : qscan p n i=n/p^i := by
  induction i with
  | zero=>simp [qscan]
  | succ i ih=>rw [qscan,ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem sscanSum (p n i:Nat) : sscan p n i=∑ j ∈ Ico 1 (i+1), n/p^j := by
  induction i with
  | zero=>simp [sscan]
  | succ i ih=>
    rw [sscan,ih,qscanPow,Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le i))]

theorem sumEnd (p n b:Nat) (hb:1≤b) (h:qscan p n b=0) : sscan p n b=∑ j ∈ Ico 1 b,n/p^j := by
  rw [sscanSum,Finset.sum_Ico_succ_top hb,←qscanPow,h,Nat.add_zero]

theorem logBound {p n b:Nat} (hp:Nat.Prime p) (hb:1≤b) : qscan p n b=0↔Nat.log p n<b := by
  rw [qscanPow]
  constructor
  · intro hz
    have h := Nat.div_eq_zero_iff.mp hz
    cases h with
    | inl e=>exact False.elim ((Nat.ne_of_gt (Nat.pow_pos hp.pos)) e)
    | inr hlt=>exact Nat.log_lt_of_lt_pow' (Nat.ne_of_gt hb) hlt
  · intro h;exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt h)

theorem nativeCell (a b i:Nat) : nCell a b i (a%cellMod b i) := by
  have hp : 0<cellMod b i := Nat.succ_pos _
  intro no;apply no ((nltIff _ _).mpr (Nat.mod_lt a hp));intro deny
  apply deny (a/cellMod b i)
  have h := splitNat hp a
  exact h.symm.trans (congrArg (fun v=>v+a%cellMod b i) (Nat.mul_comm _ _))

theorem traceValues {p n b a c d f:Nat} (q0:nCell a c 0 n) (s0:nCell d f 0 0) (step:Step a c d f p b) :
    ∀ i≤b, nCell a c i (qscan p n i)∧nCell d f i (sscan p n i) := by
  classical
  intro i;induction i with
  | zero=>intro _;exact ⟨q0,s0⟩
  | succ i ih=>
    intro hi
    have prev:=ih (Nat.le_of_lt hi)
    let qNext := a%cellMod c i.succ
    let sNext := d%cellMod f i.succ
    have qcell : nCell a c i.succ qNext := nativeCell a c _
    have scall : nCell d f i.succ sNext := nativeCell d f _
    have st := step i (qscan p n i) qNext (sscan p n i) sNext ((nltIff _ _).mpr hi) prev.1 qcell prev.2 scall
    have eqs : qNext=qscan p n i.succ ∧ sNext=sscan p n i.succ := by
      apply Classical.byContradiction;intro bad
      apply st;intro qeq seq
      have eq : qNext=qscan p n i.succ := (ndivIff _ _ _).mp qeq
      exact bad ⟨eq,seq.trans (congrArg (sscan p n i+·) eq)⟩
    exact ⟨eqs.1 ▸ qcell,eqs.2 ▸ scall⟩

theorem tableStep {p n b a c d f:Nat}
    (qtab:Peanlib.FinTableBase.Table a c (b+1) (qscan p n)) (stab:Peanlib.FinTableBase.Table d f (b+1) (sscan p n)) : Step a c d f p b := by
  intro i u v q r hi h1 h2 h3 h4
  have h := (nltIff _ _).mp hi
  have iLe : i<b+1 := Nat.lt_succ_of_lt h
  have jLe : i.succ<b+1 := Nat.succ_lt_succ h
  have eu := singleCell h1 (qtab i ((nltIff _ _).mpr iLe))
  have ev := singleCell h2 (qtab i.succ ((nltIff _ _).mpr jLe))
  have eq := singleCell h3 (stab i ((nltIff _ _).mpr iLe))
  have er := singleCell h4 (stab i.succ ((nltIff _ _).mpr jLe))
  intro no
  exact no ((ndivIff _ _ _).mpr (ev.trans (congrArg (·/p) eu.symm))) (er.trans (congrArg₂ Nat.add eq.symm ev.symm))

abbrev Raw := ∀ {p:Nat},Nat.Prime p→∀ {n b:Nat},Nat.log p n<b→emultiplicity p (Nat.factorial n)=((∑ i ∈ Ico 1 b,n/p^i : Nat):ENat)

theorem rawToCoded (h:Raw) : Coded := by
  intro p n b e z a c d f hp hb ff q0 s0 qb sb st
  have prime := (primeIff p).mpr hp
  have B := (nleIff _ _).mp hb
  have trace := traceValues q0 s0 st b (Nat.le_refl _)
  have qzero := singleCell trace.1 qb
  have val := h prime ((logBound prime B).mp qzero)
  rw [facVal prime,ENat.natCast_inj] at val
  exact ((ffIff hp).mp ff).trans (val.trans ((sumEnd p n b B qzero).symm.trans (singleCell trace.2 sb)))

theorem codedToRaw (h:Coded) : Raw := by
  classical
  intro p hp n b hlog
  have hb : 1≤b := Nat.lt_of_le_of_lt (Nat.zero_le _) hlog
  have qzero := (logBound hp hb).mpr hlog
  have hpPA := (primeIff p).mp hp
  rw [facVal hp,ENat.natCast_inj]
  apply Classical.byContradiction;intro bad
  apply Peanlib.FinTableBase.tableExists append (qscan p n) (b+1)
  intro a ha;apply ha;intro c qtab
  apply Peanlib.FinTableBase.tableExists append (sscan p n) (b+1)
  intro d hd;apply hd;intro f stab
  have q0 : nCell a c 0 n := qtab 0 ((nltIff _ _).mpr (Nat.succ_pos b))
  have s0 : nCell d f 0 0 := stab 0 ((nltIff _ _).mpr (Nat.succ_pos b))
  have qb : nCell a c b 0 := qzero ▸ qtab b ((nltIff _ _).mpr (Nat.lt_succ_self b))
  have sb : nCell d f b (sscan p n b) := stab b ((nltIff _ _).mpr (Nat.lt_succ_self b))
  have e := h p n b (_root_.padicValNat p (Nat.factorial n)) (sscan p n b) a c d f hpPA ((nleIff _ _).mpr hb) ((ffIff hpPA).mpr rfl) q0 s0 qb sb (tableStep qtab stab)
  exact bad (e.trans (sumEnd p n b hb qzero))

theorem semanticLegendre : Raw↔Coded := ⟨rawToCoded,codedToRaw⟩

abbrev RawDvd := ∀ {p n r b:Nat},Nat.Prime p→Nat.log p n<b→(p^r ∣ Nat.factorial n↔r≤∑ i ∈ Ico 1 b,n/p^i)

theorem rawDvdToCoded (h:RawDvd) : Coded := by
  apply rawToCoded
  intro p hp n b hb
  rw [facVal hp,ENat.natCast_inj]
  let e:=_root_.padicValNat p (Nat.factorial n)
  let s:=∑ i ∈ Ico 1 b,n/p^i
  have iff : ∀ r:Nat,r≤e↔r≤s := by
    intro r
    have dv := @pow_dvd_iff_le_emultiplicity Nat _ p (Nat.factorial n) r
    rw [facVal hp,ENat.natCast_le_natCast] at dv
    exact dv.symm.trans (h (r:=r) hp hb)
  exact Nat.le_antisymm ((iff e).mp (Nat.le_refl _)) ((iff s).mpr (Nat.le_refl _))
theorem codedToRawDvd (h:Coded) : RawDvd := by
  intro p n r b hp hb
  have v:=codedToRaw h hp hb
  rw [pow_dvd_iff_le_emultiplicity,v,ENat.natCast_le_natCast]
theorem semanticDvd : RawDvd↔Coded := ⟨rawDvdToCoded,codedToRawDvd⟩
end Peanlib.LegendreSemantic
#print axioms Peanlib.LegendreSemantic.semanticLegendre
#print axioms Peanlib.LegendreSemantic.semanticDvd
#print axioms Peanlib.LegendreSemantic.codedTarget