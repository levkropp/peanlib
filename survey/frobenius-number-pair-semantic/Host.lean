import Replay
import GraphBridge
import Mathlib.NumberTheory.FrobeniusNumber
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.FrobeniusSemantic
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev C (m n:Nat):Prop:=∀ d,nDvd d m→nDvd d n→d=1
abbrev Threshold (m n t:Nat):Prop:=t+m+n=m*n
abbrev Coin (m n k:Nat):Prop:=nEx fun a=>nEx fun b=>m*a+n*b=k
abbrev T0:=∀ m n,nle 2 m→nle 2 n→nEx (Threshold m n)
abbrev T1:=∀ m n t,C m n→nle 2 m→nle 2 n→Threshold m n t→(Coin m n t→False)
abbrev T2:=∀ m n t k,C m n→nle 2 m→nle 2 n→Threshold m n t→nle t.succ k→Coin m n k
abbrev Target:=nPair T0 (nPair T1 T2)
open Lean Elab Command in
run_cmd liftTermElabM do
 let env←getEnv
 let some (.thmInfo raw):=env.find? `Replay.exportedNegative | throwError "missing Frobenius PA export"
 let ty:=mkConst `Peanlib.FrobeniusSemantic.Target
 let .ok true:=Kernel.isDefEq env {} raw.type ty | throwError "full Frobenius PA target mismatch"
 addDecl (.thmDecl {name:=`Peanlib.FrobeniusSemantic.codedTarget,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
abbrev RawTarget:=∀{m n:Nat},Nat.Coprime m n→1<m→1<n→FrobeniusNumber (m*n-m-n) ({m,n}:Set Nat)
theorem pairIff {A B:Prop}:nPair A B↔A∧B:=by
 classical
 exact ⟨fun h=>⟨Classical.byContradiction (fun no=>h (fun a _=>no a)),Classical.byContradiction (fun no=>h (fun _ b=>no b))⟩,fun h no=>no h.1 h.2⟩
theorem exIff (P:Nat→Prop):nEx P↔∃ k,P k:=by
 classical
 exact ⟨fun h=>Classical.byContradiction (fun no=>h (fun k p=>no ⟨k,p⟩)),fun ⟨k,p⟩ no=>no k p⟩
theorem coinIff (m n k:Nat):Coin m n k↔k∈AddSubmonoid.closure ({m,n}:Set Nat) := by
  rw [AddSubmonoid.mem_closure_pair]
  constructor
  · intro h
    obtain ⟨a,ha⟩:=(exIff _).mp h
    obtain ⟨b,hb⟩:=(exIff _).mp ha
    exact ⟨a,b,by simpa [nsmul_eq_mul,Nat.mul_comm] using hb⟩
  · rintro ⟨a,b,h⟩ no
    apply no a
    intro no
    exact no b (by simpa [nsmul_eq_mul,Nat.mul_comm] using h)
theorem thresholdNative (m n:Nat)(hm:1<m)(hn:1<n):Threshold m n (m*n-m-n):=by
 have h:=Nat.add_le_mul hm hn
 unfold Threshold
 omega
theorem thresholdUnique {m n t:Nat}(h:Threshold m n t):t=m*n-m-n:=by
 unfold Threshold at h
 omega
theorem rawMeaning (m n t:Nat):FrobeniusNumber t ({m,n}:Set Nat)↔((Coin m n t→False) ∧ ∀k, t<k→Coin m n k):=by
 rw [frobeniusNumber_iff]
 constructor
 · intro h
   exact ⟨fun c=>h.1 ((coinIff _ _ _).mp c),fun k hk=>(coinIff _ _ _).mpr (h.2 k hk)⟩
 · intro h
   exact ⟨fun c=>h.1 ((coinIff _ _ _).mpr c),fun k hk=>(coinIff _ _ _).mp (h.2 k hk)⟩
-- Reverse direction actually uses the full original proposition to recover both
-- arithmetic optimality and representability above the threshold, not the independent proof.
theorem rawToCoded : RawTarget→Target := by
 intro raw
 apply pairIff.mpr
 constructor
 · exact (pairIff.mp codedTarget).1
 · apply pairIff.mpr
   constructor
   · intro m n t hc hm hn ht
     have h:=raw ((nCoprimeIff _ _).mp hc) ((nltIff 1 m).mp hm) ((nltIff 1 n).mp hn)
     rw [←thresholdUnique ht] at h
     exact (rawMeaning _ _ _).mp h |>.1
   · intro m n t k hc hm hn ht hk
     have h:=raw ((nCoprimeIff _ _).mp hc) ((nltIff 1 m).mp hm) ((nltIff 1 n).mp hn)
     rw [←thresholdUnique ht] at h
     exact ((rawMeaning _ _ _).mp h).2 k ((nltIff t k).mp hk)
theorem codedToRaw : Target→RawTarget := by
 intro h m n hc hm hn
 have h0:=(pairIff.mp h).1
 have hp:=(pairIff.mp (pairIff.mp h).2)
 obtain ⟨t,ht⟩:=(exIff _).mp (h0 m n ((nltIff _ _).mpr hm) ((nltIff _ _).mpr hn))
 rw [←thresholdUnique ht]
 apply (rawMeaning _ _ _).mpr
 refine ⟨hp.1 m n t ((nCoprimeIff _ _).mpr hc) ((nltIff _ _).mpr hm) ((nltIff _ _).mpr hn) ht,?_⟩
 intro k hk
 exact hp.2 m n t k ((nCoprimeIff _ _).mpr hc) ((nltIff _ _).mpr hm) ((nltIff _ _).mpr hn) ht ((nltIff _ _).mpr hk)
theorem semantic : RawTarget↔Target := ⟨rawToCoded,codedToRaw⟩
theorem sourceProof : RawTarget := codedToRaw codedTarget
#print axioms codedTarget
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
#print axioms sourceProof
end Peanlib.FrobeniusSemantic