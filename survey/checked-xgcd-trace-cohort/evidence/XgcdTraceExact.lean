import Replay
import XgcdTraceHost
namespace Peanlib.XgcdTraceExact
open Peanlib.XgcdTrace Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem outputInit (r:Nat) (s t:Int) (b:Nat) (u v:Int) : out (initial r s t b u v)=(b,u,v) := by
  change (b,diff (encode u).1 (encode u).2,diff (encode v).1 (encode v).2)=(b,u,v)
  rw [decodeEncode u,decodeEncode v]

theorem nextInitialAgree (r:Nat) (s t:Int) (b:Nat) (u v:Int) :
    out (runState (next (initial r s t b u v))) =
    Nat.xgcdAux (b%r) (u-(b/r:Nat)*s) (v-(b/r:Nat)*t) r s t := by
  let a:=initial r s t b u v
  have H:=runAgree (next a)
  change out (runState (next a)) = Nat.xgcdAux (a.b%a.r)
    (diff (a.up+(a.b/a.r)*a.sn) (a.un+(a.b/a.r)*a.sp))
    (diff (a.vp+(a.b/a.r)*a.tn) (a.vn+(a.b/a.r)*a.tp)) a.r (diff a.sp a.sn) (diff a.tp a.tn) at H
  rw [updateCorrect (a.b/a.r) a.sp a.sn a.up a.un,updateCorrect (a.b/a.r) a.tp a.tn a.vp a.vn] at H
  dsimp [a,initial] at H
  rw [decodeEncode u,decodeEncode s,decodeEncode v,decodeEncode t] at H
  exact H

theorem zeroFromLaws (I:StateInjLaw) (T:TerminalBuildLaw) (S:StepBuildLaw) (B:TraceBaseLaw)
    (Z:TerminalTraceLaw) (E:TraceExtendLaw) (s t:Int) (b:Nat) (u v:Int) : Nat.xgcdAux 0 s t b u v=(b,u,v) := by
  let a:=initial 0 s t b u v
  have term:TerminalPA (code a):=T a.sp a.sn a.tp a.tn a.b a.up a.un a.vp a.vn
  have trace:=traceRun T B S E a
  have hcode:=Z (code a) (code (runState a)) term trace
  have hout:=outputEq I a (runState a) hcode
  exact (initialAgree 0 s t b u v).symm.trans (hout.symm.trans (outputInit 0 s t b u v))

theorem recFromLaws (I:StateInjLaw) (T:TerminalBuildLaw) (S:StepBuildLaw) (B:TraceBaseLaw)
    (E:TraceExtendLaw) (F:TraceForwardLaw) (U:TraceFunctionLaw)
    (r:Nat) (s t:Int) (b:Nat) (u v:Int) (h:0<r) : Nat.xgcdAux r s t b u v=Nat.xgcdAux (b%r) (u-(b/r:Nat)*s) (v-(b/r:Nat)*t) r s t := by
  let a:=initial r s t b u v
  let d:=next a
  have ha:0<a.r:=h
  have step:=actualStep S a ha
  have ta:=traceRun T B S E a
  have td:=traceRun T B S E d
  have sameTrace:=F (code a) (code d) (code (runState a)) step ta
  have hcode:=U (code d) (code (runState a)) (code (runState d)) sameTrace td
  have hout:=outputEq I (runState a) (runState d) hcode
  exact (initialAgree r s t b u v).symm.trans (hout.trans (nextInitialAgree r s t b u v))

theorem zeroCF (C:TraceBundle) (s t:Int) (b:Nat) (u v:Int) : Nat.xgcdAux 0 s t b u v=(b,u,v) := by
  apply Decidable.byContradiction
  intro deny
  apply C
  intro app rest;apply rest
  intro I rest;apply rest
  intro T rest;apply rest
  intro S rest;apply rest
  intro B rest;apply rest
  intro Z rest;apply rest
  intro E rest;apply rest
  intro F U
  exact deny (zeroFromLaws I T S B Z E s t b u v)

theorem recCF (C:TraceBundle) (r:Nat) (s t:Int) (b:Nat) (u v:Int) (h:0<r) : Nat.xgcdAux r s t b u v=Nat.xgcdAux (b%r) (u-(b/r:Nat)*s) (v-(b/r:Nat)*t) r s t := by
  apply Decidable.byContradiction
  intro deny
  apply C
  intro app rest;apply rest
  intro I rest;apply rest
  intro T rest;apply rest
  intro S rest;apply rest
  intro B rest;apply rest
  intro Z rest;apply rest
  intro E rest;apply rest
  intro F U
  exact deny (recFromLaws I T S B E F U r s t b u v h)

theorem rightCF (C:TraceBundle) (s:Nat) (h:s≠0) : Nat.xgcdAux s 1 0 0 0 1=(s,1,0) := by
  have pos:=Nat.pos_of_ne_zero h
  have E:=recCF C s 1 0 0 0 1 pos
  have qr:=Peanlib.Compare.splitUnique (Nat.mod_lt 0 pos) pos ((Peanlib.Compare.splitNat pos 0).trans (show 0=s*0+0 by rw [Nat.mul_zero,Nat.add_zero]))
  rw [qr.1,qr.2] at E
  change Nat.xgcdAux s 1 0 0 0 1=Nat.xgcdAux 0 0 1 s 1 0 at E
  exact E.trans (zeroCF C 0 1 s 1 0)

theorem exact_zero {s t:Int} {b:Nat} {u v:Int} : Nat.xgcdAux 0 s t b u v=(b,u,v) :=
  zeroCF Replay.exportedNegative s t b u v

theorem exact_rec {r:Nat} {s t:Int} {b:Nat} {u v:Int} (h:0<r) : Nat.xgcdAux r s t b u v=Nat.xgcdAux (b%r) (u-(b/r:Nat)*s) (v-(b/r:Nat)*t) r s t :=
  recCF Replay.exportedNegative r s t b u v h

theorem exact_gcdA_zero_left {s:Nat} : Nat.gcdA 0 s=0 := by
  change (Nat.xgcdAux 0 1 0 s 0 1).2.1=0
  exact congrArg (fun t:Nat×Int×Int=>t.2.1) (zeroCF Replay.exportedNegative 1 0 s 0 1)

theorem exact_gcdB_zero_left {s:Nat} : Nat.gcdB 0 s=1 := by
  change (Nat.xgcdAux 0 1 0 s 0 1).2.2=1
  exact congrArg (fun t:Nat×Int×Int=>t.2.2) (zeroCF Replay.exportedNegative 1 0 s 0 1)

theorem exact_gcdA_zero_right {s:Nat} (h:s≠0) : Nat.gcdA s 0=1 := by
  change (Nat.xgcdAux s 1 0 0 0 1).2.1=1
  exact congrArg (fun t:Nat×Int×Int=>t.2.1) (rightCF Replay.exportedNegative s h)

theorem exact_gcdB_zero_right {s:Nat} (h:s≠0) : Nat.gcdB s 0=0 := by
  change (Nat.xgcdAux s 1 0 0 0 1).2.2=0
  exact congrArg (fun t:Nat×Int×Int=>t.2.2) (rightCF Replay.exportedNegative s h)
end Peanlib.XgcdTraceExact
#print axioms Peanlib.XgcdTraceExact.outputInit
#print axioms Peanlib.XgcdTraceExact.nextInitialAgree
#print axioms Peanlib.XgcdTraceExact.zeroFromLaws
#print axioms Peanlib.XgcdTraceExact.recFromLaws
#print axioms Peanlib.XgcdTraceExact.zeroCF
#print axioms Peanlib.XgcdTraceExact.recCF
#print axioms Peanlib.XgcdTraceExact.rightCF
#print axioms Peanlib.XgcdTraceExact.exact_zero
#print axioms Peanlib.XgcdTraceExact.exact_rec
#print axioms Peanlib.XgcdTraceExact.exact_gcdA_zero_left
#print axioms Peanlib.XgcdTraceExact.exact_gcdB_zero_left
#print axioms Peanlib.XgcdTraceExact.exact_gcdA_zero_right
#print axioms Peanlib.XgcdTraceExact.exact_gcdB_zero_right
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`Nat.xgcd_zero_left,`Peanlib.XgcdTraceExact.exact_zero),(`Nat.xgcdAux_rec,`Peanlib.XgcdTraceExact.exact_rec),(`Nat.gcdA_zero_left,`Peanlib.XgcdTraceExact.exact_gcdA_zero_left),(`Nat.gcdB_zero_left,`Peanlib.XgcdTraceExact.exact_gcdB_zero_left),(`Nat.gcdA_zero_right,`Peanlib.XgcdTraceExact.exact_gcdA_zero_right),(`Nat.gcdB_zero_right,`Peanlib.XgcdTraceExact.exact_gcdB_zero_right)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "raw type mismatch {source}"
    unless (←collectAxioms proof).isEmpty do throwError "saved theorem axioms {proof}"
    let mut deps : Array Name := #[]
    for c in raw.type.getUsedConstants do
      for a in ←collectAxioms c do
        unless deps.contains a do deps:=deps.push a
    logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
