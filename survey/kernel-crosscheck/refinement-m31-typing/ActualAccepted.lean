import ActualProbe
open Lean4Lean CompactDependent NativeTyping SourceTrace DeclarationGate ActualProbe
namespace ActualAccepted
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

def wfCheck (u:Nat) : VExpr → Bool
  | .bvar _ => true
  | .sort l => decide (l.WF u)
  | .const _ ls => RestrictedDependent.levelsWF u ls
  | .app x y | .lam x y | .forallE x y => wfCheck u x && wfCheck u y

theorem wfCheck_sound (u:Nat) (v:VExpr) (h:wfCheck u v=true) : v.LevelWF u := by
  induction v <;> simp_all [wfCheck,VExpr.LevelWF,RestrictedDependent.levelsWF,List.all_eq_true]

def finishRead (b:ProbeObs) (w:ClosureMachine.Checked b.cl) : Option (SourceRead b.o) :=
  if h : b.o.values w.key.ctx w.out=some (erase w.view) ∧ w.key.env=0 ∧ w.orig=[] ∧ ClosureTrim.need w.term=[] ∧ w.levels=VLevel.params b.o.U ∧ wfCheck b.o.U (erase w.term)=true then
    some (fromClosure b.o b.cl w h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (wfCheck_sound _ _ h.2.2.2.2.2))
  else none

def nativeDecl : NativeDecl := ⟨`M31Probe.dependent,0,47,52,9,15,7,23,17,26,some 29,.imax (.succ .zero) (.imax .zero .zero)⟩

structure Result where
  o : Obs
  accepted : Accepted o `M31Probe.dependent
  envExact : o.env=ProbeAuthority.env
  uExact : o.U=0
  frameCount : Nat
  auxCount : Nat

def runAccepted : Option Result := do
  let b ← actualObs
  let aux ← AuxReplay.buildAux b.o auxSpecs
  let r ← AuxReplay.replay b.o b.ordered aux #[] plans
  let hw ← ClosureMachine.checkClosure b.cl ⟨47,0,0,0⟩ 9
  let vw ← ClosureMachine.checkClosure b.cl ⟨52,0,0,0⟩ 15
  let h ← finishRead b hw
  let v ← finishRead b vw
  let a ← AuxReplay.checkReplayed b.o `M31Probe.dependent nativeDecl aux plans r h v
  return ⟨b.o,a,b.envExact,b.universeExact,r.frames.length,aux.size⟩

def expectedProbe : RExpr := .pi (.sort .zero) (.pi (.bvar 0) (.app (.app (.app (.const `Eq [.zero]) (.bvar 1)) (.bvar 0)) (.bvar 0)))
def valueProbe : RExpr := .lam (.sort .zero) (.lam (.bvar 0) (.app (.app (.const `Eq.refl [.zero]) (.bvar 1)) (.bvar 0)))
def exactData := runAccepted.map fun r => (r.accepted.expected.source,r.accepted.value.source,r.auxCount,r.frameCount)
#eval runAccepted.map fun r=> (r.auxCount,r.frameCount,r.accepted.expected.exprId,r.accepted.value.exprId)
theorem exactDataCorrect : exactData=some (expectedProbe,valueProbe,7,23) := by decide +kernel

theorem actual_theorem_sound : ProbeAuthority.env.HasType 0 [] (erase expectedProbe) (.sort .zero) ∧ ProbeAuthority.env.HasType 0 [] (erase valueProbe) (erase expectedProbe) := by
  have h:=exactDataCorrect
  unfold exactData at h
  cases hr:runAccepted with
  | none=>simp [hr] at h
  | some r =>
    simp [hr] at h
    obtain ⟨ht,hv,_,_⟩ := h
    rw [←r.envExact, ←r.uExact, ←ht, ←hv]
    exact ⟨r.accepted.header,r.accepted.proof⟩

#print axioms wfCheck_sound
#print axioms finishRead
#print axioms exactDataCorrect
#print axioms actual_theorem_sound
end ActualAccepted