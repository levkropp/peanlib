import Replay
import FactorView
import ZModExtBridge
import Mathlib.NumberTheory.Wilson
namespace Peanlib.WilsonConverse
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev FactPA (n z:Nat) := NEx fun r=>NEx fun b=>NPair (Cell r b 0 1) (NPair (∀ i x, NLt i n→Cell r b i x→Cell r b (i+1) ((i+1)*x)) (Cell r b n z))
theorem factWitness (app:AppendLaw) (n:Nat) : FactPA n (Nat.factorial n) := by
  intro no; apply tableExists app Nat.factorial (n+1)
  intro r ax; apply ax; intro b tf
  apply no r; intro nb; apply nb b
  intro first; apply first (firstCell tf)
  intro rest; apply rest
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    rw [ex]
    exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
private theorem smallMod {n i:Nat} (hp:0<n) (hi:i<n) : i%n=i := by
  have E:= (Peanlib.Compare.splitNat hp i).trans (show i=n*0+i by rw [Nat.mul_zero,Nat.zero_add])
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt i hp) hi E).2
private theorem castDvd (n f:Nat) (h:zcast n f=zneg n (zone n)) (h1:n≠1) : n∣f+1 := by
  cases n with
  | zero => exact False.elim (Int.noConfusion h)
  | succ n => cases n with
    | zero => exact False.elim (h1 rfl)
    | succ n =>
      let p:=n.succ.succ
      have pp:0<p:=Nat.succ_pos _
      have oneLt:1<p:=Nat.succ_lt_succ (Nat.succ_pos _)
      have r1:1%p=1:=smallMod pp oneLt
      have rn:n.succ%p=n.succ:=smallMod pp (Nat.lt_succ_self _)
      have ef:f%p=(p-(1%p))%p:=congrArg Fin.val h
      rw [r1] at ef
      have ef':f%p=n.succ:=ef.trans rn
      refine ⟨f/p+1,?_⟩
      symm
      calc
        p*(f/p+1)=p*(f/p)+p:=Nat.mul_succ _ _
        _=(p*(f/p)+n.succ)+1:=(Nat.add_assoc (p*(f/p)) n.succ 1).symm
        _=(p*(f/p)+f%p)+1:=congrArg (fun r=>p*(f/p)+r+1) ef'.symm
        _=f+1:=congrArg (fun r=>r+1) (Peanlib.Compare.splitNat pp f)
theorem exact_converse {n:Nat} (h:zcast n (Nat.factorial (n-1))=zneg n (zone n)) (h1:n≠1) : factorPrime n := by
  apply primePAValue n
  intro deny
  apply Replay.exportedNegative
  intro app rest; apply rest; intro nonzero conv
  exact (conv n (n-1) (Nat.factorial (n-1)) h1 ((nsubIff _ _ _).mpr rfl) (factWitness app _) (dvdGraphPA (castDvd _ _ h h1))) deny
end Peanlib.WilsonConverse
#print axioms Peanlib.WilsonConverse.exact_converse
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.prime_of_fac_equiv_neg_one
  let proof := `Peanlib.WilsonConverse.exact_converse
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original type mismatch: {raw.type} vs {clean.type}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut deps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless deps.contains ax do deps:=deps.push ax
  logInfo m!"EXACT_OK {source} {proof} RAW_DEPS {deps}"
