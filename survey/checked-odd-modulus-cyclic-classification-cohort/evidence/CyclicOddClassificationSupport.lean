import CyclicFourMulSupport
import PrimitiveRootSupport
import PrimePowerCyclicExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicOddClassificationSupport
open Peanlib.CyclicSupport Peanlib.CyclicFixedExact Peanlib.CyclicOddDoubleSupport Peanlib.CyclicFourMulSupport Peanlib.PrimitiveRootSupport Peanlib.LucasSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.Compare Peanlib.ENatPow Peanlib.SignedBits
abbrev RepG (n:Nat) : Prop := Peanlib.CyclicFixedExact.NEx fun p=>Peanlib.CyclicFixedExact.NEx fun k=>nPair (NPr p) (nPair (OddG p) (PowG p k n))
abbrev BoundG (n:Nat) : Prop := Peanlib.CyclicFixedExact.NEx fun p=>Peanlib.CyclicFixedExact.NEx fun k=>nPair (nle p n) (nPair (nle k n) (nPair (NPr p) (nPair (OddG p) (PowG p k n))))
abbrev RepB (n:Nat) : Prop := (n=1→False)→BoundG n
abbrev FullOdd (n:Nat) : Prop := nPair (nPair (CycG n→RepG n) (RepG n→CycG n)) (CycG n→RepB n)
abbrev Cert : Prop := ∀ n:Nat,OddG n→FullOdd n
def decOdd (p:Nat) : Decidable (cleanOdd p) :=
  match boundedExDec (fun a:Nat=>p=2*a+1) (fun _=>inferInstance) p.succ with
  | isTrue h => isTrue (let ⟨a,_,e⟩:=h;⟨a,e⟩)
  | isFalse bad => isFalse (fun ⟨a,e⟩=>
      let h : a≤2*a := Eq.mp (congrArg (fun t:Nat=>t≤2*a) (Nat.one_mul a)) (Nat.mul_le_mul_right a (Nat.le_succ 1))
      let H : a≤p := Eq.mp (congrArg (fun t:Nat=>a≤t) e.symm) (Nat.le_trans h (Nat.le_add_right _ _))
      bad ⟨a,Nat.lt_succ_of_le H,e⟩)
theorem oddFromGraph (p:Nat) (h:OddG p) : cleanOdd p := by
  cases decOdd p with
  | isTrue yes => exact yes
  | isFalse no => exact False.elim (h (fun a e=>no ⟨a,e⟩))
def repCheck (n p k:Nat) : Prop := znatPrime p ∧ cleanOdd p ∧ n=Nat.pow p k
def decRepCheck (n p k:Nat) : Decidable (repCheck n p k) := by
  unfold repCheck
  letI := primeDecMap p
  letI := decOdd p
  exact inferInstance
def repAt (n p:Nat) : Prop := ∃ k:Nat,k<n.succ∧repCheck n p k
def decRepAt (n p:Nat) : Decidable (repAt n p) := boundedExDec (repCheck n p) (decRepCheck n p) n.succ
theorem boundActual (n:Nat) (H:BoundG n) : ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ n=Nat.pow p k := by
  cases boundedExDec (repAt n) (decRepAt n) n.succ with
  | isTrue yes =>
    obtain ⟨p,_,k,_,hp,ho,he⟩:=yes
    exact ⟨p,k,hp,ho,he⟩
  | isFalse no =>
    exfalso
    apply H
    intro p hp
    apply hp
    intro k hk
    apply hk
    intro bp rest
    apply rest
    intro bk rest
    apply rest
    intro pr rest
    apply rest
    intro odd pow
    exact no ⟨p,Nat.lt_succ_of_le ((nleIff _ _).mp bp),k,Nat.lt_succ_of_le ((nleIff _ _).mp bk),prFromGraph p pr,oddFromGraph p odd,(powGraph _ _ _).mp pow⟩
theorem boundForGraph (F:Cert) (n:Nat) (hn:cleanOdd n) (h:cleanCyclic n) (h1:n≠1) : BoundG n := by
  cases n with
  | zero =>
    obtain ⟨a,e⟩:=hn
    exact False.elim (Nat.noConfusion e)
  | succ m =>
    intro no
    exact F m.succ (oddToG _ hn) (fun _ hb=>hb (cyclicGraph m h) h1 no)
theorem oddIff (F:Cert) {n:Nat} (hn:cleanOdd n) : cleanCyclic n ↔ ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ n=Nat.pow p k := by
  constructor
  · intro h
    cases Nat.decEq n 1 with
    | isTrue he =>
      have pr3 : znatPrime 3 := by
        letI := primeDecMap 3
        decide
      exact ⟨3,0,pr3,⟨1,rfl⟩,he⟩
    | isFalse h1 => exact boundActual n (boundForGraph F n hn h h1)
  · rintro ⟨p,k,hp,hop,e⟩
    have hp2 : p≠2 := by
      intro hp2
      obtain ⟨a,he⟩ := hop
      cases a with
      | zero =>
        have e : (2:Nat)=1 := hp2.symm.trans he
        exact Nat.noConfusion (Nat.succ.inj e)
      | succ a =>
        have hge : 3≤2*Nat.succ a+1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le a)))
        exact Nat.not_succ_le_self 2 (Eq.mp (congrArg (fun t:Nat=>3≤t) (hp2.symm.trans he).symm) hge)
    exact Eq.mp (congrArg cleanCyclic e.symm) (Peanlib.PrimePowerCyclicExact.oddPowerExact p hp hp2 k)
end Peanlib.CyclicOddClassificationSupport
#print axioms Peanlib.CyclicOddClassificationSupport.decOdd
#print axioms Peanlib.CyclicOddClassificationSupport.oddFromGraph
#print axioms Peanlib.CyclicOddClassificationSupport.decRepCheck
#print axioms Peanlib.CyclicOddClassificationSupport.decRepAt
#print axioms Peanlib.CyclicOddClassificationSupport.boundActual
#print axioms Peanlib.CyclicOddClassificationSupport.oddIff
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let s ← getConstInfo `ZMod.isCyclic_units_iff_of_odd
  let t ← getConstInfo `Peanlib.CyclicOddClassificationSupport.oddIff
  let .forallE _ _ body _ := t.type | throwError "certificate binder absent"
  let .ok true := Kernel.isDefEq env {} s.type body | throwError "actual full source mismatch"
  logInfo "actual whole odd-modulus cyclicity classification type kernel-defeq"
