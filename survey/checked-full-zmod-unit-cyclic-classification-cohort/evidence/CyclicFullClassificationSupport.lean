import CyclicOddClassificationSupport
import CyclicOddDoubleExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.CyclicFullClassificationSupport
open Peanlib.CyclicSupport Peanlib.CyclicFixedExact Peanlib.CyclicOddDoubleSupport Peanlib.CyclicFourMulSupport Peanlib.CyclicOddClassificationSupport Peanlib.ZModInt Peanlib.ZModBridge Peanlib.Compare Peanlib.ENatPow Peanlib.SignedBits Peanlib.LucasSupport
abbrev EOr (P Q:Prop) := (P→False)→Q
abbrev OPair (n p k q:Nat) : Prop := nPair (NPr p) (nPair (OddG p) (nPair (nle 1 k) (nPair (PowG p k q) (EOr (n=q) (n=2*q)))))
abbrev RepAny (n:Nat) : Prop := NEx fun p=>NEx fun k=>NEx fun q=>OPair n p k q
abbrev BoundAny (n:Nat) : Prop := NEx fun p=>NEx fun k=>NEx fun q=>nPair (nle p n) (nPair (nle k n) (OPair n p k q))
abbrev ClassG (n:Nat) (R:Prop) : Prop := EOr (n=0) (EOr (n=1) (EOr (n=2) (EOr (n=4) R)))
abbrev Cert : Prop := ∀ n:Nat,nPair (nPair (FullGraph n→ClassG n (RepAny n)) (ClassG n (RepAny n)→FullGraph n)) (FullGraph n→ClassG n (BoundAny n))
def repCheckFull (n p k:Nat) : Prop := znatPrime p ∧ cleanOdd p ∧ 1≤k ∧ (n=Nat.pow p k ∨ n=2*Nat.pow p k)
def decRepCheckFull (n p k:Nat) : Decidable (repCheckFull n p k) := by
  unfold repCheckFull
  letI := primeDecMap p
  letI := decOdd p
  exact inferInstance
def repAtFull (n p:Nat) : Prop := ∃ k:Nat,k<n.succ∧repCheckFull n p k
def decRepAtFull (n p:Nat) : Decidable (repAtFull n p) := boundedExDec (repCheckFull n p) (decRepCheckFull n p) n.succ
theorem boundActualFull (n:Nat) (H:BoundAny n) : ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ 1≤k ∧ (n=Nat.pow p k ∨ n=2*Nat.pow p k) := by
  cases boundedExDec (repAtFull n) (decRepAtFull n) n.succ with
  | isTrue yes =>
    obtain ⟨p,_,k,_,hp,ho,hk,he⟩:=yes
    exact ⟨p,k,hp,ho,hk,he⟩
  | isFalse no =>
    exfalso
    apply H
    intro p hp
    apply hp
    intro k hk
    apply hk
    intro q hq
    apply hq
    intro bp rest
    apply rest
    intro bk op
    apply op
    intro pr rest
    apply rest
    intro odd rest
    apply rest
    intro kp rest
    apply rest
    intro pow rel
    have he : q=Nat.pow p k := (powGraph _ _ _).mp pow
    have hr : n=Nat.pow p k ∨ n=2*Nat.pow p k := by
      cases Nat.decEq n q with
      | isTrue yes => exact Or.inl (yes.trans he)
      | isFalse no => exact Or.inr ((rel no).trans (congrArg (fun t=>2*t) he))
    exact no ⟨p,Nat.lt_succ_of_le ((nleIff _ _).mp bp),k,Nat.lt_succ_of_le ((nleIff _ _).mp bk),prFromGraph p pr,oddFromGraph p odd,(nleIff _ _).mp kp,hr⟩
theorem cleanAddMul (a b c:Nat) : (a+b)*c=a*c+b*c := by
  calc
    _ = c*(a+b) := Nat.mul_comm _ _
    _ = c*a+c*b := Nat.mul_add _ _ _
    _ = a*c+c*b := congrArg (fun z=>z+c*b) (Nat.mul_comm c a)
    _ = a*c+b*c := congrArg (fun z=>a*c+z) (Nat.mul_comm c b)
theorem cleanOddMul {a b:Nat} (ha:cleanOdd a) (hb:cleanOdd b) : cleanOdd (a*b) := by
  obtain ⟨x,rfl⟩:=ha
  obtain ⟨y,rfl⟩:=hb
  refine ⟨2*x*y+y+x,?_⟩
  have h : (2*x)*(2*y)=2*(2*x*y) := by
    calc
      _ = 2*(x*(2*y)) := Peanlib.Compare.mulAssoc _ _ _
      _ = 2*((x*2)*y) := congrArg (fun z=>2*z) (Peanlib.Compare.mulAssoc x 2 y).symm
      _ = 2*((2*x)*y) := congrArg (fun z=>2*(z*y)) (Nat.mul_comm x 2)
  calc
    (2*x+1)*(2*y+1) = (2*x+1)*(2*y)+(2*x+1)*1 := Nat.mul_add _ _ _
    _ = ((2*x)*(2*y)+1*(2*y))+(2*x+1)*1 := congrArg (fun z=>z+(2*x+1)*1) (cleanAddMul _ _ _)
    _ = ((2*x)*(2*y)+2*y)+(2*x+1)*1 := congrArg (fun z=>((2*x)*(2*y)+z)+(2*x+1)*1) (Nat.one_mul _)
    _ = ((2*x)*(2*y)+2*y)+(2*x+1) := congrArg (fun z=>((2*x)*(2*y)+2*y)+z) (Nat.mul_one _)
    _ = (2*(2*x*y)+2*y)+(2*x+1) := congrArg (fun z=>(z+2*y)+(2*x+1)) h
    _ = ((2*(2*x*y)+2*y)+2*x)+1 := (Nat.add_assoc _ _ _).symm
    _ = (2*(2*x*y+y)+2*x)+1 := congrArg (fun z=>(z+2*x)+1) (Nat.mul_add 2 (2*x*y) y).symm
    _ = 2*(2*x*y+y+x)+1 := congrArg (fun z=>z+1) (Nat.mul_add 2 (2*x*y+y) x).symm
theorem cleanOddPow (p k:Nat) (hp:cleanOdd p) : cleanOdd (Nat.pow p k) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => change cleanOdd (Nat.pow p n*p); exact cleanOddMul ih hp
theorem oddNotTwo {p:Nat} (hp:cleanOdd p) : p≠2 := by
  intro hp2
  obtain ⟨a,he⟩:=hp
  cases a with
  | zero =>
    have e : (2:Nat)=1 := hp2.symm.trans he
    exact Nat.noConfusion (Nat.succ.inj e)
  | succ a =>
    have hge : 3≤2*Nat.succ a+1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le a)))
    exact Nat.not_succ_le_self 2 (Eq.mp (congrArg (fun t:Nat=>3≤t) (hp2.symm.trans he).symm) hge)
theorem boundFromCyc (F:Cert) (n:Nat) (h:cleanCyclic n) (h0:n≠0) (h1:n≠1) (h2:n≠2) (h4:n≠4) : BoundAny n := by
  have hg : FullGraph n := by
    intro _
    intro no
    apply no h0
    cases n with
    | zero => exact False.elim (h0 rfl)
    | succ m => exact cyclicGraph m h
  intro no
  exact F n (fun _ b=>b hg h0 h1 h2 h4 no)
theorem fullIff (F:Cert) (n:Nat) : cleanCyclic n ↔ n=0 ∨ n=1 ∨ n=2 ∨ n=4 ∨ ∃ p k:Nat,znatPrime p ∧ cleanOdd p ∧ 1≤k ∧ (n=Nat.pow p k ∨ n=2*Nat.pow p k) := by
  constructor
  · intro h
    cases Nat.decEq n 0 with
    | isTrue he => exact Or.inl he
    | isFalse h0 =>
      cases Nat.decEq n 1 with
      | isTrue he => exact Or.inr (Or.inl he)
      | isFalse h1 =>
        cases Nat.decEq n 2 with
        | isTrue he => exact Or.inr (Or.inr (Or.inl he))
        | isFalse h2 =>
          cases Nat.decEq n 4 with
          | isTrue he => exact Or.inr (Or.inr (Or.inr (Or.inl he)))
          | isFalse h4 => exact Or.inr (Or.inr (Or.inr (Or.inr (boundActualFull n (boundFromCyc F n h h0 h1 h2 h4)))))
  · rintro (h|h|h|h|⟨p,k,hp,ho,_,he⟩)
    · cases h; exact Peanlib.CyclicZeroExact.exact
    · cases h; exact Peanlib.CyclicFixedExact.cyclicOne
    · cases h; exact Peanlib.CyclicFixedExact.cyclicTwo
    · cases h; exact Peanlib.CyclicFixedExact.cyclicFour
    · have hc : cleanCyclic (Nat.pow p k) := Peanlib.PrimePowerCyclicExact.oddPowerExact p hp (oddNotTwo ho) k
      cases he with
      | inl e => exact Eq.mp (congrArg cleanCyclic e.symm) hc
      | inr e =>
        have hd : cleanCyclic (2*Nat.pow p k) := (Peanlib.CyclicOddDoubleExact.exactSource (Nat.pow p k) (cleanOddPow p k ho)).mpr hc
        exact Eq.mp (congrArg cleanCyclic e.symm) hd
end Peanlib.CyclicFullClassificationSupport
#print axioms Peanlib.CyclicFullClassificationSupport.boundActualFull
#print axioms Peanlib.CyclicFullClassificationSupport.cleanOddMul
#print axioms Peanlib.CyclicFullClassificationSupport.cleanOddPow
#print axioms Peanlib.CyclicFullClassificationSupport.fullIff
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let raw ← getConstInfo `ZMod.isCyclic_units_iff
  let t ← getConstInfo `Peanlib.CyclicFullClassificationSupport.fullIff
  let .forallE _ _ body _ := t.type | throwError "certificate binder absent"
  let .ok true := Kernel.isDefEq env {} raw.type body | throwError "actual complete source type mismatch"
  logInfo "actual full all-modulus cyclicity classification kernel-defeq"
