import SumTwoSquaresDecompFormal
import SumTwoSquaresRootView
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.SumTwoSquaresDecompExact
open Peanlib.Compare Peanlib.QuadraticHost Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.SumTwoSquaresRootView Peanlib.ScopeListSum
def SumRep (n : Nat) := ∃ x y : Nat, n=x*x+y*y
theorem selfLeSq (x : Nat) : x≤x*x := by
  cases x with
  | zero => exact Nat.le_refl _
  | succ x => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem repStable (n : Nat) : (¬¬SumRep n) → SumRep n := by
  intro h
  let inner (x:Nat) := ∃ y, y≤n ∧ n=x*x+y*y
  let outer (x:Nat) := inner x
  let dd : Decidable (∃ x, x≤n ∧ outer x) := boundedDec outer (fun x=>boundedDec (fun y=>n=x*x+y*y) (fun _=>inferInstance) n) n
  have e : ∃ x, x≤n ∧ outer x := by
    apply @Decidable.byContradiction _ dd
    intro no
    apply h
    intro e
    obtain ⟨x,y,r⟩:=e
    have hx : x≤n:=r.symm ▸ Nat.le_trans (selfLeSq x) (Nat.le_add_right (x*x) (y*y))
    have hy : y≤n:=r.symm ▸ Nat.le_trans (selfLeSq y) (Nat.le_add_left (y*y) (x*x))
    exact no ⟨x,hx,y,hy,r⟩
  obtain ⟨x,_,y,_,hr⟩:=e
  exact ⟨x,y,hr⟩
theorem sqEq (x : Nat) : Nat.pow x 2=x*x :=
  congrArg (fun m : Nat=>m*x) (Nat.one_mul x)
theorem powSumEq (x y : Nat) : Nat.pow x 2+Nat.pow y 2=x*x+y*y :=
  (congrArg (fun m=>m+Nat.pow y 2) (sqEq x)).trans (congrArg (fun m=>x*x+m) (sqEq y))
def Decomp (n:Nat) := ∃ a b:Nat,n=a*a*b ∧ cleanSquare b (zneg b (zone b))
abbrev SumPA (n:Nat) := NEx fun x => NEx fun y=>n=x*x+y*y
abbrev DecompPA (n:Nat) := NEx fun a=>NEx fun b=>NPair (n=a*a*b) (RootPA b)
def rootDecision (n:Nat) : Decidable (cleanSquare n (zneg n (zone n))) := by
  cases n with
  | zero => exact .isFalse negativeOneNoSquare0
  | succ n =>
    let p:=n.succ
    let a:=zneg p (zone p)
    let pred (b:Nat) : Prop := a=zmul p (zcast p b) (zcast p b)
    let dec : Decidable (∃ b,b≤p ∧ pred b) := boundedDec pred (fun _=>inferInstance) p
    exact match dec with
    | .isTrue h => .isTrue (let ⟨b,_,e⟩:=h;⟨zcast p b,e⟩)
    | .isFalse h => .isFalse (fun hs=>by
        obtain ⟨r,e⟩:=hs
        have real := viaVal p (Nat.succ_pos n) r
        exact h ⟨r.val,Nat.le_of_lt (posVal r (Nat.succ_pos n)),e.trans ((congrArg (fun z=>zmul p z r) real.symm).trans (congrArg (zmul p (zcast p r.val)) real.symm))⟩)
theorem decompBounds {n a b:Nat} (hn:0<n) (h:n=a*a*b) : a≤n ∧ b≤n := by
  have nz : n≠0 := fun e=>Nat.not_lt_zero _ (e ▸ hn)
  have ha : a≠0 := fun e=>nz (h.trans ((congrArg (fun m:Nat=>m*m*b) e).trans (Nat.zero_mul b)))
  have hb : b≠0 := fun e=>nz (h.trans (congrArg (fun m:Nat=>a*a*m) e))
  have pa := Nat.pos_of_ne_zero ha
  have pb := Nat.pos_of_ne_zero hb
  exact ⟨h.symm ▸ Nat.le_trans (selfLeSq a) (Nat.le_mul_of_pos_right _ pb),
    h.symm ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos pa pa)⟩
theorem decompStable (n:Nat) : (¬¬Decomp n)→Decomp n := by
  intro H
  cases n with
  | zero => exact ⟨0,1,rfl,⟨⟨0,Nat.zero_lt_succ 0⟩,rfl⟩⟩
  | succ n =>
    let p:=n.succ
    let body (a b:Nat) := p=a*a*b ∧ cleanSquare b (zneg b (zone b))
    let bodyDec (a b:Nat) : Decidable (body a b) := @instDecidableAnd _ _ (Nat.decEq _ _) (rootDecision b)
    let dd : Decidable (∃ a,a≤p ∧ ∃ b,b≤p ∧ body a b) :=
      boundedDec (fun a=>∃ b,b≤p ∧ body a b) (fun a=>boundedDec (body a) (bodyDec a) p) p
    have h : ∃ a,a≤p ∧ ∃ b,b≤p ∧ body a b := by
      apply @Decidable.byContradiction _ dd
      intro no
      apply H
      intro e
      obtain ⟨a,b,eq,rt⟩:=e
      have bounds:=decompBounds (Nat.succ_pos n) eq
      exact no ⟨a,bounds.1,b,bounds.2,eq,rt⟩
    obtain ⟨a,_,b,_,e,r⟩:=h
    exact ⟨a,b,e,r⟩
theorem sumToPA {n:Nat} (h:SumRep n) : SumPA n := by
  obtain ⟨x,y,e⟩:=h
  intro no
  exact no x (fun deny=>deny y e)
theorem decompToPA {n:Nat} (h:Decomp n) : DecompPA n := by
  obtain ⟨a,b,e,r⟩:=h
  intro no
  exact no a (fun deny=>deny b (fun next=>next e (rootTo b r)))
theorem exact_core (n:Nat) : SumRep n ↔ Decomp n := by
  constructor
  · intro h
    apply decompStable
    intro deny
    exact Peanlib.SumTwoSquaresDecompFormal.exportedNegative n (fun l _ =>
      l (sumToPA h) (fun a ha=>ha (fun b hb=>hb (fun e r=>deny ⟨a,b,e,rootFrom b r⟩))))
  · intro h
    apply repStable
    intro deny
    exact Peanlib.SumTwoSquaresDecompFormal.exportedNegative n (fun _ r =>
      r (decompToPA h) (fun x hx=>hx (fun y e=>deny ⟨x,y,e⟩)))
theorem exact {n : Nat} : (∃ x y:Nat,n=Nat.pow x 2+Nat.pow y 2) ↔
    ∃ a b:Nat,n=Nat.pow a 2*b ∧ cleanSquare b (zneg b (zone b)) := by
  constructor
  · intro h
    obtain ⟨x,y,e⟩:=h
    obtain ⟨a,b,eq,rt⟩:=(exact_core n).mp ⟨x,y,e.trans (powSumEq x y)⟩
    exact ⟨a,b,eq.trans (congrArg (fun m:Nat=>m*b) (sqEq a).symm),rt⟩
  · intro h
    obtain ⟨a,b,e,rt⟩:=h
    obtain ⟨x,y,eq⟩:=(exact_core n).mpr ⟨a,b,e.trans (congrArg (fun m:Nat=>m*b) (sqEq a)),rt⟩
    exact ⟨x,y,eq.trans (powSumEq x y).symm⟩
end Peanlib.SumTwoSquaresDecompExact
#print axioms Peanlib.SumTwoSquaresDecompExact.rootDecision
#print axioms Peanlib.SumTwoSquaresDecompExact.decompStable
#print axioms Peanlib.SumTwoSquaresDecompExact.exact_core
#print axioms Peanlib.SumTwoSquaresDecompExact.exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Nat.eq_sq_add_sq_iff_eq_sq_mul
  let t ← getConstInfo ``Peanlib.SumTwoSquaresDecompExact.exact
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.SumTwoSquaresDecompExact.exact
  unless ax.isEmpty do throwError "Axioms: {ax}"
  logInfo "exact zero-axiom: Nat.eq_sq_add_sq_iff_eq_sq_mul"
