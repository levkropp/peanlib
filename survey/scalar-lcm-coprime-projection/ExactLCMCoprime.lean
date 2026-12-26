import ExactLCMProjection
import CoprimePowPAExact
import CoprimeProductArithmetic
namespace Peanlib.LCMProjection
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← instantiateMVars (← Elab.Term.elabType (← `(∀ {p q:Nat} (a b:Nat), factorPrime p → factorPrime q → p≠q → Nat.Coprime (Nat.pow p a) (Nat.pow q b))))
  addDecl (.thmDecl {name:=`Peanlib.LCMProjection.powCoprime,levelParams:=[],type:=t,value:=mkConst `CoprimePowPA.StructuralExtra.exact})

def Cplain (a b:Nat) := ∀ d:Nat,(∃ k:Nat,d*k=a)→(∃ k:Nat,d*k=b)→d=1
theorem coprimePlainIff (a b:Nat): Cplain a b ↔ Nat.Coprime a b := by
  have g:=gcdGreatest a b
  constructor
  · intro h
    exact h (Nat.gcd a b) ((dvdIff _ _).mpr g.1) ((dvdIff _ _).mpr g.2.1)
  · intro h d x y
    have k:=g.2.2 d ((dvdIff _ _).mp x) ((dvdIff _ _).mp y)
    change Nat.gcd a b=1 at h
    rw [h] at k
    exact dvdEqual k ⟨d,(Nat.one_mul _).symm⟩

theorem coprimeOneLeft (n:Nat):Nat.Coprime 1 n :=
  (coprimePlainIff 1 n).mp fun d h _=>dvdEqual ((dvdIff _ _).mp h) ⟨d,(Nat.one_mul _).symm⟩
theorem coprimeOneRight (n:Nat):Nat.Coprime n 1 :=
  (coprimePlainIff n 1).mp fun d _ h=>dvdEqual ((dvdIff _ _).mp h) ⟨d,(Nat.one_mul _).symm⟩
theorem coprimeMulRight {a b c:Nat} (x:Nat.Coprime a b) (y:Nat.Coprime a c):Nat.Coprime a (b*c) :=
  (coprimePlainIff _ _).mp (CoprimeProductReplay.arithmetic.1 a b c ((coprimePlainIff _ _).mpr x) ((coprimePlainIff _ _).mpr y))
theorem coprimeMulLeft {a b c:Nat} (x:Nat.Coprime a c) (y:Nat.Coprime b c):Nat.Coprime (a*b) c :=
  (coprimePlainIff _ _).mp (CoprimeProductReplay.arithmetic.2 a b c ((coprimePlainIff _ _).mpr x) ((coprimePlainIff _ _).mpr y))

theorem weightCoprime (a b p q:Nat) (hp:factorPrime p) (hq:factorPrime q):
    Nat.Coprime (leftWeight a b p) (rightWeight a b q) := by
  unfold leftWeight rightWeight
  by_cases x:sf b p≤sf a p
  · rw [if_pos x]
    by_cases y:sf b q≤sf a q
    · rw [if_pos y]
      exact coprimeOneRight _
    · rw [if_neg y]
      exact powCoprime _ _ hp hq (fun e=>y (e ▸ x))
  · rw [if_neg x]
    exact coprimeOneLeft _

theorem coprimeMapRight (a:Nat) (l:List Nat) (f:Nat→Nat) (h:∀ p∈l,Nat.Coprime a (f p)):
    Nat.Coprime a (prodNat (l.map f)) := by
  induction l with
  | nil=>exact coprimeOneRight _
  | cons p l ih=>exact coprimeMulRight (h p (.head l)) (ih fun q hq=>h q (.tail p hq))
theorem coprimeMapProducts (l r:List Nat) (f g:Nat→Nat) (h:∀ p∈l,∀ q∈r,Nat.Coprime (f p) (g q)):
    Nat.Coprime (prodNat (l.map f)) (prodNat (r.map g)) := by
  induction l with
  | nil=>exact coprimeOneLeft _
  | cons p l ih=>
    exact coprimeMulLeft (coprimeMapRight _ r g (h p (.head l)))
      (ih fun q hq=>h q (.tail p hq))

theorem coprime_factorizationLCMLeft_factorizationLCMRight (a b:Nat):
    Nat.Coprime (cleanLeft a b) (cleanRight a b) := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact bad (coprimeMapProducts _ _ (leftWeight a b) (rightWeight a b) (fun p hp q hq=>
    weightCoprime a b p q
      (factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp hp))
      (factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem q _).mp hq))))
end Peanlib.LCMProjection
#print axioms Peanlib.LCMProjection.coprime_factorizationLCMLeft_factorizationLCMRight
