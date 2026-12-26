import Replay
import FactorView
import Mathlib.NumberTheory.FrobeniusNumber
import Lean.Elab.Command
namespace Peanlib.FrobeniusExact
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
@[instance_reducible] def cleanAddZero : AddZeroClass Nat where
  zero := 0
  add := Nat.add
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
abbrev CleanMonoid := @AddSubmonoid Nat cleanAddZero
abbrev carrier (S : CleanMonoid) : Set Nat := S.toAddSubsemigroup.carrier
abbrev subsetPair (m n : Nat) (S : CleanMonoid) : Prop := ∀ ⦃x : Nat⦄, x=m ∨ x=n → carrier S x
abbrev inner (m n : Nat) (S : CleanMonoid) : Set Nat := fun k => ∀ T : Set Nat, (∃ _h : subsetPair m n S, carrier S = T) → T k
def cleanClosure (m n k : Nat) : Prop := ∀ T : Set Nat, (∃ S : CleanMonoid, inner m n S = T) → T k
def cleanFrobenius (m n k : Nat) : Prop := ¬ cleanClosure m n k ∧ ∀ ⦃x : Nat⦄, ¬ cleanClosure m n x → x≤k
abbrev Rep (m n k : Nat) := ∃ a b : Nat, a*m+b*n=k
abbrev RepPA (m n k : Nat) := NEx fun a => NEx fun b => a*m+b*n=k
abbrev SubPA (x y z : Nat) := NPair (NLe y x → y+z=x) (NLe x y → z=0)
abbrev CopPA (a b : Nat) := ∀ d : Nat, nDvd d a → nDvd d b → d=1
abbrev Law := ∀ m n t f : Nat, CopPA m n → NLt 1 m → NLt 1 n → SubPA (m*n) m t → SubPA t n f → NPair (¬ RepPA m n f) (∀ k : Nat, NLt f k → RepPA m n k)
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.FrobeniusExact.Law
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full PA Frobenius formula mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FrobeniusExact.law,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem addSwap (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Nat.add_assoc a b (c+d), ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc a c (b+d)]
theorem congrAdd {a b c d : Nat} (h : a=b) (j : c=d) : a+c=b+d := by cases h; cases j; rfl
theorem cleanAddMul (a c m : Nat) : (a+c)*m=a*m+c*m := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_mul,Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_mul,ih,Nat.succ_mul]
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm (c*m) m]
def span (m n : Nat) : CleanMonoid where
  carrier := Rep m n
  zero_mem' := ⟨0,0,(congrAdd (Nat.zero_mul m) (Nat.zero_mul n)).trans rfl⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a,b,ha⟩ := hx
    obtain ⟨c,d,hc⟩ := hy
    refine ⟨a+c,b+d,?_⟩
    exact (congrAdd (cleanAddMul a c m) (cleanAddMul b d n)).trans ((addSwap _ _ _ _).trans (congrAdd ha hc))
theorem spanPair (m n : Nat) : subsetPair m n (span m n) := by
  intro x hx
  cases hx with
  | inl h => subst x; exact ⟨1,0,(congrAdd (Nat.one_mul m) (Nat.zero_mul n)).trans (Nat.add_zero _)⟩
  | inr h => subst x; exact ⟨0,1,(congrAdd (Nat.zero_mul m) (Nat.one_mul n)).trans (Nat.zero_add _)⟩
theorem mulMember {S : CleanMonoid} {x : Nat} (hx : carrier S x) (c : Nat) : carrier S (c*x) := by
  induction c with
  | zero => rw [Nat.zero_mul]; exact S.zero_mem'
  | succ c ih => rw [Nat.succ_mul]; exact S.add_mem' ih hx

theorem repToClosure {m n k : Nat} (h : Rep m n k) : cleanClosure m n k := by
  intro T ht
  obtain ⟨S,e⟩ := ht; subst T
  intro U hu
  obtain ⟨pair,e⟩ := hu; subst U
  obtain ⟨a,b,e⟩ := h; subst k
  exact S.add_mem' (mulMember (pair (Or.inl rfl)) a) (mulMember (pair (Or.inr rfl)) b)
theorem closureToRep {m n k : Nat} (h : cleanClosure m n k) : Rep m n k :=
  h (inner m n (span m n)) ⟨span m n,rfl⟩ (carrier (span m n)) ⟨spanPair m n,rfl⟩

theorem repToPA {m n k : Nat} (h : Rep m n k) : RepPA m n k := by
  obtain ⟨a,b,e⟩ := h; exact fun deny => deny a (fun d => d b e)
theorem oneLeMul (a m : Nat) (hm : 1≤m) : a≤a*m :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm) (Nat.mul_le_mul_left a hm)

def decExistsLT (P : Nat → Prop) (yes : ∀ a, Decidable (P a)) : ∀ k : Nat, Decidable (∃ a, a<k ∧ P a)
  | 0 => isFalse (fun h => let ⟨a,ha,_⟩ := h; Nat.not_lt_zero a ha)
  | k+1 => match yes k with
    | isTrue h => isTrue ⟨k,Nat.lt_succ_self k,h⟩
    | isFalse hk => match decExistsLT P yes k with
      | isTrue h => isTrue (let ⟨a,ha,hp⟩ := h; ⟨a,Nat.lt_succ_of_lt ha,hp⟩)
      | isFalse old => isFalse (fun h => by
          obtain ⟨a,ha,hp⟩ := h
          by_cases same : a=k
          · exact hk (same ▸ hp)
          · exact old ⟨a,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ha) same,hp⟩)
theorem repFromPA {m n k : Nat} (hm : 1≤m) (hn : 1≤n) (h : RepPA m n k) : Rep m n k := by
  let dInner (a : Nat) := decExistsLT (fun b => a*m+b*n=k) (fun _ => inferInstance) k.succ
  letI : Decidable (∃ a : Nat, a<k.succ ∧ ∃ b : Nat,b<k.succ ∧ a*m+b*n=k) := decExistsLT (fun a => ∃ b : Nat,b<k.succ ∧ a*m+b*n=k) dInner k.succ
  have bounded : ∃ a : Nat, a<k.succ ∧ ∃ b : Nat,b<k.succ ∧ a*m+b*n=k := by
    apply Decidable.byContradiction; intro deny
    apply h; intro a ha; apply ha; intro b eq
    have ha' : a≤k := Nat.le_trans (oneLeMul a m hm) (eq ▸ Nat.le_add_right (a*m) (b*n))
    have hb' : b≤k := Nat.le_trans (oneLeMul b n hn) (eq ▸ Nat.le_add_left (b*n) (a*m))
    exact deny ⟨a,Nat.lt_succ_of_le ha',b,Nat.lt_succ_of_le hb',eq⟩
  obtain ⟨a,_,b,_,eq⟩ := bounded
  exact ⟨a,b,eq⟩

theorem exact : ∀ {m n : Nat}, Nat.Coprime m n → 1<m → 1<n → cleanFrobenius m n (m*n-m-n) := by
  intro m n cop hm hn
  let t := m*n-m
  let f := t-n
  have p := law m n t f ((nCoprimeIff _ _).mpr cop) ((nLtIff _ _).mpr hm) ((nLtIff _ _).mpr hn) ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl)
  constructor
  · intro hc
    apply p; intro no _
    exact no (repToPA (closureToRep hc))
  · intro x hx
    apply Nat.le_of_not_gt; intro hgt
    apply p; intro _ allAbove
    exact hx (repToClosure (repFromPA (Nat.le_of_lt hm) (Nat.le_of_lt hn) (allAbove x ((nLtIff _ _).mpr hgt))))
end Peanlib.FrobeniusExact
#print axioms Peanlib.FrobeniusExact.cleanClosure
#print axioms Peanlib.FrobeniusExact.cleanFrobenius
#print axioms Peanlib.FrobeniusExact.repToClosure
#print axioms Peanlib.FrobeniusExact.closureToRep
#print axioms Peanlib.FrobeniusExact.repFromPA
#print axioms Peanlib.FrobeniusExact.exact
