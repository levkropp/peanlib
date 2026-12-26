import Replay

-- Standard natural-number statements recovered from a PA certificate.
-- The syntax tree and the proof both reduce to the pinned Peanis target.
-- A bounded existential may contain only decidable bounded subformulas.
namespace Peanlib.Arithmetic
open Peanis
set_option genInjectivity false

def leCode (a b : Term) : Form := .exN (.eq (.add a.up (.var 0)) b.up)
def ltCode (a b : Term) : Form := leCode (.succ a) b

theorem evalUp (ρ : Env) (k : Nat) (a : Term) :
    a.up.eval (ρ.withN k) = a.eval ρ :=
  Term.eval_sub a (fun i => .var (i+1)) (ρ.withN k) ρ (fun _ => rfl)

theorem leCorrect (ρ : Env) (a b : Term) :
    Holds ρ (leCode a b) ↔ a.eval ρ ≤ b.eval ρ := by
  have eqn (k : Nat) :
      Holds (ρ.withN k) (.eq (.add a.up (.var 0)) b.up) ↔ a.eval ρ + k = b.eval ρ := by
    change (a.up.eval (ρ.withN k) + k = b.up.eval (ρ.withN k)) ↔ _
    rw [evalUp, evalUp]
  constructor
  · intro h
    exact Decidable.byContradiction fun no =>
      h fun k e => no (Nat.le.intro ((eqn k).mp e))
  · intro h no
    obtain ⟨k,e⟩ := Nat.le.dest h
    exact no k ((eqn k).mpr e)

theorem ltCorrect (ρ : Env) (a b : Term) :
    Holds ρ (ltCode a b) ↔ a.eval ρ < b.eval ρ :=
  leCorrect ρ (.succ a) b

theorem andCorrect {ρ : Env} {a b : Form} {P Q : Prop}
    (f : Holds ρ a ↔ P) (g : Holds ρ b ↔ Q) : Holds ρ (.conj a b) ↔ P ∧ Q :=
  ⟨fun h => ⟨f.mp (stable ρ a fun no => h fun x _ => no x),
              g.mp (stable ρ b fun no => h fun _ y => no y)⟩,
   fun ⟨x,y⟩ no => no (f.mpr x) (g.mpr y)⟩

theorem biCorrect {ρ : Env} {a b : Form} {P Q : Prop}
    (f : Holds ρ a ↔ P) (g : Holds ρ b ↔ Q) : Holds ρ (.iff a b) ↔ (P ↔ Q) :=
  (andCorrect (a := .imp a b) (b := .imp b a) (ρ := ρ)
    (imp_congr f g) (imp_congr g f)).trans
      ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

inductive Boundary where
  | strict
  | inclusive

def Boundary.rel (b : Boundary) (k n : Nat) : Prop :=
  match b with
  | .strict => k < n
  | .inclusive => k ≤ n

def Boundary.stop (b : Boundary) (n : Nat) : Nat :=
  match b with
  | .strict => n
  | .inclusive => n.succ

def Boundary.guard (b : Boundary) (t : Term) : Form :=
  match b with
  | .strict => ltCode (.var 0) t.up
  | .inclusive => leCode (.var 0) t.up

theorem Boundary.until (b : Boundary) (k n : Nat) : b.rel k n ↔ k < b.stop n := by
  cases b with
  | strict => exact Iff.rfl
  | inclusive => exact ⟨Nat.lt_succ_of_le, Nat.le_of_lt_succ⟩

theorem Boundary.correct (b : Boundary) (ρ : Env) (t : Term) (k : Nat) :
    Holds (ρ.withN k) (b.guard t) ↔ b.rel k (t.eval ρ) := by
  cases b with
  | strict =>
    have h := ltCorrect (ρ.withN k) (.var 0) t.up
    rw [evalUp] at h
    exact h
  | inclusive =>
    have h := leCorrect (ρ.withN k) (.var 0) t.up
    rw [evalUp] at h
    exact h

abbrev Split (P : Prop) := P ∨ ¬P

theorem finiteSearch (P : Nat → Prop) (test : ∀ k, Split (P k)) (n : Nat) :
    Split (∃ k, k < n ∧ P k) := by
  induction n with
  | zero => exact .inr (fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h)
  | succ n ih =>
    cases ih with
    | inl h =>
      obtain ⟨k,lt,p⟩ := h
      exact .inl ⟨k,Nat.lt_succ_of_lt lt,p⟩
    | inr no =>
      cases test n with
      | inl hn => exact .inl ⟨n,Nat.lt_succ_self n,hn⟩
      | inr hn =>
        exact .inr fun ⟨k,lt,p⟩ =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim
            (fun e => no ⟨k,e,p⟩) (fun e => hn (e ▸ p))

theorem Boundary.search (b : Boundary) (n : Nat) (P : Nat → Prop)
    (test : ∀ k, Split (P k)) : Split (∃ k, b.rel k n ∧ P k) :=
  (finiteSearch P test (b.stop n)).elim
    (fun ⟨k,h,p⟩ => .inl ⟨k,(b.until k n).mpr h,p⟩)
    (fun no => .inr fun ⟨k,h,p⟩ => no ⟨k,(b.until k n).mp h,p⟩)

theorem Boundary.checkAll (b : Boundary) (n : Nat) (P : Nat → Prop)
    (test : ∀ k, Split (P k)) : Split (∀ k, b.rel k n → P k) :=
  (b.search n (fun k => ¬P k) (fun k => (test k).elim
    (fun p => .inr fun f => f p) Or.inl)).elim
      (fun ⟨k,h,f⟩ => .inr fun all => f (all k h))
      (fun no => .inl fun k h => (test k).elim id (fun f => False.elim (no ⟨k,h,f⟩)))

-- For a term in the PA signature, assigning k to its innermost slot
-- produces either a value at least k, or a value independent of that slot.
-- In particular the equation t(k) = n has a witness ≤ n if it has one.
theorem termBound (t : Term) (ρ : Env) (k : Nat) :
    k ≤ t.eval (ρ.withN k) ∨ ∀ j, t.eval (ρ.withN j) = t.eval (ρ.withN k) := by
  induction t with
  | var i =>
    cases i with
    | zero => exact .inl (Nat.le_refl k)
    | succ _ => exact .inr (fun _ => rfl)
  | zero => exact .inr (fun _ => rfl)
  | succ a h =>
    exact h.elim (fun l => .inl (Nat.le.step l)) (fun e => .inr (fun j => congrArg Nat.succ (e j)))
  | add a b f g =>
    exact f.elim (fun h => .inl (Nat.le_trans h (Nat.le_add_right _ _))) (fun x =>
      g.elim (fun h => .inl (Nat.le_trans h (Nat.le_add_left _ _))) (fun y =>
        .inr fun j => (congr (congrArg Nat.add (x j)) (y j) : Nat.add _ _ = Nat.add _ _)))
  | mul a b f g =>
    cases f with
    | inl x =>
      cases g with
      | inl y =>
        cases k with
        | zero => exact .inl (Nat.zero_le _)
        | succ k => exact .inl (Nat.le_trans x (Nat.le_mul_of_pos_right _
            (Nat.lt_of_lt_of_le (Nat.succ_pos k) y)))
      | inr y =>
        by_cases e : b.eval (ρ.withN k) = 0
        · right
          intro j
          change a.eval _ * b.eval _ = a.eval _ * b.eval _
          rw [y j,e,Nat.mul_zero,Nat.mul_zero]
        · exact .inl (Nat.le_trans x (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e)))
    | inr x =>
      cases g with
      | inl y =>
        by_cases e : a.eval (ρ.withN k) = 0
        · right
          intro j
          change a.eval _ * b.eval _ = a.eval _ * b.eval _
          rw [x j,e,Nat.zero_mul,Nat.zero_mul]
        · exact .inl (Nat.le_trans y (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e)))
      | inr y => exact .inr (fun j =>
          (congr (congrArg Nat.mul (x j)) (y j) : Nat.mul _ _ = Nat.mul _ _))

theorem smallWitness (t : Term) (ρ : Env) (n : Nat)
    (h : ∃ k, t.eval (ρ.withN k) = n) : ∃ j, j ≤ n ∧ t.eval (ρ.withN j) = n := by
  obtain ⟨k,e⟩ := h
  exact (termBound t ρ k).elim (fun l => ⟨k,Nat.le_trans l (Nat.le_of_eq e),e⟩)
    (fun fixed => ⟨0,Nat.zero_le n,(fixed 0).trans e⟩)

def equation (reverse : Bool) (a b : Nat) : Prop :=
  if reverse then b = a else a = b

def equationCode (reverse : Bool) (t u : Term) : Form :=
  if reverse then .eq u.up t else .eq t u.up

theorem equationIff (r : Bool) (a b : Nat) : equation r a b ↔ a = b := by
  cases r with
  | false => exact Iff.rfl
  | true => exact ⟨Eq.symm,Eq.symm⟩

theorem equationAt (r : Bool) (t u : Term) (ρ : Env) (k : Nat) :
    Holds (ρ.withN k) (equationCode r t u) ↔
      equation r (t.eval (ρ.withN k)) (u.eval ρ) := by
  cases r with
  | false =>
    change (t.eval (ρ.withN k) = u.up.eval (ρ.withN k)) ↔ _
    rw [evalUp]
    exact Iff.rfl
  | true =>
    change (u.up.eval (ρ.withN k) = t.eval (ρ.withN k)) ↔ _
    rw [evalUp]
    exact Iff.rfl

theorem equationTest (r : Bool) (t : Term) (ρ : Env) (n : Nat) :
    Split (∃ k, equation r (t.eval (ρ.withN k)) n) :=
  (Boundary.inclusive.search n (fun k => t.eval (ρ.withN k) = n)
    (fun _ => Decidable.em _)).elim
      (fun ⟨k,_,e⟩ => .inl ⟨k,(equationIff r _ _).mpr e⟩)
      (fun no => .inr fun ⟨k,e⟩ => no (smallWitness t ρ n ⟨k,(equationIff r _ _).mp e⟩))

inductive Sentence where
  | bot
  | eq (a b : Term)
  | le (a b : Term)
  | lt (a b : Term)
  | imp (p q : Sentence)
  | conj (p q : Sentence)
  | iff (p q : Sentence)
  | solve (reverse : Bool) (t u : Term)
  | all (p : Sentence)
  | every (b : Boundary) (t : Term) (p : Sentence)
  | some (b : Boundary) (t : Term) (p : Sentence)

namespace Sentence
def encode : Sentence → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .le a b => leCode a b
  | .lt a b => ltCode a b
  | .imp p q => .imp p.encode q.encode
  | .conj p q => .conj p.encode q.encode
  | .iff p q => .iff p.encode q.encode
  | .solve r t u => .exN (equationCode r t u)
  | .all p => .allN p.encode
  | .every b t p => .allN (.imp (b.guard t) p.encode)
  | .some b t p => .exN (.conj (b.guard t) p.encode)

def denote (ρ : Env) : Sentence → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .le a b => a.eval ρ ≤ b.eval ρ
  | .lt a b => a.eval ρ < b.eval ρ
  | .imp p q => p.denote ρ → q.denote ρ
  | .conj p q => p.denote ρ ∧ q.denote ρ
  | .iff p q => p.denote ρ ↔ q.denote ρ
  | .solve r t u => ∃ k, equation r (t.eval (ρ.withN k)) (u.eval ρ)
  | .all p => ∀ k, p.denote (ρ.withN k)
  | .every b t p => ∀ k, b.rel k (t.eval ρ) → p.denote (ρ.withN k)
  | .some b t p => ∃ k, b.rel k (t.eval ρ) ∧ p.denote (ρ.withN k)

-- An unbounded universal is admissible, but finite search cannot decide it.
def bounded : Sentence → Bool
  | .imp p q => p.bounded && q.bounded
  | .conj p q => p.bounded && q.bounded
  | .iff p q => p.bounded && q.bounded
  | .all _ => false
  | .every _ _ p => p.bounded
  | .some _ _ p => p.bounded
  | .solve _ _ _ => true
  | .bot => true
  | .eq _ _ => true
  | .le _ _ => true
  | .lt _ _ => true

def admissible : Sentence → Bool
  | .imp p q => p.admissible && q.admissible
  | .conj p q => p.admissible && q.admissible
  | .iff p q => p.admissible && q.admissible
  | .all p => p.admissible
  | .every _ _ p => p.admissible
  | .some _ _ p => p.bounded && p.admissible
  | .solve _ _ _ => true
  | .bot => true
  | .eq _ _ => true
  | .le _ _ => true
  | .lt _ _ => true

theorem parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl,h⟩

theorem splitAnd {P Q : Prop} (p : Split P) (q : Split Q) : Split (P ∧ Q) :=
  p.elim (fun x => q.elim (fun y => .inl ⟨x,y⟩) (fun f => .inr fun h => f h.2))
    (fun f => .inr fun h => f h.1)

theorem splitImp {P Q : Prop} (p : Split P) (q : Split Q) : Split (P → Q) :=
  p.elim (fun x => q.elim (fun y => .inl fun _ => y) (fun f => .inr fun h => f (h x)))
    (fun f => .inl fun x => False.elim (f x))

theorem splitIff {P Q : Prop} (p : Split P) (q : Split Q) : Split (P ↔ Q) :=
  (splitAnd (splitImp p q) (splitImp q p)).elim (fun h => .inl ⟨h.1,h.2⟩)
    (fun no => .inr fun h => no ⟨h.mp,h.mpr⟩)

theorem test (p : Sentence) (h : p.bounded = true) (ρ : Env) : Split (p.denote ρ) := by
  induction p generalizing ρ with
  | bot => exact .inr id
  | eq a b => exact Decidable.em (a.eval ρ = b.eval ρ)
  | le a b => exact Decidable.em (a.eval ρ ≤ b.eval ρ)
  | lt a b => exact Decidable.em (a.eval ρ < b.eval ρ)
  | imp p q f g => exact splitImp (f (parts h).1 ρ) (g (parts h).2 ρ)
  | conj p q f g => exact splitAnd (f (parts h).1 ρ) (g (parts h).2 ρ)
  | iff p q f g => exact splitIff (f (parts h).1 ρ) (g (parts h).2 ρ)
  | solve r t u => exact equationTest r t ρ (u.eval ρ)
  | all _ _ => cases h
  | every b t p f =>
    exact b.checkAll (t.eval ρ) (fun k => p.denote (ρ.withN k)) (fun k => f h _)
  | some b t p f =>
    exact b.search (t.eval ρ) (fun k => p.denote (ρ.withN k)) (fun k => f h _)

theorem correct (p : Sentence) (h : p.admissible = true) (ρ : Env) :
    Holds ρ p.encode ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq _ _ => exact Iff.rfl
  | le a b => exact leCorrect ρ a b
  | lt a b => exact ltCorrect ρ a b
  | imp p q f g => exact imp_congr (f (parts h).1 ρ) (g (parts h).2 ρ)
  | conj p q f g => exact andCorrect (f (parts h).1 ρ) (g (parts h).2 ρ)
  | iff p q f g => exact biCorrect (f (parts h).1 ρ) (g (parts h).2 ρ)
  | solve r t u =>
    constructor
    · intro no
      exact (equationTest r t ρ (u.eval ρ)).elim id (fun deny =>
        False.elim (no fun k e => deny ⟨k,(equationAt r t u ρ k).mp e⟩))
    · intro yes no
      obtain ⟨k,e⟩ := yes
      exact no k ((equationAt r t u ρ k).mpr e)
  | all p f => exact forall_congr' (fun k => f h (ρ.withN k))
  | every b t p f =>
    exact forall_congr' (fun k => imp_congr (b.correct ρ t k) (f h (ρ.withN k)))
  | some b t p f =>
    have step (k : Nat) := andCorrect (b.correct ρ t k) (f (parts h).2 (ρ.withN k))
    constructor
    · intro no
      exact (b.search (t.eval ρ) (fun k => p.denote (ρ.withN k))
        (fun k => p.test (parts h).1 _)).elim id
          (fun deny => False.elim (no fun k w => deny ⟨k,(step k).mp w⟩))
    · intro yes no
      obtain ⟨k,w⟩ := yes
      exact no k ((step k).mpr w)

theorem fromPA (p : Sentence) (h : p.admissible = true) {d : Proof}
    (certificate : accept .pa p.encode d) (ρ : Env) : p.denote ρ :=
  (p.correct h ρ).mp (accept_sound certificate ρ)

end Sentence

def literal : Nat → Term
  | 0 => .zero
  | Nat.succ k => .succ (literal k)

def pairing (a b : Term) : Term := .add (.mul (.add a b) (.add a b)) a

def pairNat (a b : Nat) : Nat := (a+b)*(a+b)+a

def closed : Env := ⟨fun _ => 0,fun _ _ => False⟩
end Peanlib.Arithmetic

open Lean in
run_cmd do
  let env ← getEnv
  for (n, d) in env.constants.map₂.toList do
    if (Name.isPrefixOf `Peanlib.Arithmetic n) && d.isTheorem then
      let deps ← collectAxioms n
      unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

namespace Replay
open Peanlib.Arithmetic

section
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def arithmeticForm : Sentence :=
  (.conj (.all (.all (.all (.all (.all (.all (.all (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 3) (.var 5))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 3) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 4)) (.var 5))))) (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 2) (.var 4))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 2) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 3)) (.var 4))))) (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 1) (.add (.var 5) (.var 4)))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 1) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 2)) (.add (.var 5) (.var 4)))))) (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 0) (.add (.var 3) (.var 2)))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 0) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 1)) (.add (.var 3) (.var 2)))))) (.eq (.var 1) (.var 0))))))))))))) (.conj (.all (.all (.all (.all (.all (.all (.all (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 3) (.var 5))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 3) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 4)) (.var 5))))) (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 2) (.var 4))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 2) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 3)) (.var 4))))) (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 1) (.mul (.var 5) (.var 4)))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 1) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 2)) (.mul (.var 5) (.var 4)))))) (.imp (.conj (.imp (.eq (.var 6) (literal 0)) (.eq (.var 0) (.mul (.var 3) (.var 2)))) (.imp (.lt (literal 0) (.var 6)) (.conj (.lt (.var 0) (.var 6)) (.solve false (.add (.mul (.var 7) (.var 0)) (.var 1)) (.mul (.var 3) (.var 2)))))) (.eq (.var 1) (.var 0))))))))))))) (.conj (.all (.all (.all (.imp (.conj (.imp (.eq (.var 1) (literal 0)) (.eq (.var 0) (.var 2))) (.imp (.lt (literal 0) (.var 1)) (.conj (.lt (.var 0) (.var 1)) (.solve false (.add (.mul (.var 2) (.var 0)) (.var 1)) (.var 2))))) (.imp (.lt (.var 2) (.var 1)) (.eq (.var 0) (.var 2))))))) (.conj (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.conj (.eq (.add (.add (.add (.mul (.var 11) (.add (.var 7) (.var 3))) (.mul (.var 10) (.add (.var 6) (.var 2)))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.add (.var 5) (.var 1))) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.add (.var 4) (.var 0))))) (.add (.add (.add (.mul (.var 11) (.var 6)) (.mul (.var 10) (.var 7))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.var 4)) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.var 5)))) (.add (.add (.mul (.var 11) (.var 2)) (.mul (.var 10) (.var 3))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.var 0)) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.var 1)))))) (.add (.add (.add (.mul (.var 11) (.add (.var 6) (.var 2))) (.mul (.var 10) (.add (.var 7) (.var 3)))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.add (.var 4) (.var 0))) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.add (.var 5) (.var 1))))) (.add (.add (.add (.mul (.var 11) (.var 7)) (.mul (.var 10) (.var 6))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.var 5)) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.var 4)))) (.add (.add (.mul (.var 11) (.var 3)) (.mul (.var 10) (.var 2))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.var 1)) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.var 0))))))) (.eq (.add (.add (.add (.mul (.var 11) (.add (.var 5) (.var 1))) (.mul (.var 10) (.add (.var 4) (.var 0)))) (.add (.mul (.var 9) (.add (.var 7) (.var 3))) (.mul (.var 8) (.add (.var 6) (.var 2))))) (.add (.add (.add (.mul (.var 11) (.var 4)) (.mul (.var 10) (.var 5))) (.add (.mul (.var 9) (.var 6)) (.mul (.var 8) (.var 7)))) (.add (.add (.mul (.var 11) (.var 0)) (.mul (.var 10) (.var 1))) (.add (.mul (.var 9) (.var 2)) (.mul (.var 8) (.var 3)))))) (.add (.add (.add (.mul (.var 11) (.add (.var 4) (.var 0))) (.mul (.var 10) (.add (.var 5) (.var 1)))) (.add (.mul (.var 9) (.add (.var 6) (.var 2))) (.mul (.var 8) (.add (.var 7) (.var 3))))) (.add (.add (.add (.mul (.var 11) (.var 5)) (.mul (.var 10) (.var 4))) (.add (.mul (.var 9) (.var 7)) (.mul (.var 8) (.var 6)))) (.add (.add (.mul (.var 11) (.var 1)) (.mul (.var 10) (.var 0))) (.add (.mul (.var 9) (.var 3)) (.mul (.var 8) (.var 2)))))))))))))))))))) (.conj (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.conj (.eq (.add (.add (.add (.mul (.add (.var 11) (.var 7)) (.var 3)) (.mul (.add (.var 10) (.var 6)) (.var 2))) (.add (.mul (.add (.mul (literal 3) (.add (.var 9) (.var 5))) (.mul (literal 0) (.add (.var 8) (.var 4)))) (.var 1)) (.mul (.add (.mul (literal 3) (.add (.var 8) (.var 4))) (.mul (literal 0) (.add (.var 9) (.var 5)))) (.var 0)))) (.add (.add (.add (.mul (.var 11) (.var 2)) (.mul (.var 10) (.var 3))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.var 0)) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.var 1)))) (.add (.add (.mul (.var 7) (.var 2)) (.mul (.var 6) (.var 3))) (.add (.mul (.add (.mul (literal 3) (.var 5)) (.mul (literal 0) (.var 4))) (.var 0)) (.mul (.add (.mul (literal 3) (.var 4)) (.mul (literal 0) (.var 5))) (.var 1)))))) (.add (.add (.add (.mul (.add (.var 11) (.var 7)) (.var 2)) (.mul (.add (.var 10) (.var 6)) (.var 3))) (.add (.mul (.add (.mul (literal 3) (.add (.var 9) (.var 5))) (.mul (literal 0) (.add (.var 8) (.var 4)))) (.var 0)) (.mul (.add (.mul (literal 3) (.add (.var 8) (.var 4))) (.mul (literal 0) (.add (.var 9) (.var 5)))) (.var 1)))) (.add (.add (.add (.mul (.var 11) (.var 3)) (.mul (.var 10) (.var 2))) (.add (.mul (.add (.mul (literal 3) (.var 9)) (.mul (literal 0) (.var 8))) (.var 1)) (.mul (.add (.mul (literal 3) (.var 8)) (.mul (literal 0) (.var 9))) (.var 0)))) (.add (.add (.mul (.var 7) (.var 3)) (.mul (.var 6) (.var 2))) (.add (.mul (.add (.mul (literal 3) (.var 5)) (.mul (literal 0) (.var 4))) (.var 1)) (.mul (.add (.mul (literal 3) (.var 4)) (.mul (literal 0) (.var 5))) (.var 0))))))) (.eq (.add (.add (.add (.mul (.add (.var 11) (.var 7)) (.var 1)) (.mul (.add (.var 10) (.var 6)) (.var 0))) (.add (.mul (.add (.var 9) (.var 5)) (.var 3)) (.mul (.add (.var 8) (.var 4)) (.var 2)))) (.add (.add (.add (.mul (.var 11) (.var 0)) (.mul (.var 10) (.var 1))) (.add (.mul (.var 9) (.var 2)) (.mul (.var 8) (.var 3)))) (.add (.add (.mul (.var 7) (.var 0)) (.mul (.var 6) (.var 1))) (.add (.mul (.var 5) (.var 2)) (.mul (.var 4) (.var 3)))))) (.add (.add (.add (.mul (.add (.var 11) (.var 7)) (.var 0)) (.mul (.add (.var 10) (.var 6)) (.var 1))) (.add (.mul (.add (.var 9) (.var 5)) (.var 2)) (.mul (.add (.var 8) (.var 4)) (.var 3)))) (.add (.add (.add (.mul (.var 11) (.var 1)) (.mul (.var 10) (.var 0))) (.add (.mul (.var 9) (.var 3)) (.mul (.var 8) (.var 2)))) (.add (.add (.mul (.var 7) (.var 1)) (.mul (.var 6) (.var 0))) (.add (.mul (.var 5) (.var 3)) (.mul (.var 4) (.var 2)))))))))))))))))))) (.conj (.conj (.eq (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)))) (literal 0)) (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)))) (literal 0))) (.add (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (literal 1)) (.mul (literal 0) (literal 0))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 1))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))))) (literal 1)) (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 1))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (literal 1)) (.mul (literal 0) (literal 0))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))))) (literal 0)))) (literal 0)) (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)))) (literal 0)) (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)))) (literal 0))) (.add (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (literal 1)) (.mul (literal 0) (literal 0))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 1))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))))) (literal 0)) (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 1))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (literal 1)) (.mul (literal 0) (literal 0))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))))) (literal 1)))) (literal 3))) (.eq (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)))) (literal 1)) (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)))) (literal 0))) (.add (.mul (.add (.add (.mul (literal 1) (literal 1)) (.mul (literal 0) (literal 0))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))) (literal 0)) (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 1))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))) (literal 0)))) (literal 0)) (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)))) (literal 0)) (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)))) (literal 1))) (.add (.mul (.add (.add (.mul (literal 1) (literal 1)) (.mul (literal 0) (literal 0))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))) (literal 0)) (.mul (.add (.add (.mul (literal 1) (literal 0)) (.mul (literal 0) (literal 1))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 0)))) (literal 0)))) (literal 0)))) (.conj (.eq (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))))) (.add (literal 1) (literal 0))) (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))))) (.add (literal 0) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 1))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (literal 0) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0)))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 1)))) (.add (.mul (literal 0) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0))))))) (.add (literal 0) (literal 1))) (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 1)))) (.add (.mul (literal 0) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0)))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 1))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (literal 0) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0))))))) (.add (literal 0) (literal 0))))) (.add (.add (.mul (literal 2) (literal 0)) (.mul (literal 0) (literal 2))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1))))) (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))))) (.add (literal 0) (literal 0))) (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))))) (.add (literal 1) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 1))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (literal 0) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0)))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 1)))) (.add (.mul (literal 0) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0))))))) (.add (literal 0) (literal 0))) (.mul (.add (.mul (literal 3) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 1)))) (.add (.mul (literal 0) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0)))))) (.mul (literal 0) (.add (.add (.mul (literal 1) (.add (literal 0) (literal 1))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (literal 0) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0))))))) (.add (literal 0) (literal 1))))) (.add (.add (.mul (literal 2) (literal 2)) (.mul (literal 0) (literal 0))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 1)) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (literal 0)))))) (.eq (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))))) (.add (literal 0) (literal 1))) (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))))) (.add (literal 0) (literal 0)))) (.add (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 1))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (literal 0) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0))))) (.add (literal 1) (literal 0))) (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 1)))) (.add (.mul (literal 0) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0))))) (.add (literal 0) (literal 0))))) (.add (.add (.mul (literal 2) (literal 0)) (.mul (literal 0) (literal 1))) (.add (.mul (literal 0) (literal 0)) (.mul (literal 0) (literal 2))))) (.add (.add (.add (.mul (.add (.add (.mul (literal 1) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))))) (.add (literal 0) (literal 0))) (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0)))) (.add (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 0))) (.mul (.add (.mul (literal 3) (literal 0)) (.mul (literal 0) (literal 0))) (.add (literal 0) (literal 1))))) (.add (literal 0) (literal 1)))) (.add (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 1))) (.mul (literal 0) (.add (literal 0) (literal 0)))) (.add (.mul (literal 0) (.add (literal 1) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 0))))) (.add (literal 0) (literal 0))) (.mul (.add (.add (.mul (literal 1) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 0) (literal 1)))) (.add (.mul (literal 0) (.add (literal 0) (literal 0))) (.mul (literal 0) (.add (literal 1) (literal 0))))) (.add (literal 1) (literal 0))))) (.add (.add (.mul (literal 2) (literal 1)) (.mul (literal 0) (literal 0))) (.add (.mul (literal 0) (literal 2)) (.mul (literal 0) (literal 0)))))))))))))

theorem arithmeticEncoding : arithmeticForm.encode = target := rfl

theorem arithmeticEquivalent : Peanis.Holds closed target ↔
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((0 < n0) → ((n3 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((0 < n0) → ((n4 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 + n2))) ∧ ((0 < n0) → ((n5 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 + n2)))))) → ((((n0 = 0) → (n6 = (n3 + n4))) ∧ ((0 < n0) → ((n6 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 + n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((0 < n0) → ((n3 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((0 < n0) → ((n4 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 * n2))) ∧ ((0 < n0) → ((n5 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 * n2)))))) → ((((n0 = 0) → (n6 = (n3 * n4))) ∧ ((0 < n0) → ((n6 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 * n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((0 < n1) → ((n2 < n1) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((n0 < n1) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * (n4 + n8)) + (n1 * (n5 + n9))) + ((((3 * n2) + (0 * n3)) * (n6 + n10)) + (((3 * n3) + (0 * n2)) * (n7 + n11)))) + ((((n0 * n5) + (n1 * n4)) + ((((3 * n2) + (0 * n3)) * n7) + (((3 * n3) + (0 * n2)) * n6))) + (((n0 * n9) + (n1 * n8)) + ((((3 * n2) + (0 * n3)) * n11) + (((3 * n3) + (0 * n2)) * n10))))) = ((((n0 * (n5 + n9)) + (n1 * (n4 + n8))) + ((((3 * n2) + (0 * n3)) * (n7 + n11)) + (((3 * n3) + (0 * n2)) * (n6 + n10)))) + ((((n0 * n4) + (n1 * n5)) + ((((3 * n2) + (0 * n3)) * n6) + (((3 * n3) + (0 * n2)) * n7))) + (((n0 * n8) + (n1 * n9)) + ((((3 * n2) + (0 * n3)) * n10) + (((3 * n3) + (0 * n2)) * n11)))))) ∧ (((((n0 * (n6 + n10)) + (n1 * (n7 + n11))) + ((n2 * (n4 + n8)) + (n3 * (n5 + n9)))) + ((((n0 * n7) + (n1 * n6)) + ((n2 * n5) + (n3 * n4))) + (((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))))) = ((((n0 * (n7 + n11)) + (n1 * (n6 + n10))) + ((n2 * (n5 + n9)) + (n3 * (n4 + n8)))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + (((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((n0 + n4) * n8) + ((n1 + n5) * n9)) + ((((3 * (n2 + n6)) + (0 * (n3 + n7))) * n10) + (((3 * (n3 + n7)) + (0 * (n2 + n6))) * n11))) + ((((n0 * n9) + (n1 * n8)) + ((((3 * n2) + (0 * n3)) * n11) + (((3 * n3) + (0 * n2)) * n10))) + (((n4 * n9) + (n5 * n8)) + ((((3 * n6) + (0 * n7)) * n11) + (((3 * n7) + (0 * n6)) * n10))))) = (((((n0 + n4) * n9) + ((n1 + n5) * n8)) + ((((3 * (n2 + n6)) + (0 * (n3 + n7))) * n11) + (((3 * (n3 + n7)) + (0 * (n2 + n6))) * n10))) + ((((n0 * n8) + (n1 * n9)) + ((((3 * n2) + (0 * n3)) * n10) + (((3 * n3) + (0 * n2)) * n11))) + (((n4 * n8) + (n5 * n9)) + ((((3 * n6) + (0 * n7)) * n10) + (((3 * n7) + (0 * n6)) * n11)))))) ∧ ((((((n0 + n4) * n10) + ((n1 + n5) * n11)) + (((n2 + n6) * n8) + ((n3 + n7) * n9))) + ((((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))) + (((n4 * n11) + (n5 * n10)) + ((n6 * n9) + (n7 * n8))))) = (((((n0 + n4) * n11) + ((n1 + n5) * n10)) + (((n2 + n6) * n9) + ((n3 + n7) * n8))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + (((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9))))))))))))))))))) ∧ ((((((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 0) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 0)) + ((((3 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))))) * 1) + (((3 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * 0))) + 0) = (((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 0) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 0)) + ((((3 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))))) * 0) + (((3 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * 1))) + 3)) ∧ ((((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 1) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 0)) + (((((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + ((((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))) * 0))) + 0) = (((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 0) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 1)) + (((((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + ((((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))) * 0))) + 0))) ∧ (((((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (1 + 0)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (0 + 0))) + ((((3 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0))))) + (0 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))))) * (0 + 1)) + (((3 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0))))) + (0 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))))) * (0 + 0)))) + (((2 * 0) + (0 * 2)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1)))) = (((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (1 + 0))) + ((((3 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0))))) + (0 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))))) * (0 + 0)) + (((3 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0))))) + (0 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))))) * (0 + 1)))) + (((2 * 2) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))))) ∧ ((((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (0 + 1)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (0 + 0))) + (((((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))) * (1 + 0)) + ((((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))) * (0 + 0)))) + (((2 * 0) + (0 * 1)) + ((0 * 0) + (0 * 2)))) = (((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (0 + 1))) + (((((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))) * (0 + 0)) + ((((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))) * (1 + 0)))) + (((2 * 1) + (0 * 0)) + ((0 * 2) + (0 * 0)))))))))))) :=
  arithmeticForm.correct rfl closed

theorem arithmetic :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((0 < n0) → ((n3 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((0 < n0) → ((n4 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 + n2))) ∧ ((0 < n0) → ((n5 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 + n2)))))) → ((((n0 = 0) → (n6 = (n3 + n4))) ∧ ((0 < n0) → ((n6 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 + n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((0 < n0) → ((n3 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((0 < n0) → ((n4 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 * n2))) ∧ ((0 < n0) → ((n5 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 * n2)))))) → ((((n0 = 0) → (n6 = (n3 * n4))) ∧ ((0 < n0) → ((n6 < n0) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 * n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((0 < n1) → ((n2 < n1) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((n0 < n1) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((((n0 * (n4 + n8)) + (n1 * (n5 + n9))) + ((((3 * n2) + (0 * n3)) * (n6 + n10)) + (((3 * n3) + (0 * n2)) * (n7 + n11)))) + ((((n0 * n5) + (n1 * n4)) + ((((3 * n2) + (0 * n3)) * n7) + (((3 * n3) + (0 * n2)) * n6))) + (((n0 * n9) + (n1 * n8)) + ((((3 * n2) + (0 * n3)) * n11) + (((3 * n3) + (0 * n2)) * n10))))) = ((((n0 * (n5 + n9)) + (n1 * (n4 + n8))) + ((((3 * n2) + (0 * n3)) * (n7 + n11)) + (((3 * n3) + (0 * n2)) * (n6 + n10)))) + ((((n0 * n4) + (n1 * n5)) + ((((3 * n2) + (0 * n3)) * n6) + (((3 * n3) + (0 * n2)) * n7))) + (((n0 * n8) + (n1 * n9)) + ((((3 * n2) + (0 * n3)) * n10) + (((3 * n3) + (0 * n2)) * n11)))))) ∧ (((((n0 * (n6 + n10)) + (n1 * (n7 + n11))) + ((n2 * (n4 + n8)) + (n3 * (n5 + n9)))) + ((((n0 * n7) + (n1 * n6)) + ((n2 * n5) + (n3 * n4))) + (((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))))) = ((((n0 * (n7 + n11)) + (n1 * (n6 + n10))) + ((n2 * (n5 + n9)) + (n3 * (n4 + n8)))) + ((((n0 * n6) + (n1 * n7)) + ((n2 * n4) + (n3 * n5))) + (((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((n0 + n4) * n8) + ((n1 + n5) * n9)) + ((((3 * (n2 + n6)) + (0 * (n3 + n7))) * n10) + (((3 * (n3 + n7)) + (0 * (n2 + n6))) * n11))) + ((((n0 * n9) + (n1 * n8)) + ((((3 * n2) + (0 * n3)) * n11) + (((3 * n3) + (0 * n2)) * n10))) + (((n4 * n9) + (n5 * n8)) + ((((3 * n6) + (0 * n7)) * n11) + (((3 * n7) + (0 * n6)) * n10))))) = (((((n0 + n4) * n9) + ((n1 + n5) * n8)) + ((((3 * (n2 + n6)) + (0 * (n3 + n7))) * n11) + (((3 * (n3 + n7)) + (0 * (n2 + n6))) * n10))) + ((((n0 * n8) + (n1 * n9)) + ((((3 * n2) + (0 * n3)) * n10) + (((3 * n3) + (0 * n2)) * n11))) + (((n4 * n8) + (n5 * n9)) + ((((3 * n6) + (0 * n7)) * n10) + (((3 * n7) + (0 * n6)) * n11)))))) ∧ ((((((n0 + n4) * n10) + ((n1 + n5) * n11)) + (((n2 + n6) * n8) + ((n3 + n7) * n9))) + ((((n0 * n11) + (n1 * n10)) + ((n2 * n9) + (n3 * n8))) + (((n4 * n11) + (n5 * n10)) + ((n6 * n9) + (n7 * n8))))) = (((((n0 + n4) * n11) + ((n1 + n5) * n10)) + (((n2 + n6) * n9) + ((n3 + n7) * n8))) + ((((n0 * n10) + (n1 * n11)) + ((n2 * n8) + (n3 * n9))) + (((n4 * n10) + (n5 * n11)) + ((n6 * n8) + (n7 * n9))))))))))))))))))) ∧ ((((((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 0) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 0)) + ((((3 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))))) * 1) + (((3 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * 0))) + 0) = (((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 0) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 0)) + ((((3 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))))) * 0) + (((3 * (((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0)))) + (0 * (((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))))) * 1))) + 3)) ∧ ((((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 1) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 0)) + (((((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + ((((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))) * 0))) + 0) = (((((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))) * 0) + ((((1 * 0) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1))) * 1)) + (((((1 * 1) + (0 * 0)) + ((0 * 0) + (0 * 0))) * 0) + ((((1 * 0) + (0 * 1)) + ((0 * 0) + (0 * 0))) * 0))) + 0))) ∧ (((((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (1 + 0)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (0 + 0))) + ((((3 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0))))) + (0 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))))) * (0 + 1)) + (((3 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0))))) + (0 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))))) * (0 + 0)))) + (((2 * 0) + (0 * 2)) + ((((3 * 0) + (0 * 0)) * 0) + (((3 * 0) + (0 * 0)) * 1)))) = (((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (1 + 0))) + ((((3 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0))))) + (0 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))))) * (0 + 0)) + (((3 * (((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0))))) + (0 * (((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))))) * (0 + 1)))) + (((2 * 2) + (0 * 0)) + ((((3 * 0) + (0 * 0)) * 1) + (((3 * 0) + (0 * 0)) * 0))))) ∧ ((((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (0 + 1)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (0 + 0))) + (((((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))) * (1 + 0)) + ((((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))) * (0 + 0)))) + (((2 * 0) + (0 * 1)) + ((0 * 0) + (0 * 2)))) = (((((((1 * (1 + 0)) + (0 * (0 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 1)) + (((3 * 0) + (0 * 0)) * (0 + 0)))) * (0 + 0)) + ((((1 * (0 + 0)) + (0 * (1 + 0))) + ((((3 * 0) + (0 * 0)) * (0 + 0)) + (((3 * 0) + (0 * 0)) * (0 + 1)))) * (0 + 1))) + (((((1 * (0 + 1)) + (0 * (0 + 0))) + ((0 * (1 + 0)) + (0 * (0 + 0)))) * (0 + 0)) + ((((1 * (0 + 0)) + (0 * (0 + 1))) + ((0 * (0 + 0)) + (0 * (1 + 0)))) * (1 + 0)))) + (((2 * 1) + (0 * 0)) + ((0 * 2) + (0 * 0)))))))))))) :=
  arithmeticForm.fromPA rfl verified closed

end
end Replay

#print axioms Peanlib.Arithmetic.termBound
#print axioms Peanlib.Arithmetic.smallWitness
#print axioms Peanlib.Arithmetic.Sentence.test
#print axioms Peanlib.Arithmetic.Sentence.correct
#print axioms Peanlib.Arithmetic.Sentence.fromPA
#print axioms Replay.arithmeticEncoding
#print axioms Replay.arithmeticEquivalent
#print axioms Replay.arithmetic
