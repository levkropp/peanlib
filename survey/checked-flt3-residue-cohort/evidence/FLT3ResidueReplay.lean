-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FLT3ResidueReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FLT3ResiduePA.Peanis
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end FLT3ResiduePA.Peanis



namespace FLT3ResiduePA.Peanis
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end FLT3ResiduePA.Peanis



namespace FLT3ResiduePA.Peanis
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end FLT3ResiduePA.Peanis



namespace FLT3ResiduePA.Peanis

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end FLT3ResiduePA.Peanis



namespace FLT3ResiduePA.Peanis
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end FLT3ResiduePA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FLT3ResiduePA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FLT3ResiduePA.Peanis.Term.var
  | "z" => some ``FLT3ResiduePA.Peanis.Term.zero
  | "s" => some ``FLT3ResiduePA.Peanis.Term.succ
  | "+" => some ``FLT3ResiduePA.Peanis.Term.add
  | "*" => some ``FLT3ResiduePA.Peanis.Term.mul
  | "bot" => some ``FLT3ResiduePA.Peanis.Form.bot
  | "=" => some ``FLT3ResiduePA.Peanis.Form.eq
  | "in" => some ``FLT3ResiduePA.Peanis.Form.mem
  | "imp" => some ``FLT3ResiduePA.Peanis.Form.imp
  | "all" => some ``FLT3ResiduePA.Peanis.Form.allN
  | "allS" => some ``FLT3ResiduePA.Peanis.Form.allS
  | "refl" => some ``FLT3ResiduePA.Peanis.Law.refl
  | "inj" => some ``FLT3ResiduePA.Peanis.Law.injective
  | "nz" => some ``FLT3ResiduePA.Peanis.Law.nonzero
  | "add0" => some ``FLT3ResiduePA.Peanis.Law.addZero
  | "addS" => some ``FLT3ResiduePA.Peanis.Law.addSucc
  | "mul0" => some ``FLT3ResiduePA.Peanis.Law.mulZero
  | "mulS" => some ``FLT3ResiduePA.Peanis.Law.mulSucc
  | "?" => some ``FLT3ResiduePA.Peanis.Proof.hole
  | "hyp" => some ``FLT3ResiduePA.Peanis.Proof.hyp
  | "law" => some ``FLT3ResiduePA.Peanis.Proof.law
  | "intro" => some ``FLT3ResiduePA.Peanis.Proof.intro
  | "mp" => some ``FLT3ResiduePA.Peanis.Proof.app
  | "dne" => some ``FLT3ResiduePA.Peanis.Proof.dne
  | "gen" => some ``FLT3ResiduePA.Peanis.Proof.genN
  | "genS" => some ``FLT3ResiduePA.Peanis.Proof.genS
  | "spec" => some ``FLT3ResiduePA.Peanis.Proof.specN
  | "specS" => some ``FLT3ResiduePA.Peanis.Proof.specS
  | "subst" => some ``FLT3ResiduePA.Peanis.Proof.subst
  | "ind" => some ``FLT3ResiduePA.Peanis.Proof.ind
  | "comp" => some ``FLT3ResiduePA.Peanis.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "flt3_residue_pa_table% " table:str : term => readTable constructorName table.getString

end FLT3ResiduePA.Peanis.Export



namespace FLT3ResiduePA.PeanisMeta.Direct
open FLT3ResiduePA.Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : FLT3ResiduePA.Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : FLT3ResiduePA.Peanis.Term → M Expr
  | .var n => do aM ``FLT3ResiduePA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FLT3ResiduePA.Peanis.Term.zero
  | .succ x => do aM ``FLT3ResiduePA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FLT3ResiduePA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FLT3ResiduePA.Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end FLT3ResiduePA.PeanisMeta.Direct

open FLT3ResiduePA.Peanis Lean
namespace FLT3ResiduePA.PeanisMeta.Checked
open FLT3ResiduePA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FLT3ResiduePA.Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : FLT3ResiduePA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FLT3ResiduePA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FLT3ResiduePA.PeanisMeta.Checked

namespace FLT3ResiduePA.PeanisMeta.Checked
open FLT3ResiduePA.Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end FLT3ResiduePA.PeanisMeta.Checked



namespace FLT3ResidueReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FLT3ResiduePA.Peanis.Form :=
  flt3_residue_pa_table% "z
s 0
s 1
s 2
v n0
* 3 4
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
imp 11 8
v n2
* 13 13
* 14 13
s 3
s 16
s 17
s 18
s 19
s 20
* 21 6
+ 15 22
* 21 4
+ 1 24
= 23 25
imp 26 8
all 27
imp 28 8
imp 29 8
all 30
imp 31 8
imp 32 8
+ 20 24
= 23 34
imp 35 8
all 36
imp 37 8
imp 38 8
all 39
imp 40 8
imp 33 41
imp 12 42
all 43
* 13 6
= 45 0
v n3
+ 47 13
= 5 48
imp 49 8
all 50
imp 51 8
imp 52 8
v n4
+ 54 22
+ 48 24
= 55 56
imp 57 8
all 58
imp 59 8
imp 60 8
all 61
imp 62 8
imp 63 42
imp 53 64
imp 46 65
all 66
all 67
all 68
imp 69 8
imp 44 70
imp 71 8"
noncomputable def certificate : FLT3ResiduePA.Peanis.Proof :=
  flt3_residue_pa_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
+ 102 5
+ 136 1
= 137 18
imp 138 89
all 139
imp 140 89
imp 141 107
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 89
all 149
imp 150 89
imp 98 151
all 152
all 153
= 7 5
imp 155 89
all 156
imp 157 89
imp 158 89
all 159
= 147 5
imp 161 89
all 162
imp 163 89
imp 94 89
imp 164 165
all 166
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 165 164
imp 98 178
all 179
all 180
= 8 17
imp 182 89
all 183
imp 184 89
imp 185 94
imp 98 186
all 187
all 188
+ 51 1
= 190 5
imp 191 89
all 192
imp 193 89
imp 194 175
all 195
= 190 6
imp 197 89
all 198
imp 199 89
all 200
s 102
= 7 202
imp 203 89
all 204
imp 205 89
* 202 1
+ 207 5
= 208 17
imp 209 89
all 210
imp 211 89
imp 212 89
imp 206 213
imp 214 89
imp 215 89
all 216
imp 217 89
all 218
all 219
= 7 102
imp 221 89
all 222
imp 223 89
+ 69 1
= 225 102
imp 226 89
imp 224 227
imp 228 89
imp 229 89
all 230
imp 231 89
imp 232 89
all 233
imp 234 89
imp 194 235
all 236
all 237
imp 151 98
all 239
all 240
s 51
s 242
= 7 243
imp 244 89
all 245
imp 246 89
= 1 51
imp 248 89
= 1 242
imp 249 250
imp 170 251
imp 247 252
all 253
* 8 8
* 255 8
* 5 5
* 257 5
* 257 1
* 243 259
+ 258 260
* 1 1
* 5 262
* 243 263
+ 261 264
* 262 1
+ 265 266
= 256 267
all 268
all 269
* 243 1
* 271 271
* 272 271
s 243
s 274
s 275
s 276
s 277
s 278
* 243 266
* 279 280
= 273 281
all 282
* 243 5
* 284 284
* 285 1
* 243 286
* 279 260
= 287 288
all 289
all 290
* 284 262
* 243 292
* 279 263
= 293 294
all 295
all 296
* 279 102
* 279 17
+ 298 299
* 279 5
+ 300 301
+ 302 1
+ 102 17
+ 304 5
* 279 305
+ 1 306
= 303 307
all 308
all 309
all 310
all 311
+ 284 1
* 313 313
* 314 313
* 243 258
+ 316 260
+ 317 263
* 279 318
+ 266 319
= 315 320
all 321
all 322
= 271 5
imp 324 89
all 325
imp 326 89
imp 327 89
* 17 17
* 329 17
+ 330 301
* 279 1
+ 51 332
= 331 333
imp 334 89
all 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
+ 278 332
= 331 342
imp 343 89
all 344
imp 345 89
imp 346 89
all 347
imp 348 89
imp 341 349
imp 328 350
all 351
v n5
* 353 5
+ 117 354
* 353 1
+ 102 356
= 355 357
imp 358 89
all 359
imp 360 89
imp 361 89
all 362
imp 363 89
+ 102 354
+ 17 356
= 365 366
imp 367 89
all 368
imp 369 89
imp 370 89
all 371
imp 372 89
= 355 366
imp 374 89
all 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 373 380
imp 364 381
all 382
all 383
all 384
all 385
+ 117 17
+ 387 354
+ 304 356
= 388 389
imp 390 89
all 391
imp 392 89
imp 393 89
all 394
imp 395 89
imp 364 396
all 397
all 398
all 399
all 400
+ 123 354
* 102 17
+ 403 356
= 402 404
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
imp 364 411
all 412
all 413
all 414
all 415
* 17 117
+ 417 354
* 17 102
+ 419 356
= 418 420
imp 421 89
all 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 364 427
all 428
all 429
all 430
all 431
v n6
* 433 5
+ 353 434
* 433 1
+ 117 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 102 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
* 353 102
+ 454 434
+ 123 436
= 455 456
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 453 463
imp 444 464
all 465
all 466
all 467
all 468
all 469
* 117 5
+ 102 471
* 117 1
+ 17 473
= 472 474
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
+ 17 471
+ 102 473
= 482 483
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 481 490
all 491
all 492
all 493
+ 17 117
+ 495 354
+ 17 102
+ 497 356
= 496 498
imp 499 89
all 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 364 505
all 506
all 507
all 508
all 509
+ 353 102
+ 511 434
+ 387 436
= 512 513
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 453 520
imp 444 521
all 522
all 523
all 524
all 525
all 526
v n7
+ 528 301
+ 433 102
+ 530 332
= 529 531
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
+ 353 301
+ 387 332
= 539 540
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 528 353
* 433 117
+ 548 549
+ 550 301
* 433 353
* 528 117
+ 552 553
+ 554 403
+ 555 332
= 551 556
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 547 563
imp 538 564
all 565
all 566
all 567
all 568
all 569
all 570
+ 117 301
+ 304 332
= 572 573
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
* 117 117
* 102 102
+ 581 582
* 583 117
* 102 117
* 117 102
+ 585 586
* 587 102
+ 584 588
+ 589 301
* 587 117
* 583 102
+ 591 592
+ 593 330
+ 594 332
= 590 595
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 580 602
all 603
all 604
all 605
= 190 17
imp 607 89
all 608
imp 609 89
= 190 69
imp 611 89
all 612
imp 613 89
imp 194 614
imp 610 615
all 616
all 617
= 59 0
= 5 0
imp 620 89
imp 621 169
imp 619 622
all 623
all 624
+ 17 69
+ 0 70
= 626 627
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
all 634
= 271 18
imp 636 89
all 637
imp 638 89
imp 639 89
+ 582 329
* 641 102
+ 419 403
* 643 17
+ 642 644
+ 645 301
* 643 102
* 641 17
+ 647 648
+ 649 51
+ 650 332
= 646 651
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
+ 649 278
+ 660 332
= 646 661
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 659 668
imp 640 669
imp 619 670
all 671
all 672
imp 505 364
all 674
all 675
all 676
all 677
+ 117 102
+ 679 332
= 539 680
imp 681 89
all 682
imp 683 89
imp 684 89
all 685
imp 686 89
+ 102 301
+ 17 332
= 688 689
imp 690 89
all 691
imp 692 89
imp 693 89
all 694
imp 695 89
imp 547 696
imp 687 697
all 698
all 699
all 700
all 701
= 69 0
= 271 304
imp 704 89
all 705
imp 706 89
imp 707 89
imp 580 350
imp 708 709
imp 703 710
all 711
all 712
all 713
hyp
mp 352 715 715
mp 714 716 715
intro 717
intro 718
+ 593 51
+ 720 332
= 590 721
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 728 89
+ 593 278
+ 730 332
= 590 731
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
imp 729 738
* 353 353
+ 740 581
* 741 353
* 117 353
* 353 117
+ 743 744
* 745 117
+ 742 746
+ 747 301
* 745 353
* 741 117
+ 749 750
* 582 102
+ 751 752
+ 753 332
= 748 754
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
+ 751 17
+ 762 332
= 748 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
+ 752 301
= 771 689
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 770 778
imp 761 779
* 433 433
+ 781 740
* 782 433
* 353 433
+ 784 552
* 785 353
+ 783 786
+ 787 301
* 785 433
* 782 353
+ 789 790
+ 791 102
+ 792 332
= 788 793
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
+ 791 17
+ 801 332
= 788 802
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 696
imp 800 810
all 811
* 528 528
+ 813 781
* 814 528
* 433 528
* 528 433
+ 816 817
* 818 433
+ 815 819
+ 820 301
= 821 680
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
= 821 540
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 835 696
imp 828 836
all 837
all 838
* 5 17
+ 840 69
* 841 17
+ 329 257
* 843 5
+ 842 844
* 843 17
* 841 5
+ 846 847
spec 701 848 715
spec 839 845 849
spec 812 266 850
spec 780 278 851
mp 602 852 715
mp 738 853 715
intro 854
intro 855
mp 729 715 715
mp 738 856 857
mp 350 715 858
intro 859
spec 780 51 851
mp 602 861 715
mp 728 862 715
mp 340 715 863
intro 864
dne 865
intro 866
mp 350 715 867
intro 868
mp 729 860 869
intro 870
dne 871
intro 872
* 102 1
= 874 0
+ 117 5
= 271 876
imp 877 89
all 878
imp 879 89
imp 880 89
+ 740 329
* 882 353
* 17 353
* 353 17
+ 884 885
* 886 17
+ 883 887
+ 888 301
* 886 353
* 882 17
+ 890 891
+ 892 51
+ 893 332
= 889 894
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
+ 892 278
+ 903 332
= 889 904
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 902 911
imp 881 912
imp 875 913
spec 672 17 715
spec 914 5 915
mp 703 916 715
mp 708 917 715
mp 739 873 918
intro 919
+ 751 330
+ 921 332
= 748 922
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 547 929
+ 433 301
= 931 573
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
+ 781 582
* 939 433
* 102 433
* 433 102
+ 941 942
* 943 102
+ 940 944
+ 945 301
* 943 433
* 939 102
+ 947 948
+ 949 330
+ 950 332
= 946 951
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 938 958
all 959
spec 605 17 715
spec 960 5 961
spec 930 1 962
mp 580 963 715
mp 602 920 964
intro 965
intro 966
intro 967
gen 968
gen 969
gen 970
mp 714 719 971
intro 972
+ 679 301
= 974 540
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
+ 495 301
+ 497 332
= 982 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
+ 102 332
= 572 991
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 990 998
+ 17 353
+ 1000 301
= 1001 983
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
= 539 991
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1008 1015
all 1016
all 999
all 1018
spec 677 279 715
spec 1019 5 1020
spec 1017 1 1021
spec 999 17 1022
+ 353 332
= 974 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
+ 353 117
+ 1032 301
+ 433 332
= 1033 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 931 689
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
= 1033 689
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1048 1055
imp 1041 1056
+ 433 353
+ 1058 301
= 1059 991
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
= 1059 689
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 696 1073
imp 1066 1074
all 1075
= 572 689
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 696 1083
imp 998 1084
all 1085
all 1086
spec 385 279 715
spec 1087 18 1088
spec 1076 102 1089
spec 1057 25 1090
+ 17 301
= 1092 1034
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1048 1099
= 1092 991
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 696 1107
all 1108
spec 493 279 715
spec 1109 102 1110
spec 1100 18 1111
mp 687 1112 715
mp 1031 1091 1113
mp 547 1114 715
mp 981 1023 1115
intro 1116
intro 1117
gen 1118
gen 1119
gen 1120
gen 1121
mp 702 973 1122
intro 1123
* 528 5
+ 433 1125
* 528 1
+ 353 1127
= 1126 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
* 433 17
+ 353 1136
= 1137 437
imp 1138 89
all 1139
imp 1140 89
spec 1133 5 715
spec 1139 1 715
+ 17 355
+ 17 357
= 1144 1145
+ 1 1137
+ 117 434
+ 1 1148
= 1147 1149
= 1137 1148
imp 1150 1151
* 528 102
+ 433 1153
+ 1 1154
= 1155 13
= 1154 5
imp 1156 1157
all 1158
spec 46 355 715
spec 1159 357 1160
spec 1152 17 1161
+ 102 1137
= 1163 1
+ 102 353
+ 1165 1136
= 1166 1
+ 102 117
+ 1168 434
= 1169 1
* 1 353
+ 1171 497
+ 102 1148
= 1 1173
= 1173 1
+ 1171 102
+ 17 1176
* 5 433
+ 1178 1
+ 102 1179
+ 1178 103
= 1180 1181
+ 117 8
+ 5 118
= 1183 1184
all 1185
spec 34 17 715
spec 1186 1171 1187
spec 1182 102 1188
= 1173 103
= 1148 1
+ 102 1171
+ 1 117
= 118 1193
spec 15 102 715
spec 1194 1171 1195
= 1148 118
* 1 433
= 436 1198
spec 66 353 715
spec 1199 1 1200
refl 357
law 1202
subst 1197 356 1171 1201 1203
subst 1191 1192 1176 1196 1204
refl 1145
law 1206
subst 1190 357 1176 1205 1207
subst 1175 1177 1172 1189 1208
subst 1174 1145 1172 1209 1207
+ 497 1171
+ 1168 1178
= 1212 1
+ 17 1192
+ 117 1178
+ 102 1215
= 1216 103
refl 1214
law 1218
subst 1217 1192 1176 1196 1219
+ 1168 1
+ 102 118
= 1221 1222
+ 876 1
= 1224 1183
all 1225
spec 23 17 715
spec 1226 102 1227
spec 1223 1171 1228
subst 1213 1214 1177 1220 1229
subst 1213 1177 1172 1189 1230
= 1169 1221
refl 498
law 1233
subst 1232 356 1171 1201 1234
subst 1170 1211 1172 1231 1235
subst 1170 1172 1145 1210 1236
subst 1167 498 1145 1237 715
* 5 353
+ 1239 495
= 1 1166
+ 495 1239
* 17 433
+ 1165 1243
= 1244 1
+ 1239 117
+ 17 1246
+ 1243 1
+ 102 1248
+ 1243 103
= 1249 1250
spec 1186 1239 1187
spec 1251 117 1252
+ 117 1239
+ 17 1254
+ 353 1243
+ 102 1256
= 1257 103
+ 353 1
+ 1 353
= 1259 1260
spec 15 117 715
spec 1261 1239 1262
refl 1255
law 1264
subst 1258 1254 1246 1263 1265
+ 1165 1
+ 102 1259
= 1267 1268
spec 1226 117 1227
spec 1269 1239 1270
subst 1245 1255 1247 1266 1271
subst 1245 1247 1240 1253 1272
= 1166 1267
spec 1199 5 1200
refl 496
law 1276
subst 1274 354 1239 1275 1277
subst 1167 1242 1240 1273 1278
subst 1241 496 1240 1279 1277
= 1163 103
= 1137 1
= 1137 1259
refl 355
law 1284
subst 1283 354 1239 1275 1285
subst 1282 1254 1246 1263 1286
refl 1144
law 1288
subst 1281 355 1246 1287 1289
subst 1164 1247 1240 1253 1290
subst 1164 1240 496 1280 1291
subst 1164 496 1145 1238 1292
mp 1146 1162 1293
mp 358 1143 1294
intro 1295
mp 1141 1142 1296
intro 1297
mp 1135 715 1298
intro 1299
gen 1300
mp 501 715 1301
intro 1302
dne 1303
mp 444 715 1304
intro 1305
gen 1306
mp 504 715 1307
intro 1308
dne 1309
intro 1310
gen 1311
gen 1312
gen 1313
gen 1314
mp 678 1124 1315
intro 1316
= 271 17
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
= 771 333
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
= 771 342
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1330 1337
+ 581 329
* 1339 117
+ 417 123
* 1341 17
+ 1340 1342
+ 1343 301
* 1341 117
* 1339 17
+ 1345 1346
+ 1347 278
+ 1348 332
= 1344 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 1 5
refl 1
law 1358
subst 1357 1 0 715 1359
* 0 0
+ 581 1361
* 1362 117
* 0 117
* 117 0
+ 1364 1365
* 1366 0
+ 1363 1367
+ 1368 301
= 1369 689
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
* 0 5
* 5 0
+ 1377 1378
* 1379 5
+ 257 1361
* 1381 0
+ 1380 1382
+ 1383 278
= 278 1
+ 51 51
+ 51 1386
+ 51 1387
+ 51 1388
+ 51 1389
+ 51 1390
+ 51 1391
* 0 17
* 17 0
+ 1393 1394
* 1395 17
+ 329 1361
* 1397 0
+ 1396 1398
+ 1399 278
= 1 1400
= 1400 1
+ 0 1392
spec 3 1392 715
+ 0 278
= 1405 2
+ 1391 51
= 1407 1
+ 1390 51
+ 51 1409
= 1410 190
= 1409 1
+ 1389 51
+ 51 1413
= 1414 190
= 1413 1
+ 1388 51
+ 51 1417
= 1418 190
= 1417 1
+ 1387 51
+ 51 1421
= 1422 190
= 1421 1
+ 1386 51
+ 51 1425
= 1426 190
+ 1386 1
+ 51 190
= 1428 1429
+ 51 5
+ 1431 1
+ 51 8
= 1432 1433
all 1434
spec 23 51 715
spec 1435 51 1436
spec 1430 51 1437
refl 1426
law 1439
subst 1427 1425 1387 1438 1440
+ 1387 1
+ 51 1428
= 1442 1443
spec 1435 1386 1436
spec 1444 51 1445
subst 1424 1426 1388 1441 1446
refl 1422
law 1448
subst 1423 1421 1388 1447 1449
+ 1388 1
+ 51 1442
= 1451 1452
spec 1435 1387 1436
spec 1453 51 1454
subst 1420 1422 1389 1450 1455
refl 1418
law 1457
subst 1419 1417 1389 1456 1458
+ 1389 1
+ 51 1451
= 1460 1461
spec 1435 1388 1436
spec 1462 51 1463
subst 1416 1418 1390 1459 1464
refl 1414
law 1466
subst 1415 1413 1390 1465 1467
+ 1390 1
+ 51 1460
= 1469 1470
spec 1435 1389 1436
spec 1471 51 1472
subst 1412 1414 1391 1468 1473
refl 1410
law 1475
subst 1411 1409 1391 1474 1476
+ 1391 1
+ 51 1469
= 1478 1479
spec 1435 1390 1436
spec 1480 51 1481
subst 1408 1410 1392 1477 1482
s 1391
= 1 1407
+ 1391 0
s 1486
= 1487 171
add0 1391
law 1489
refl 1487
law 1491
subst 1488 1486 1391 1490 1492
addS 1391 0
law 1494
subst 1408 1487 1484 1493 1495
refl 1407
law 1497
subst 1485 1407 1484 1496 1498
= 278 171
= 277 1
s 1390
= 1 1409
+ 1390 0
s 1504
= 1505 171
add0 1390
law 1507
refl 1505
law 1509
subst 1506 1504 1390 1508 1510
addS 1390 0
law 1512
subst 1412 1505 1502 1511 1513
refl 1409
law 1515
subst 1503 1409 1502 1514 1516
= 277 171
= 276 1
s 1389
= 1 1413
+ 1389 0
s 1522
= 1523 171
add0 1389
law 1525
refl 1523
law 1527
subst 1524 1522 1389 1526 1528
addS 1389 0
law 1530
subst 1416 1523 1520 1529 1531
refl 1413
law 1533
subst 1521 1413 1520 1532 1534
= 276 171
= 275 1
s 1388
= 1 1417
+ 1388 0
s 1540
= 1541 171
add0 1388
law 1543
refl 1541
law 1545
subst 1542 1540 1388 1544 1546
addS 1388 0
law 1548
subst 1420 1541 1538 1547 1549
refl 1417
law 1551
subst 1539 1417 1538 1550 1552
= 275 171
= 274 1
s 1387
= 1 1421
+ 1387 0
s 1558
= 1559 171
add0 1387
law 1561
refl 1559
law 1563
subst 1560 1558 1387 1562 1564
addS 1387 0
law 1566
subst 1424 1559 1556 1565 1567
refl 1421
law 1569
subst 1557 1421 1556 1568 1570
= 274 171
= 243 1
s 1386
= 1 1425
= 1425 1
+ 1386 0
s 1577
= 1578 171
add0 1386
law 1580
refl 1578
law 1582
subst 1579 1577 1386 1581 1583
addS 1386 0
law 1585
subst 1576 1578 1574 1584 1586
refl 1425
law 1588
subst 1575 1425 1574 1587 1589
= 243 171
= 1 1386
= 1386 1
+ 51 0
s 1594
= 1595 171
add0 51
law 1597
refl 1595
law 1599
subst 1596 1594 51 1598 1600
addS 51 0
law 1602
subst 1593 1595 242 1601 1603
refl 1386
law 1605
subst 1592 1386 242 1604 1606
refl 243
law 1608
subst 1591 242 1386 1607 1609
subst 1573 1574 1425 1590 1610
subst 1573 1425 1387 1438 1611
refl 274
law 1613
subst 1572 243 1387 1612 1614
subst 1555 1556 1421 1571 1615
subst 1555 1421 1388 1447 1616
refl 275
law 1618
subst 1554 274 1388 1617 1619
subst 1537 1538 1417 1553 1620
subst 1537 1417 1389 1456 1621
refl 276
law 1623
subst 1536 275 1389 1622 1624
subst 1519 1520 1413 1535 1625
subst 1519 1413 1390 1465 1626
refl 277
law 1628
subst 1518 276 1390 1627 1629
subst 1501 1502 1409 1517 1630
subst 1501 1409 1391 1474 1631
refl 278
law 1633
subst 1500 277 1391 1632 1634
subst 1385 1484 1407 1499 1635
subst 1385 1407 1392 1483 1636
refl 1405
law 1638
subst 1406 278 1392 1637 1639
+ 1 278
= 1400 1641
= 1399 1
+ 0 0
add0 0
law 1645
+ 0 1382
+ 0 1398
= 1648 2
= 1398 1
* 257 0
mul0 257
law 1652
* 1 0
= 1398 1654
= 1397 1
+ 257 0
add0 257
law 1658
+ 329 1
= 1397 1660
mul0 0
law 1662
refl 1381
law 1664
subst 1661 1361 0 1663 1665
subst 1656 1657 257 1659 1666
refl 1382
law 1668
subst 1655 1381 257 1667 1669
subst 1650 1651 0 1653 1670
refl 1647
law 1672
subst 1649 1382 0 1671 1673
+ 1 1398
= 1399 1675
= 1396 1
spec 49 5 715
* 1 17
= 1396 1679
= 1395 1
+ 0 1378
+ 0 1394
= 1683 2
mul0 5
law 1685
refl 1682
law 1687
subst 1684 1378 0 1686 1688
+ 1 1394
= 1395 1690
refl 1379
law 1692
subst 1691 1377 0 1678 1693
subst 1681 1682 1644 1689 1694
subst 1681 1644 0 1646 1695
refl 1380
law 1697
subst 1680 1379 0 1696 1698
subst 1677 1377 0 1678 1699
refl 1383
law 1701
subst 1676 1380 0 1700 1702
subst 1643 1647 1644 1674 1703
subst 1643 1644 0 1646 1704
refl 1384
law 1706
subst 1642 1383 0 1705 1707
subst 1402 1405 1403 1640 1708
subst 1402 1403 1392 1404 1709
subst 1401 1384 1392 1710 1707
subst 1385 1392 1384 1711 1637
= 1092 342
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
* 1381 5
* 1379 0
+ 1720 1721
= 330 1
* 5 257
* 1397 17
* 1395 0
+ 1725 1726
= 1 1727
= 1727 1
+ 1724 0
add0 1724
law 1731
+ 1724 1721
* 17 329
+ 1734 1726
+ 1734 1
= 1735 1736
= 1726 1
= 1726 1654
refl 1721
law 1740
subst 1739 1379 0 1696 1741
subst 1738 1361 0 1663 1742
refl 1733
law 1744
subst 1737 1721 0 1743 1745
+ 1 1726
= 1727 1747
= 1725 1
* 329 1
* 17 70
= 1750 1751
* 125 1
* 102 59
= 1753 1754
all 1755
spec 86 5 715
spec 1756 5 1757
spec 1752 5 1758
= 1725 1679
refl 1720
law 1761
subst 1760 1381 257 1667 1762
subst 1749 258 1724 1759 1763
refl 1722
law 1765
subst 1748 1720 1724 1764 1766
subst 1729 1733 1730 1746 1767
subst 1729 1730 1724 1732 1768
subst 1728 1722 1724 1769 1766
subst 1723 1724 1722 1770 1759
subst 1719 258 1722 1771 715
subst 1376 278 1384 1712 1772
subst 1356 0 1 1360 1773
intro 1774
intro 1775
mp 1330 715 715
mp 1337 1776 1777
mp 669 715 1778
intro 1779
+ 1347 51
+ 1781 332
= 1344 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
+ 1383 51
+ 1399 51
= 1 1791
= 1791 1
+ 0 51
spec 3 51 715
+ 1 51
= 1791 1796
refl 1790
law 1798
subst 1797 1383 0 1705 1799
subst 1793 1794 51 1795 1800
subst 1792 1790 51 1801 1799
= 1092 333
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
subst 1809 258 1722 1771 715
subst 1376 51 1790 1802 1810
subst 1789 0 1 1360 1811
mp 658 715 1812
intro 1813
dne 1814
intro 1815
mp 669 715 1816
intro 1817
mp 1330 1780 1818
intro 1819
dne 1820
intro 1821
spec 351 5 715
mp 1322 1823 715
mp 1338 1822 1824
intro 1825
+ 5 0
add0 5
law 1828
= 271 136
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
subst 1834 1 0 715 715
subst 328 1827 5 1829 1835
mp 1322 1826 1836
intro 1837
mp 621 715 715
mp 169 1838 1839
mp 669 715 1840
intro 1841
+ 329 582
* 1843 17
+ 403 419
* 1845 102
+ 1844 1846
+ 1847 301
* 1845 17
* 1843 102
+ 1849 1850
+ 1851 51
+ 1852 332
= 1848 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
= 1 17
refl 5
law 1862
subst 1861 5 0 715 1863
+ 1361 582
* 1865 0
* 102 0
* 0 102
+ 1867 1868
* 1869 102
+ 1866 1870
+ 1871 301
= 1872 689
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
+ 266 51
+ 1654 48
* 1881 0
+ 1361 262
* 1883 1
+ 1882 1884
+ 1885 51
+ 258 51
= 1887 1
* 1 262
+ 51 1889
+ 1378 1377
* 1891 0
+ 1361 257
* 1893 5
+ 1892 1894
+ 1895 51
= 1 1896
= 1896 1
+ 1889 51
+ 1724 1
+ 1 1724
= 1900 1901
spec 15 1889 715
spec 1902 51 1903
= 1896 1796
= 1895 1
+ 0 1889
spec 3 1889 715
+ 0 1884
+ 0 1894
= 1910 2
= 1894 1
* 5 59
= 259 1913
spec 86 1 715
spec 85 1 1915
spec 1914 1 1916
= 1894 64
= 1893 1
+ 0 262
spec 3 262 715
+ 1 257
= 1893 1922
refl 1883
law 1924
subst 1923 1361 0 1663 1925
subst 1919 1920 262 1921 1926
refl 1884
law 1928
subst 1918 1883 262 1927 1929
subst 1912 266 1889 1917 1930
refl 1909
law 1932
subst 1911 1884 1889 1931 1933
+ 1 1894
= 1895 1935
= 1892 1
= 1892 1654
= 1891 1
+ 0 48
+ 0 1377
= 1941 2
spec 49 1 715
refl 1940
law 1944
subst 1942 48 0 1943 1945
+ 1 1377
= 1891 1947
mul0 1
law 1949
refl 1881
law 1951
subst 1948 1654 0 1950 1952
subst 1939 1940 1644 1946 1953
subst 1939 1644 0 1646 1954
refl 1882
law 1956
subst 1938 1881 0 1955 1957
subst 1937 1361 0 1663 1958
refl 1885
law 1960
subst 1936 1882 0 1959 1961
subst 1906 1909 1907 1934 1962
subst 1906 1907 1889 1908 1963
refl 1886
law 1965
subst 1905 1885 1889 1964 1966
subst 1898 1899 1890 1904 1967
subst 1897 1886 1890 1968 1966
= 1887 1796
refl 1880
law 1971
subst 1970 266 1889 1917 1972
subst 1888 1899 1890 1904 1973
subst 1888 1890 1886 1969 1974
+ 752 51
+ 1976 332
= 1092 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
* 1883 0
* 1881 1
+ 1985 1986
* 1893 0
* 1891 5
+ 1988 1989
= 1 1990
= 1990 1
+ 0 1986
+ 0 1989
= 1994 2
= 1989 1
= 1989 64
refl 1986
law 1998
subst 1997 1881 0 1955 1999
subst 1996 48 0 1943 2000
refl 1993
law 2002
subst 1995 1986 0 2001 2003
+ 1 1989
= 1990 2005
= 1988 1
* 262 0
mul0 262
law 2009
= 1988 1654
refl 1985
law 2012
subst 2011 1883 262 1927 2013
subst 2007 2008 0 2010 2014
refl 1987
law 2016
subst 2006 1985 0 2015 2017
subst 1992 1993 1644 2004 2018
subst 1992 1644 0 1646 2019
subst 1991 1987 0 2020 2017
+ 278 51
+ 2022 301
+ 330 51
+ 2024 332
= 2023 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
+ 0 301
+ 2022 332
= 2033 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
= 2023 689
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 2033 689
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2048 2055
imp 2041 2056
= 2033 991
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 696 2055
imp 2064 2065
all 2066
spec 1087 0 1088
spec 2067 2022 2068
spec 2057 1880 2069
+ 0 332
= 2023 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
= 1092 2034
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2048 2085
spec 1109 2022 1110
spec 2086 0 2087
refl 0
law 2089
= 1092 2071
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 279 1
+ 51 1392
= 1 2022
= 2022 1
+ 1392 51
= 2102 1
+ 51 1407
= 2104 190
refl 2104
law 2106
subst 2105 1407 1392 1483 2107
+ 1392 1
+ 51 1478
= 2109 2110
spec 1435 1391 1436
spec 2111 51 2112
subst 2103 2104 2099 2108 2113
= 2022 1796
refl 2022
law 2116
subst 2115 278 1392 1637 2117
subst 2101 2102 2099 2114 2118
subst 2100 2022 2099 2119 2117
s 1392
= 1 2102
+ 1392 0
s 2123
= 2124 171
add0 1392
law 2126
refl 2124
law 2128
subst 2125 2123 1392 2127 2129
addS 1392 0
law 2131
subst 2103 2124 2121 2130 2132
refl 2102
law 2134
subst 2122 2102 2121 2133 2135
= 279 171
refl 279
law 2138
subst 2137 278 1392 1637 2139
subst 2098 2121 2102 2136 2140
subst 2098 2102 2099 2114 2141
subst 2098 2099 2022 2120 2142
spec 634 279 715
subst 2097 279 2022 2143 2144
subst 2048 0 0 2090 2145
mp 2078 2088 2146
mp 2041 2070 2147
+ 2024 301
= 2149 2034
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
+ 1976 301
= 2157 689
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 1984
spec 1109 1880 1110
spec 2165 2022 2166
+ 752 17
+ 2168 301
+ 278 17
+ 2170 332
= 2169 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 1337 2178
* 581 117
+ 2180 301
= 2181 991
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
+ 2180 17
+ 2189 301
= 2190 573
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2188 2197
all 2198
+ 387 301
= 2200 573
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 998 2207
all 2208
all 2209
spec 400 279 715
spec 2210 266 2211
spec 2199 278 2212
spec 2179 51 2213
mp 349 2214 715
mp 2156 2167 2215
mp 2032 2148 2216
subst 1984 0 1987 2021 2217
subst 1879 1880 1886 1975 2218
subst 1860 0 5 1864 2219
mp 658 715 2220
intro 2221
dne 2222
intro 2223
intro 2224
mp 341 715 715
mp 349 2225 2226
mp 669 715 2227
intro 2228
+ 1851 278
+ 2230 332
= 1848 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
+ 266 278
+ 1885 278
+ 258 278
= 2241 1
+ 51 1890
+ 51 2243
+ 51 2244
+ 51 2245
+ 51 2246
+ 51 2247
+ 51 2248
+ 1895 278
= 1 2250
= 2250 1
+ 1889 1392
+ 1724 1392
= 2254 1
+ 1889 1391
+ 51 2256
+ 1724 1391
+ 51 2258
= 2259 190
= 2258 1
+ 1889 1390
+ 51 2262
+ 1724 1390
+ 51 2264
= 2265 190
= 2264 1
+ 1889 1389
+ 51 2268
+ 1724 1389
+ 51 2270
= 2271 190
= 2270 1
+ 1889 1388
+ 51 2274
+ 1724 1388
+ 51 2276
= 2277 190
= 2276 1
+ 1889 1387
+ 51 2280
+ 1724 1387
+ 51 2282
= 2283 190
= 2282 1
+ 1889 1386
+ 51 2286
+ 1724 1386
+ 51 2288
= 2289 190
= 2288 1
+ 51 1899
+ 1724 51
+ 51 2293
= 2294 190
refl 2292
law 2296
subst 2295 1899 1890 1904 2297
+ 1724 190
+ 51 1900
= 2299 2300
+ 1734 8
+ 5 1736
= 2302 2303
all 2304
spec 34 1889 715
spec 2305 51 2306
spec 2301 51 2307
subst 2291 2292 2243 2298 2308
refl 2287
law 2310
subst 2290 2286 2243 2309 2311
spec 2301 1386 2307
subst 2285 2287 2244 2312 2313
refl 2281
law 2315
subst 2284 2280 2244 2314 2316
spec 2301 1387 2307
subst 2279 2281 2245 2317 2318
refl 2275
law 2320
subst 2278 2274 2245 2319 2321
spec 2301 1388 2307
subst 2273 2275 2246 2322 2323
refl 2269
law 2325
subst 2272 2268 2246 2324 2326
spec 2301 1389 2307
subst 2267 2269 2247 2327 2328
refl 2263
law 2330
subst 2266 2262 2247 2329 2331
spec 2301 1390 2307
subst 2261 2263 2248 2332 2333
refl 2257
law 2335
subst 2260 2256 2248 2334 2336
spec 2301 1391 2307
subst 2255 2257 2249 2337 2338
+ 1889 278
+ 1724 278
= 2341 1900
refl 2340
law 2343
subst 2342 278 1392 1637 2344
= 2250 1641
refl 2240
law 2347
subst 2346 1885 1889 1964 2348
subst 2252 2340 2253 2345 2349
subst 2252 2253 2249 2339 2350
subst 2251 2240 2249 2351 2348
= 2241 1641
refl 2239
law 2354
subst 2353 266 1889 1917 2355
subst 2242 2340 2253 2345 2356
subst 2242 2253 2249 2339 2357
subst 2242 2249 2240 2352 2358
+ 752 278
+ 2360 332
= 1092 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
+ 51 278
+ 2369 301
+ 330 278
+ 2371 332
= 2370 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
+ 2369 332
= 2033 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
= 2370 689
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 2055
imp 2387 2395
spec 2067 2369 2068
spec 2396 2239 2397
= 2370 2071
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
= 1092 2380
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2394 2412
spec 1109 2369 1110
spec 2413 0 2414
= 1 2369
= 2369 190
refl 2369
law 2418
subst 2417 278 1392 1637 2419
subst 2416 2369 2099 2420 2419
subst 2098 2099 2369 2421 2142
subst 2097 279 2369 2422 2144
subst 2394 0 0 2090 2423
mp 2405 2415 2424
mp 2387 2398 2425
+ 2371 301
= 2427 2380
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
+ 2360 301
= 2435 689
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 2368
spec 1109 2239 1110
spec 2443 2369 2444
+ 51 17
+ 2446 332
= 2169 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 1329 2454
spec 2199 51 2212
spec 2455 278 2456
mp 340 2457 715
mp 2434 2445 2458
mp 2379 2426 2459
subst 2368 0 1987 2021 2460
subst 1879 2239 2240 2359 2461
subst 2238 0 5 1864 2462
intro 2463
mp 669 715 2464
intro 2465
mp 341 2229 2466
intro 2467
dne 2468
intro 2469
spec 351 1 715
mp 328 2471 715
mp 350 2470 2472
intro 2473
spec 3 1 715
+ 5 17
= 271 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
subst 2481 5 0 715 715
subst 328 2 1 2475 2482
mp 328 2474 2483
mp 669 715 2484
intro 2485
mp 621 1842 2486
intro 2487
dne 2488
intro 2489
= 70 0
= 17 0
imp 2492 89
imp 2493 169
imp 2491 2494
spec 624 5 715
spec 2495 1 2496
mp 619 2497 715
mp 622 2490 2498
intro 2499
intro 2500
gen 2501
gen 2502
mp 673 1317 2503
intro 2504
+ 5 1378
+ 0 59
= 2506 2507
imp 2508 89
all 2509
imp 2510 89
spec 632 0 715
+ 1 1654
+ 0 52
= 2513 2514
spec 2509 51 715
= 2506 1
* 5 51
+ 0 2518
= 1 2519
= 2519 1
= 2519 2
spec 53 1 715
refl 2514
law 2524
subst 2522 52 1 2523 2525
subst 2521 2 1 2475 2526
subst 2520 2514 1 2527 2525
+ 1 0
add0 1
law 2530
= 2506 8
refl 2513
law 2533
subst 2532 1654 0 1950 2534
subst 2517 2529 1 2531 2535
subst 2517 1 2514 2528 2536
mp 2515 2516 2537
intro 2538
mp 2511 2512 2539
intro 2540
gen 2541
mp 635 2505 2542
intro 2543
= 0 59
= 0 1
imp 2546 89
imp 194 2547
spec 167 0 715
spec 2548 59 2549
= 190 102
imp 2551 89
all 2552
imp 2553 89
= 190 125
imp 2555 89
all 2556
imp 2557 89
imp 194 2558
imp 2554 2559
spec 617 5 715
spec 2560 1 2561
= 0 5
imp 2563 89
= 2 17
imp 2565 89
all 2566
imp 2567 89
imp 2547 194
imp 92 2569
spec 180 0 715
spec 2570 5 2571
spec 92 5 715
mp 2568 2572 2573
subst 169 0 5 715 2090
mp 620 715 2575
intro 2576
mp 2564 2574 2577
mp 610 2562 2578
spec 2570 1 2571
spec 92 1 715
mp 92 2580 2581
subst 169 0 1 715 2090
mp 169 715 2583
intro 2584
mp 2547 2582 2585
mp 194 2579 2586
mp 614 2550 2587
= 1 69
refl 59
law 2590
subst 2589 59 0 715 2591
mp 2545 2588 2592
intro 2593
dne 2594
mp 169 715 2595
intro 2596
mp 620 715 715
intro 2598
dne 2599
mp 169 715 2600
intro 2601
mp 621 2597 2602
intro 2603
dne 2604
intro 2605
intro 2606
gen 2607
gen 2608
mp 625 2544 2609
intro 2610
* 51 51
+ 2612 1
= 2613 69
imp 2614 89
all 2615
imp 2616 89
= 190 2612
imp 2618 89
all 2619
imp 2620 89
= 2613 5
imp 2622 89
all 2623
imp 2624 89
imp 2625 194
imp 2621 2626
imp 98 194
imp 610 2628
all 2629
spec 115 51 715
spec 2630 2612 2631
spec 2627 59 2632
= 51 2612
= 51 1
imp 2635 194
spec 100 51 715
spec 2636 2612 2637
= 1 2612
spec 56 51 715
refl 2612
law 2641
subst 2639 2612 51 2640 2642
mp 2634 2638 2643
mp 2621 2633 2644
= 2613 125
imp 2646 89
all 2647
imp 2648 89
imp 194 2649
imp 2554 2650
= 190 117
imp 2652 89
all 2653
imp 2654 89
* 51 17
+ 2656 1
= 2657 471
imp 2658 89
all 2659
imp 2660 89
imp 98 2661
imp 2655 2662
all 2663
= 2657 125
imp 2665 89
all 2666
imp 2667 89
imp 98 2668
imp 2554 2669
all 2670
all 2671
spec 134 51 715
spec 2672 5 2673
spec 2664 51 2674
spec 2651 1 2675
mp 610 2676 715
mp 194 2677 715
mp 2617 2645 2678
intro 2679
intro 2680
gen 2681
gen 2682
mp 618 2611 2683
intro 2684
+ 583 301
+ 587 329
+ 2687 332
= 2686 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
+ 741 301
+ 745 582
+ 2697 332
= 2696 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
* 582 17
+ 751 2706
+ 2707 332
= 748 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 547 2715
imp 2705 2716
+ 782 301
+ 785 102
+ 2719 332
= 2718 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
+ 353 17
+ 2728 332
= 931 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
+ 791 403
+ 2737 332
= 788 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2736 2745
imp 2727 2746
all 2747
+ 814 301
+ 818 102
+ 2750 332
= 2749 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 529 540
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
* 818 117
+ 815 2766
+ 2767 301
* 818 528
* 814 117
+ 2769 2770
+ 2771 403
+ 2772 332
= 2768 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2765 2780
imp 2758 2781
all 2782
all 2783
v n8
* 2785 2785
+ 2786 813
+ 2787 301
* 528 2785
* 2785 528
+ 2789 2790
+ 2791 102
+ 2792 332
= 2788 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
* 2787 353
* 2791 117
+ 2801 2802
+ 2803 301
* 2791 353
* 2787 117
+ 2805 2806
+ 2807 403
+ 2808 332
= 2804 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 547 2816
imp 2800 2817
all 2818
all 2819
all 2820
v n9
* 2822 2822
+ 2823 2786
+ 2824 301
= 2825 531
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
* 2824 353
+ 2833 549
+ 2834 301
* 2824 117
+ 552 2836
+ 2837 403
+ 2838 332
= 2835 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 547 2846
imp 2832 2847
all 2848
all 2849
all 2850
all 2851
spec 570 843 715
spec 2852 841 2853
spec 2821 17 2854
spec 2784 5 2855
spec 2748 262 2856
spec 2717 1 2857
+ 745 403
+ 2859 332
= 2696 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 547 2867
imp 687 2868
+ 511 332
= 931 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
+ 785 403
+ 2878 332
= 2718 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2736 2886
imp 2877 2887
all 2888
+ 813 549
+ 2890 301
+ 816 553
+ 2892 403
+ 2893 332
= 2891 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2765 2901
imp 538 2902
all 2903
all 2904
+ 2785 301
+ 528 102
+ 2907 332
= 2906 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
* 2785 353
+ 2916 553
+ 2917 301
* 2785 117
+ 548 2919
+ 2920 403
+ 2921 332
= 2918 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 547 2929
imp 2915 2930
all 2931
all 2932
all 2933
+ 2822 301
= 2935 531
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
* 2822 353
+ 2943 549
+ 2944 301
* 2822 117
+ 552 2946
+ 2947 403
+ 2948 332
= 2945 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 547 2956
imp 2942 2957
all 2958
all 2959
all 2960
all 2961
spec 570 17 715
spec 2962 5 2963
spec 2934 17 2964
spec 2905 5 2965
spec 2889 1 2966
spec 2869 1 2967
mp 580 2968 715
mp 580 2969 715
mp 2695 2858 2970
mp 580 2971 715
intro 2972
gen 2973
gen 2974
gen 2975
mp 606 2685 2976
intro 2977
* 530 387
+ 2979 549
+ 2980 301
= 2981 556
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
+ 2980 332
= 551 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
* 2785 433
+ 2997 548
+ 2998 301
+ 528 117
* 3000 511
+ 3001 548
+ 3002 332
= 2999 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
+ 3002 301
= 3011 689
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
= 2999 689
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3018 3025
imp 3010 3026
+ 586 885
+ 3028 59
* 2822 528
+ 3030 2997
+ 3031 301
= 3032 991
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
= 3032 689
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 696 3046
imp 3039 3047
all 3048
* 876 25
+ 3050 123
+ 454 123
spec 1087 3052 1088
spec 3049 3051 3053
spec 3027 3029 3054
+ 548 301
+ 2979 332
= 3056 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
+ 2997 301
+ 3001 332
= 3065 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
+ 2997 17
+ 3074 301
+ 3001 17
+ 3076 332
= 3075 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3073 3084
+ 3030 301
= 3086 991
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
+ 3030 17
+ 3094 301
= 3095 573
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3093 3102
all 3103
spec 2210 454 2211
spec 3104 3050 3105
spec 3085 123 3106
+ 3000 332
= 2906 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
* 3000 17
+ 3116 332
= 3065 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 1048 3124
imp 3115 3125
+ 2785 353
+ 3127 332
= 2935 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
* 2822 102
+ 3136 301
* 3127 17
+ 3138 332
= 3137 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 696 3146
imp 3135 3147
all 3148
v n10
+ 3150 301
+ 117 332
= 3151 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
* 3150 102
+ 3160 301
+ 123 332
= 3161 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 696 3169
imp 3159 3170
all 3171
all 3172
= 539 3152
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
+ 454 301
= 3181 3162
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 696 3188
imp 3180 3189
all 3190
all 3191
all 3192
spec 469 279 715
spec 3193 353 3194
spec 3173 876 3195
spec 3149 102 3196
spec 3126 25 3197
mp 538 3198 715
mp 547 3199 715
mp 3064 3107 3200
mp 2996 3055 3201
+ 555 301
= 3203 2989
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
+ 817 2916
+ 3211 586
+ 3212 301
= 3213 689
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
+ 3212 332
= 1092 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3220 3228
spec 1109 3029 1110
spec 3229 3051 3230
* 117 25
* 876 17
+ 3232 3233
+ 3234 59
* 353 136
* 2728 102
+ 3236 3237
+ 3238 69
= 3239 1
* 1 117
+ 417 417
+ 840 3242
+ 3241 3243
+ 64 3244
* 2728 136
+ 3246 454
= 1 3247
= 3247 1
+ 840 417
+ 3241 3250
+ 64 3251
+ 3252 417
* 102 353
+ 419 3254
+ 1239 3255
+ 840 3256
+ 3257 3254
= 3258 1
+ 3251 417
+ 64 3260
+ 3256 3254
+ 840 3262
+ 840 1
= 3263 3264
= 3262 1
+ 3250 417
+ 3241 3267
+ 3255 3254
+ 1239 3269
+ 1239 1
= 3270 3271
+ 3255 1
+ 3254 1
+ 419 3274
= 3273 3275
+ 585 5
+ 3277 1
+ 585 8
= 3278 3279
all 3280
spec 23 840 715
spec 3281 417 3282
spec 3276 417 3283
refl 3268
law 3285
subst 3272 3267 3243 3284 3286
+ 3256 1
+ 1239 3273
= 3288 3289
+ 1243 5
+ 3291 1
+ 1243 8
= 3292 3293
all 3294
spec 23 3241 715
spec 3295 3250 3296
spec 3290 417 3297
subst 3266 3268 3244 3287 3298
refl 3261
law 3300
subst 3265 3260 3244 3299 3301
+ 3257 1
+ 840 3288
= 3303 3304
+ 419 5
+ 3306 1
+ 419 8
= 3307 3308
all 3309
spec 23 64 715
spec 3310 3251 3311
spec 3305 417 3312
subst 3259 3261 3245 3302 3313
+ 3252 123
+ 3257 454
= 3316 3303
= 356 1171
spec 66 117 715
spec 3318 17 3319
refl 3315
law 3321
subst 3317 123 417 3320 3322
+ 1 454
= 3247 3324
= 3246 1
+ 5 117
* 3327 42
+ 5 102
* 1000 3329
= 3330 1
+ 64 840
+ 3241 417
+ 3332 3333
+ 840 419
+ 1239 3254
+ 3335 3336
= 3337 1
+ 840 3333
+ 64 3339
+ 419 3336
+ 840 3341
= 3342 3264
+ 419 3271
+ 419 1
+ 1239 3345
= 3344 3346
+ 585 1
+ 5 3348
= 3279 3349
all 3350
spec 34 840 715
spec 3351 3241 3352
spec 3347 417 3353
refl 3340
law 3355
subst 3343 3339 3251 3354 3356
+ 3335 1
+ 840 3345
= 3358 3359
spec 3310 840 3311
spec 3360 3333 3361
subst 3338 3340 3252 3357 3362
* 5 42
* 117 42
+ 3364 3365
* 17 3329
* 353 3329
+ 3367 3368
= 3369 1
+ 3332 3365
+ 3335 3368
= 3372 3358
= 3368 1
+ 473 123
+ 354 454
= 3376 1
+ 3241 123
+ 1239 454
= 3379 3271
refl 3378
law 3381
subst 3380 123 417 3320 3382
= 3376 3324
spec 3318 1 3319
refl 3375
law 3386
subst 3384 473 3241 3385 3387
subst 3377 3378 3333 3383 3388
* 353 8
+ 354 356
= 3390 3391
* 433 8
+ 434 436
= 3393 3394
all 3395
spec 74 117 715
spec 3396 1 3397
spec 3392 17 3398
subst 3374 3375 3333 3389 3399
refl 3371
law 3401
subst 3373 3365 3333 3400 3402
+ 1 3368
= 3369 3404
= 3367 1
+ 59 840
+ 69 419
+ 1 419
= 3408 3409
= 70 1679
spec 66 5 715
spec 3411 1 3412
refl 3407
law 3414
subst 3410 59 64 3413 3415
* 102 8
+ 125 874
= 3417 3418
all 3419
spec 74 5 715
spec 3420 1 3421
spec 72 17 3422
subst 3406 3407 3332 3416 3423
refl 3366
law 3425
subst 3405 3364 3332 3424 3426
subst 3370 3371 3334 3403 3427
* 1000 1
+ 70 356
= 3429 3430
* 136 1
+ 874 59
= 3432 3433
all 3434
spec 80 5 715
spec 3435 117 3436
spec 3431 42 3437
subst 3331 3366 3334 3428 3438
subst 3331 3334 3252 3363 3439
* 3327 25
* 1000 136
= 3442 3429
+ 1 102
= 103 3444
spec 15 17 715
spec 3445 1 3446
refl 3441
law 3448
subst 3443 25 42 3447 3449
* 1 136
= 3246 3451
spec 1261 5 1262
refl 3050
law 3454
subst 3452 876 3327 3453 3455
subst 3326 3441 3328 3450 3456
subst 3326 3328 3252 3440 3457
refl 3051
law 3459
subst 3325 3050 3252 3458 3460
subst 3249 3315 3253 3323 3461
subst 3249 3253 3245 3314 3462
subst 3248 3051 3245 3463 3460
+ 3244 64
+ 3254 3254
+ 419 3466
+ 1239 3467
+ 3468 840
= 3469 1
+ 64 3243
+ 3241 3471
+ 1239 3264
+ 840 3271
= 3473 3474
+ 5 1248
= 3293 3476
all 3477
spec 34 3241 715
spec 3478 64 3479
spec 3475 3243 3480
+ 3243 64
+ 3241 3482
+ 3467 840
+ 1239 3484
= 3485 3271
= 3484 1
+ 64 3242
+ 840 3488
+ 419 3264
= 3490 3359
spec 3351 64 3352
spec 3491 3242 3492
+ 3242 64
+ 840 3494
+ 3466 840
+ 419 3496
= 3497 3345
= 3496 1
+ 64 417
+ 417 3500
+ 3254 3264
+ 840 3274
= 3502 3503
* 117 433
+ 3505 8
+ 3505 1
+ 5 3507
= 3506 3508
all 3509
spec 34 417 715
spec 3510 64 3511
spec 3504 417 3512
+ 417 64
+ 417 3514
+ 3254 840
+ 3254 3516
= 3517 3274
+ 1 3254
= 3274 3519
spec 15 417 715
spec 3520 64 3521
refl 3515
law 3523
subst 3518 3514 3500 3522 3524
+ 3466 1
+ 3254 3274
= 3526 3527
+ 3505 5
+ 3529 1
= 3530 3506
all 3531
spec 23 417 715
spec 3532 417 3533
spec 3528 64 3534
subst 3499 3515 3501 3525 3535
subst 3499 3501 3488 3513 3536
refl 3495
law 3538
subst 3498 3494 3488 3537 3539
+ 3467 1
+ 419 3526
= 3541 3542
spec 3281 3242 3282
spec 3543 64 3544
subst 3487 3495 3489 3540 3545
subst 3487 3489 3471 3493 3546
refl 3483
law 3548
subst 3486 3482 3471 3547 3549
+ 3468 1
+ 1239 3541
= 3551 3552
spec 3295 3243 3296
spec 3553 64 3554
subst 3470 3483 3472 3550 3555
subst 3470 3472 3245 3481 3556
+ 3244 59
+ 3468 69
= 3559 3551
refl 3558
law 3561
subst 3560 59 64 3413 3562
+ 1 69
= 3239 3564
= 3238 1
+ 3333 3250
+ 3336 3255
= 3568 1
+ 417 3250
+ 3241 3570
+ 3254 3255
+ 1239 3572
= 3573 3271
+ 3254 3345
= 3575 3275
spec 3510 840 3511
spec 3576 417 3577
refl 3571
law 3579
subst 3574 3570 3243 3578 3580
+ 3336 1
+ 1239 3274
= 3582 3583
spec 3295 417 3296
spec 3584 3250 3585
subst 3569 3571 3244 3581 3586
+ 3333 3233
+ 3336 3237
= 3589 3582
= 3237 1
* 3327 17
* 1000 102
= 3593 1
+ 840 123
+ 419 454
= 3596 3345
refl 3595
law 3598
subst 3597 123 417 3320 3599
spec 3431 17 3437
subst 3594 3595 3250 3600 3601
* 1 102
= 3237 3603
refl 3233
law 3605
subst 3604 876 3327 3453 3606
subst 3591 3592 3250 3602 3607
refl 3588
law 3609
subst 3590 3233 3250 3608 3610
+ 1 3237
= 3238 3612
= 3236 1
= 3236 356
refl 3232
law 3616
subst 3615 25 42 3447 3617
subst 3614 3365 3333 3400 3618
refl 3234
law 3620
subst 3613 3232 3333 3619 3621
subst 3566 3588 3567 3611 3622
subst 3566 3567 3244 3587 3623
refl 3235
law 3625
subst 3565 3234 3244 3624 3626
subst 3240 3558 3465 3563 3627
subst 3240 3465 3245 3557 3628
subst 3240 3245 3051 3464 3629
* 528 511
* 3000 353
+ 3631 3632
+ 3633 586
+ 3634 332
= 1092 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
refl 3029
law 3643
+ 554 301
* 433 387
* 530 117
+ 3646 3647
+ 3648 332
= 3645 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
+ 3211 301
+ 3633 332
= 3657 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
+ 3211 17
+ 3666 301
+ 3633 17
+ 3668 332
= 3667 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3665 3676
* 2822 433
+ 2790 3678
+ 3679 301
= 3680 991
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
+ 3679 17
+ 3688 301
= 3689 573
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3687 3696
all 3697
spec 2210 3028 2211
spec 3698 3234 3699
spec 3677 59 3700
+ 553 301
+ 3647 332
= 3702 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
+ 552 301
+ 3646 332
= 3711 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
+ 817 301
+ 3631 332
= 3720 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
+ 2916 301
= 3729 689
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
+ 3631 17
+ 3737 332
= 3657 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3736 3745
imp 3728 3746
+ 2790 301
+ 433 117
* 2785 3749
+ 3750 332
= 3748 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
+ 2790 102
+ 3759 301
+ 3750 17
+ 3761 332
= 3760 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 696 3769
imp 3758 3770
all 3771
* 2822 2785
+ 3773 301
= 3774 3152
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
+ 3773 102
+ 3782 301
= 3783 540
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 696 3790
imp 3781 3791
all 3792
all 3793
+ 511 301
= 3795 540
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 696 3802
imp 3180 3803
all 3804
all 3805
all 3806
spec 526 279 715
spec 3807 586 3808
spec 3794 3232 3809
spec 3772 885 3810
spec 3747 3233 3811
+ 1243 301
* 17 511
+ 3814 332
= 3813 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 2877 3822
= 529 991
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
* 17 528
+ 3831 301
+ 419 332
= 3832 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3830 3840
all 3841
+ 417 301
= 3843 3833
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 998 3850
all 3851
all 3852
spec 431 279 715
spec 3853 102 3854
spec 3842 25 3855
spec 3823 117 3856
mp 547 3857 715
mp 3719 3812 3858
* 2785 17
+ 3860 301
= 3861 3117
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3115 3868
= 2935 991
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
* 2822 17
+ 3877 301
+ 403 332
= 3878 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3876 3886
all 3887
+ 123 301
= 3889 3879
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 998 3896
all 3897
all 3898
spec 415 279 715
spec 3899 353 3900
spec 3888 876 3901
spec 3869 17 3902
mp 538 3903 715
mp 3710 3859 3904
mp 3656 3701 3905
subst 3642 3029 3029 3644 3906
subst 3220 3235 3051 3630 3907
mp 3210 3231 3908
mp 2988 3202 3909
intro 3910
intro 3911
gen 3912
gen 3913
gen 3914
gen 3915
gen 3916
gen 3917
mp 571 2978 3918
intro 3919
+ 679 434
= 3921 513
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
+ 679 436
= 512 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
+ 3749 1125
+ 1032 1127
= 3937 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
+ 1032 1125
+ 17 1127
= 3946 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
= 3937 3947
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3954 3961
imp 3945 3962
+ 528 353
* 2785 5
+ 3964 3965
* 2785 1
+ 102 3967
= 3966 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
+ 102 3965
+ 17 3967
= 3976 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
= 3966 3977
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3984 3991
imp 3975 3992
all 3993
* 2822 5
+ 117 3995
* 2822 1
+ 102 3997
= 3996 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
+ 102 3995
+ 17 3997
= 4006 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
= 3996 4007
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4014 4021
imp 4005 4022
all 4023
all 4024
spec 385 117 715
spec 4025 136 4026
spec 3994 18 4027
spec 3963 25 4028
+ 433 17
+ 4030 1125
+ 2728 1127
= 4031 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 1135 4039
+ 528 3965
= 4041 3968
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
+ 528 17
+ 4049 3965
+ 304 3967
= 4050 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4048 4058
all 4059
+ 387 3995
+ 304 3997
= 4061 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4005 4069
all 4070
all 4071
spec 400 117 715
spec 4072 102 4073
spec 4060 17 4074
spec 4040 5 4075
mp 444 4076 715
mp 3936 4029 4077
+ 117 1125
+ 102 1127
= 4079 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
+ 495 1125
+ 497 1127
= 4088 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4087 4096
+ 353 3965
= 4098 3968
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
+ 1000 3965
+ 497 3967
= 4106 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4105 4114
all 4115
+ 495 3995
+ 497 3997
= 4117 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4005 4125
all 4126
all 4127
spec 509 117 715
spec 4128 5 4129
spec 4116 1 4130
spec 4097 17 4131
mp 453 4132 715
mp 3928 4078 4133
intro 4134
intro 4135
gen 4136
gen 4137
gen 4138
gen 4139
gen 4140
mp 527 3920 4141
intro 4142
+ 1165 434
+ 1168 436
= 4144 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
+ 117 433
+ 4153 1125
+ 117 353
+ 4155 1127
= 4154 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
= 1166 4145
imp 4164 89
all 4165
imp 4166 89
spec 4161 5 715
spec 4165 1 715
= 1 1169
subst 4170 498 1172 1236 1234
subst 1175 1172 498 4171 1209
subst 1281 355 357 715 1289
subst 1164 1145 498 4172 4173
= 1 1163
subst 4175 1144 1240 1291 1289
subst 1167 1240 1144 4176 1279
subst 1167 1144 498 4174 4177
mp 499 4169 4178
intro 4179
mp 4167 4168 4180
intro 4181
mp 4163 715 4182
intro 4183
gen 4184
mp 360 715 4185
intro 4186
dne 4187
mp 4152 715 4188
intro 4189
gen 4190
mp 363 715 4191
intro 4192
dne 4193
intro 4194
gen 4195
gen 4196
gen 4197
gen 4198
mp 510 4143 4199
intro 4200
+ 117 356
= 365 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
+ 353 436
= 1148 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
spec 4215 1 715
= 474 472
spec 4204 5 715
+ 117 885
= 1 4221
refl 472
law 4223
subst 4222 472 474 715 4224
mp 4219 4220 4225
intro 4226
mp 4206 4218 4227
intro 4228
mp 4217 715 4229
intro 4230
gen 4231
mp 477 715 4232
intro 4233
dne 4234
mp 4209 715 4235
intro 4236
gen 4237
mp 480 715 4238
intro 4239
dne 4240
intro 4241
gen 4242
gen 4243
gen 4244
mp 494 4201 4245
intro 4246
+ 586 434
= 4248 456
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
+ 586 436
= 455 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
+ 549 1125
+ 744 1127
= 4264 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
+ 744 1125
= 4273 3947
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 4264 3947
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4280 4287
imp 4272 4288
+ 548 3965
= 4290 3968
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
= 4290 3977
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 3984 4304
imp 4297 4305
all 4306
spec 4025 125 4026
spec 4307 69 4308
spec 4289 70 4309
+ 1136 1125
+ 885 1127
= 4311 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 1135 4319
* 528 17
+ 4321 3965
+ 403 3967
= 4322 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4048 4330
all 4331
+ 123 3995
+ 403 3997
= 4333 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4005 4341
all 4342
all 4343
spec 415 117 715
spec 4344 102 4345
spec 4332 17 4346
spec 4320 5 4347
mp 444 4348 715
mp 4263 4310 4349
+ 417 1125
+ 419 1127
= 4351 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4087 4359
+ 884 3965
+ 419 3967
= 4361 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4105 4369
all 4370
+ 417 3995
+ 419 3997
= 4372 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4005 4380
all 4381
all 4382
spec 431 117 715
spec 4383 5 4384
spec 4371 1 4385
spec 4360 17 4386
mp 453 4387 715
mp 4255 4350 4388
intro 4389
intro 4390
gen 4391
gen 4392
gen 4393
gen 4394
gen 4395
mp 470 4247 4396
intro 4397
+ 3254 434
+ 585 436
= 4399 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
+ 3505 1125
+ 743 1127
= 4408 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
* 433 403
+ 3254 4417
= 4418 4400
imp 4419 89
all 4420
imp 4421 89
spec 4414 69 715
* 353 69
+ 417 4424
* 353 70
+ 419 4426
= 4425 4427
spec 4420 70 715
= 4418 1
* 17 355
* 102 1137
= 4432 1
* 17 357
* 102 1148
= 4435 1
* 1 884
+ 4437 419
* 433 125
+ 585 4439
= 1 4440
= 4440 1
+ 419 4437
+ 1 585
= 3348 4444
spec 15 419 715
spec 4445 4437 4446
= 4440 3348
= 4439 1
* 353 1679
* 5 102
* 433 4451
= 4452 1
* 1 885
* 5 942
= 4455 59
spec 1199 17 1200
refl 4454
law 4458
subst 4456 885 884 4457 4459
* 1171 17
* 1178 1
* 5 436
= 4462 4463
spec 85 353 1915
spec 4464 17 4465
* 356 17
* 434 102
= 4468 3603
refl 4467
law 4470
subst 4469 356 1171 1201 4471
= 1 4468
* 434 1
* 433 59
= 4474 4475
* 1125 1
* 528 59
= 4477 4478
all 4479
spec 86 353 715
spec 4480 1 4481
spec 4476 17 4482
subst 4473 4467 4450 4483 4471
subst 4453 4467 4461 4472 4484
subst 4453 4461 4454 4466 4485
subst 4453 4454 4437 4460 4486
= 4439 436
= 874 3603
spec 66 17 715
spec 4489 1 4490
refl 4426
law 4492
subst 4488 70 1679 4491 4493
subst 4449 4450 4437 4487 4494
refl 4427
law 4496
subst 4448 4426 4437 4495 4497
subst 4442 4443 4438 4447 4498
subst 4441 4427 4438 4499 4497
* 17 1176
+ 1178 117
* 102 4502
= 4503 1
* 17 1171
+ 4505 419
* 102 1178
+ 4507 585
= 4508 4444
= 4507 1
* 1679 353
* 4451 1
* 5 874
= 4512 4513
spec 85 17 1915
spec 4514 353 4515
* 70 353
* 125 433
= 4518 1198
refl 4517
law 4520
subst 4519 70 1679 4491 4521
= 1 4518
* 471 1
* 117 59
= 4524 4525
all 4526
spec 86 17 715
spec 4527 1 4528
spec 1755 353 4529
subst 4523 4517 4505 4530 4521
subst 4510 4517 4511 4522 4531
subst 4510 4511 4437 4516 4532
refl 4506
law 4534
subst 4509 4505 4437 4533 4535
* 102 1179
+ 4507 874
= 4537 4538
* 117 8
+ 471 473
= 4540 4541
all 4542
spec 74 17 715
spec 4543 1171 4544
spec 4539 102 4545
subst 4504 4506 4438 4536 4546
= 4435 874
refl 4434
law 4549
subst 4548 357 1176 1205 4550
subst 4436 4501 4438 4547 4551
subst 4436 4438 4427 4500 4552
= 4432 874
refl 4431
law 4555
subst 4554 355 357 715 4556
subst 4433 4434 4427 4553 4557
* 5 884
+ 4559 417
= 1 4432
* 17 1246
+ 1243 353
* 102 4563
= 4564 1
* 17 1239
+ 4566 417
* 102 1243
+ 4568 3254
= 4569 3519
= 4568 1
* 840 353
* 419 1
* 17 874
= 4573 4574
spec 1756 17 1757
spec 4575 353 4576
* 69 353
* 403 433
= 4579 1198
spec 4489 5 4490
refl 4578
law 4582
subst 4580 69 840 4581 4583
= 1 4579
* 403 1
* 102 70
= 4586 4587
spec 4527 5 4528
spec 4588 353 4589
subst 4585 4578 4566 4590 4583
subst 4571 4578 4572 4584 4591
subst 4571 4572 4559 4577 4592
refl 4567
law 4594
subst 4570 4566 4559 4593 4595
* 102 1248
+ 4568 874
= 4597 4598
spec 4543 1239 4544
spec 4599 117 4600
subst 4565 4567 4560 4596 4601
subst 4554 355 1246 1287 4556
subst 4433 4562 4560 4602 4603
subst 4561 4431 4560 4604 4556
+ 417 4559
spec 3520 4559 3521
= 4418 3274
= 4417 1
* 353 840
* 433 419
= 4611 1
* 5 885
* 17 942
= 4614 70
refl 4613
law 4616
subst 4615 885 884 4457 4617
* 1239 17
* 1243 1
* 17 436
= 4620 4621
spec 1756 353 1757
spec 4622 17 4623
* 354 17
* 1136 102
= 4626 3603
refl 4625
law 4628
subst 4627 354 1239 1275 4629
= 1 4626
* 1136 1
* 433 70
= 4632 4633
spec 4480 5 4481
spec 4634 17 4635
subst 4631 4625 4610 4636 4629
subst 4612 4625 4619 4630 4637
subst 4612 4619 4613 4624 4638
subst 4612 4613 4559 4618 4639
= 4417 436
refl 4424
law 4642
subst 4641 69 840 4581 4643
subst 4609 4610 4559 4640 4644
refl 4425
law 4646
subst 4608 4424 4559 4645 4647
subst 4430 4606 4560 4607 4648
subst 4430 4560 4431 4605 4649
subst 4430 4431 4427 4558 4650
mp 4428 4429 4651
intro 4652
mp 4422 4423 4653
intro 4654
mp 4416 715 4655
intro 4656
gen 4657
mp 360 715 4658
intro 4659
dne 4660
mp 4407 715 4661
intro 4662
gen 4663
mp 363 715 4664
intro 4665
dne 4666
intro 4667
gen 4668
gen 4669
gen 4670
gen 4671
mp 432 4398 4672
intro 4673
+ 454 4417
= 4675 4256
imp 4676 89
all 4677
imp 4678 89
spec 4270 69 715
+ 123 4424
+ 403 4426
= 4681 4682
spec 4677 70 715
= 4675 1
* 355 17
* 1137 102
= 4687 1
* 357 17
* 1148 102
= 4690 1
+ 586 4439
= 1 4692
= 4692 1
+ 1 4439
= 4692 4695
= 473 3241
spec 66 102 715
spec 4697 17 4698
refl 4682
law 4700
subst 4696 403 419 4699 4701
subst 4694 4427 4443 4498 4702
subst 4694 4443 4438 4447 4703
subst 4693 4682 4438 4704 4701
* 1176 17
* 4502 102
= 4707 1
+ 4461 403
* 1178 102
+ 4710 586
= 4711 1
+ 4437 403
* 5 941
+ 4714 586
+ 4714 1
= 4715 4716
refl 4713
law 4718
subst 4717 403 419 4699 4719
+ 1 586
= 4711 4721
= 4710 1
subst 4723 4454 4437 4460 4466
refl 4709
law 4725
subst 4722 4461 4437 4724 4726
subst 4712 4713 4438 4720 4727
* 4502 1
+ 4462 473
= 4729 4730
+ 3831 5
* 4732 1
* 3831 1
+ 4734 59
= 4733 4735
all 4736
spec 80 1171 715
spec 4737 102 4738
spec 4731 17 4739
subst 4708 4709 4438 4728 4740
= 4690 3603
refl 4689
law 4743
subst 4742 357 1176 1205 4744
subst 4691 4706 4438 4741 4745
subst 4691 4438 4682 4705 4746
= 4687 3603
refl 4686
law 4749
subst 4748 355 357 715 4750
subst 4688 4689 4682 4747 4751
= 1 4687
* 1246 17
* 4563 102
= 4755 1
+ 4619 123
* 1243 102
+ 4758 454
= 4759 1
+ 4559 123
* 17 941
+ 4762 454
+ 4762 1
= 4763 4764
refl 4761
law 4766
subst 4765 123 417 3320 4767
= 4759 3324
= 4758 1
subst 4770 4613 4559 4618 4624
refl 4757
law 4772
subst 4769 4619 4559 4771 4773
subst 4760 4761 4560 4768 4774
* 4563 1
+ 4620 356
= 4776 4777
* 102 528
+ 4779 5
* 4780 1
* 4779 1
+ 4782 59
= 4781 4783
all 4784
spec 80 1239 715
spec 4785 117 4786
spec 4778 17 4787
subst 4756 4757 4560 4775 4788
subst 4748 355 1246 1287 4750
subst 4688 4754 4560 4789 4790
subst 4753 4686 4560 4791 4750
+ 1 4417
= 4675 4793
refl 4681
law 4795
subst 4794 123 417 3320 4796
subst 4685 4425 4606 4648 4797
subst 4685 4606 4560 4607 4798
subst 4685 4560 4686 4792 4799
subst 4685 4686 4682 4752 4800
mp 4683 4684 4801
intro 4802
mp 4679 4680 4803
intro 4804
mp 4272 715 4805
intro 4806
gen 4807
mp 360 715 4808
intro 4809
dne 4810
mp 4263 715 4811
intro 4812
gen 4813
mp 363 715 4814
intro 4815
dne 4816
intro 4817
gen 4818
gen 4819
gen 4820
gen 4821
mp 416 4674 4822
intro 4823
+ 511 1136
= 4825 3929
imp 4826 89
all 4827
imp 4828 89
spec 3943 5 715
spec 4827 1 715
= 4825 1
+ 355 17
+ 1137 102
= 4834 1
+ 357 17
+ 1148 102
= 4837 1
= 1 3921
= 3921 1
+ 1 434
= 3921 4841
spec 1194 17 1195
refl 389
law 4844
subst 4842 304 497 4843 4845
subst 4840 498 1211 1235 4846
subst 4840 1211 1172 1231 4847
subst 4839 389 1172 4848 4845
+ 1176 17
+ 4502 102
= 4851 1
+ 1171 304
+ 1178 679
= 4854 1179
refl 4853
law 4856
subst 4855 304 497 4843 4857
+ 4502 1
+ 1178 118
= 4859 4860
+ 4732 1
+ 3831 8
= 4862 4863
all 4864
spec 23 1171 715
spec 4865 102 4866
spec 4861 17 4867
subst 4852 4853 1172 4858 4868
= 4837 3444
refl 4836
law 4871
subst 4870 357 1176 1205 4872
subst 4838 4850 1172 4869 4873
subst 4838 1172 389 4849 4874
= 4834 3444
refl 4833
law 4877
subst 4876 355 357 715 4878
subst 4835 4836 389 4875 4879
= 1 4834
+ 1246 17
+ 4563 102
= 4883 1
+ 1239 387
+ 1243 511
= 4886 1248
spec 1261 17 1262
refl 4885
law 4889
subst 4887 387 495 4888 4890
+ 4563 1
+ 1243 1259
= 4892 4893
+ 4780 1
+ 4779 8
= 4895 4896
all 4897
spec 23 1239 715
spec 4898 117 4899
spec 4894 17 4900
subst 4884 4885 1240 4891 4901
subst 4876 355 1246 1287 4878
subst 4835 4882 1240 4902 4903
subst 4881 4833 1240 4904 4878
+ 1 1136
= 4825 4906
refl 388
law 4908
subst 4907 387 495 4888 4909
subst 4832 496 1242 1278 4910
subst 4832 1242 1240 1273 4911
subst 4832 1240 4833 4905 4912
subst 4832 4833 389 4880 4913
mp 390 4831 4914
intro 4915
mp 4829 4830 4916
intro 4917
mp 3945 715 4918
intro 4919
gen 4920
mp 360 715 4921
intro 4922
dne 4923
mp 3936 715 4924
intro 4925
gen 4926
mp 363 715 4927
intro 4928
dne 4929
intro 4930
gen 4931
gen 4932
gen 4933
gen 4934
mp 401 4824 4935
intro 4936
+ 102 436
= 435 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
+ 117 1127
= 1126 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
+ 353 1125
= 4954 4946
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
+ 353 3967
= 4041 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
+ 2785 3995
+ 433 3997
= 4969 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
* 2785 387
+ 528 4978
= 4979 4961
imp 4980 89
all 4981
imp 4982 89
spec 4975 136 715
* 528 136
+ 433 4985
* 528 25
+ 117 4987
= 4986 4988
spec 4981 25 715
= 4979 1
+ 1154 1125
+ 528 2919
+ 4993 3860
= 4994 1
+ 353 4321
+ 4996 1125
* 2785 102
+ 433 4998
+ 4999 3860
= 5000 1
+ 4954 4321
+ 433 3860
+ 5003 4998
= 5004 1
+ 4946 4321
+ 4098 4998
= 5007 1
* 1 528
+ 3831 117
+ 5009 5010
* 2785 136
+ 353 5012
= 1 5013
= 5013 1
+ 5009 3831
+ 117 5016
* 5 2785
* 102 2785
+ 5018 5019
+ 353 5020
= 5021 1
+ 117 3831
+ 5009 5023
+ 353 5019
+ 5018 5025
+ 5018 1
= 5026 5027
spec 1261 3831 1262
refl 5024
law 5030
subst 5028 5023 5010 5029 5031
+ 353 5027
+ 5018 1259
= 5033 5034
+ 433 8
+ 433 1
+ 5 5037
= 5036 5038
all 5039
spec 34 117 715
spec 5040 5009 5041
spec 5035 3831 5042
subst 5022 5024 5011 5032 5043
= 5013 1259
= 5012 1
* 528 42
* 2785 3329
= 5048 1
+ 1127 4321
+ 3965 4998
= 5051 1
+ 5009 4321
+ 5018 4998
= 5054 5027
* 1 2785
= 3967 5056
spec 66 528 715
spec 5057 17 5058
refl 5053
law 5060
subst 5055 4321 3831 5059 5061
+ 1 4998
= 5051 5063
spec 5057 1 5058
refl 5050
law 5066
subst 5064 1127 5009 5065 5067
subst 5052 5053 5016 5062 5068
* 2785 8
+ 3965 3967
= 5070 5071
* 2822 8
+ 3995 3997
= 5073 5074
all 5075
spec 74 528 715
spec 5076 1 5077
spec 5072 17 5078
subst 5049 5050 5016 5069 5079
= 5012 3967
refl 4987
law 5082
subst 5081 25 42 3447 5083
subst 5046 5047 5016 5080 5084
refl 4988
law 5086
subst 5045 4987 5016 5085 5087
subst 5015 5017 5011 5044 5088
subst 5014 4988 5011 5089 5087
+ 5009 117
+ 5091 3831
+ 5018 353
+ 5093 5019
= 5094 1
+ 5093 1
= 5096 5034
* 17 2822
+ 5098 5
+ 5099 1
+ 5098 8
= 5100 5101
all 5102
spec 23 5009 715
spec 5103 117 5104
spec 5097 3831 5105
subst 5095 5024 5011 5032 5106
+ 5091 4321
+ 5093 4998
= 5109 5096
refl 5108
law 5111
subst 5110 4321 3831 5059 5112
= 5007 5063
= 4098 1
+ 117 5009
spec 1261 5009 1262
= 4098 1259
refl 4946
law 5119
subst 5118 1127 5009 5065 5120
subst 5115 5116 5091 5117 5121
refl 5006
law 5123
subst 5114 4946 5091 5122 5124
subst 5008 5108 5092 5113 5125
subst 5008 5092 5011 5107 5126
subst 5008 5011 4988 5090 5127
= 5004 5063
refl 5002
law 5130
subst 5129 4954 4946 715 5131
subst 5005 5006 4988 5128 5132
* 5 528
+ 3831 353
+ 5134 5135
= 1 5004
+ 5134 353
+ 5138 3831
* 17 2785
+ 5140 433
+ 5141 5019
= 5142 1
+ 353 3831
+ 5134 5144
+ 433 5019
+ 5140 5146
+ 5140 1
= 5147 5148
+ 1 433
= 5037 5150
spec 15 353 715
spec 5151 3831 5152
refl 5145
law 5154
subst 5149 5144 5135 5153 5155
+ 5141 1
+ 5140 5037
= 5157 5158
* 102 2822
+ 5160 5
+ 5161 1
+ 5160 8
= 5162 5163
all 5164
spec 23 5134 715
spec 5165 353 5166
spec 5159 3831 5167
subst 5143 5145 5136 5156 5168
+ 5138 4321
+ 5141 4998
= 5171 5157
refl 5170
law 5173
subst 5172 4321 3831 5059 5174
= 5003 1
+ 353 5134
spec 5151 5134 5152
= 5003 5037
spec 5057 5 5058
refl 4954
law 5181
subst 5179 1125 5134 5180 5182
subst 5176 5177 5138 5178 5183
subst 5129 4954 5138 5184 5131
subst 5005 5170 5139 5175 5185
subst 5005 5139 5136 5169 5186
subst 5137 5002 5136 5187 5131
+ 5135 5134
+ 5019 433
+ 5190 5140
= 5191 1
+ 3831 5138
+ 5019 5148
+ 5019 1
+ 5140 5195
= 5194 5196
* 117 2822
+ 5198 8
+ 5198 1
+ 5 5200
= 5199 5201
all 5202
spec 34 3831 715
spec 5203 5134 5204
spec 5197 353 5205
+ 3831 5177
+ 433 5140
+ 5019 5208
= 5209 5195
refl 5207
law 5211
subst 5210 5177 5138 5178 5212
+ 5190 1
+ 5019 5037
= 5214 5215
+ 5198 5
+ 5217 1
= 5218 5199
all 5219
spec 23 3831 715
spec 5220 353 5221
spec 5216 5134 5222
subst 5192 5207 5193 5213 5223
subst 5192 5193 5136 5206 5224
+ 5135 1125
+ 5190 3860
= 5227 5214
refl 5226
law 5229
subst 5228 1125 5134 5180 5230
+ 1 3860
= 5000 5232
= 4999 1
= 4999 5037
refl 4996
law 5236
subst 5235 4321 3831 5059 5237
subst 5234 5144 5135 5153 5238
refl 4997
law 5240
subst 5233 4996 5135 5239 5241
subst 5001 5226 5189 5231 5242
subst 5001 5189 5136 5225 5243
subst 5001 5136 5002 5188 5244
subst 5001 5002 4988 5133 5245
= 4994 5232
refl 4992
law 5248
subst 5247 1154 4996 715 5249
subst 4995 4997 4988 5246 5250
+ 4779 433
+ 5134 5252
= 1 4994
+ 5252 5134
* 117 2785
+ 5256 528
+ 5257 5140
= 5258 1
+ 5134 433
+ 4779 5260
+ 5256 5148
+ 5256 1
+ 5140 5263
= 5262 5264
* 353 2822
+ 5266 8
+ 5266 1
+ 5 5268
= 5267 5269
all 5270
spec 34 4779 715
spec 5271 5134 5272
spec 5265 433 5273
+ 433 5134
+ 4779 5275
+ 528 5140
+ 5256 5277
= 5278 5263
+ 528 1
+ 1 528
= 5280 5281
spec 15 433 715
spec 5282 5134 5283
refl 5276
law 5285
subst 5279 5275 5260 5284 5286
+ 5257 1
+ 5256 5280
= 5288 5289
+ 5266 5
+ 5291 1
= 5292 5267
all 5293
spec 23 4779 715
spec 5294 433 5295
spec 5290 5134 5296
subst 5259 5276 5261 5287 5297
subst 5259 5261 5253 5274 5298
+ 5252 1125
+ 5257 3860
= 5301 5288
refl 5300
law 5303
subst 5302 1125 5134 5180 5304
= 4993 1
+ 433 4779
spec 5282 4779 5283
= 4993 5280
spec 5057 102 5058
refl 1154
law 5311
subst 5309 1153 4779 5310 5312
subst 5306 5307 5252 5308 5313
subst 5247 1154 5252 5314 5249
subst 4995 5300 5255 5305 5315
subst 4995 5255 5253 5299 5316
subst 5254 4992 5253 5317 5249
+ 5134 4779
+ 433 5319
+ 5140 5256
+ 528 5321
= 5322 1
+ 5134 5307
+ 528 5256
+ 5140 5325
= 5326 5148
refl 5324
law 5328
subst 5327 5307 5252 5308 5329
+ 528 5148
+ 5140 5280
= 5331 5332
+ 2785 8
+ 2785 1
+ 5 5335
= 5334 5336
all 5337
spec 34 433 715
spec 5338 5134 5339
spec 5333 4779 5340
subst 5323 5324 5253 5330 5341
= 4979 5280
= 4978 1
* 528 3329
* 2785 495
= 5346 1
+ 1125 1153
+ 3860 2919
= 5349 1
+ 5134 1153
+ 5140 2919
= 5352 5148
refl 5351
law 5354
subst 5353 1153 4779 5310 5355
+ 1 2919
= 5349 5357
refl 5348
law 5359
subst 5358 1125 5134 5180 5360
subst 5350 5351 5319 5356 5361
* 2785 25
+ 3860 3967
= 5363 5364
spec 5076 5 5077
spec 5365 102 5366
subst 5347 5348 5319 5362 5367
= 4978 3967
spec 1194 5 1195
refl 4985
law 5371
subst 5369 136 3329 5370 5372
subst 5344 5345 5319 5368 5373
refl 4986
law 5375
subst 5343 4985 5319 5374 5376
subst 4991 5320 5253 5342 5377
subst 4991 5253 4992 5318 5378
subst 4991 4992 4988 5251 5379
mp 4989 4990 5380
intro 5381
mp 4983 4984 5382
intro 5383
mp 4977 715 5384
intro 5385
gen 5386
mp 4957 715 5387
intro 5388
dne 5389
mp 4968 715 5390
intro 5391
gen 5392
mp 4960 715 5393
intro 5394
dne 5395
mp 4953 715 5396
intro 5397
gen 5398
mp 360 715 5399
intro 5400
dne 5401
mp 4945 715 5402
intro 5403
gen 5404
mp 363 715 5405
intro 5406
dne 5407
intro 5408
intro 5409
gen 5410
gen 5411
gen 5412
gen 5413
mp 386 4937 5414
intro 5415
= 313 17
imp 5417 89
imp 247 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
= 190 243
imp 5426 89
all 5427
imp 5428 89
spec 237 1 715
spec 236 243 5430
+ 51 242
= 5432 243
spec 5427 242 715
= 5432 1
= 1 243
subst 5436 243 1387 1612 1609
= 5432 190
refl 5432
law 5439
subst 5438 242 1386 1607 5440
subst 5435 1387 243 5437 5441
mp 5433 5434 5442
intro 5443
mp 5429 5431 5444
= 2181 342
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
+ 284 242
= 5453 17
* 279 0
+ 752 5455
= 5456 342
imp 5457 89
all 5458
imp 5459 89
spec 5450 0 715
+ 330 5455
* 257 242
* 243 5463
+ 316 5464
* 242 242
* 5 5466
+ 5465 5467
* 279 5468
+ 278 5469
= 5462 5470
spec 5458 5468 715
= 5456 1
= 752 1
* 5453 5453
* 5475 5453
* 243 17
+ 5477 242
* 5478 5478
* 5479 5478
= 5480 1
* 5466 242
+ 5482 5469
* 243 330
* 329 242
* 243 5485
+ 5484 5486
* 17 5466
+ 5487 5488
* 279 5489
+ 5482 5490
+ 1 5490
= 5491 5492
= 5482 1
= 1 278
subst 5495 278 1392 1637 1634
* 1388 1386
= 5497 1
+ 1386 1390
spec 1430 1390 1437
* 51 1386
* 1387 1386
+ 5501 5502
= 5503 1
+ 1386 5502
= 5505 1428
= 5502 1
+ 1386 1388
spec 1430 1388 1437
* 1386 1386
+ 5501 5510
= 5511 1
+ 1386 5510
= 5513 1428
= 5510 1
+ 1386 1386
spec 1430 1386 1437
+ 5501 5501
= 5518 1
+ 1386 5501
= 5520 1428
= 5501 1
+ 2612 2612
= 5523 1
+ 51 2612
= 5525 190
refl 5525
law 5527
subst 5526 2612 51 2640 5528
+ 1 2612
= 5523 5530
refl 5523
law 5532
subst 5531 2612 51 2640 5533
subst 5524 5525 1386 5529 5534
* 51 190
+ 2612 55
= 5536 5537
* 51 8
* 51 5
+ 5540 55
= 5539 5541
all 5542
spec 74 51 715
spec 5543 51 5544
spec 5538 51 5545
subst 5522 5523 1386 5535 5546
refl 5520
law 5548
subst 5521 5501 1386 5547 5549
+ 1 5501
= 5518 5551
refl 5518
law 5553
subst 5552 5501 1386 5547 5554
subst 5519 5520 5516 5550 5555
* 1386 1
+ 55 55
= 5557 5558
* 1431 1
+ 55 59
= 5560 5561
all 5562
spec 80 51 715
spec 5563 51 5564
spec 5559 1386 5565
subst 5515 5518 5516 5556 5566
subst 5515 5516 1388 5517 5567
refl 5513
law 5569
subst 5514 5510 1388 5568 5570
+ 1 5510
= 5511 5572
refl 5511
law 5574
subst 5573 5501 1386 5547 5575
subst 5512 5513 5508 5571 5576
* 1387 1
+ 55 5557
= 5578 5579
spec 5563 1386 5564
spec 5580 1386 5581
subst 5507 5511 5508 5577 5582
subst 5507 5508 1390 5509 5583
refl 5505
law 5585
subst 5506 5502 1390 5584 5586
+ 1 5502
= 5503 5588
refl 5503
law 5590
subst 5589 5501 1386 5547 5591
subst 5504 5505 5499 5587 5592
* 1388 1
+ 55 5578
= 5594 5595
spec 5563 1387 5564
spec 5596 1386 5597
subst 5498 5503 5499 5593 5598
subst 5498 5499 1392 5500 5599
* 1388 242
= 5601 5594
refl 5601
law 5603
subst 5602 242 1386 1607 5604
* 1 242
= 5482 5606
= 5466 1
* 1386 242
= 5609 5557
refl 5609
law 5611
subst 5610 242 1386 1607 5612
= 5466 5606
refl 5466
law 5615
subst 5614 242 1386 1607 5616
subst 5608 5609 5510 5613 5617
subst 5608 5510 1388 5568 5618
refl 5482
law 5620
subst 5607 5466 1388 5619 5621
subst 5494 5601 5497 5605 5622
subst 5494 5497 1392 5600 5623
subst 5494 1392 278 5496 5624
refl 5483
law 5626
subst 5493 5482 278 5625 5627
+ 5477 1
* 5629 5629
* 5630 5629
* 243 1750
+ 5484 5632
* 17 262
+ 5633 5634
* 279 5635
+ 266 5636
= 5631 5637
spec 322 5 715
spec 5638 242 5639
subst 5481 5483 5470 5628 5640
= 266 5480
= 1 102
= 1 5478
refl 5453
law 5645
subst 5644 5453 17 715 5646
refl 17
law 5648
subst 5643 17 5453 5647 5649
refl 5476
law 5651
subst 5642 5453 17 5650 5652
subst 5474 5476 5470 5641 5653
= 1 752
* 582 1
* 102 874
= 5656 5657
spec 4527 17 4528
spec 5658 17 5659
refl 330
law 5661
subst 5655 330 1734 5660 5662
+ 1734 0
add0 1734
law 5665
+ 1734 5455
* 102 582
+ 5668 5455
+ 5668 1
= 5669 5670
= 5455 1
* 2099 0
mul0 2099
law 5674
= 5455 1654
refl 5455
law 5677
subst 5676 279 2099 2142 5678
subst 5672 5673 0 5675 5679
refl 5667
law 5681
subst 5671 5455 0 5680 5682
+ 1 5455
= 5456 5684
refl 5462
law 5686
subst 5685 330 1734 5660 5687
subst 5473 5667 5664 5683 5688
subst 5473 5664 1734 5666 5689
subst 5473 1734 330 5663 5690
subst 5473 330 5470 5654 5691
mp 5471 5472 5692
intro 5693
mp 5460 5461 5694
intro 5695
intro 5696
= 5629 102
subst 5698 1 242 715 715
mp 5454 5697 5699
intro 5700
spec 253 1 715
mp 247 5702 715
mp 170 5703 715
mp 249 5704 715
mp 250 5701 5705
mp 5452 715 5706
intro 5707
= 2181 333
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
+ 284 51
= 5716 17
= 5456 333
imp 5718 89
all 5719
imp 5720 89
spec 5713 0 715
* 257 51
* 243 5723
+ 316 5724
* 5 2612
+ 5725 5726
* 279 5727
+ 51 5728
= 5462 5729
spec 5719 5727 715
* 5716 5716
* 5732 5716
+ 5477 51
* 5734 5734
* 5735 5734
= 5736 1
* 2612 51
+ 5738 5728
* 329 51
* 243 5740
+ 5484 5741
* 17 2612
+ 5742 5743
* 279 5744
+ 5738 5745
+ 1 5745
= 5746 5747
= 5738 1
= 5738 52
refl 5738
law 5751
subst 5750 2612 51 2640 5752
subst 5749 2612 51 2640 5753
refl 5739
law 5755
subst 5748 5738 51 5754 5756
spec 5638 51 5639
subst 5737 5739 5729 5757 5758
= 266 5736
= 1 5734
refl 5716
law 5762
subst 5761 5716 17 715 5763
subst 5643 17 5716 5764 5649
refl 5733
law 5766
subst 5760 5716 17 5765 5767
subst 5474 5733 5729 5759 5768
subst 5473 330 5729 5769 5691
mp 5730 5731 5770
intro 5771
mp 5721 5722 5772
intro 5773
intro 5774
subst 5698 1 51 715 715
mp 5717 5775 5776
mp 5715 715 5777
intro 5778
dne 5779
mp 5452 715 5780
intro 5781
mp 249 5708 5782
intro 5783
dne 5784
mp 5452 715 5785
intro 5786
= 271 102
imp 5788 89
all 5789
imp 5790 89
= 284 17
spec 5789 5 715
= 5477 1
+ 284 0
subst 5698 1 0 715 715
+ 5 5
+ 5 5797
+ 5477 0
= 1 5799
= 5799 1
+ 5798 0
add0 5798
law 5803
= 5799 2529
* 1387 5
* 1387 17
= 5807 1
* 1386 5
+ 5540 5809
* 1386 17
+ 2656 5811
= 5812 1
+ 5 5809
+ 17 5811
= 5815 25
= 5811 1
+ 5540 5540
+ 2656 2656
= 5819 1
+ 5 5540
+ 17 2656
= 5822 25
spec 56 5 715
refl 5821
law 5825
subst 5823 5540 5 5824 5826
+ 1 2656
= 5819 5828
refl 5818
law 5830
subst 5829 5540 5 5824 5831
subst 5820 5821 5797 5827 5832
spec 5559 5 5565
subst 5817 5818 5797 5833 5834
refl 5814
law 5836
subst 5816 5809 5797 5835 5837
+ 1 5811
= 5812 5839
refl 5810
law 5841
subst 5840 5540 5 5824 5842
subst 5813 5814 5798 5838 5843
spec 5580 5 5581
subst 5808 5810 5798 5844 5845
= 5477 1679
refl 284
law 5848
subst 5847 243 1387 1612 5849
subst 5794 5806 5798 5846 5850
refl 5795
law 5852
subst 5805 284 5798 5851 5853
subst 5801 5802 5798 5804 5854
subst 5800 5795 5798 5855 5853
subst 5794 5798 5795 5856 5851
subst 5794 5795 17 5796 5857
mp 5792 5793 5858
intro 5859
mp 5791 715 5860
intro 5861
dne 5862
mp 5452 715 5863
intro 5864
mp 170 5787 5865
intro 5866
dne 5867
intro 5868
mp 5417 715 715
intro 5870
intro 5871
mp 5419 715 5872
intro 5873
dne 5874
mp 5417 5869 5875
intro 5876
mp 247 715 715
intro 5878
intro 5879
mp 5419 715 5880
intro 5881
dne 5882
mp 247 5877 5883
intro 5884
mp 5420 5885 715
mp 5452 715 5886
intro 5887
gen 5888
mp 5422 715 5889
intro 5890
dne 5891
mp 1337 715 5892
intro 5893
gen 5894
mp 5425 5445 5895
intro 5896
dne 5897
intro 5898
intro 5899
gen 5900
mp 352 5416 5901
intro 5902
+ 5477 5
* 5904 5904
* 5905 5904
= 5906 1
* 285 284
+ 5908 287
+ 5909 293
+ 5910 266
* 5477 5477
* 5912 5477
* 5912 5
* 243 5914
+ 5913 5915
* 5477 257
* 243 5917
+ 5916 5918
+ 5919 258
= 5920 1
* 279 316
+ 5922 287
+ 5923 293
+ 5924 266
* 279 5484
+ 5926 5915
+ 5927 5918
+ 5928 258
= 5929 1
+ 5922 288
+ 5931 293
+ 5932 266
* 329 5
* 243 5934
* 279 5935
+ 5926 5936
+ 5937 5918
+ 5938 258
= 5939 1
+ 5931 294
+ 5941 266
* 17 257
* 279 5943
+ 5937 5944
+ 5945 1
+ 5484 5935
+ 5947 5943
* 279 5948
+ 1 5949
= 5946 5950
* 243 752
* 279 5952
* 243 2706
* 279 5954
+ 5953 5955
+ 5956 301
+ 5957 1
+ 5952 5954
+ 5959 5
* 279 5960
+ 1 5961
= 5958 5962
all 5963
* 243 2180
* 279 5965
+ 5966 299
+ 5967 301
+ 5968 1
+ 5965 17
+ 5970 5
* 279 5971
+ 1 5972
= 5969 5973
all 5974
all 5975
spec 311 316 715
spec 5976 260 5977
spec 5964 263 5978
spec 5951 266 5979
+ 5937 1
+ 5981 258
+ 5945 258
= 5982 5983
= 1 5918
* 5477 262
* 243 5986
* 279 5634
= 5987 5988
spec 296 5 715
spec 5989 1 5990
refl 293
law 5992
subst 5985 293 294 5991 5993
refl 5942
law 5995
subst 5984 294 293 5994 5996
subst 5940 5942 320 5980 5997
+ 5926 1
+ 5999 5918
+ 6000 258
= 6001 5939
= 1 5915
* 5912 1
* 243 6004
* 279 5632
= 6005 6006
spec 290 5 715
spec 6007 1 6008
refl 287
law 6010
subst 6003 287 288 6009 6011
refl 5933
law 6013
subst 6002 288 287 6012 6014
subst 5930 5933 320 5998 6015
+ 1 5915
+ 6017 5918
+ 6018 258
= 6019 5929
= 1 5913
spec 282 5 715
refl 5908
law 6023
subst 6021 5908 5922 6022 6024
refl 5925
law 6026
subst 6020 5922 5908 6025 6027
subst 5921 5925 320 6016 6028
+ 5913 6005
+ 6030 5987
+ 6031 266
= 5631 6032
spec 269 284 715
spec 6033 1 6034
subst 5907 5911 320 6029 6035
gen 6036
gen 6037
mp 323 5903 6038
intro 6039
* 279 117
+ 6041 298
+ 6042 299
+ 6043 5
= 6044 1
+ 102 102
+ 102 6046
+ 102 6047
+ 102 6048
+ 102 6049
+ 102 6050
+ 102 6051
+ 102 6052
+ 17 6053
+ 17 6054
+ 17 6055
+ 17 6056
+ 17 6057
+ 17 6058
+ 17 6059
+ 17 6060
+ 17 6061
+ 5 6062
+ 5 6063
+ 5 6064
+ 5 6065
+ 5 6066
+ 5 6067
+ 5 6068
+ 5 6069
+ 5 6070
+ 1 6071
+ 679 17
* 279 6073
+ 5 6074
= 1 6075
= 6075 8
= 6074 1
+ 5 497
* 2099 6079
+ 17 1168
* 2099 6081
= 6082 1
+ 17 6052
+ 17 6084
+ 17 6085
+ 17 6086
+ 17 6087
+ 17 6088
+ 17 6089
+ 17 6090
+ 5 6091
+ 5 6092
+ 5 6093
+ 5 6094
+ 5 6095
+ 5 6096
+ 5 6097
+ 5 6098
+ 6079 6099
+ 117 117
+ 117 6101
+ 117 6102
+ 117 6103
+ 117 6104
+ 117 6105
+ 117 6106
+ 102 6107
+ 102 6108
+ 102 6109
+ 102 6110
+ 102 6111
+ 102 6112
+ 102 6113
+ 102 6114
+ 17 6115
+ 17 6116
+ 17 6117
+ 17 6118
+ 17 6119
+ 17 6120
+ 17 6121
+ 17 6122
+ 6081 6123
= 6124 1
+ 497 6099
+ 5 6126
+ 1168 6123
+ 17 6128
= 6129 25
= 6128 1
+ 5 6061
+ 5 6132
+ 5 6133
+ 5 6134
+ 5 6135
+ 5 6136
+ 5 6137
+ 5 6138
+ 17 6139
+ 117 6107
+ 102 6141
+ 102 6142
+ 102 6143
+ 102 6144
+ 102 6145
+ 102 6146
+ 102 6147
+ 102 6148
+ 17 6149
+ 17 6150
+ 17 6151
+ 17 6152
+ 17 6153
+ 17 6154
+ 17 6155
+ 17 6156
+ 102 6157
= 6158 1
+ 17 6138
+ 5 6160
+ 102 6156
+ 17 6162
= 6163 25
= 6162 1
+ 17 6137
+ 5 6166
+ 102 6155
+ 17 6168
= 6169 25
= 6168 1
+ 17 6136
+ 5 6172
+ 102 6154
+ 17 6174
= 6175 25
= 6174 1
+ 17 6135
+ 5 6178
+ 102 6153
+ 17 6180
= 6181 25
= 6180 1
+ 17 6134
+ 5 6184
+ 102 6152
+ 17 6186
= 6187 25
= 6186 1
+ 17 6133
+ 5 6190
+ 102 6151
+ 17 6192
= 6193 25
= 6192 1
+ 17 6132
+ 5 6196
+ 102 6150
+ 17 6198
= 6199 25
+ 102 25
+ 17 103
= 6201 6202
spec 1186 5 1187
spec 6203 6061 6204
refl 6197
law 6206
subst 6200 6196 6063 6205 6207
spec 6203 6132 6204
subst 6195 6197 6064 6208 6209
refl 6191
law 6211
subst 6194 6190 6064 6210 6212
spec 6203 6133 6204
subst 6189 6191 6065 6213 6214
refl 6185
law 6216
subst 6188 6184 6065 6215 6217
spec 6203 6134 6204
subst 6183 6185 6066 6218 6219
refl 6179
law 6221
subst 6182 6178 6066 6220 6222
spec 6203 6135 6204
subst 6177 6179 6067 6223 6224
refl 6173
law 6226
subst 6176 6172 6067 6225 6227
spec 6203 6136 6204
subst 6171 6173 6068 6228 6229
refl 6167
law 6231
subst 6170 6166 6068 6230 6232
spec 6203 6137 6204
subst 6165 6167 6069 6233 6234
refl 6161
law 6236
subst 6164 6160 6069 6235 6237
spec 6203 6138 6204
subst 6159 6161 6070 6238 6239
+ 102 6099
+ 17 6241
+ 117 6123
+ 102 6243
= 6244 103
= 6243 1
+ 102 6098
+ 5 6247
+ 117 6122
+ 17 6249
= 6250 25
= 6249 1
+ 102 6097
+ 5 6253
+ 117 6121
+ 17 6255
= 6256 25
= 6255 1
+ 102 6096
+ 5 6259
+ 117 6120
+ 17 6261
= 6262 25
= 6261 1
+ 102 6095
+ 5 6265
+ 117 6119
+ 17 6267
= 6268 25
= 6267 1
+ 102 6094
+ 5 6271
+ 117 6118
+ 17 6273
= 6274 25
= 6273 1
+ 102 6093
+ 5 6277
+ 117 6117
+ 17 6279
= 6280 25
= 6279 1
+ 102 6092
+ 5 6283
+ 117 6116
+ 17 6285
= 6286 25
= 6285 1
+ 102 6091
+ 5 6289
+ 117 6115
+ 17 6291
= 6292 25
= 6291 1
+ 102 6090
+ 17 6295
+ 117 6114
+ 102 6297
= 6298 103
= 6297 1
+ 102 6089
+ 17 6301
+ 117 6113
+ 102 6303
= 6304 103
= 6303 1
+ 102 6088
+ 17 6307
+ 117 6112
+ 102 6309
= 6310 103
= 6309 1
+ 102 6087
+ 17 6313
+ 117 6111
+ 102 6315
= 6316 103
= 6315 1
+ 102 6086
+ 17 6319
+ 117 6110
+ 102 6321
= 6322 103
= 6321 1
+ 102 6085
+ 17 6325
+ 117 6109
+ 102 6327
= 6328 103
= 6327 1
+ 102 6084
+ 17 6331
+ 117 6108
+ 102 6333
= 6334 103
+ 117 103
= 6336 1222
+ 353 8
+ 5 1259
= 6338 6339
all 6340
spec 34 102 715
spec 6341 17 6342
spec 6337 6052 6343
refl 6332
law 6345
subst 6335 6331 6054 6344 6346
spec 6337 6084 6343
subst 6330 6332 6055 6347 6348
refl 6326
law 6350
subst 6329 6325 6055 6349 6351
spec 6337 6085 6343
subst 6324 6326 6056 6352 6353
refl 6320
law 6355
subst 6323 6319 6056 6354 6356
spec 6337 6086 6343
subst 6318 6320 6057 6357 6358
refl 6314
law 6360
subst 6317 6313 6057 6359 6361
spec 6337 6087 6343
subst 6312 6314 6058 6362 6363
refl 6308
law 6365
subst 6311 6307 6058 6364 6366
spec 6337 6088 6343
subst 6306 6308 6059 6367 6368
refl 6302
law 6370
subst 6305 6301 6059 6369 6371
spec 6337 6089 6343
subst 6300 6302 6060 6372 6373
refl 6296
law 6375
subst 6299 6295 6060 6374 6376
spec 6337 6090 6343
subst 6294 6296 6061 6377 6378
refl 6290
law 6380
subst 6293 6289 6061 6379 6381
+ 117 25
+ 17 118
= 6383 6384
spec 6341 5 6342
spec 6385 6091 6386
subst 6288 6290 6132 6382 6387
refl 6284
law 6389
subst 6287 6283 6132 6388 6390
spec 6385 6092 6386
subst 6282 6284 6133 6391 6392
refl 6278
law 6394
subst 6281 6277 6133 6393 6395
spec 6385 6093 6386
subst 6276 6278 6134 6396 6397
refl 6272
law 6399
subst 6275 6271 6134 6398 6400
spec 6385 6094 6386
subst 6270 6272 6135 6401 6402
refl 6266
law 6404
subst 6269 6265 6135 6403 6405
spec 6385 6095 6386
subst 6264 6266 6136 6406 6407
refl 6260
law 6409
subst 6263 6259 6136 6408 6410
spec 6385 6096 6386
subst 6258 6260 6137 6411 6412
refl 6254
law 6414
subst 6257 6253 6137 6413 6415
spec 6385 6097 6386
subst 6252 6254 6138 6416 6417
refl 6248
law 6419
subst 6251 6247 6138 6418 6420
spec 6385 6098 6386
subst 6246 6248 6139 6421 6422
refl 6242
law 6424
subst 6245 6241 6139 6423 6425
spec 1223 6099 1228
subst 6131 6242 6140 6426 6427
subst 6131 6140 6070 6240 6428
refl 6127
law 6430
subst 6130 6126 6070 6429 6431
+ 6081 1
+ 17 1221
= 6433 6434
+ 102 8
= 137 6436
all 6437
spec 23 5 715
spec 6438 497 6439
spec 6435 6099 6440
subst 6125 6127 6071 6432 6441
* 51 6079
* 1392 6079
+ 6443 6444
* 51 6081
* 1392 6081
+ 6446 6447
= 6448 1
+ 6079 6444
+ 6081 6447
= 6451 6433
= 6447 1
+ 17 6051
+ 17 6454
+ 17 6455
+ 17 6456
+ 17 6457
+ 17 6458
+ 17 6459
+ 5 6460
+ 5 6461
+ 5 6462
+ 5 6463
+ 5 6464
+ 5 6465
+ 5 6466
+ 6079 6467
+ 102 6106
+ 102 6469
+ 102 6470
+ 102 6471
+ 102 6472
+ 102 6473
+ 102 6474
+ 17 6475
+ 17 6476
+ 17 6477
+ 17 6478
+ 17 6479
+ 17 6480
+ 17 6481
+ 6081 6482
= 6483 1
+ 497 6467
+ 5 6485
+ 1168 6482
+ 17 6487
= 6488 25
= 6487 1
+ 5 6090
+ 5 6491
+ 5 6492
+ 5 6493
+ 5 6494
+ 5 6495
+ 5 6496
+ 17 6497
+ 17 6114
+ 17 6499
+ 17 6500
+ 17 6501
+ 17 6502
+ 17 6503
+ 17 6504
+ 102 6505
= 6506 1
+ 17 6496
+ 5 6508
+ 102 6504
+ 17 6510
= 6511 25
= 6510 1
+ 17 6495
+ 5 6514
+ 102 6503
+ 17 6516
= 6517 25
= 6516 1
+ 17 6494
+ 5 6520
+ 102 6502
+ 17 6522
= 6523 25
= 6522 1
+ 17 6493
+ 5 6526
+ 102 6501
+ 17 6528
= 6529 25
= 6528 1
+ 17 6492
+ 5 6532
+ 102 6500
+ 17 6534
= 6535 25
= 6534 1
+ 17 6491
+ 5 6538
+ 102 6499
+ 17 6540
= 6541 25
spec 6203 6090 6204
refl 6539
law 6544
subst 6542 6538 6092 6543 6545
spec 6203 6491 6204
subst 6537 6539 6093 6546 6547
refl 6533
law 6549
subst 6536 6532 6093 6548 6550
spec 6203 6492 6204
subst 6531 6533 6094 6551 6552
refl 6527
law 6554
subst 6530 6526 6094 6553 6555
spec 6203 6493 6204
subst 6525 6527 6095 6556 6557
refl 6521
law 6559
subst 6524 6520 6095 6558 6560
spec 6203 6494 6204
subst 6519 6521 6096 6561 6562
refl 6515
law 6564
subst 6518 6514 6096 6563 6565
spec 6203 6495 6204
subst 6513 6515 6097 6566 6567
refl 6509
law 6569
subst 6512 6508 6097 6568 6570
spec 6203 6496 6204
subst 6507 6509 6098 6571 6572
+ 102 6467
+ 17 6574
+ 117 6482
+ 102 6576
= 6577 103
= 6576 1
+ 102 6466
+ 5 6580
+ 117 6481
+ 17 6582
= 6583 25
= 6582 1
+ 102 6465
+ 5 6586
+ 117 6480
+ 17 6588
= 6589 25
= 6588 1
+ 102 6464
+ 5 6592
+ 117 6479
+ 17 6594
= 6595 25
= 6594 1
+ 102 6463
+ 5 6598
+ 117 6478
+ 17 6600
= 6601 25
= 6600 1
+ 102 6462
+ 5 6604
+ 117 6477
+ 17 6606
= 6607 25
= 6606 1
+ 102 6461
+ 5 6610
+ 117 6476
+ 17 6612
= 6613 25
= 6612 1
+ 102 6460
+ 5 6616
+ 117 6475
+ 17 6618
= 6619 25
= 6618 1
+ 102 6459
+ 17 6622
+ 117 6474
+ 102 6624
= 6625 103
= 6624 1
+ 102 6458
+ 17 6628
+ 117 6473
+ 102 6630
= 6631 103
= 6630 1
+ 102 6457
+ 17 6634
+ 117 6472
+ 102 6636
= 6637 103
= 6636 1
+ 102 6456
+ 17 6640
+ 117 6471
+ 102 6642
= 6643 103
= 6642 1
+ 102 6455
+ 17 6646
+ 117 6470
+ 102 6648
= 6649 103
= 6648 1
+ 102 6454
+ 17 6652
+ 117 6469
+ 102 6654
= 6655 103
spec 6337 6051 6343
refl 6653
law 6658
subst 6656 6652 6084 6657 6659
spec 6337 6454 6343
subst 6651 6653 6085 6660 6661
refl 6647
law 6663
subst 6650 6646 6085 6662 6664
spec 6337 6455 6343
subst 6645 6647 6086 6665 6666
refl 6641
law 6668
subst 6644 6640 6086 6667 6669
spec 6337 6456 6343
subst 6639 6641 6087 6670 6671
refl 6635
law 6673
subst 6638 6634 6087 6672 6674
spec 6337 6457 6343
subst 6633 6635 6088 6675 6676
refl 6629
law 6678
subst 6632 6628 6088 6677 6679
spec 6337 6458 6343
subst 6627 6629 6089 6680 6681
refl 6623
law 6683
subst 6626 6622 6089 6682 6684
spec 6337 6459 6343
subst 6621 6623 6090 6685 6686
refl 6617
law 6688
subst 6620 6616 6090 6687 6689
spec 6385 6460 6386
subst 6615 6617 6491 6690 6691
refl 6611
law 6693
subst 6614 6610 6491 6692 6694
spec 6385 6461 6386
subst 6609 6611 6492 6695 6696
refl 6605
law 6698
subst 6608 6604 6492 6697 6699
spec 6385 6462 6386
subst 6603 6605 6493 6700 6701
refl 6599
law 6703
subst 6602 6598 6493 6702 6704
spec 6385 6463 6386
subst 6597 6599 6494 6705 6706
refl 6593
law 6708
subst 6596 6592 6494 6707 6709
spec 6385 6464 6386
subst 6591 6593 6495 6710 6711
refl 6587
law 6713
subst 6590 6586 6495 6712 6714
spec 6385 6465 6386
subst 6585 6587 6496 6715 6716
refl 6581
law 6718
subst 6584 6580 6496 6717 6719
spec 6385 6466 6386
subst 6579 6581 6497 6720 6721
refl 6575
law 6723
subst 6578 6574 6497 6722 6724
spec 1223 6467 1228
subst 6490 6575 6498 6725 6726
subst 6490 6498 6098 6573 6727
refl 6486
law 6729
subst 6489 6485 6098 6728 6730
spec 6435 6467 6440
subst 6484 6486 6099 6731 6732
* 1391 6079
+ 6443 6734
* 1391 6081
+ 6446 6736
= 6737 1
+ 6079 6734
+ 6081 6736
= 6740 6433
= 6736 1
+ 17 6050
+ 17 6743
+ 17 6744
+ 17 6745
+ 17 6746
+ 17 6747
+ 5 6748
+ 5 6749
+ 5 6750
+ 5 6751
+ 5 6752
+ 5 6753
+ 6079 6754
+ 102 6105
+ 102 6756
+ 102 6757
+ 102 6758
+ 102 6759
+ 102 6760
+ 17 6761
+ 17 6762
+ 17 6763
+ 17 6764
+ 17 6765
+ 17 6766
+ 6081 6767
= 6768 1
+ 497 6754
+ 5 6770
+ 1168 6767
+ 17 6772
= 6773 25
= 6772 1
+ 5 6459
+ 5 6776
+ 5 6777
+ 5 6778
+ 5 6779
+ 5 6780
+ 17 6781
+ 17 6474
+ 17 6783
+ 17 6784
+ 17 6785
+ 17 6786
+ 17 6787
+ 102 6788
= 6789 1
+ 17 6780
+ 5 6791
+ 102 6787
+ 17 6793
= 6794 25
= 6793 1
+ 17 6779
+ 5 6797
+ 102 6786
+ 17 6799
= 6800 25
= 6799 1
+ 17 6778
+ 5 6803
+ 102 6785
+ 17 6805
= 6806 25
= 6805 1
+ 17 6777
+ 5 6809
+ 102 6784
+ 17 6811
= 6812 25
= 6811 1
+ 17 6776
+ 5 6815
+ 102 6783
+ 17 6817
= 6818 25
spec 6203 6459 6204
refl 6816
law 6821
subst 6819 6815 6461 6820 6822
spec 6203 6776 6204
subst 6814 6816 6462 6823 6824
refl 6810
law 6826
subst 6813 6809 6462 6825 6827
spec 6203 6777 6204
subst 6808 6810 6463 6828 6829
refl 6804
law 6831
subst 6807 6803 6463 6830 6832
spec 6203 6778 6204
subst 6802 6804 6464 6833 6834
refl 6798
law 6836
subst 6801 6797 6464 6835 6837
spec 6203 6779 6204
subst 6796 6798 6465 6838 6839
refl 6792
law 6841
subst 6795 6791 6465 6840 6842
spec 6203 6780 6204
subst 6790 6792 6466 6843 6844
+ 102 6754
+ 17 6846
+ 117 6767
+ 102 6848
= 6849 103
= 6848 1
+ 102 6753
+ 5 6852
+ 117 6766
+ 17 6854
= 6855 25
= 6854 1
+ 102 6752
+ 5 6858
+ 117 6765
+ 17 6860
= 6861 25
= 6860 1
+ 102 6751
+ 5 6864
+ 117 6764
+ 17 6866
= 6867 25
= 6866 1
+ 102 6750
+ 5 6870
+ 117 6763
+ 17 6872
= 6873 25
= 6872 1
+ 102 6749
+ 5 6876
+ 117 6762
+ 17 6878
= 6879 25
= 6878 1
+ 102 6748
+ 5 6882
+ 117 6761
+ 17 6884
= 6885 25
= 6884 1
+ 102 6747
+ 17 6888
+ 117 6760
+ 102 6890
= 6891 103
= 6890 1
+ 102 6746
+ 17 6894
+ 117 6759
+ 102 6896
= 6897 103
= 6896 1
+ 102 6745
+ 17 6900
+ 117 6758
+ 102 6902
= 6903 103
= 6902 1
+ 102 6744
+ 17 6906
+ 117 6757
+ 102 6908
= 6909 103
= 6908 1
+ 102 6743
+ 17 6912
+ 117 6756
+ 102 6914
= 6915 103
spec 6337 6050 6343
refl 6913
law 6918
subst 6916 6912 6454 6917 6919
spec 6337 6743 6343
subst 6911 6913 6455 6920 6921
refl 6907
law 6923
subst 6910 6906 6455 6922 6924
spec 6337 6744 6343
subst 6905 6907 6456 6925 6926
refl 6901
law 6928
subst 6904 6900 6456 6927 6929
spec 6337 6745 6343
subst 6899 6901 6457 6930 6931
refl 6895
law 6933
subst 6898 6894 6457 6932 6934
spec 6337 6746 6343
subst 6893 6895 6458 6935 6936
refl 6889
law 6938
subst 6892 6888 6458 6937 6939
spec 6337 6747 6343
subst 6887 6889 6459 6940 6941
refl 6883
law 6943
subst 6886 6882 6459 6942 6944
spec 6385 6748 6386
subst 6881 6883 6776 6945 6946
refl 6877
law 6948
subst 6880 6876 6776 6947 6949
spec 6385 6749 6386
subst 6875 6877 6777 6950 6951
refl 6871
law 6953
subst 6874 6870 6777 6952 6954
spec 6385 6750 6386
subst 6869 6871 6778 6955 6956
refl 6865
law 6958
subst 6868 6864 6778 6957 6959
spec 6385 6751 6386
subst 6863 6865 6779 6960 6961
refl 6859
law 6963
subst 6862 6858 6779 6962 6964
spec 6385 6752 6386
subst 6857 6859 6780 6965 6966
refl 6853
law 6968
subst 6856 6852 6780 6967 6969
spec 6385 6753 6386
subst 6851 6853 6781 6970 6971
refl 6847
law 6973
subst 6850 6846 6781 6972 6974
spec 1223 6754 1228
subst 6775 6847 6782 6975 6976
subst 6775 6782 6466 6845 6977
refl 6771
law 6979
subst 6774 6770 6466 6978 6980
spec 6435 6754 6440
subst 6769 6771 6467 6981 6982
* 1390 6079
+ 6443 6984
* 1390 6081
+ 6446 6986
= 6987 1
+ 6079 6984
+ 6081 6986
= 6990 6433
= 6986 1
+ 17 6049
+ 17 6993
+ 17 6994
+ 17 6995
+ 17 6996
+ 5 6997
+ 5 6998
+ 5 6999
+ 5 7000
+ 5 7001
+ 6079 7002
+ 102 6104
+ 102 7004
+ 102 7005
+ 102 7006
+ 102 7007
+ 17 7008
+ 17 7009
+ 17 7010
+ 17 7011
+ 17 7012
+ 6081 7013
= 7014 1
+ 497 7002
+ 5 7016
+ 1168 7013
+ 17 7018
= 7019 25
= 7018 1
+ 5 6747
+ 5 7022
+ 5 7023
+ 5 7024
+ 5 7025
+ 17 7026
+ 17 6760
+ 17 7028
+ 17 7029
+ 17 7030
+ 17 7031
+ 102 7032
= 7033 1
+ 17 7025
+ 5 7035
+ 102 7031
+ 17 7037
= 7038 25
= 7037 1
+ 17 7024
+ 5 7041
+ 102 7030
+ 17 7043
= 7044 25
= 7043 1
+ 17 7023
+ 5 7047
+ 102 7029
+ 17 7049
= 7050 25
= 7049 1
+ 17 7022
+ 5 7053
+ 102 7028
+ 17 7055
= 7056 25
spec 6203 6747 6204
refl 7054
law 7059
subst 7057 7053 6749 7058 7060
spec 6203 7022 6204
subst 7052 7054 6750 7061 7062
refl 7048
law 7064
subst 7051 7047 6750 7063 7065
spec 6203 7023 6204
subst 7046 7048 6751 7066 7067
refl 7042
law 7069
subst 7045 7041 6751 7068 7070
spec 6203 7024 6204
subst 7040 7042 6752 7071 7072
refl 7036
law 7074
subst 7039 7035 6752 7073 7075
spec 6203 7025 6204
subst 7034 7036 6753 7076 7077
+ 102 7002
+ 17 7079
+ 117 7013
+ 102 7081
= 7082 103
= 7081 1
+ 102 7001
+ 5 7085
+ 117 7012
+ 17 7087
= 7088 25
= 7087 1
+ 102 7000
+ 5 7091
+ 117 7011
+ 17 7093
= 7094 25
= 7093 1
+ 102 6999
+ 5 7097
+ 117 7010
+ 17 7099
= 7100 25
= 7099 1
+ 102 6998
+ 5 7103
+ 117 7009
+ 17 7105
= 7106 25
= 7105 1
+ 102 6997
+ 5 7109
+ 117 7008
+ 17 7111
= 7112 25
= 7111 1
+ 102 6996
+ 17 7115
+ 117 7007
+ 102 7117
= 7118 103
= 7117 1
+ 102 6995
+ 17 7121
+ 117 7006
+ 102 7123
= 7124 103
= 7123 1
+ 102 6994
+ 17 7127
+ 117 7005
+ 102 7129
= 7130 103
= 7129 1
+ 102 6993
+ 17 7133
+ 117 7004
+ 102 7135
= 7136 103
spec 6337 6049 6343
refl 7134
law 7139
subst 7137 7133 6743 7138 7140
spec 6337 6993 6343
subst 7132 7134 6744 7141 7142
refl 7128
law 7144
subst 7131 7127 6744 7143 7145
spec 6337 6994 6343
subst 7126 7128 6745 7146 7147
refl 7122
law 7149
subst 7125 7121 6745 7148 7150
spec 6337 6995 6343
subst 7120 7122 6746 7151 7152
refl 7116
law 7154
subst 7119 7115 6746 7153 7155
spec 6337 6996 6343
subst 7114 7116 6747 7156 7157
refl 7110
law 7159
subst 7113 7109 6747 7158 7160
spec 6385 6997 6386
subst 7108 7110 7022 7161 7162
refl 7104
law 7164
subst 7107 7103 7022 7163 7165
spec 6385 6998 6386
subst 7102 7104 7023 7166 7167
refl 7098
law 7169
subst 7101 7097 7023 7168 7170
spec 6385 6999 6386
subst 7096 7098 7024 7171 7172
refl 7092
law 7174
subst 7095 7091 7024 7173 7175
spec 6385 7000 6386
subst 7090 7092 7025 7176 7177
refl 7086
law 7179
subst 7089 7085 7025 7178 7180
spec 6385 7001 6386
subst 7084 7086 7026 7181 7182
refl 7080
law 7184
subst 7083 7079 7026 7183 7185
spec 1223 7002 1228
subst 7021 7080 7027 7186 7187
subst 7021 7027 6753 7078 7188
refl 7017
law 7190
subst 7020 7016 6753 7189 7191
spec 6435 7002 6440
subst 7015 7017 6754 7192 7193
* 1389 6079
+ 6443 7195
* 1389 6081
+ 6446 7197
= 7198 1
+ 6079 7195
+ 6081 7197
= 7201 6433
= 7197 1
+ 17 6048
+ 17 7204
+ 17 7205
+ 17 7206
+ 5 7207
+ 5 7208
+ 5 7209
+ 5 7210
+ 6079 7211
+ 102 6103
+ 102 7213
+ 102 7214
+ 102 7215
+ 17 7216
+ 17 7217
+ 17 7218
+ 17 7219
+ 6081 7220
= 7221 1
+ 497 7211
+ 5 7223
+ 1168 7220
+ 17 7225
= 7226 25
= 7225 1
+ 5 6996
+ 5 7229
+ 5 7230
+ 5 7231
+ 17 7232
+ 17 7007
+ 17 7234
+ 17 7235
+ 17 7236
+ 102 7237
= 7238 1
+ 17 7231
+ 5 7240
+ 102 7236
+ 17 7242
= 7243 25
= 7242 1
+ 17 7230
+ 5 7246
+ 102 7235
+ 17 7248
= 7249 25
= 7248 1
+ 17 7229
+ 5 7252
+ 102 7234
+ 17 7254
= 7255 25
spec 6203 6996 6204
refl 7253
law 7258
subst 7256 7252 6998 7257 7259
spec 6203 7229 6204
subst 7251 7253 6999 7260 7261
refl 7247
law 7263
subst 7250 7246 6999 7262 7264
spec 6203 7230 6204
subst 7245 7247 7000 7265 7266
refl 7241
law 7268
subst 7244 7240 7000 7267 7269
spec 6203 7231 6204
subst 7239 7241 7001 7270 7271
+ 102 7211
+ 17 7273
+ 117 7220
+ 102 7275
= 7276 103
= 7275 1
+ 102 7210
+ 5 7279
+ 117 7219
+ 17 7281
= 7282 25
= 7281 1
+ 102 7209
+ 5 7285
+ 117 7218
+ 17 7287
= 7288 25
= 7287 1
+ 102 7208
+ 5 7291
+ 117 7217
+ 17 7293
= 7294 25
= 7293 1
+ 102 7207
+ 5 7297
+ 117 7216
+ 17 7299
= 7300 25
= 7299 1
+ 102 7206
+ 17 7303
+ 117 7215
+ 102 7305
= 7306 103
= 7305 1
+ 102 7205
+ 17 7309
+ 117 7214
+ 102 7311
= 7312 103
= 7311 1
+ 102 7204
+ 17 7315
+ 117 7213
+ 102 7317
= 7318 103
spec 6337 6048 6343
refl 7316
law 7321
subst 7319 7315 6993 7320 7322
spec 6337 7204 6343
subst 7314 7316 6994 7323 7324
refl 7310
law 7326
subst 7313 7309 6994 7325 7327
spec 6337 7205 6343
subst 7308 7310 6995 7328 7329
refl 7304
law 7331
subst 7307 7303 6995 7330 7332
spec 6337 7206 6343
subst 7302 7304 6996 7333 7334
refl 7298
law 7336
subst 7301 7297 6996 7335 7337
spec 6385 7207 6386
subst 7296 7298 7229 7338 7339
refl 7292
law 7341
subst 7295 7291 7229 7340 7342
spec 6385 7208 6386
subst 7290 7292 7230 7343 7344
refl 7286
law 7346
subst 7289 7285 7230 7345 7347
spec 6385 7209 6386
subst 7284 7286 7231 7348 7349
refl 7280
law 7351
subst 7283 7279 7231 7350 7352
spec 6385 7210 6386
subst 7278 7280 7232 7353 7354
refl 7274
law 7356
subst 7277 7273 7232 7355 7357
spec 1223 7211 1228
subst 7228 7274 7233 7358 7359
subst 7228 7233 7001 7272 7360
refl 7224
law 7362
subst 7227 7223 7001 7361 7363
spec 6435 7211 6440
subst 7222 7224 7002 7364 7365
* 1388 6079
+ 6443 7367
* 1388 6081
+ 6446 7369
= 7370 1
+ 6079 7367
+ 6081 7369
= 7373 6433
= 7369 1
+ 17 6047
+ 17 7376
+ 17 7377
+ 5 7378
+ 5 7379
+ 5 7380
+ 6079 7381
+ 102 6102
+ 102 7383
+ 102 7384
+ 17 7385
+ 17 7386
+ 17 7387
+ 6081 7388
= 7389 1
+ 497 7381
+ 5 7391
+ 1168 7388
+ 17 7393
= 7394 25
= 7393 1
+ 5 7206
+ 5 7397
+ 5 7398
+ 17 7399
+ 17 7215
+ 17 7401
+ 17 7402
+ 102 7403
= 7404 1
+ 17 7398
+ 5 7406
+ 102 7402
+ 17 7408
= 7409 25
= 7408 1
+ 17 7397
+ 5 7412
+ 102 7401
+ 17 7414
= 7415 25
spec 6203 7206 6204
refl 7413
law 7418
subst 7416 7412 7208 7417 7419
spec 6203 7397 6204
subst 7411 7413 7209 7420 7421
refl 7407
law 7423
subst 7410 7406 7209 7422 7424
spec 6203 7398 6204
subst 7405 7407 7210 7425 7426
+ 102 7381
+ 17 7428
+ 117 7388
+ 102 7430
= 7431 103
= 7430 1
+ 102 7380
+ 5 7434
+ 117 7387
+ 17 7436
= 7437 25
= 7436 1
+ 102 7379
+ 5 7440
+ 117 7386
+ 17 7442
= 7443 25
= 7442 1
+ 102 7378
+ 5 7446
+ 117 7385
+ 17 7448
= 7449 25
= 7448 1
+ 102 7377
+ 17 7452
+ 117 7384
+ 102 7454
= 7455 103
= 7454 1
+ 102 7376
+ 17 7458
+ 117 7383
+ 102 7460
= 7461 103
spec 6337 6047 6343
refl 7459
law 7464
subst 7462 7458 7204 7463 7465
spec 6337 7376 6343
subst 7457 7459 7205 7466 7467
refl 7453
law 7469
subst 7456 7452 7205 7468 7470
spec 6337 7377 6343
subst 7451 7453 7206 7471 7472
refl 7447
law 7474
subst 7450 7446 7206 7473 7475
spec 6385 7378 6386
subst 7445 7447 7397 7476 7477
refl 7441
law 7479
subst 7444 7440 7397 7478 7480
spec 6385 7379 6386
subst 7439 7441 7398 7481 7482
refl 7435
law 7484
subst 7438 7434 7398 7483 7485
spec 6385 7380 6386
subst 7433 7435 7399 7486 7487
refl 7429
law 7489
subst 7432 7428 7399 7488 7490
spec 1223 7381 1228
subst 7396 7429 7400 7491 7492
subst 7396 7400 7210 7427 7493
refl 7392
law 7495
subst 7395 7391 7210 7494 7496
spec 6435 7381 6440
subst 7390 7392 7211 7497 7498
* 1387 6079
+ 6443 7500
* 1387 6081
+ 6446 7502
= 7503 1
+ 6079 7500
+ 6081 7502
= 7506 6433
= 7502 1
+ 17 6046
+ 17 7509
+ 5 7510
+ 5 7511
+ 6079 7512
+ 102 6101
+ 102 7514
+ 17 7515
+ 17 7516
+ 6081 7517
= 7518 1
+ 497 7512
+ 5 7520
+ 1168 7517
+ 17 7522
= 7523 25
= 7522 1
+ 5 7377
+ 5 7526
+ 17 7527
+ 17 7384
+ 17 7529
+ 102 7530
= 7531 1
+ 17 7526
+ 5 7533
+ 102 7529
+ 17 7535
= 7536 25
spec 6203 7377 6204
refl 7534
law 7539
subst 7537 7533 7379 7538 7540
spec 6203 7526 6204
subst 7532 7534 7380 7541 7542
+ 102 7512
+ 17 7544
+ 117 7517
+ 102 7546
= 7547 103
= 7546 1
+ 102 7511
+ 5 7550
+ 117 7516
+ 17 7552
= 7553 25
= 7552 1
+ 102 7510
+ 5 7556
+ 117 7515
+ 17 7558
= 7559 25
= 7558 1
+ 102 7509
+ 17 7562
+ 117 7514
+ 102 7564
= 7565 103
spec 6337 6046 6343
refl 7563
law 7568
subst 7566 7562 7376 7567 7569
spec 6337 7509 6343
subst 7561 7563 7377 7570 7571
refl 7557
law 7573
subst 7560 7556 7377 7572 7574
spec 6385 7510 6386
subst 7555 7557 7526 7575 7576
refl 7551
law 7578
subst 7554 7550 7526 7577 7579
spec 6385 7511 6386
subst 7549 7551 7527 7580 7581
refl 7545
law 7583
subst 7548 7544 7527 7582 7584
spec 1223 7512 1228
subst 7525 7545 7528 7585 7586
subst 7525 7528 7380 7543 7587
refl 7521
law 7589
subst 7524 7520 7380 7588 7590
spec 6435 7512 6440
subst 7519 7521 7381 7591 7592
* 1386 6079
+ 6443 7594
* 1386 6081
+ 6446 7596
= 7597 1
+ 6079 7594
+ 6081 7596
= 7600 6433
= 7596 1
+ 6079 6079
+ 6081 6081
= 7604 1
+ 497 6079
+ 5 7606
+ 1168 6081
+ 17 7608
= 7609 25
= 7608 1
+ 5 7509
+ 17 7612
spec 6203 7509 6204
+ 102 6079
+ 17 7615
+ 117 6081
+ 102 7617
= 7618 103
= 7617 1
+ 102 497
+ 5 7621
+ 117 1168
+ 17 7623
= 7624 25
spec 6337 102 6343
refl 7622
law 7627
subst 7625 7621 7509 7626 7628
spec 6385 497 6386
subst 7620 7622 7612 7629 7630
refl 7616
law 7632
subst 7619 7615 7612 7631 7633
spec 1223 6079 1228
subst 7611 7616 7613 7634 7635
subst 7611 7613 7511 7614 7636
refl 7607
law 7638
subst 7610 7606 7511 7637 7639
spec 6435 6079 6440
subst 7605 7607 7512 7640 7641
+ 6443 6443
+ 6446 6446
= 7644 1
+ 6079 6443
+ 6081 6446
= 7647 6433
= 6446 1
* 51 497
+ 5540 7650
* 51 1168
+ 2656 7652
= 7653 1
+ 5 7650
+ 17 7652
= 7656 25
= 7652 1
* 51 102
+ 2656 7659
* 51 117
+ 7659 7661
= 7662 1
+ 17 7659
+ 102 7661
= 7665 103
spec 56 102 715
refl 7664
law 7668
subst 7666 7659 102 7667 7669
+ 1 7661
= 7662 7671
spec 56 17 715
refl 7660
law 7674
subst 7672 2656 17 7673 7675
subst 7663 7664 497 7670 7676
* 51 103
+ 7659 55
= 7678 7679
spec 5543 17 5544
spec 7680 102 7681
subst 7658 7660 497 7677 7682
refl 7655
law 7684
subst 7657 7650 497 7683 7685
+ 1 7652
= 7653 7687
refl 7651
law 7689
subst 7688 5540 5 5824 7690
subst 7654 7655 6079 7686 7691
* 51 25
+ 2656 55
= 7693 7694
spec 5543 5 5544
spec 7695 497 7696
subst 7649 7651 6079 7692 7697
refl 7646
law 7699
subst 7648 6443 6079 7698 7700
+ 1 6446
= 7644 7702
refl 7643
law 7704
subst 7703 6443 6079 7698 7705
subst 7645 7646 7603 7701 7706
spec 5559 6079 5565
subst 7602 7643 7603 7707 7708
subst 7602 7603 7512 7642 7709
refl 7599
law 7711
subst 7601 7594 7512 7710 7712
+ 1 7596
= 7597 7714
refl 7595
law 7716
subst 7715 6443 6079 7698 7717
subst 7598 7599 7513 7713 7718
spec 5580 6079 5581
subst 7508 7595 7513 7719 7720
subst 7508 7513 7381 7593 7721
refl 7505
law 7723
subst 7507 7500 7381 7722 7724
+ 1 7502
= 7503 7726
refl 7501
law 7728
subst 7727 6443 6079 7698 7729
subst 7504 7505 7382 7725 7730
spec 5596 6079 5597
subst 7375 7501 7382 7731 7732
subst 7375 7382 7211 7499 7733
refl 7372
law 7735
subst 7374 7367 7211 7734 7736
+ 1 7369
= 7370 7738
refl 7368
law 7740
subst 7739 6443 6079 7698 7741
subst 7371 7372 7212 7737 7742
* 1389 1
+ 55 5594
= 7744 7745
spec 5563 1388 5564
spec 7746 6079 7747
subst 7203 7368 7212 7743 7748
subst 7203 7212 7002 7366 7749
refl 7200
law 7751
subst 7202 7195 7002 7750 7752
+ 1 7197
= 7198 7754
refl 7196
law 7756
subst 7755 6443 6079 7698 7757
subst 7199 7200 7003 7753 7758
* 1390 1
+ 55 7744
= 7760 7761
spec 5563 1389 5564
spec 7762 6079 7763
subst 6992 7196 7003 7759 7764
subst 6992 7003 6754 7194 7765
refl 6989
law 7767
subst 6991 6984 6754 7766 7768
+ 1 6986
= 6987 7770
refl 6985
law 7772
subst 7771 6443 6079 7698 7773
subst 6988 6989 6755 7769 7774
* 1391 1
+ 55 7760
= 7776 7777
spec 5563 1390 5564
spec 7778 6079 7779
subst 6742 6985 6755 7775 7780
subst 6742 6755 6467 6983 7781
refl 6739
law 7783
subst 6741 6734 6467 7782 7784
+ 1 6736
= 6737 7786
refl 6735
law 7788
subst 7787 6443 6079 7698 7789
subst 6738 6739 6468 7785 7790
* 1392 1
+ 55 7776
= 7792 7793
spec 5563 1391 5564
spec 7794 6079 7795
subst 6453 6735 6468 7791 7796
subst 6453 6468 6099 6733 7797
refl 6450
law 7799
subst 6452 6444 6099 7798 7800
+ 1 6447
= 6448 7802
refl 6445
law 7804
subst 7803 6443 6079 7698 7805
subst 6449 6450 6100 7801 7806
* 2099 1
+ 55 7792
= 7808 7809
spec 5563 1392 5564
spec 7810 6079 7811
subst 6083 6445 6100 7807 7812
subst 6083 6100 6071 6442 7813
* 2099 305
* 2099 6073
= 7816 7808
= 6073 1
+ 497 5
+ 1168 17
= 7820 1
+ 17 3329
spec 6203 102 6204
+ 17 136
+ 102 387
= 7825 103
refl 7824
law 7827
subst 7826 136 3329 5370 7828
spec 1223 5 1228
subst 7821 7824 7822 7829 7830
subst 7821 7822 6079 7823 7831
= 6073 42
refl 305
law 7834
subst 7833 304 497 4843 7835
subst 7818 7819 6079 7832 7836
refl 7815
law 7838
subst 7817 305 6079 7837 7839
* 1 6073
= 6074 7841
refl 306
law 7843
subst 7842 279 2099 2142 7844
subst 6078 7815 6080 7840 7845
subst 6078 6080 6071 7814 7846
refl 307
law 7848
subst 6077 306 6071 7847 7849
subst 6076 307 6072 7850 7849
+ 6071 1
+ 102 6149
+ 17 7853
+ 17 7854
+ 17 7855
+ 17 7856
+ 17 7857
+ 17 7858
+ 17 7859
+ 17 7860
+ 17 7861
+ 7862 5
= 7863 1
+ 1 6070
+ 5 7865
+ 5 103
= 6436 7867
all 7868
spec 34 5 715
spec 7869 1 7870
spec 32 6070 7871
+ 6070 1
+ 5 7873
+ 7861 5
+ 17 7875
= 7876 25
= 7875 1
+ 1 6069
+ 5 7879
spec 32 6069 7871
+ 6069 1
+ 5 7882
+ 7860 5
+ 17 7884
= 7885 25
= 7884 1
+ 1 6068
+ 5 7888
spec 32 6068 7871
+ 6068 1
+ 5 7891
+ 7859 5
+ 17 7893
= 7894 25
= 7893 1
+ 1 6067
+ 5 7897
spec 32 6067 7871
+ 6067 1
+ 5 7900
+ 7858 5
+ 17 7902
= 7903 25
= 7902 1
+ 1 6066
+ 5 7906
spec 32 6066 7871
+ 6066 1
+ 5 7909
+ 7857 5
+ 17 7911
= 7912 25
= 7911 1
+ 1 6065
+ 5 7915
spec 32 6065 7871
+ 6065 1
+ 5 7918
+ 7856 5
+ 17 7920
= 7921 25
= 7920 1
+ 1 6064
+ 5 7924
spec 32 6064 7871
+ 6064 1
+ 5 7927
+ 7855 5
+ 17 7929
= 7930 25
= 7929 1
+ 1 6063
+ 5 7933
spec 32 6063 7871
+ 6063 1
+ 5 7936
+ 7854 5
+ 17 7938
= 7939 25
= 7938 1
+ 1 6062
+ 5 7942
spec 32 6062 7871
+ 6062 1
+ 5 7945
+ 7853 5
+ 17 7947
= 7948 25
= 7947 1
+ 1 6061
+ 17 7951
spec 1186 1 1187
spec 7868 6061 7953
+ 6061 1
+ 17 7955
+ 6149 5
+ 102 7957
= 7958 103
= 7957 1
+ 1 6060
+ 17 7961
spec 7868 6060 7953
+ 6060 1
+ 17 7964
+ 6148 5
+ 102 7966
= 7967 103
= 7966 1
+ 1 6059
+ 17 7970
spec 7868 6059 7953
+ 6059 1
+ 17 7973
+ 6147 5
+ 102 7975
= 7976 103
= 7975 1
+ 1 6058
+ 17 7979
spec 7868 6058 7953
+ 6058 1
+ 17 7982
+ 6146 5
+ 102 7984
= 7985 103
= 7984 1
+ 1 6057
+ 17 7988
spec 7868 6057 7953
+ 6057 1
+ 17 7991
+ 6145 5
+ 102 7993
= 7994 103
= 7993 1
+ 1 6056
+ 17 7997
spec 7868 6056 7953
+ 6056 1
+ 17 8000
+ 6144 5
+ 102 8002
= 8003 103
= 8002 1
+ 1 6055
+ 17 8006
spec 7868 6055 7953
+ 6055 1
+ 17 8009
+ 6143 5
+ 102 8011
= 8012 103
= 8011 1
+ 1 6054
+ 17 8015
spec 7868 6054 7953
+ 6054 1
+ 17 8018
+ 6142 5
+ 102 8020
= 8021 103
= 8020 1
+ 1 6053
+ 17 8024
spec 7868 6053 7953
+ 6053 1
+ 17 8027
+ 6141 5
+ 102 8029
= 8030 103
= 8029 1
+ 1 6052
+ 102 8033
spec 6341 1 6342
spec 1185 6052 8035
+ 6052 1
+ 102 8037
+ 6107 5
+ 117 8039
= 8040 118
= 8039 1
+ 1 6051
+ 102 8043
spec 1185 6051 8035
+ 6051 1
+ 102 8046
+ 6106 5
+ 117 8048
= 8049 118
= 8048 1
+ 1 6050
+ 102 8052
spec 1185 6050 8035
+ 6050 1
+ 102 8055
+ 6105 5
+ 117 8057
= 8058 118
= 8057 1
+ 1 6049
+ 102 8061
spec 1185 6049 8035
+ 6049 1
+ 102 8064
+ 6104 5
+ 117 8066
= 8067 118
= 8066 1
+ 1 6048
+ 102 8070
spec 1185 6048 8035
+ 6048 1
+ 102 8073
+ 6103 5
+ 117 8075
= 8076 118
= 8075 1
+ 1 6047
+ 102 8079
spec 1185 6047 8035
+ 6047 1
+ 102 8082
+ 6102 5
+ 117 8084
= 8085 118
= 8084 1
+ 1 6046
+ 102 8088
spec 1185 6046 8035
+ 6046 1
+ 102 8091
+ 6101 5
+ 117 8093
= 8094 118
= 8093 1
+ 102 3444
spec 1185 102 8035
+ 102 103
+ 117 876
= 8100 118
spec 1194 1 1195
refl 8099
law 8103
subst 8101 103 3444 8102 8104
+ 6101 1
+ 117 118
= 8106 8107
+ 353 5
+ 8109 1
= 8110 6338
all 8111
spec 23 102 715
spec 8112 102 8113
spec 8108 1 8114
subst 8096 8099 8097 8105 8115
subst 8096 8097 8088 8098 8116
refl 8092
law 8118
subst 8095 8091 8088 8117 8119
+ 6102 1
+ 117 8106
= 8121 8122
spec 8112 6046 8113
spec 8123 1 8124
subst 8087 8092 8089 8120 8125
subst 8087 8089 8079 8090 8126
refl 8083
law 8128
subst 8086 8082 8079 8127 8129
+ 6103 1
+ 117 8121
= 8131 8132
spec 8112 6047 8113
spec 8133 1 8134
subst 8078 8083 8080 8130 8135
subst 8078 8080 8070 8081 8136
refl 8074
law 8138
subst 8077 8073 8070 8137 8139
+ 6104 1
+ 117 8131
= 8141 8142
spec 8112 6048 8113
spec 8143 1 8144
subst 8069 8074 8071 8140 8145
subst 8069 8071 8061 8072 8146
refl 8065
law 8148
subst 8068 8064 8061 8147 8149
+ 6105 1
+ 117 8141
= 8151 8152
spec 8112 6049 8113
spec 8153 1 8154
subst 8060 8065 8062 8150 8155
subst 8060 8062 8052 8063 8156
refl 8056
law 8158
subst 8059 8055 8052 8157 8159
+ 6106 1
+ 117 8151
= 8161 8162
spec 8112 6050 8113
spec 8163 1 8164
subst 8051 8056 8053 8160 8165
subst 8051 8053 8043 8054 8166
refl 8047
law 8168
subst 8050 8046 8043 8167 8169
+ 6107 1
+ 117 8161
= 8171 8172
spec 8112 6051 8113
spec 8173 1 8174
subst 8042 8047 8044 8170 8175
subst 8042 8044 8033 8045 8176
refl 8038
law 8178
subst 8041 8037 8033 8177 8179
+ 6141 1
+ 117 8171
= 8181 8182
spec 8112 6052 8113
spec 8183 1 8184
subst 8032 8038 8034 8180 8185
subst 8032 8034 8024 8036 8186
refl 8028
law 8188
subst 8031 8027 8024 8187 8189
+ 6142 1
+ 102 8181
= 8191 8192
spec 1226 6053 1227
spec 8193 1 8194
subst 8023 8028 8025 8190 8195
subst 8023 8025 8015 8026 8196
refl 8019
law 8198
subst 8022 8018 8015 8197 8199
+ 6143 1
+ 102 8191
= 8201 8202
spec 1226 6054 1227
spec 8203 1 8204
subst 8014 8019 8016 8200 8205
subst 8014 8016 8006 8017 8206
refl 8010
law 8208
subst 8013 8009 8006 8207 8209
+ 6144 1
+ 102 8201
= 8211 8212
spec 1226 6055 1227
spec 8213 1 8214
subst 8005 8010 8007 8210 8215
subst 8005 8007 7997 8008 8216
refl 8001
law 8218
subst 8004 8000 7997 8217 8219
+ 6145 1
+ 102 8211
= 8221 8222
spec 1226 6056 1227
spec 8223 1 8224
subst 7996 8001 7998 8220 8225
subst 7996 7998 7988 7999 8226
refl 7992
law 8228
subst 7995 7991 7988 8227 8229
+ 6146 1
+ 102 8221
= 8231 8232
spec 1226 6057 1227
spec 8233 1 8234
subst 7987 7992 7989 8230 8235
subst 7987 7989 7979 7990 8236
refl 7983
law 8238
subst 7986 7982 7979 8237 8239
+ 6147 1
+ 102 8231
= 8241 8242
spec 1226 6058 1227
spec 8243 1 8244
subst 7978 7983 7980 8240 8245
subst 7978 7980 7970 7981 8246
refl 7974
law 8248
subst 7977 7973 7970 8247 8249
+ 6148 1
+ 102 8241
= 8251 8252
spec 1226 6059 1227
spec 8253 1 8254
subst 7969 7974 7971 8250 8255
subst 7969 7971 7961 7972 8256
refl 7965
law 8258
subst 7968 7964 7961 8257 8259
+ 6149 1
+ 102 8251
= 8261 8262
spec 1226 6060 1227
spec 8263 1 8264
subst 7960 7965 7962 8260 8265
subst 7960 7962 7951 7963 8266
refl 7956
law 8268
subst 7959 7955 7951 8267 8269
+ 7853 1
+ 102 8261
= 8271 8272
spec 1226 6061 1227
spec 8273 1 8274
subst 7950 7956 7952 8270 8275
subst 7950 7952 7942 7954 8276
refl 7946
law 8278
subst 7949 7945 7942 8277 8279
+ 7854 1
+ 17 8271
= 8281 8282
spec 6438 6062 6439
spec 8283 1 8284
subst 7941 7946 7943 8280 8285
subst 7941 7943 7933 7944 8286
refl 7937
law 8288
subst 7940 7936 7933 8287 8289
+ 7855 1
+ 17 8281
= 8291 8292
spec 6438 6063 6439
spec 8293 1 8294
subst 7932 7937 7934 8290 8295
subst 7932 7934 7924 7935 8296
refl 7928
law 8298
subst 7931 7927 7924 8297 8299
+ 7856 1
+ 17 8291
= 8301 8302
spec 6438 6064 6439
spec 8303 1 8304
subst 7923 7928 7925 8300 8305
subst 7923 7925 7915 7926 8306
refl 7919
law 8308
subst 7922 7918 7915 8307 8309
+ 7857 1
+ 17 8301
= 8311 8312
spec 6438 6065 6439
spec 8313 1 8314
subst 7914 7919 7916 8310 8315
subst 7914 7916 7906 7917 8316
refl 7910
law 8318
subst 7913 7909 7906 8317 8319
+ 7858 1
+ 17 8311
= 8321 8322
spec 6438 6066 6439
spec 8323 1 8324
subst 7905 7910 7907 8320 8325
subst 7905 7907 7897 7908 8326
refl 7901
law 8328
subst 7904 7900 7897 8327 8329
+ 7859 1
+ 17 8321
= 8331 8332
spec 6438 6067 6439
spec 8333 1 8334
subst 7896 7901 7898 8330 8335
subst 7896 7898 7888 7899 8336
refl 7892
law 8338
subst 7895 7891 7888 8337 8339
+ 7860 1
+ 17 8331
= 8341 8342
spec 6438 6068 6439
spec 8343 1 8344
subst 7887 7892 7889 8340 8345
subst 7887 7889 7879 7890 8346
refl 7883
law 8348
subst 7886 7882 7879 8347 8349
+ 7861 1
+ 17 8341
= 8351 8352
spec 6438 6069 6439
spec 8353 1 8354
subst 7878 7883 7880 8350 8355
subst 7878 7880 7865 7881 8356
refl 7874
law 8358
subst 7877 7873 7865 8357 8359
+ 7862 1
+ 17 8351
= 8361 8362
spec 6438 6070 6439
spec 8363 1 8364
subst 7864 7874 7866 8360 8365
subst 7864 7866 6072 7872 8366
= 6044 13
= 6043 1
+ 5 5798
+ 5 8370
+ 5 8371
+ 5 8372
+ 5 8373
+ 5 8374
+ 6062 8375
+ 17 17
+ 17 8377
+ 17 8378
+ 17 8379
+ 17 8380
+ 17 8381
+ 17 8382
+ 17 8383
+ 7853 8384
= 8385 1
+ 5 6139
+ 17 8387
+ 17 6157
+ 102 8389
= 8390 1
+ 5 6140
+ 17 6158
= 8393 25
refl 8392
law 8395
subst 8394 6140 6070 6240 8396
spec 6203 6139 6204
subst 8391 8392 6071 8397 8398
+ 6061 8375
+ 17 8400
+ 6149 8384
+ 102 8402
= 8403 103
= 8402 1
+ 5 6060
+ 5 8406
+ 5 8407
+ 5 8408
+ 5 8409
+ 5 8410
+ 5 8411
+ 5 8412
+ 5 8413
+ 17 8414
+ 17 6148
+ 17 8416
+ 17 8417
+ 17 8418
+ 17 8419
+ 17 8420
+ 17 8421
+ 17 8422
+ 17 8423
+ 102 8424
= 8425 1
+ 17 8413
+ 5 8427
+ 102 8423
+ 17 8429
= 8430 25
= 8429 1
+ 17 8412
+ 5 8433
+ 102 8422
+ 17 8435
= 8436 25
= 8435 1
+ 17 8411
+ 5 8439
+ 102 8421
+ 17 8441
= 8442 25
= 8441 1
+ 17 8410
+ 5 8445
+ 102 8420
+ 17 8447
= 8448 25
= 8447 1
+ 17 8409
+ 5 8451
+ 102 8419
+ 17 8453
= 8454 25
= 8453 1
+ 17 8408
+ 5 8457
+ 102 8418
+ 17 8459
= 8460 25
= 8459 1
+ 17 8407
+ 5 8463
+ 102 8417
+ 17 8465
= 8466 25
= 8465 1
+ 17 8406
+ 5 8469
+ 102 8416
+ 17 8471
= 8472 25
spec 6203 6060 6204
refl 8470
law 8475
subst 8473 8469 6132 8474 8476
spec 6203 8406 6204
subst 8468 8470 6133 8477 8478
refl 8464
law 8480
subst 8467 8463 6133 8479 8481
spec 6203 8407 6204
subst 8462 8464 6134 8482 8483
refl 8458
law 8485
subst 8461 8457 6134 8484 8486
spec 6203 8408 6204
subst 8456 8458 6135 8487 8488
refl 8452
law 8490
subst 8455 8451 6135 8489 8491
spec 6203 8409 6204
subst 8450 8452 6136 8492 8493
refl 8446
law 8495
subst 8449 8445 6136 8494 8496
spec 6203 8410 6204
subst 8444 8446 6137 8497 8498
refl 8440
law 8500
subst 8443 8439 6137 8499 8501
spec 6203 8411 6204
subst 8438 8440 6138 8502 8503
refl 8434
law 8505
subst 8437 8433 6138 8504 8506
spec 6203 8412 6204
subst 8432 8434 6139 8507 8508
refl 8428
law 8510
subst 8431 8427 6139 8509 8511
spec 6203 8413 6204
subst 8426 8428 8387 8512 8513
+ 6060 8375
+ 17 8515
+ 6148 8384
+ 102 8517
= 8518 103
= 8517 1
+ 5 6059
+ 5 8521
+ 5 8522
+ 5 8523
+ 5 8524
+ 5 8525
+ 5 8526
+ 5 8527
+ 5 8528
+ 17 8529
+ 17 6147
+ 17 8531
+ 17 8532
+ 17 8533
+ 17 8534
+ 17 8535
+ 17 8536
+ 17 8537
+ 17 8538
+ 102 8539
= 8540 1
+ 17 8528
+ 5 8542
+ 102 8538
+ 17 8544
= 8545 25
= 8544 1
+ 17 8527
+ 5 8548
+ 102 8537
+ 17 8550
= 8551 25
= 8550 1
+ 17 8526
+ 5 8554
+ 102 8536
+ 17 8556
= 8557 25
= 8556 1
+ 17 8525
+ 5 8560
+ 102 8535
+ 17 8562
= 8563 25
= 8562 1
+ 17 8524
+ 5 8566
+ 102 8534
+ 17 8568
= 8569 25
= 8568 1
+ 17 8523
+ 5 8572
+ 102 8533
+ 17 8574
= 8575 25
= 8574 1
+ 17 8522
+ 5 8578
+ 102 8532
+ 17 8580
= 8581 25
= 8580 1
+ 17 8521
+ 5 8584
+ 102 8531
+ 17 8586
= 8587 25
spec 6203 6059 6204
refl 8585
law 8590
subst 8588 8584 8406 8589 8591
spec 6203 8521 6204
subst 8583 8585 8407 8592 8593
refl 8579
law 8595
subst 8582 8578 8407 8594 8596
spec 6203 8522 6204
subst 8577 8579 8408 8597 8598
refl 8573
law 8600
subst 8576 8572 8408 8599 8601
spec 6203 8523 6204
subst 8571 8573 8409 8602 8603
refl 8567
law 8605
subst 8570 8566 8409 8604 8606
spec 6203 8524 6204
subst 8565 8567 8410 8607 8608
refl 8561
law 8610
subst 8564 8560 8410 8609 8611
spec 6203 8525 6204
subst 8559 8561 8411 8612 8613
refl 8555
law 8615
subst 8558 8554 8411 8614 8616
spec 6203 8526 6204
subst 8553 8555 8412 8617 8618
refl 8549
law 8620
subst 8552 8548 8412 8619 8621
spec 6203 8527 6204
subst 8547 8549 8413 8622 8623
refl 8543
law 8625
subst 8546 8542 8413 8624 8626
spec 6203 8528 6204
subst 8541 8543 8414 8627 8628
+ 6059 8375
+ 17 8630
+ 6147 8384
+ 102 8632
= 8633 103
= 8632 1
+ 5 6058
+ 5 8636
+ 5 8637
+ 5 8638
+ 5 8639
+ 5 8640
+ 5 8641
+ 5 8642
+ 5 8643
+ 17 8644
+ 17 6146
+ 17 8646
+ 17 8647
+ 17 8648
+ 17 8649
+ 17 8650
+ 17 8651
+ 17 8652
+ 17 8653
+ 102 8654
= 8655 1
+ 17 8643
+ 5 8657
+ 102 8653
+ 17 8659
= 8660 25
= 8659 1
+ 17 8642
+ 5 8663
+ 102 8652
+ 17 8665
= 8666 25
= 8665 1
+ 17 8641
+ 5 8669
+ 102 8651
+ 17 8671
= 8672 25
= 8671 1
+ 17 8640
+ 5 8675
+ 102 8650
+ 17 8677
= 8678 25
= 8677 1
+ 17 8639
+ 5 8681
+ 102 8649
+ 17 8683
= 8684 25
= 8683 1
+ 17 8638
+ 5 8687
+ 102 8648
+ 17 8689
= 8690 25
= 8689 1
+ 17 8637
+ 5 8693
+ 102 8647
+ 17 8695
= 8696 25
= 8695 1
+ 17 8636
+ 5 8699
+ 102 8646
+ 17 8701
= 8702 25
spec 6203 6058 6204
refl 8700
law 8705
subst 8703 8699 8521 8704 8706
spec 6203 8636 6204
subst 8698 8700 8522 8707 8708
refl 8694
law 8710
subst 8697 8693 8522 8709 8711
spec 6203 8637 6204
subst 8692 8694 8523 8712 8713
refl 8688
law 8715
subst 8691 8687 8523 8714 8716
spec 6203 8638 6204
subst 8686 8688 8524 8717 8718
refl 8682
law 8720
subst 8685 8681 8524 8719 8721
spec 6203 8639 6204
subst 8680 8682 8525 8722 8723
refl 8676
law 8725
subst 8679 8675 8525 8724 8726
spec 6203 8640 6204
subst 8674 8676 8526 8727 8728
refl 8670
law 8730
subst 8673 8669 8526 8729 8731
spec 6203 8641 6204
subst 8668 8670 8527 8732 8733
refl 8664
law 8735
subst 8667 8663 8527 8734 8736
spec 6203 8642 6204
subst 8662 8664 8528 8737 8738
refl 8658
law 8740
subst 8661 8657 8528 8739 8741
spec 6203 8643 6204
subst 8656 8658 8529 8742 8743
+ 6058 8375
+ 17 8745
+ 6146 8384
+ 102 8747
= 8748 103
= 8747 1
+ 5 6057
+ 5 8751
+ 5 8752
+ 5 8753
+ 5 8754
+ 5 8755
+ 5 8756
+ 5 8757
+ 5 8758
+ 17 8759
+ 17 6145
+ 17 8761
+ 17 8762
+ 17 8763
+ 17 8764
+ 17 8765
+ 17 8766
+ 17 8767
+ 17 8768
+ 102 8769
= 8770 1
+ 17 8758
+ 5 8772
+ 102 8768
+ 17 8774
= 8775 25
= 8774 1
+ 17 8757
+ 5 8778
+ 102 8767
+ 17 8780
= 8781 25
= 8780 1
+ 17 8756
+ 5 8784
+ 102 8766
+ 17 8786
= 8787 25
= 8786 1
+ 17 8755
+ 5 8790
+ 102 8765
+ 17 8792
= 8793 25
= 8792 1
+ 17 8754
+ 5 8796
+ 102 8764
+ 17 8798
= 8799 25
= 8798 1
+ 17 8753
+ 5 8802
+ 102 8763
+ 17 8804
= 8805 25
= 8804 1
+ 17 8752
+ 5 8808
+ 102 8762
+ 17 8810
= 8811 25
= 8810 1
+ 17 8751
+ 5 8814
+ 102 8761
+ 17 8816
= 8817 25
spec 6203 6057 6204
refl 8815
law 8820
subst 8818 8814 8636 8819 8821
spec 6203 8751 6204
subst 8813 8815 8637 8822 8823
refl 8809
law 8825
subst 8812 8808 8637 8824 8826
spec 6203 8752 6204
subst 8807 8809 8638 8827 8828
refl 8803
law 8830
subst 8806 8802 8638 8829 8831
spec 6203 8753 6204
subst 8801 8803 8639 8832 8833
refl 8797
law 8835
subst 8800 8796 8639 8834 8836
spec 6203 8754 6204
subst 8795 8797 8640 8837 8838
refl 8791
law 8840
subst 8794 8790 8640 8839 8841
spec 6203 8755 6204
subst 8789 8791 8641 8842 8843
refl 8785
law 8845
subst 8788 8784 8641 8844 8846
spec 6203 8756 6204
subst 8783 8785 8642 8847 8848
refl 8779
law 8850
subst 8782 8778 8642 8849 8851
spec 6203 8757 6204
subst 8777 8779 8643 8852 8853
refl 8773
law 8855
subst 8776 8772 8643 8854 8856
spec 6203 8758 6204
subst 8771 8773 8644 8857 8858
+ 6057 8375
+ 17 8860
+ 6145 8384
+ 102 8862
= 8863 103
= 8862 1
+ 5 6056
+ 5 8866
+ 5 8867
+ 5 8868
+ 5 8869
+ 5 8870
+ 5 8871
+ 5 8872
+ 5 8873
+ 17 8874
+ 17 6144
+ 17 8876
+ 17 8877
+ 17 8878
+ 17 8879
+ 17 8880
+ 17 8881
+ 17 8882
+ 17 8883
+ 102 8884
= 8885 1
+ 17 8873
+ 5 8887
+ 102 8883
+ 17 8889
= 8890 25
= 8889 1
+ 17 8872
+ 5 8893
+ 102 8882
+ 17 8895
= 8896 25
= 8895 1
+ 17 8871
+ 5 8899
+ 102 8881
+ 17 8901
= 8902 25
= 8901 1
+ 17 8870
+ 5 8905
+ 102 8880
+ 17 8907
= 8908 25
= 8907 1
+ 17 8869
+ 5 8911
+ 102 8879
+ 17 8913
= 8914 25
= 8913 1
+ 17 8868
+ 5 8917
+ 102 8878
+ 17 8919
= 8920 25
= 8919 1
+ 17 8867
+ 5 8923
+ 102 8877
+ 17 8925
= 8926 25
= 8925 1
+ 17 8866
+ 5 8929
+ 102 8876
+ 17 8931
= 8932 25
spec 6203 6056 6204
refl 8930
law 8935
subst 8933 8929 8751 8934 8936
spec 6203 8866 6204
subst 8928 8930 8752 8937 8938
refl 8924
law 8940
subst 8927 8923 8752 8939 8941
spec 6203 8867 6204
subst 8922 8924 8753 8942 8943
refl 8918
law 8945
subst 8921 8917 8753 8944 8946
spec 6203 8868 6204
subst 8916 8918 8754 8947 8948
refl 8912
law 8950
subst 8915 8911 8754 8949 8951
spec 6203 8869 6204
subst 8910 8912 8755 8952 8953
refl 8906
law 8955
subst 8909 8905 8755 8954 8956
spec 6203 8870 6204
subst 8904 8906 8756 8957 8958
refl 8900
law 8960
subst 8903 8899 8756 8959 8961
spec 6203 8871 6204
subst 8898 8900 8757 8962 8963
refl 8894
law 8965
subst 8897 8893 8757 8964 8966
spec 6203 8872 6204
subst 8892 8894 8758 8967 8968
refl 8888
law 8970
subst 8891 8887 8758 8969 8971
spec 6203 8873 6204
subst 8886 8888 8759 8972 8973
+ 6056 8375
+ 17 8975
+ 6144 8384
+ 102 8977
= 8978 103
= 8977 1
+ 5 6055
+ 5 8981
+ 5 8982
+ 5 8983
+ 5 8984
+ 5 8985
+ 5 8986
+ 5 8987
+ 5 8988
+ 17 8989
+ 17 6143
+ 17 8991
+ 17 8992
+ 17 8993
+ 17 8994
+ 17 8995
+ 17 8996
+ 17 8997
+ 17 8998
+ 102 8999
= 9000 1
+ 17 8988
+ 5 9002
+ 102 8998
+ 17 9004
= 9005 25
= 9004 1
+ 17 8987
+ 5 9008
+ 102 8997
+ 17 9010
= 9011 25
= 9010 1
+ 17 8986
+ 5 9014
+ 102 8996
+ 17 9016
= 9017 25
= 9016 1
+ 17 8985
+ 5 9020
+ 102 8995
+ 17 9022
= 9023 25
= 9022 1
+ 17 8984
+ 5 9026
+ 102 8994
+ 17 9028
= 9029 25
= 9028 1
+ 17 8983
+ 5 9032
+ 102 8993
+ 17 9034
= 9035 25
= 9034 1
+ 17 8982
+ 5 9038
+ 102 8992
+ 17 9040
= 9041 25
= 9040 1
+ 17 8981
+ 5 9044
+ 102 8991
+ 17 9046
= 9047 25
spec 6203 6055 6204
refl 9045
law 9050
subst 9048 9044 8866 9049 9051
spec 6203 8981 6204
subst 9043 9045 8867 9052 9053
refl 9039
law 9055
subst 9042 9038 8867 9054 9056
spec 6203 8982 6204
subst 9037 9039 8868 9057 9058
refl 9033
law 9060
subst 9036 9032 8868 9059 9061
spec 6203 8983 6204
subst 9031 9033 8869 9062 9063
refl 9027
law 9065
subst 9030 9026 8869 9064 9066
spec 6203 8984 6204
subst 9025 9027 8870 9067 9068
refl 9021
law 9070
subst 9024 9020 8870 9069 9071
spec 6203 8985 6204
subst 9019 9021 8871 9072 9073
refl 9015
law 9075
subst 9018 9014 8871 9074 9076
spec 6203 8986 6204
subst 9013 9015 8872 9077 9078
refl 9009
law 9080
subst 9012 9008 8872 9079 9081
spec 6203 8987 6204
subst 9007 9009 8873 9082 9083
refl 9003
law 9085
subst 9006 9002 8873 9084 9086
spec 6203 8988 6204
subst 9001 9003 8874 9087 9088
+ 6055 8375
+ 17 9090
+ 6143 8384
+ 102 9092
= 9093 103
= 9092 1
+ 5 6054
+ 5 9096
+ 5 9097
+ 5 9098
+ 5 9099
+ 5 9100
+ 5 9101
+ 5 9102
+ 5 9103
+ 17 9104
+ 17 6142
+ 17 9106
+ 17 9107
+ 17 9108
+ 17 9109
+ 17 9110
+ 17 9111
+ 17 9112
+ 17 9113
+ 102 9114
= 9115 1
+ 17 9103
+ 5 9117
+ 102 9113
+ 17 9119
= 9120 25
= 9119 1
+ 17 9102
+ 5 9123
+ 102 9112
+ 17 9125
= 9126 25
= 9125 1
+ 17 9101
+ 5 9129
+ 102 9111
+ 17 9131
= 9132 25
= 9131 1
+ 17 9100
+ 5 9135
+ 102 9110
+ 17 9137
= 9138 25
= 9137 1
+ 17 9099
+ 5 9141
+ 102 9109
+ 17 9143
= 9144 25
= 9143 1
+ 17 9098
+ 5 9147
+ 102 9108
+ 17 9149
= 9150 25
= 9149 1
+ 17 9097
+ 5 9153
+ 102 9107
+ 17 9155
= 9156 25
= 9155 1
+ 17 9096
+ 5 9159
+ 102 9106
+ 17 9161
= 9162 25
spec 6203 6054 6204
refl 9160
law 9165
subst 9163 9159 8981 9164 9166
spec 6203 9096 6204
subst 9158 9160 8982 9167 9168
refl 9154
law 9170
subst 9157 9153 8982 9169 9171
spec 6203 9097 6204
subst 9152 9154 8983 9172 9173
refl 9148
law 9175
subst 9151 9147 8983 9174 9176
spec 6203 9098 6204
subst 9146 9148 8984 9177 9178
refl 9142
law 9180
subst 9145 9141 8984 9179 9181
spec 6203 9099 6204
subst 9140 9142 8985 9182 9183
refl 9136
law 9185
subst 9139 9135 8985 9184 9186
spec 6203 9100 6204
subst 9134 9136 8986 9187 9188
refl 9130
law 9190
subst 9133 9129 8986 9189 9191
spec 6203 9101 6204
subst 9128 9130 8987 9192 9193
refl 9124
law 9195
subst 9127 9123 8987 9194 9196
spec 6203 9102 6204
subst 9122 9124 8988 9197 9198
refl 9118
law 9200
subst 9121 9117 8988 9199 9201
spec 6203 9103 6204
subst 9116 9118 8989 9202 9203
+ 6054 8375
+ 17 9205
+ 6142 8384
+ 102 9207
= 9208 103
= 9207 1
+ 5 6053
+ 5 9211
+ 5 9212
+ 5 9213
+ 5 9214
+ 5 9215
+ 5 9216
+ 5 9217
+ 5 9218
+ 17 9219
+ 17 6141
+ 17 9221
+ 17 9222
+ 17 9223
+ 17 9224
+ 17 9225
+ 17 9226
+ 17 9227
+ 17 9228
+ 102 9229
= 9230 1
+ 17 9218
+ 5 9232
+ 102 9228
+ 17 9234
= 9235 25
= 9234 1
+ 17 9217
+ 5 9238
+ 102 9227
+ 17 9240
= 9241 25
= 9240 1
+ 17 9216
+ 5 9244
+ 102 9226
+ 17 9246
= 9247 25
= 9246 1
+ 17 9215
+ 5 9250
+ 102 9225
+ 17 9252
= 9253 25
= 9252 1
+ 17 9214
+ 5 9256
+ 102 9224
+ 17 9258
= 9259 25
= 9258 1
+ 17 9213
+ 5 9262
+ 102 9223
+ 17 9264
= 9265 25
= 9264 1
+ 17 9212
+ 5 9268
+ 102 9222
+ 17 9270
= 9271 25
= 9270 1
+ 17 9211
+ 5 9274
+ 102 9221
+ 17 9276
= 9277 25
spec 6203 6053 6204
refl 9275
law 9280
subst 9278 9274 9096 9279 9281
spec 6203 9211 6204
subst 9273 9275 9097 9282 9283
refl 9269
law 9285
subst 9272 9268 9097 9284 9286
spec 6203 9212 6204
subst 9267 9269 9098 9287 9288
refl 9263
law 9290
subst 9266 9262 9098 9289 9291
spec 6203 9213 6204
subst 9261 9263 9099 9292 9293
refl 9257
law 9295
subst 9260 9256 9099 9294 9296
spec 6203 9214 6204
subst 9255 9257 9100 9297 9298
refl 9251
law 9300
subst 9254 9250 9100 9299 9301
spec 6203 9215 6204
subst 9249 9251 9101 9302 9303
refl 9245
law 9305
subst 9248 9244 9101 9304 9306
spec 6203 9216 6204
subst 9243 9245 9102 9307 9308
refl 9239
law 9310
subst 9242 9238 9102 9309 9311
spec 6203 9217 6204
subst 9237 9239 9103 9312 9313
refl 9233
law 9315
subst 9236 9232 9103 9314 9316
spec 6203 9218 6204
subst 9231 9233 9104 9317 9318
+ 6053 8375
+ 17 9320
+ 6141 8384
+ 102 9322
= 9323 103
= 9322 1
+ 5 6052
+ 5 9326
+ 5 9327
+ 5 9328
+ 5 9329
+ 5 9330
+ 5 9331
+ 5 9332
+ 5 9333
+ 102 9334
+ 17 6107
+ 17 9336
+ 17 9337
+ 17 9338
+ 17 9339
+ 17 9340
+ 17 9341
+ 17 9342
+ 17 9343
+ 117 9344
= 9345 1
+ 102 9333
+ 5 9347
+ 117 9343
+ 17 9349
= 9350 25
= 9349 1
+ 102 9332
+ 5 9353
+ 117 9342
+ 17 9355
= 9356 25
= 9355 1
+ 102 9331
+ 5 9359
+ 117 9341
+ 17 9361
= 9362 25
= 9361 1
+ 102 9330
+ 5 9365
+ 117 9340
+ 17 9367
= 9368 25
= 9367 1
+ 102 9329
+ 5 9371
+ 117 9339
+ 17 9373
= 9374 25
= 9373 1
+ 102 9328
+ 5 9377
+ 117 9338
+ 17 9379
= 9380 25
= 9379 1
+ 102 9327
+ 5 9383
+ 117 9337
+ 17 9385
= 9386 25
= 9385 1
+ 102 9326
+ 5 9389
+ 117 9336
+ 17 9391
= 9392 25
spec 6385 6052 6386
refl 9390
law 9395
subst 9393 9389 9211 9394 9396
spec 6385 9326 6386
subst 9388 9390 9212 9397 9398
refl 9384
law 9400
subst 9387 9383 9212 9399 9401
spec 6385 9327 6386
subst 9382 9384 9213 9402 9403
refl 9378
law 9405
subst 9381 9377 9213 9404 9406
spec 6385 9328 6386
subst 9376 9378 9214 9407 9408
refl 9372
law 9410
subst 9375 9371 9214 9409 9411
spec 6385 9329 6386
subst 9370 9372 9215 9412 9413
refl 9366
law 9415
subst 9369 9365 9215 9414 9416
spec 6385 9330 6386
subst 9364 9366 9216 9417 9418
refl 9360
law 9420
subst 9363 9359 9216 9419 9421
spec 6385 9331 6386
subst 9358 9360 9217 9422 9423
refl 9354
law 9425
subst 9357 9353 9217 9424 9426
spec 6385 9332 6386
subst 9352 9354 9218 9427 9428
refl 9348
law 9430
subst 9351 9347 9218 9429 9431
spec 6385 9333 6386
subst 9346 9348 9219 9432 9433
+ 6052 8375
+ 102 9435
+ 6107 8384
+ 117 9437
= 9438 118
= 9437 1
+ 5 6051
+ 5 9441
+ 5 9442
+ 5 9443
+ 5 9444
+ 5 9445
+ 5 9446
+ 5 9447
+ 5 9448
+ 102 9449
+ 17 6106
+ 17 9451
+ 17 9452
+ 17 9453
+ 17 9454
+ 17 9455
+ 17 9456
+ 17 9457
+ 17 9458
+ 117 9459
= 9460 1
+ 102 9448
+ 5 9462
+ 117 9458
+ 17 9464
= 9465 25
= 9464 1
+ 102 9447
+ 5 9468
+ 117 9457
+ 17 9470
= 9471 25
= 9470 1
+ 102 9446
+ 5 9474
+ 117 9456
+ 17 9476
= 9477 25
= 9476 1
+ 102 9445
+ 5 9480
+ 117 9455
+ 17 9482
= 9483 25
= 9482 1
+ 102 9444
+ 5 9486
+ 117 9454
+ 17 9488
= 9489 25
= 9488 1
+ 102 9443
+ 5 9492
+ 117 9453
+ 17 9494
= 9495 25
= 9494 1
+ 102 9442
+ 5 9498
+ 117 9452
+ 17 9500
= 9501 25
= 9500 1
+ 102 9441
+ 5 9504
+ 117 9451
+ 17 9506
= 9507 25
spec 6385 6051 6386
refl 9505
law 9510
subst 9508 9504 9326 9509 9511
spec 6385 9441 6386
subst 9503 9505 9327 9512 9513
refl 9499
law 9515
subst 9502 9498 9327 9514 9516
spec 6385 9442 6386
subst 9497 9499 9328 9517 9518
refl 9493
law 9520
subst 9496 9492 9328 9519 9521
spec 6385 9443 6386
subst 9491 9493 9329 9522 9523
refl 9487
law 9525
subst 9490 9486 9329 9524 9526
spec 6385 9444 6386
subst 9485 9487 9330 9527 9528
refl 9481
law 9530
subst 9484 9480 9330 9529 9531
spec 6385 9445 6386
subst 9479 9481 9331 9532 9533
refl 9475
law 9535
subst 9478 9474 9331 9534 9536
spec 6385 9446 6386
subst 9473 9475 9332 9537 9538
refl 9469
law 9540
subst 9472 9468 9332 9539 9541
spec 6385 9447 6386
subst 9467 9469 9333 9542 9543
refl 9463
law 9545
subst 9466 9462 9333 9544 9546
spec 6385 9448 6386
subst 9461 9463 9334 9547 9548
+ 6051 8375
+ 102 9550
+ 6106 8384
+ 117 9552
= 9553 118
= 9552 1
+ 5 6050
+ 5 9556
+ 5 9557
+ 5 9558
+ 5 9559
+ 5 9560
+ 5 9561
+ 5 9562
+ 5 9563
+ 102 9564
+ 17 6105
+ 17 9566
+ 17 9567
+ 17 9568
+ 17 9569
+ 17 9570
+ 17 9571
+ 17 9572
+ 17 9573
+ 117 9574
= 9575 1
+ 102 9563
+ 5 9577
+ 117 9573
+ 17 9579
= 9580 25
= 9579 1
+ 102 9562
+ 5 9583
+ 117 9572
+ 17 9585
= 9586 25
= 9585 1
+ 102 9561
+ 5 9589
+ 117 9571
+ 17 9591
= 9592 25
= 9591 1
+ 102 9560
+ 5 9595
+ 117 9570
+ 17 9597
= 9598 25
= 9597 1
+ 102 9559
+ 5 9601
+ 117 9569
+ 17 9603
= 9604 25
= 9603 1
+ 102 9558
+ 5 9607
+ 117 9568
+ 17 9609
= 9610 25
= 9609 1
+ 102 9557
+ 5 9613
+ 117 9567
+ 17 9615
= 9616 25
= 9615 1
+ 102 9556
+ 5 9619
+ 117 9566
+ 17 9621
= 9622 25
spec 6385 6050 6386
refl 9620
law 9625
subst 9623 9619 9441 9624 9626
spec 6385 9556 6386
subst 9618 9620 9442 9627 9628
refl 9614
law 9630
subst 9617 9613 9442 9629 9631
spec 6385 9557 6386
subst 9612 9614 9443 9632 9633
refl 9608
law 9635
subst 9611 9607 9443 9634 9636
spec 6385 9558 6386
subst 9606 9608 9444 9637 9638
refl 9602
law 9640
subst 9605 9601 9444 9639 9641
spec 6385 9559 6386
subst 9600 9602 9445 9642 9643
refl 9596
law 9645
subst 9599 9595 9445 9644 9646
spec 6385 9560 6386
subst 9594 9596 9446 9647 9648
refl 9590
law 9650
subst 9593 9589 9446 9649 9651
spec 6385 9561 6386
subst 9588 9590 9447 9652 9653
refl 9584
law 9655
subst 9587 9583 9447 9654 9656
spec 6385 9562 6386
subst 9582 9584 9448 9657 9658
refl 9578
law 9660
subst 9581 9577 9448 9659 9661
spec 6385 9563 6386
subst 9576 9578 9449 9662 9663
+ 6050 8375
+ 102 9665
+ 6105 8384
+ 117 9667
= 9668 118
= 9667 1
+ 5 6049
+ 5 9671
+ 5 9672
+ 5 9673
+ 5 9674
+ 5 9675
+ 5 9676
+ 5 9677
+ 5 9678
+ 102 9679
+ 17 6104
+ 17 9681
+ 17 9682
+ 17 9683
+ 17 9684
+ 17 9685
+ 17 9686
+ 17 9687
+ 17 9688
+ 117 9689
= 9690 1
+ 102 9678
+ 5 9692
+ 117 9688
+ 17 9694
= 9695 25
= 9694 1
+ 102 9677
+ 5 9698
+ 117 9687
+ 17 9700
= 9701 25
= 9700 1
+ 102 9676
+ 5 9704
+ 117 9686
+ 17 9706
= 9707 25
= 9706 1
+ 102 9675
+ 5 9710
+ 117 9685
+ 17 9712
= 9713 25
= 9712 1
+ 102 9674
+ 5 9716
+ 117 9684
+ 17 9718
= 9719 25
= 9718 1
+ 102 9673
+ 5 9722
+ 117 9683
+ 17 9724
= 9725 25
= 9724 1
+ 102 9672
+ 5 9728
+ 117 9682
+ 17 9730
= 9731 25
= 9730 1
+ 102 9671
+ 5 9734
+ 117 9681
+ 17 9736
= 9737 25
spec 6385 6049 6386
refl 9735
law 9740
subst 9738 9734 9556 9739 9741
spec 6385 9671 6386
subst 9733 9735 9557 9742 9743
refl 9729
law 9745
subst 9732 9728 9557 9744 9746
spec 6385 9672 6386
subst 9727 9729 9558 9747 9748
refl 9723
law 9750
subst 9726 9722 9558 9749 9751
spec 6385 9673 6386
subst 9721 9723 9559 9752 9753
refl 9717
law 9755
subst 9720 9716 9559 9754 9756
spec 6385 9674 6386
subst 9715 9717 9560 9757 9758
refl 9711
law 9760
subst 9714 9710 9560 9759 9761
spec 6385 9675 6386
subst 9709 9711 9561 9762 9763
refl 9705
law 9765
subst 9708 9704 9561 9764 9766
spec 6385 9676 6386
subst 9703 9705 9562 9767 9768
refl 9699
law 9770
subst 9702 9698 9562 9769 9771
spec 6385 9677 6386
subst 9697 9699 9563 9772 9773
refl 9693
law 9775
subst 9696 9692 9563 9774 9776
spec 6385 9678 6386
subst 9691 9693 9564 9777 9778
+ 6049 8375
+ 102 9780
+ 6104 8384
+ 117 9782
= 9783 118
= 9782 1
+ 5 6048
+ 5 9786
+ 5 9787
+ 5 9788
+ 5 9789
+ 5 9790
+ 5 9791
+ 5 9792
+ 5 9793
+ 102 9794
+ 17 6103
+ 17 9796
+ 17 9797
+ 17 9798
+ 17 9799
+ 17 9800
+ 17 9801
+ 17 9802
+ 17 9803
+ 117 9804
= 9805 1
+ 102 9793
+ 5 9807
+ 117 9803
+ 17 9809
= 9810 25
= 9809 1
+ 102 9792
+ 5 9813
+ 117 9802
+ 17 9815
= 9816 25
= 9815 1
+ 102 9791
+ 5 9819
+ 117 9801
+ 17 9821
= 9822 25
= 9821 1
+ 102 9790
+ 5 9825
+ 117 9800
+ 17 9827
= 9828 25
= 9827 1
+ 102 9789
+ 5 9831
+ 117 9799
+ 17 9833
= 9834 25
= 9833 1
+ 102 9788
+ 5 9837
+ 117 9798
+ 17 9839
= 9840 25
= 9839 1
+ 102 9787
+ 5 9843
+ 117 9797
+ 17 9845
= 9846 25
= 9845 1
+ 102 9786
+ 5 9849
+ 117 9796
+ 17 9851
= 9852 25
spec 6385 6048 6386
refl 9850
law 9855
subst 9853 9849 9671 9854 9856
spec 6385 9786 6386
subst 9848 9850 9672 9857 9858
refl 9844
law 9860
subst 9847 9843 9672 9859 9861
spec 6385 9787 6386
subst 9842 9844 9673 9862 9863
refl 9838
law 9865
subst 9841 9837 9673 9864 9866
spec 6385 9788 6386
subst 9836 9838 9674 9867 9868
refl 9832
law 9870
subst 9835 9831 9674 9869 9871
spec 6385 9789 6386
subst 9830 9832 9675 9872 9873
refl 9826
law 9875
subst 9829 9825 9675 9874 9876
spec 6385 9790 6386
subst 9824 9826 9676 9877 9878
refl 9820
law 9880
subst 9823 9819 9676 9879 9881
spec 6385 9791 6386
subst 9818 9820 9677 9882 9883
refl 9814
law 9885
subst 9817 9813 9677 9884 9886
spec 6385 9792 6386
subst 9812 9814 9678 9887 9888
refl 9808
law 9890
subst 9811 9807 9678 9889 9891
spec 6385 9793 6386
subst 9806 9808 9679 9892 9893
+ 6048 8375
+ 102 9895
+ 6103 8384
+ 117 9897
= 9898 118
= 9897 1
+ 5 6047
+ 5 9901
+ 5 9902
+ 5 9903
+ 5 9904
+ 5 9905
+ 5 9906
+ 5 9907
+ 5 9908
+ 102 9909
+ 17 6102
+ 17 9911
+ 17 9912
+ 17 9913
+ 17 9914
+ 17 9915
+ 17 9916
+ 17 9917
+ 17 9918
+ 117 9919
= 9920 1
+ 102 9908
+ 5 9922
+ 117 9918
+ 17 9924
= 9925 25
= 9924 1
+ 102 9907
+ 5 9928
+ 117 9917
+ 17 9930
= 9931 25
= 9930 1
+ 102 9906
+ 5 9934
+ 117 9916
+ 17 9936
= 9937 25
= 9936 1
+ 102 9905
+ 5 9940
+ 117 9915
+ 17 9942
= 9943 25
= 9942 1
+ 102 9904
+ 5 9946
+ 117 9914
+ 17 9948
= 9949 25
= 9948 1
+ 102 9903
+ 5 9952
+ 117 9913
+ 17 9954
= 9955 25
= 9954 1
+ 102 9902
+ 5 9958
+ 117 9912
+ 17 9960
= 9961 25
= 9960 1
+ 102 9901
+ 5 9964
+ 117 9911
+ 17 9966
= 9967 25
spec 6385 6047 6386
refl 9965
law 9970
subst 9968 9964 9786 9969 9971
spec 6385 9901 6386
subst 9963 9965 9787 9972 9973
refl 9959
law 9975
subst 9962 9958 9787 9974 9976
spec 6385 9902 6386
subst 9957 9959 9788 9977 9978
refl 9953
law 9980
subst 9956 9952 9788 9979 9981
spec 6385 9903 6386
subst 9951 9953 9789 9982 9983
refl 9947
law 9985
subst 9950 9946 9789 9984 9986
spec 6385 9904 6386
subst 9945 9947 9790 9987 9988
refl 9941
law 9990
subst 9944 9940 9790 9989 9991
spec 6385 9905 6386
subst 9939 9941 9791 9992 9993
refl 9935
law 9995
subst 9938 9934 9791 9994 9996
spec 6385 9906 6386
subst 9933 9935 9792 9997 9998
refl 9929
law 10000
subst 9932 9928 9792 9999 10001
spec 6385 9907 6386
subst 9927 9929 9793 10002 10003
refl 9923
law 10005
subst 9926 9922 9793 10004 10006
spec 6385 9908 6386
subst 9921 9923 9794 10007 10008
+ 6047 8375
+ 102 10010
+ 6102 8384
+ 117 10012
= 10013 118
= 10012 1
+ 5 6046
+ 5 10016
+ 5 10017
+ 5 10018
+ 5 10019
+ 5 10020
+ 5 10021
+ 5 10022
+ 5 10023
+ 102 10024
+ 17 6101
+ 17 10026
+ 17 10027
+ 17 10028
+ 17 10029
+ 17 10030
+ 17 10031
+ 17 10032
+ 17 10033
+ 117 10034
= 10035 1
+ 102 10023
+ 5 10037
+ 117 10033
+ 17 10039
= 10040 25
= 10039 1
+ 102 10022
+ 5 10043
+ 117 10032
+ 17 10045
= 10046 25
= 10045 1
+ 102 10021
+ 5 10049
+ 117 10031
+ 17 10051
= 10052 25
= 10051 1
+ 102 10020
+ 5 10055
+ 117 10030
+ 17 10057
= 10058 25
= 10057 1
+ 102 10019
+ 5 10061
+ 117 10029
+ 17 10063
= 10064 25
= 10063 1
+ 102 10018
+ 5 10067
+ 117 10028
+ 17 10069
= 10070 25
= 10069 1
+ 102 10017
+ 5 10073
+ 117 10027
+ 17 10075
= 10076 25
= 10075 1
+ 102 10016
+ 5 10079
+ 117 10026
+ 17 10081
= 10082 25
spec 6385 6046 6386
refl 10080
law 10085
subst 10083 10079 9901 10084 10086
spec 6385 10016 6386
subst 10078 10080 9902 10087 10088
refl 10074
law 10090
subst 10077 10073 9902 10089 10091
spec 6385 10017 6386
subst 10072 10074 9903 10092 10093
refl 10068
law 10095
subst 10071 10067 9903 10094 10096
spec 6385 10018 6386
subst 10066 10068 9904 10097 10098
refl 10062
law 10100
subst 10065 10061 9904 10099 10101
spec 6385 10019 6386
subst 10060 10062 9905 10102 10103
refl 10056
law 10105
subst 10059 10055 9905 10104 10106
spec 6385 10020 6386
subst 10054 10056 9906 10107 10108
refl 10050
law 10110
subst 10053 10049 9906 10109 10111
spec 6385 10021 6386
subst 10048 10050 9907 10112 10113
refl 10044
law 10115
subst 10047 10043 9907 10114 10116
spec 6385 10022 6386
subst 10042 10044 9908 10117 10118
refl 10038
law 10120
subst 10041 10037 9908 10119 10121
spec 6385 10023 6386
subst 10036 10038 9909 10122 10123
+ 6046 8375
+ 102 10125
+ 6101 8384
+ 117 10127
= 10128 118
= 10127 1
+ 5 3329
+ 5 10131
+ 5 10132
+ 5 10133
+ 5 10134
+ 5 10135
+ 5 10136
+ 5 10137
+ 102 10138
+ 17 495
+ 17 10140
+ 17 10141
+ 17 10142
+ 17 10143
+ 17 10144
+ 17 10145
+ 17 10146
+ 117 10147
= 10148 1
+ 102 10137
+ 5 10150
+ 117 10146
+ 17 10152
= 10153 25
= 10152 1
+ 102 10136
+ 5 10156
+ 117 10145
+ 17 10158
= 10159 25
= 10158 1
+ 102 10135
+ 5 10162
+ 117 10144
+ 17 10164
= 10165 25
= 10164 1
+ 102 10134
+ 5 10168
+ 117 10143
+ 17 10170
= 10171 25
= 10170 1
+ 102 10133
+ 5 10174
+ 117 10142
+ 17 10176
= 10177 25
= 10176 1
+ 102 10132
+ 5 10180
+ 117 10141
+ 17 10182
= 10183 25
= 10182 1
+ 102 10131
+ 5 10186
+ 117 10140
+ 17 10188
= 10189 25
= 10188 1
+ 102 3329
+ 5 10192
+ 117 495
+ 17 10194
= 10195 25
spec 6385 102 6386
refl 10193
law 10198
subst 10196 10192 10016 10197 10199
spec 6385 3329 6386
subst 10191 10193 10017 10200 10201
refl 10187
law 10203
subst 10190 10186 10017 10202 10204
spec 6385 10131 6386
subst 10185 10187 10018 10205 10206
refl 10181
law 10208
subst 10184 10180 10018 10207 10209
spec 6385 10132 6386
subst 10179 10181 10019 10210 10211
refl 10175
law 10213
subst 10178 10174 10019 10212 10214
spec 6385 10133 6386
subst 10173 10175 10020 10215 10216
refl 10169
law 10218
subst 10172 10168 10020 10217 10219
spec 6385 10134 6386
subst 10167 10169 10021 10220 10221
refl 10163
law 10223
subst 10166 10162 10021 10222 10224
spec 6385 10135 6386
subst 10161 10163 10022 10225 10226
refl 10157
law 10228
subst 10160 10156 10022 10227 10229
spec 6385 10136 6386
subst 10155 10157 10023 10230 10231
refl 10151
law 10233
subst 10154 10150 10023 10232 10234
spec 6385 10137 6386
subst 10149 10151 10024 10235 10236
+ 102 8375
+ 102 10238
+ 117 8384
+ 117 10240
= 10241 118
= 10240 1
+ 102 8374
+ 5 10244
+ 117 8383
+ 17 10246
= 10247 25
= 10246 1
+ 102 8373
+ 5 10250
+ 117 8382
+ 17 10252
= 10253 25
= 10252 1
+ 102 8372
+ 5 10256
+ 117 8381
+ 17 10258
= 10259 25
= 10258 1
+ 102 8371
+ 5 10262
+ 117 8380
+ 17 10264
= 10265 25
= 10264 1
+ 102 8370
+ 5 10268
+ 117 8379
+ 17 10270
= 10271 25
= 10270 1
+ 102 5798
+ 5 10274
+ 117 8378
+ 17 10276
= 10277 25
= 10276 1
+ 102 5797
+ 5 10280
+ 117 8377
+ 17 10282
= 10283 25
= 10282 1
+ 5 136
+ 17 387
= 10287 25
refl 10286
law 10289
subst 10288 136 3329 5370 10290
spec 6385 5 6386
subst 10285 10286 10131 10291 10292
refl 10281
law 10294
subst 10284 10280 10131 10293 10295
spec 6385 5797 6386
subst 10279 10281 10132 10296 10297
refl 10275
law 10299
subst 10278 10274 10132 10298 10300
spec 6385 5798 6386
subst 10273 10275 10133 10301 10302
refl 10269
law 10304
subst 10272 10268 10133 10303 10305
spec 6385 8370 6386
subst 10267 10269 10134 10306 10307
refl 10263
law 10309
subst 10266 10262 10134 10308 10310
spec 6385 8371 6386
subst 10261 10263 10135 10311 10312
refl 10257
law 10314
subst 10260 10256 10135 10313 10315
spec 6385 8372 6386
subst 10255 10257 10136 10316 10317
refl 10251
law 10319
subst 10254 10250 10136 10318 10320
spec 6385 8373 6386
subst 10249 10251 10137 10321 10322
refl 10245
law 10324
subst 10248 10244 10137 10323 10325
spec 6385 8374 6386
subst 10243 10245 10138 10326 10327
refl 10239
law 10329
subst 10242 10238 10138 10328 10330
spec 8108 8375 8114
subst 10130 10239 10139 10331 10332
subst 10130 10139 10024 10237 10333
refl 10126
law 10335
subst 10129 10125 10024 10334 10336
spec 8123 8375 8124
subst 10015 10126 10025 10337 10338
subst 10015 10025 9909 10124 10339
refl 10011
law 10341
subst 10014 10010 9909 10340 10342
spec 8133 8375 8134
subst 9900 10011 9910 10343 10344
subst 9900 9910 9794 10009 10345
refl 9896
law 10347
subst 9899 9895 9794 10346 10348
spec 8143 8375 8144
subst 9785 9896 9795 10349 10350
subst 9785 9795 9679 9894 10351
refl 9781
law 10353
subst 9784 9780 9679 10352 10354
spec 8153 8375 8154
subst 9670 9781 9680 10355 10356
subst 9670 9680 9564 9779 10357
refl 9666
law 10359
subst 9669 9665 9564 10358 10360
spec 8163 8375 8164
subst 9555 9666 9565 10361 10362
subst 9555 9565 9449 9664 10363
refl 9551
law 10365
subst 9554 9550 9449 10364 10366
spec 8173 8375 8174
subst 9440 9551 9450 10367 10368
subst 9440 9450 9334 9549 10369
refl 9436
law 10371
subst 9439 9435 9334 10370 10372
spec 8183 8375 8184
subst 9325 9436 9335 10373 10374
subst 9325 9335 9219 9434 10375
refl 9321
law 10377
subst 9324 9320 9219 10376 10378
spec 8193 8375 8194
subst 9210 9321 9220 10379 10380
subst 9210 9220 9104 9319 10381
refl 9206
law 10383
subst 9209 9205 9104 10382 10384
spec 8203 8375 8204
subst 9095 9206 9105 10385 10386
subst 9095 9105 8989 9204 10387
refl 9091
law 10389
subst 9094 9090 8989 10388 10390
spec 8213 8375 8214
subst 8980 9091 8990 10391 10392
subst 8980 8990 8874 9089 10393
refl 8976
law 10395
subst 8979 8975 8874 10394 10396
spec 8223 8375 8224
subst 8865 8976 8875 10397 10398
subst 8865 8875 8759 8974 10399
refl 8861
law 10401
subst 8864 8860 8759 10400 10402
spec 8233 8375 8234
subst 8750 8861 8760 10403 10404
subst 8750 8760 8644 8859 10405
refl 8746
law 10407
subst 8749 8745 8644 10406 10408
spec 8243 8375 8244
subst 8635 8746 8645 10409 10410
subst 8635 8645 8529 8744 10411
refl 8631
law 10413
subst 8634 8630 8529 10412 10414
spec 8253 8375 8254
subst 8520 8631 8530 10415 10416
subst 8520 8530 8414 8629 10417
refl 8516
law 10419
subst 8519 8515 8414 10418 10420
spec 8263 8375 8264
subst 8405 8516 8415 10421 10422
subst 8405 8415 8387 8514 10423
refl 8401
law 10425
subst 8404 8400 8387 10424 10426
spec 8273 8375 8274
subst 8386 8401 8388 10427 10428
subst 8386 8388 6071 8399 10429
+ 6062 301
+ 7853 299
= 10432 8271
= 299 1
* 2099 5
* 2099 17
= 10436 1
* 1392 5
+ 5540 10438
* 1392 17
+ 2656 10440
= 10441 1
+ 5 10438
+ 17 10440
= 10444 25
= 10440 1
* 1391 5
+ 5540 10447
* 1391 17
+ 2656 10449
= 10450 1
+ 5 10447
+ 17 10449
= 10453 25
= 10449 1
* 1390 5
+ 5540 10456
* 1390 17
+ 2656 10458
= 10459 1
+ 5 10456
+ 17 10458
= 10462 25
= 10458 1
* 1389 5
+ 5540 10465
* 1389 17
+ 2656 10467
= 10468 1
+ 5 10465
+ 17 10467
= 10471 25
= 10467 1
* 1388 5
+ 5540 10474
* 1388 17
+ 2656 10476
= 10477 1
+ 5 10474
+ 17 10476
= 10480 25
= 10476 1
+ 5540 5806
+ 2656 5807
= 10484 1
+ 5 5806
+ 17 5807
= 10487 25
refl 10486
law 10489
subst 10488 5806 5798 5846 10490
+ 1 5807
= 10484 10492
refl 10483
law 10494
subst 10493 5540 5 5824 10495
subst 10485 10486 8370 10491 10496
spec 5596 5 5597
subst 10482 10483 8370 10497 10498
refl 10479
law 10500
subst 10481 10474 8370 10499 10501
+ 1 10476
= 10477 10503
refl 10475
law 10505
subst 10504 5540 5 5824 10506
subst 10478 10479 8371 10502 10507
spec 7746 5 7747
subst 10473 10475 8371 10508 10509
refl 10470
law 10511
subst 10472 10465 8371 10510 10512
+ 1 10467
= 10468 10514
refl 10466
law 10516
subst 10515 5540 5 5824 10517
subst 10469 10470 8372 10513 10518
spec 7762 5 7763
subst 10464 10466 8372 10519 10520
refl 10461
law 10522
subst 10463 10456 8372 10521 10523
+ 1 10458
= 10459 10525
refl 10457
law 10527
subst 10526 5540 5 5824 10528
subst 10460 10461 8373 10524 10529
spec 7778 5 7779
subst 10455 10457 8373 10530 10531
refl 10452
law 10533
subst 10454 10447 8373 10532 10534
+ 1 10449
= 10450 10536
refl 10448
law 10538
subst 10537 5540 5 5824 10539
subst 10451 10452 8374 10535 10540
spec 7794 5 7795
subst 10446 10448 8374 10541 10542
refl 10443
law 10544
subst 10445 10438 8374 10543 10545
+ 1 10440
= 10441 10547
refl 10439
law 10549
subst 10548 5540 5 5824 10550
subst 10442 10443 8375 10546 10551
spec 7810 5 7811
subst 10437 10439 8375 10552 10553
= 299 1679
refl 301
law 10556
subst 10555 279 2099 2142 10557
subst 10434 10435 8375 10554 10558
refl 10431
law 10560
subst 10433 301 8375 10559 10561
+ 1 299
= 6043 10563
= 6042 1
+ 6053 8384
+ 6141 6053
= 10567 1
+ 17 6091
+ 102 10569
+ 102 6115
+ 117 10571
= 10572 1
+ 17 6289
+ 102 6291
= 10575 103
refl 10574
law 10577
subst 10576 6289 6061 6379 10578
spec 6337 6091 6343
subst 10573 10574 6062 10579 10580
+ 6052 8384
+ 102 10582
+ 6107 6053
+ 117 10584
= 10585 118
= 10584 1
+ 17 6460
+ 17 10588
+ 102 10589
+ 102 6475
+ 102 10591
+ 117 10592
= 10593 1
+ 102 10588
+ 17 10595
+ 117 10591
+ 102 10597
= 10598 103
= 10597 1
+ 17 6616
+ 102 6618
= 10602 103
refl 10601
law 10604
subst 10603 6616 6090 6687 10605
spec 6337 6460 6343
subst 10600 10601 6091 10606 10607
refl 10596
law 10609
subst 10599 10595 6091 10608 10610
spec 6337 10588 6343
subst 10594 10596 10569 10611 10612
+ 6051 8384
+ 102 10614
+ 6106 6053
+ 117 10616
= 10617 118
= 10616 1
+ 17 6748
+ 17 10620
+ 17 10621
+ 102 10622
+ 102 6761
+ 102 10624
+ 102 10625
+ 117 10626
= 10627 1
+ 102 10621
+ 17 10629
+ 117 10625
+ 102 10631
= 10632 103
= 10631 1
+ 102 10620
+ 17 10635
+ 117 10624
+ 102 10637
= 10638 103
= 10637 1
+ 17 6882
+ 102 6884
= 10642 103
refl 10641
law 10644
subst 10643 6882 6459 6942 10645
spec 6337 6748 6343
subst 10640 10641 6460 10646 10647
refl 10636
law 10649
subst 10639 10635 6460 10648 10650
spec 6337 10620 6343
subst 10634 10636 10588 10651 10652
refl 10630
law 10654
subst 10633 10629 10588 10653 10655
spec 6337 10621 6343
subst 10628 10630 10589 10656 10657
+ 6050 8384
+ 102 10659
+ 6105 6053
+ 117 10661
= 10662 118
= 10661 1
+ 17 6997
+ 17 10665
+ 17 10666
+ 17 10667
+ 102 10668
+ 102 7008
+ 102 10670
+ 102 10671
+ 102 10672
+ 117 10673
= 10674 1
+ 102 10667
+ 17 10676
+ 117 10672
+ 102 10678
= 10679 103
= 10678 1
+ 102 10666
+ 17 10682
+ 117 10671
+ 102 10684
= 10685 103
= 10684 1
+ 102 10665
+ 17 10688
+ 117 10670
+ 102 10690
= 10691 103
= 10690 1
+ 17 7109
+ 102 7111
= 10695 103
refl 10694
law 10697
subst 10696 7109 6747 7158 10698
spec 6337 6997 6343
subst 10693 10694 6748 10699 10700
refl 10689
law 10702
subst 10692 10688 6748 10701 10703
spec 6337 10665 6343
subst 10687 10689 10620 10704 10705
refl 10683
law 10707
subst 10686 10682 10620 10706 10708
spec 6337 10666 6343
subst 10681 10683 10621 10709 10710
refl 10677
law 10712
subst 10680 10676 10621 10711 10713
spec 6337 10667 6343
subst 10675 10677 10622 10714 10715
+ 6049 8384
+ 102 10717
+ 6104 6053
+ 117 10719
= 10720 118
= 10719 1
+ 17 7207
+ 17 10723
+ 17 10724
+ 17 10725
+ 17 10726
+ 102 10727
+ 102 7216
+ 102 10729
+ 102 10730
+ 102 10731
+ 102 10732
+ 117 10733
= 10734 1
+ 102 10726
+ 17 10736
+ 117 10732
+ 102 10738
= 10739 103
= 10738 1
+ 102 10725
+ 17 10742
+ 117 10731
+ 102 10744
= 10745 103
= 10744 1
+ 102 10724
+ 17 10748
+ 117 10730
+ 102 10750
= 10751 103
= 10750 1
+ 102 10723
+ 17 10754
+ 117 10729
+ 102 10756
= 10757 103
= 10756 1
+ 17 7297
+ 102 7299
= 10761 103
refl 10760
law 10763
subst 10762 7297 6996 7335 10764
spec 6337 7207 6343
subst 10759 10760 6997 10765 10766
refl 10755
law 10768
subst 10758 10754 6997 10767 10769
spec 6337 10723 6343
subst 10753 10755 10665 10770 10771
refl 10749
law 10773
subst 10752 10748 10665 10772 10774
spec 6337 10724 6343
subst 10747 10749 10666 10775 10776
refl 10743
law 10778
subst 10746 10742 10666 10777 10779
spec 6337 10725 6343
subst 10741 10743 10667 10780 10781
refl 10737
law 10783
subst 10740 10736 10667 10782 10784
spec 6337 10726 6343
subst 10735 10737 10668 10785 10786
+ 6048 8384
+ 102 10788
+ 6103 6053
+ 117 10790
= 10791 118
= 10790 1
+ 17 7378
+ 17 10794
+ 17 10795
+ 17 10796
+ 17 10797
+ 17 10798
+ 102 10799
+ 102 7385
+ 102 10801
+ 102 10802
+ 102 10803
+ 102 10804
+ 102 10805
+ 117 10806
= 10807 1
+ 102 10798
+ 17 10809
+ 117 10805
+ 102 10811
= 10812 103
= 10811 1
+ 102 10797
+ 17 10815
+ 117 10804
+ 102 10817
= 10818 103
= 10817 1
+ 102 10796
+ 17 10821
+ 117 10803
+ 102 10823
= 10824 103
= 10823 1
+ 102 10795
+ 17 10827
+ 117 10802
+ 102 10829
= 10830 103
= 10829 1
+ 102 10794
+ 17 10833
+ 117 10801
+ 102 10835
= 10836 103
= 10835 1
+ 17 7446
+ 102 7448
= 10840 103
refl 10839
law 10842
subst 10841 7446 7206 7473 10843
spec 6337 7378 6343
subst 10838 10839 7207 10844 10845
refl 10834
law 10847
subst 10837 10833 7207 10846 10848
spec 6337 10794 6343
subst 10832 10834 10723 10849 10850
refl 10828
law 10852
subst 10831 10827 10723 10851 10853
spec 6337 10795 6343
subst 10826 10828 10724 10854 10855
refl 10822
law 10857
subst 10825 10821 10724 10856 10858
spec 6337 10796 6343
subst 10820 10822 10725 10859 10860
refl 10816
law 10862
subst 10819 10815 10725 10861 10863
spec 6337 10797 6343
subst 10814 10816 10726 10864 10865
refl 10810
law 10867
subst 10813 10809 10726 10866 10868
spec 6337 10798 6343
subst 10808 10810 10727 10869 10870
+ 6047 8384
+ 102 10872
+ 6102 6053
+ 117 10874
= 10875 118
= 10874 1
+ 17 7510
+ 17 10878
+ 17 10879
+ 17 10880
+ 17 10881
+ 17 10882
+ 17 10883
+ 102 10884
+ 102 7515
+ 102 10886
+ 102 10887
+ 102 10888
+ 102 10889
+ 102 10890
+ 102 10891
+ 117 10892
= 10893 1
+ 102 10883
+ 17 10895
+ 117 10891
+ 102 10897
= 10898 103
= 10897 1
+ 102 10882
+ 17 10901
+ 117 10890
+ 102 10903
= 10904 103
= 10903 1
+ 102 10881
+ 17 10907
+ 117 10889
+ 102 10909
= 10910 103
= 10909 1
+ 102 10880
+ 17 10913
+ 117 10888
+ 102 10915
= 10916 103
= 10915 1
+ 102 10879
+ 17 10919
+ 117 10887
+ 102 10921
= 10922 103
= 10921 1
+ 102 10878
+ 17 10925
+ 117 10886
+ 102 10927
= 10928 103
= 10927 1
+ 17 7556
+ 102 7558
= 10932 103
refl 10931
law 10934
subst 10933 7556 7377 7572 10935
spec 6337 7510 6343
subst 10930 10931 7378 10936 10937
refl 10926
law 10939
subst 10929 10925 7378 10938 10940
spec 6337 10878 6343
subst 10924 10926 10794 10941 10942
refl 10920
law 10944
subst 10923 10919 10794 10943 10945
spec 6337 10879 6343
subst 10918 10920 10795 10946 10947
refl 10914
law 10949
subst 10917 10913 10795 10948 10950
spec 6337 10880 6343
subst 10912 10914 10796 10951 10952
refl 10908
law 10954
subst 10911 10907 10796 10953 10955
spec 6337 10881 6343
subst 10906 10908 10797 10956 10957
refl 10902
law 10959
subst 10905 10901 10797 10958 10960
spec 6337 10882 6343
subst 10900 10902 10798 10961 10962
refl 10896
law 10964
subst 10899 10895 10798 10963 10965
spec 6337 10883 6343
subst 10894 10896 10799 10966 10967
+ 6046 8384
+ 102 10969
+ 6101 6053
+ 117 10971
= 10972 118
= 10971 1
+ 17 497
+ 17 10975
+ 17 10976
+ 17 10977
+ 17 10978
+ 17 10979
+ 17 10980
+ 17 10981
+ 102 10982
+ 102 1168
+ 102 10984
+ 102 10985
+ 102 10986
+ 102 10987
+ 102 10988
+ 102 10989
+ 102 10990
+ 117 10991
= 10992 1
+ 102 10981
+ 17 10994
+ 117 10990
+ 102 10996
= 10997 103
= 10996 1
+ 102 10980
+ 17 11000
+ 117 10989
+ 102 11002
= 11003 103
= 11002 1
+ 102 10979
+ 17 11006
+ 117 10988
+ 102 11008
= 11009 103
= 11008 1
+ 102 10978
+ 17 11012
+ 117 10987
+ 102 11014
= 11015 103
= 11014 1
+ 102 10977
+ 17 11018
+ 117 10986
+ 102 11020
= 11021 103
= 11020 1
+ 102 10976
+ 17 11024
+ 117 10985
+ 102 11026
= 11027 103
= 11026 1
+ 102 10975
+ 17 11030
+ 117 10984
+ 102 11032
= 11033 103
= 11032 1
+ 17 7621
+ 102 7623
= 11037 103
refl 11036
law 11039
subst 11038 7621 7509 7626 11040
spec 6337 497 6343
subst 11035 11036 7510 11041 11042
refl 11031
law 11044
subst 11034 11030 7510 11043 11045
spec 6337 10975 6343
subst 11029 11031 10878 11046 11047
refl 11025
law 11049
subst 11028 11024 10878 11048 11050
spec 6337 10976 6343
subst 11023 11025 10879 11051 11052
refl 11019
law 11054
subst 11022 11018 10879 11053 11055
spec 6337 10977 6343
subst 11017 11019 10880 11056 11057
refl 11013
law 11059
subst 11016 11012 10880 11058 11060
spec 6337 10978 6343
subst 11011 11013 10881 11061 11062
refl 11007
law 11064
subst 11010 11006 10881 11063 11065
spec 6337 10979 6343
subst 11005 11007 10882 11066 11067
refl 11001
law 11069
subst 11004 11000 10882 11068 11070
spec 6337 10980 6343
subst 10999 11001 10883 11071 11072
refl 10995
law 11074
subst 10998 10994 10883 11073 11075
spec 6337 10981 6343
subst 10993 10995 10884 11076 11077
+ 102 8384
+ 102 11079
+ 117 6053
+ 117 11081
= 11082 118
= 11081 1
+ 102 8383
+ 17 11085
+ 117 6052
+ 102 11087
= 11088 103
= 11087 1
+ 102 8382
+ 17 11091
+ 117 6051
+ 102 11093
= 11094 103
= 11093 1
+ 102 8381
+ 17 11097
+ 117 6050
+ 102 11099
= 11100 103
= 11099 1
+ 102 8380
+ 17 11103
+ 117 6049
+ 102 11105
= 11106 103
= 11105 1
+ 102 8379
+ 17 11109
+ 117 6048
+ 102 11111
= 11112 103
= 11111 1
+ 102 8378
+ 17 11115
+ 117 6047
+ 102 11117
= 11118 103
= 11117 1
+ 102 8377
+ 17 11121
+ 117 6046
+ 102 11123
= 11124 103
= 11123 1
+ 17 304
+ 102 679
= 11128 103
refl 11127
law 11130
subst 11129 304 497 4843 11131
spec 6337 17 6343
subst 11126 11127 10975 11132 11133
refl 11122
law 11135
subst 11125 11121 10975 11134 11136
spec 6337 8377 6343
subst 11120 11122 10976 11137 11138
refl 11116
law 11140
subst 11119 11115 10976 11139 11141
spec 6337 8378 6343
subst 11114 11116 10977 11142 11143
refl 11110
law 11145
subst 11113 11109 10977 11144 11146
spec 6337 8379 6343
subst 11108 11110 10978 11147 11148
refl 11104
law 11150
subst 11107 11103 10978 11149 11151
spec 6337 8380 6343
subst 11102 11104 10979 11152 11153
refl 11098
law 11155
subst 11101 11097 10979 11154 11156
spec 6337 8381 6343
subst 11096 11098 10980 11157 11158
refl 11092
law 11160
subst 11095 11091 10980 11159 11161
spec 6337 8382 6343
subst 11090 11092 10981 11162 11163
refl 11086
law 11165
subst 11089 11085 10981 11164 11166
spec 6337 8383 6343
subst 11084 11086 10982 11167 11168
refl 11080
law 11170
subst 11083 11079 10982 11169 11171
spec 8108 8384 8114
subst 10974 11080 10983 11172 11173
subst 10974 10983 10884 11078 11174
refl 10970
law 11176
subst 10973 10969 10884 11175 11177
spec 8123 8384 8124
subst 10877 10970 10885 11178 11179
subst 10877 10885 10799 10968 11180
refl 10873
law 11182
subst 10876 10872 10799 11181 11183
spec 8133 8384 8134
subst 10793 10873 10800 11184 11185
subst 10793 10800 10727 10871 11186
refl 10789
law 11188
subst 10792 10788 10727 11187 11189
spec 8143 8384 8144
subst 10722 10789 10728 11190 11191
subst 10722 10728 10668 10787 11192
refl 10718
law 11194
subst 10721 10717 10668 11193 11195
spec 8153 8384 8154
subst 10664 10718 10669 11196 11197
subst 10664 10669 10622 10716 11198
refl 10660
law 11200
subst 10663 10659 10622 11199 11201
spec 8163 8384 8164
subst 10619 10660 10623 11202 11203
subst 10619 10623 10589 10658 11204
refl 10615
law 11206
subst 10618 10614 10589 11205 11207
spec 8173 8384 8174
subst 10587 10615 10590 11208 11209
subst 10587 10590 10569 10613 11210
refl 10583
law 11212
subst 10586 10582 10569 11211 11213
spec 8183 8384 8184
subst 10568 10583 10570 11214 11215
subst 10568 10570 6062 10581 11216
+ 6053 299
+ 6141 298
= 11219 8181
= 298 1
* 2099 102
= 11222 1
* 1392 102
+ 7659 11224
= 11225 1
+ 102 11224
= 11227 103
= 11224 1
* 1391 102
+ 7659 11230
= 11231 1
+ 102 11230
= 11233 103
= 11230 1
* 1390 102
+ 7659 11236
= 11237 1
+ 102 11236
= 11239 103
= 11236 1
* 1389 102
+ 7659 11242
= 11243 1
+ 102 11242
= 11245 103
= 11242 1
* 1388 102
+ 7659 11248
= 11249 1
+ 102 11248
= 11251 103
= 11248 1
* 1387 102
+ 7659 11254
= 11255 1
+ 102 11254
= 11257 103
= 11254 1
* 1386 102
+ 7659 11260
= 11261 1
+ 102 11260
= 11263 103
= 11260 1
+ 7659 7659
= 11266 1
+ 102 7659
= 11268 103
refl 5822
law 11270
subst 11269 2656 17 7673 11271
+ 1 7659
= 11266 11273
refl 5819
law 11275
subst 11274 2656 17 7673 11276
subst 11267 5822 8377 11272 11277
spec 5559 17 5565
subst 11265 5819 8377 11278 11279
refl 5815
law 11281
subst 11264 5811 8377 11280 11282
+ 1 11260
= 11261 11284
refl 5812
law 11286
subst 11285 2656 17 7673 11287
subst 11262 5815 8378 11283 11288
spec 5580 17 5581
subst 11259 5812 8378 11289 11290
refl 10487
law 11292
subst 11258 5807 8378 11291 11293
+ 1 11254
= 11255 11295
refl 10484
law 11297
subst 11296 2656 17 7673 11298
subst 11256 10487 8379 11294 11299
spec 5596 17 5597
subst 11253 10484 8379 11300 11301
refl 10480
law 11303
subst 11252 10476 8379 11302 11304
+ 1 11248
= 11249 11306
refl 10477
law 11308
subst 11307 2656 17 7673 11309
subst 11250 10480 8380 11305 11310
spec 7746 17 7747
subst 11247 10477 8380 11311 11312
refl 10471
law 11314
subst 11246 10467 8380 11313 11315
+ 1 11242
= 11243 11317
refl 10468
law 11319
subst 11318 2656 17 7673 11320
subst 11244 10471 8381 11316 11321
spec 7762 17 7763
subst 11241 10468 8381 11322 11323
refl 10462
law 11325
subst 11240 10458 8381 11324 11326
+ 1 11236
= 11237 11328
refl 10459
law 11330
subst 11329 2656 17 7673 11331
subst 11238 10462 8382 11327 11332
spec 7778 17 7779
subst 11235 10459 8382 11333 11334
refl 10453
law 11336
subst 11234 10449 8382 11335 11337
+ 1 11230
= 11231 11339
refl 10450
law 11341
subst 11340 2656 17 7673 11342
subst 11232 10453 8383 11338 11343
spec 7794 17 7795
subst 11229 10450 8383 11344 11345
refl 10444
law 11347
subst 11228 10440 8383 11346 11348
+ 1 11224
= 11225 11350
refl 10441
law 11352
subst 11351 2656 17 7673 11353
subst 11226 10444 8384 11349 11354
spec 7810 17 7811
subst 11223 10441 8384 11355 11356
= 298 3603
refl 299
law 11359
subst 11358 279 2099 2142 11360
subst 11221 10436 8384 11357 11361
refl 11218
law 11363
subst 11220 299 8384 11362 11364
+ 1 298
= 6042 11366
= 6041 1
* 2099 117
= 11369 1
* 1392 117
+ 7661 11371
= 11372 1
+ 117 11371
= 11374 118
= 11371 1
* 1391 117
+ 7661 11377
= 11378 1
+ 117 11377
= 11380 118
= 11377 1
* 1390 117
+ 7661 11383
= 11384 1
+ 117 11383
= 11386 118
= 11383 1
* 1389 117
+ 7661 11389
= 11390 1
+ 117 11389
= 11392 118
= 11389 1
* 1388 117
+ 7661 11395
= 11396 1
+ 117 11395
= 11398 118
= 11395 1
* 1387 117
+ 7661 11401
= 11402 1
+ 117 11401
= 11404 118
= 11401 1
* 1386 117
+ 7661 11407
= 11408 1
+ 117 11407
= 11410 118
= 11407 1
+ 7661 7661
= 11413 1
+ 117 7661
= 11415 118
refl 11268
law 11417
subst 11416 7659 102 7667 11418
= 11413 7671
refl 11266
law 11421
subst 11420 7659 102 7667 11422
subst 11414 11268 6046 11419 11423
spec 5559 102 5565
subst 11412 11266 6046 11424 11425
refl 11263
law 11427
subst 11411 11260 6046 11426 11428
+ 1 11407
= 11408 11430
refl 11261
law 11432
subst 11431 7659 102 7667 11433
subst 11409 11263 6047 11429 11434
spec 5580 102 5581
subst 11406 11261 6047 11435 11436
refl 11257
law 11438
subst 11405 11254 6047 11437 11439
+ 1 11401
= 11402 11441
refl 11255
law 11443
subst 11442 7659 102 7667 11444
subst 11403 11257 6048 11440 11445
spec 5596 102 5597
subst 11400 11255 6048 11446 11447
refl 11251
law 11449
subst 11399 11248 6048 11448 11450
+ 1 11395
= 11396 11452
refl 11249
law 11454
subst 11453 7659 102 7667 11455
subst 11397 11251 6049 11451 11456
spec 7746 102 7747
subst 11394 11249 6049 11457 11458
refl 11245
law 11460
subst 11393 11242 6049 11459 11461
+ 1 11389
= 11390 11463
refl 11243
law 11465
subst 11464 7659 102 7667 11466
subst 11391 11245 6050 11462 11467
spec 7762 102 7763
subst 11388 11243 6050 11468 11469
refl 11239
law 11471
subst 11387 11236 6050 11470 11472
+ 1 11383
= 11384 11474
refl 11237
law 11476
subst 11475 7659 102 7667 11477
subst 11385 11239 6051 11473 11478
spec 7778 102 7779
subst 11382 11237 6051 11479 11480
refl 11233
law 11482
subst 11381 11230 6051 11481 11483
+ 1 11377
= 11378 11485
refl 11231
law 11487
subst 11486 7659 102 7667 11488
subst 11379 11233 6052 11484 11489
spec 7794 102 7795
subst 11376 11231 6052 11490 11491
refl 11227
law 11493
subst 11375 11224 6052 11492 11494
+ 1 11371
= 11372 11496
refl 11225
law 11498
subst 11497 7659 102 7667 11499
subst 11373 11227 6053 11495 11500
spec 7810 102 7811
subst 11370 11225 6053 11501 11502
= 6041 3241
refl 298
law 11505
subst 11504 279 2099 2142 11506
subst 11368 11222 6053 11503 11507
refl 300
law 11509
subst 11367 298 6053 11508 11510
subst 10565 11218 10566 11365 11511
subst 10565 10566 6062 11217 11512
refl 302
law 11514
subst 10564 300 6062 11513 11515
subst 8369 10431 8376 10562 11516
subst 8369 8376 6071 10430 11517
refl 303
law 11519
subst 8368 302 6071 11518 11520
subst 6045 7852 6072 8367 11521
subst 6045 6072 307 7851 11522
gen 11523
gen 11524
gen 11525
gen 11526
mp 312 6040 11527
intro 11528
= 5918 1
* 1 64
+ 11531 11531
+ 11531 11532
+ 11531 11533
+ 11531 11534
+ 11531 11535
+ 11531 11536
+ 11531 11537
+ 11531 11538
= 1 5944
= 5944 1
* 2099 11531
* 5 840
* 2099 11543
= 11544 1
* 51 11531
* 1392 11531
+ 11546 11547
* 51 11543
* 1392 11543
+ 11549 11550
= 11551 1
+ 11531 11547
+ 11543 11550
+ 11543 1
= 11554 11555
= 11550 1
* 1391 11531
+ 11546 11558
* 1391 11543
+ 11549 11560
= 11561 1
+ 11531 11558
+ 11543 11560
= 11564 11555
= 11560 1
* 1390 11531
+ 11546 11567
* 1390 11543
+ 11549 11569
= 11570 1
+ 11531 11567
+ 11543 11569
= 11573 11555
= 11569 1
* 1389 11531
+ 11546 11576
* 1389 11543
+ 11549 11578
= 11579 1
+ 11531 11576
+ 11543 11578
= 11582 11555
= 11578 1
* 1388 11531
+ 11546 11585
* 1388 11543
+ 11549 11587
= 11588 1
+ 11531 11585
+ 11543 11587
= 11591 11555
= 11587 1
* 1387 11531
+ 11546 11594
* 1387 11543
+ 11549 11596
= 11597 1
+ 11531 11594
+ 11543 11596
= 11600 11555
= 11596 1
* 1386 11531
+ 11546 11603
* 1386 11543
+ 11549 11605
= 11606 1
+ 11531 11603
+ 11543 11605
= 11609 11555
= 11605 1
+ 11546 11546
+ 11549 11549
= 11613 1
+ 11531 11546
+ 11543 11549
= 11616 11555
spec 56 11531 715
refl 11615
law 11619
subst 11617 11546 11531 11618 11620
+ 1 11549
= 11613 11622
refl 11612
law 11624
subst 11623 11546 11531 11618 11625
subst 11614 11615 11532 11621 11626
spec 5559 11531 5565
subst 11611 11612 11532 11627 11628
refl 11608
law 11630
subst 11610 11603 11532 11629 11631
+ 1 11605
= 11606 11633
refl 11604
law 11635
subst 11634 11546 11531 11618 11636
subst 11607 11608 11533 11632 11637
spec 5580 11531 5581
subst 11602 11604 11533 11638 11639
refl 11599
law 11641
subst 11601 11594 11533 11640 11642
+ 1 11596
= 11597 11644
refl 11595
law 11646
subst 11645 11546 11531 11618 11647
subst 11598 11599 11534 11643 11648
spec 5596 11531 5597
subst 11593 11595 11534 11649 11650
refl 11590
law 11652
subst 11592 11585 11534 11651 11653
+ 1 11587
= 11588 11655
refl 11586
law 11657
subst 11656 11546 11531 11618 11658
subst 11589 11590 11535 11654 11659
spec 7746 11531 7747
subst 11584 11586 11535 11660 11661
refl 11581
law 11663
subst 11583 11576 11535 11662 11664
+ 1 11578
= 11579 11666
refl 11577
law 11668
subst 11667 11546 11531 11618 11669
subst 11580 11581 11536 11665 11670
spec 7762 11531 7763
subst 11575 11577 11536 11671 11672
refl 11572
law 11674
subst 11574 11567 11536 11673 11675
+ 1 11569
= 11570 11677
refl 11568
law 11679
subst 11678 11546 11531 11618 11680
subst 11571 11572 11537 11676 11681
spec 7778 11531 7779
subst 11566 11568 11537 11682 11683
refl 11563
law 11685
subst 11565 11558 11537 11684 11686
+ 1 11560
= 11561 11688
refl 11559
law 11690
subst 11689 11546 11531 11618 11691
subst 11562 11563 11538 11687 11692
spec 7794 11531 7795
subst 11557 11559 11538 11693 11694
refl 11553
law 11696
subst 11556 11547 11538 11695 11697
+ 1 11550
= 11551 11699
refl 11548
law 11701
subst 11700 11546 11531 11618 11702
subst 11552 11553 11539 11698 11703
spec 7810 11531 7811
subst 11545 11548 11539 11704 11705
* 2099 263
* 2099 5943
= 11708 7808
= 5943 1
* 1 59
* 5 69
= 11712 59
refl 11711
law 11714
subst 11713 59 64 3413 11715
* 64 1
* 840 1
* 5 70
= 11718 11719
spec 85 5 1915
spec 11720 1 11721
* 59 1
* 69 5
= 11724 64
refl 11723
law 11726
subst 11725 59 64 3413 11727
= 1 11724
spec 1756 1 1757
spec 84 1 11730
subst 11729 11723 263 11731 11727
subst 11710 11723 11717 11728 11732
subst 11710 11717 11711 11722 11733
subst 11710 11711 11531 11716 11734
refl 11707
law 11736
subst 11709 263 11531 11735 11737
* 1 5943
= 5944 11739
refl 294
law 11741
subst 11740 279 2099 2142 11742
subst 11541 11707 11542 11738 11743
subst 11541 11542 11539 11706 11744
subst 11540 294 11539 11745 11742
* 1387 11533
+ 11543 11543
+ 11543 11748
* 1387 11749
= 11750 1
+ 11533 11536
+ 11543 11749
+ 11543 11753
+ 11543 11754
+ 11749 11755
= 11756 1
+ 11532 11536
+ 11531 11758
+ 11748 11755
+ 11543 11760
= 11761 11555
+ 11748 1
+ 11543 11555
= 11763 11764
* 17 419
+ 11766 5
+ 11767 1
+ 11766 8
= 11768 11769
all 11770
spec 23 11531 715
spec 11771 11531 11772
spec 11765 11536 11773
refl 11759
law 11775
subst 11762 11758 11538 11774 11776
+ 11749 1
+ 11543 11763
= 11778 11779
spec 11771 11532 11772
spec 11780 11536 11781
subst 11757 11759 11539 11777 11782
* 51 11533
* 1386 11533
+ 11784 11785
* 51 11749
* 1386 11749
+ 11787 11788
= 11789 1
+ 11533 11785
+ 11749 11788
= 11792 11778
= 11788 1
+ 11533 11533
+ 11749 11749
= 11796 1
+ 11532 11533
+ 11531 11798
+ 11748 11749
+ 11543 11800
= 11801 11555
spec 11765 11533 11773
refl 11799
law 11804
subst 11802 11798 11535 11803 11805
spec 11780 11533 11781
subst 11797 11799 11536 11806 11807
+ 11784 11784
+ 11787 11787
= 11810 1
+ 11533 11784
+ 11749 11787
= 11813 11778
= 11787 1
* 51 11532
+ 11546 11816
* 51 11748
+ 11549 11818
= 11819 1
+ 11531 11816
+ 11543 11818
= 11822 11555
= 11818 1
* 51 11555
+ 11549 55
= 11825 11826
spec 5543 11531 5544
spec 11827 11531 11828
subst 11824 11612 11532 11627 11829
refl 11821
law 11831
subst 11823 11816 11532 11830 11832
+ 1 11818
= 11819 11834
refl 11817
law 11836
subst 11835 11546 11531 11618 11837
subst 11820 11821 11533 11833 11838
spec 11827 11532 11828
subst 11815 11817 11533 11839 11840
refl 11812
law 11842
subst 11814 11784 11533 11841 11843
+ 1 11787
= 11810 11845
refl 11809
law 11847
subst 11846 11784 11533 11841 11848
subst 11811 11812 11795 11844 11849
spec 5559 11533 5565
subst 11794 11809 11795 11850 11851
subst 11794 11795 11536 11808 11852
refl 11791
law 11854
subst 11793 11785 11536 11853 11855
+ 1 11788
= 11789 11857
refl 11786
law 11859
subst 11858 11784 11533 11841 11860
subst 11790 11791 11752 11856 11861
spec 5580 11533 5581
subst 11751 11786 11752 11862 11863
subst 11751 11752 11539 11783 11864
* 1387 292
* 1387 5917
= 11867 5578
= 5917 1
* 5798 262
* 8378 257
= 11871 1
* 5797 262
+ 263 11873
* 8377 257
+ 5943 11875
= 11876 1
+ 11531 11873
+ 11543 11875
= 11879 11555
= 11875 1
+ 263 263
+ 5943 5943
= 11883 1
+ 11531 263
+ 11543 5943
= 11886 11555
refl 11885
law 11888
subst 11887 263 11531 11735 11889
+ 1 5943
= 11883 11891
refl 11882
law 11893
subst 11892 263 11531 11735 11894
subst 11884 11885 11532 11890 11895
* 8377 1
+ 70 70
= 11897 11898
spec 3435 5 3436
spec 11899 262 11900
subst 11881 11882 11532 11896 11901
refl 11878
law 11903
subst 11880 11873 11532 11902 11904
+ 1 11875
= 11876 11906
refl 11874
law 11908
subst 11907 263 11531 11735 11909
subst 11877 11878 11533 11905 11910
* 8378 1
+ 70 11897
= 11912 11913
spec 3435 5797 3436
spec 11914 262 11915
subst 11872 11874 11533 11911 11916
* 1 257
= 5917 11918
refl 292
law 11920
subst 11919 284 5798 5851 11921
subst 11869 11870 11533 11917 11922
refl 11866
law 11924
subst 11868 292 11533 11923 11925
* 1 5917
= 5918 11927
subst 11928 243 1387 1612 5993
subst 11530 11866 11747 11926 11929
subst 11530 11747 11539 11865 11930
subst 11530 11539 294 11746 11931
gen 11932
gen 11933
mp 297 11529 11934
intro 11935
= 5915 1
+ 11918 11918
+ 11918 11938
+ 11918 11939
+ 11918 11940
+ 11918 11941
+ 11918 11942
+ 11918 11943
+ 11918 11944
+ 11918 11945
+ 11918 11946
+ 11918 11947
+ 11918 11948
+ 11918 11949
+ 11918 11950
+ 11918 11951
+ 11918 11952
+ 11918 11953
+ 11918 11954
+ 11918 11955
+ 11918 11956
+ 11918 11957
+ 11918 11958
+ 11918 11959
+ 11918 11960
+ 11918 11961
+ 11918 11962
= 1 5936
= 5936 1
* 2099 11939
* 5 329
+ 11967 11967
+ 11967 11968
* 2099 11969
= 11970 1
+ 11939 11960
+ 11967 11969
+ 11967 11973
+ 11967 11974
+ 11967 11975
+ 11967 11976
+ 11967 11977
+ 11967 11978
+ 11967 11979
+ 11967 11980
+ 11967 11981
+ 11967 11982
+ 11967 11983
+ 11967 11984
+ 11967 11985
+ 11967 11986
+ 11967 11987
+ 11967 11988
+ 11967 11989
+ 11967 11990
+ 11967 11991
+ 11967 11992
+ 11969 11993
= 11994 1
+ 11938 11960
+ 11918 11996
+ 11968 11993
+ 11967 11998
+ 11967 1
= 11999 12000
+ 11968 1
+ 11967 12000
= 12002 12003
* 17 582
+ 12005 5
+ 12006 1
+ 12005 8
= 12007 12008
all 12009
spec 23 11918 715
spec 12010 11918 12011
spec 12004 11960 12012
refl 11997
law 12014
subst 12001 11996 11962 12013 12015
+ 11969 1
+ 11967 12002
= 12017 12018
spec 12010 11938 12011
spec 12019 11960 12020
subst 11995 11997 11963 12016 12021
* 51 11939
* 1392 11939
+ 12023 12024
* 51 11969
* 1392 11969
+ 12026 12027
= 12028 1
+ 11939 12024
+ 11969 12027
= 12031 12017
= 12027 1
+ 11939 11957
+ 11969 11990
= 12035 1
+ 11938 11957
+ 11918 12037
+ 11968 11990
+ 11967 12039
= 12040 12000
spec 12004 11957 12012
refl 12038
law 12043
subst 12041 12037 11959 12042 12044
spec 12019 11957 12020
subst 12036 12038 11960 12045 12046
* 1391 11939
+ 12023 12048
* 1391 11969
+ 12026 12050
= 12051 1
+ 11939 12048
+ 11969 12050
= 12054 12017
= 12050 1
+ 11939 11954
+ 11969 11987
= 12058 1
+ 11938 11954
+ 11918 12060
+ 11968 11987
+ 11967 12062
= 12063 12000
spec 12004 11954 12012
refl 12061
law 12066
subst 12064 12060 11956 12065 12067
spec 12019 11954 12020
subst 12059 12061 11957 12068 12069
* 1390 11939
+ 12023 12071
* 1390 11969
+ 12026 12073
= 12074 1
+ 11939 12071
+ 11969 12073
= 12077 12017
= 12073 1
+ 11939 11951
+ 11969 11984
= 12081 1
+ 11938 11951
+ 11918 12083
+ 11968 11984
+ 11967 12085
= 12086 12000
spec 12004 11951 12012
refl 12084
law 12089
subst 12087 12083 11953 12088 12090
spec 12019 11951 12020
subst 12082 12084 11954 12091 12092
* 1389 11939
+ 12023 12094
* 1389 11969
+ 12026 12096
= 12097 1
+ 11939 12094
+ 11969 12096
= 12100 12017
= 12096 1
+ 11939 11948
+ 11969 11981
= 12104 1
+ 11938 11948
+ 11918 12106
+ 11968 11981
+ 11967 12108
= 12109 12000
spec 12004 11948 12012
refl 12107
law 12112
subst 12110 12106 11950 12111 12113
spec 12019 11948 12020
subst 12105 12107 11951 12114 12115
* 1388 11939
+ 12023 12117
* 1388 11969
+ 12026 12119
= 12120 1
+ 11939 12117
+ 11969 12119
= 12123 12017
= 12119 1
+ 11939 11945
+ 11969 11978
= 12127 1
+ 11938 11945
+ 11918 12129
+ 11968 11978
+ 11967 12131
= 12132 12000
spec 12004 11945 12012
refl 12130
law 12135
subst 12133 12129 11947 12134 12136
spec 12019 11945 12020
subst 12128 12130 11948 12137 12138
* 1387 11939
+ 12023 12140
* 1387 11969
+ 12026 12142
= 12143 1
+ 11939 12140
+ 11969 12142
= 12146 12017
= 12142 1
+ 11939 11942
+ 11969 11975
= 12150 1
+ 11938 11942
+ 11918 12152
+ 11968 11975
+ 11967 12154
= 12155 12000
spec 12004 11942 12012
refl 12153
law 12158
subst 12156 12152 11944 12157 12159
spec 12019 11942 12020
subst 12151 12153 11945 12160 12161
* 1386 11939
+ 12023 12163
* 1386 11969
+ 12026 12165
= 12166 1
+ 11939 12163
+ 11969 12165
= 12169 12017
= 12165 1
+ 11939 11939
+ 11969 11969
= 12173 1
+ 11938 11939
+ 11918 12175
+ 11968 11969
+ 11967 12177
= 12178 12000
spec 12004 11939 12012
refl 12176
law 12181
subst 12179 12175 11941 12180 12182
spec 12019 11939 12020
subst 12174 12176 11942 12183 12184
+ 12023 12023
+ 12026 12026
= 12187 1
+ 11939 12023
+ 11969 12026
= 12190 12017
= 12026 1
* 51 11918
* 51 11938
+ 12193 12194
* 51 11967
* 51 11968
+ 12196 12197
= 12198 1
+ 11918 12194
+ 11967 12197
= 12201 12000
= 12197 1
+ 12193 12193
+ 12196 12196
= 12205 1
+ 11918 12193
+ 11967 12196
= 12208 12000
spec 56 11918 715
refl 12207
law 12211
subst 12209 12193 11918 12210 12212
+ 1 12196
= 12205 12214
refl 12204
law 12216
subst 12215 12193 11918 12210 12217
subst 12206 12207 11938 12213 12218
* 51 12000
+ 12196 55
= 12220 12221
spec 5543 11918 5544
spec 12222 11918 12223
subst 12203 12204 11938 12219 12224
refl 12200
law 12226
subst 12202 12194 11938 12225 12227
+ 1 12197
= 12198 12229
refl 12195
law 12231
subst 12230 12193 11918 12210 12232
subst 12199 12200 11939 12228 12233
spec 12222 11938 12223
subst 12192 12195 11939 12234 12235
refl 12189
law 12237
subst 12191 12023 11939 12236 12238
+ 1 12026
= 12187 12240
refl 12186
law 12242
subst 12241 12023 11939 12236 12243
subst 12188 12189 12172 12239 12244
spec 5559 11939 5565
subst 12171 12186 12172 12245 12246
subst 12171 12172 11942 12185 12247
refl 12168
law 12249
subst 12170 12163 11942 12248 12250
+ 1 12165
= 12166 12252
refl 12164
law 12254
subst 12253 12023 11939 12236 12255
subst 12167 12168 12149 12251 12256
spec 5580 11939 5581
subst 12148 12164 12149 12257 12258
subst 12148 12149 11945 12162 12259
refl 12145
law 12261
subst 12147 12140 11945 12260 12262
+ 1 12142
= 12143 12264
refl 12141
law 12266
subst 12265 12023 11939 12236 12267
subst 12144 12145 12126 12263 12268
spec 5596 11939 5597
subst 12125 12141 12126 12269 12270
subst 12125 12126 11948 12139 12271
refl 12122
law 12273
subst 12124 12117 11948 12272 12274
+ 1 12119
= 12120 12276
refl 12118
law 12278
subst 12277 12023 11939 12236 12279
subst 12121 12122 12103 12275 12280
spec 7746 11939 7747
subst 12102 12118 12103 12281 12282
subst 12102 12103 11951 12116 12283
refl 12099
law 12285
subst 12101 12094 11951 12284 12286
+ 1 12096
= 12097 12288
refl 12095
law 12290
subst 12289 12023 11939 12236 12291
subst 12098 12099 12080 12287 12292
spec 7762 11939 7763
subst 12079 12095 12080 12293 12294
subst 12079 12080 11954 12093 12295
refl 12076
law 12297
subst 12078 12071 11954 12296 12298
+ 1 12073
= 12074 12300
refl 12072
law 12302
subst 12301 12023 11939 12236 12303
subst 12075 12076 12057 12299 12304
spec 7778 11939 7779
subst 12056 12072 12057 12305 12306
subst 12056 12057 11957 12070 12307
refl 12053
law 12309
subst 12055 12048 11957 12308 12310
+ 1 12050
= 12051 12312
refl 12049
law 12314
subst 12313 12023 11939 12236 12315
subst 12052 12053 12034 12311 12316
spec 7794 11939 7795
subst 12033 12049 12034 12317 12318
subst 12033 12034 11960 12047 12319
refl 12030
law 12321
subst 12032 12024 11960 12320 12322
+ 1 12027
= 12028 12324
refl 12025
law 12326
subst 12325 12023 11939 12236 12327
subst 12029 12030 11972 12323 12328
spec 7810 11939 7811
subst 11971 12025 11972 12329 12330
subst 11971 11972 11963 12022 12331
* 2099 260
* 2099 5935
= 12334 7808
= 5935 1
* 1387 11918
* 1387 11967
= 12338 1
* 1386 11918
+ 12193 12340
* 1386 11967
+ 12196 12342
= 12343 1
+ 11918 12340
+ 11967 12342
= 12346 12000
= 12342 1
spec 5559 11918 5565
subst 12348 12204 11938 12219 12349
refl 12345
law 12351
subst 12347 12340 11938 12350 12352
+ 1 12342
= 12343 12354
refl 12341
law 12356
subst 12355 12193 11918 12210 12357
subst 12344 12345 11939 12353 12358
spec 5580 11918 5581
subst 12339 12341 11939 12359 12360
* 1387 259
* 1387 5934
= 12363 5578
= 5934 1
* 5 64
* 17 840
= 12367 1
* 64 5
spec 11720 5 11721
* 59 5
* 69 17
= 12372 1679
refl 12371
law 12374
subst 12373 59 64 3413 12375
= 1 12372
spec 84 5 11730
subst 12377 12371 12366 12378 12375
subst 12368 12371 12369 12376 12379
subst 12368 12369 11918 12370 12380
* 17 69
= 12382 70
refl 1913
law 12384
subst 12383 59 64 3413 12385
spec 1752 1 1758
subst 12365 1913 12366 12386 12387
subst 12365 12366 11918 12381 12388
refl 12362
law 12390
subst 12364 259 11918 12389 12391
* 1 5934
= 5935 12393
refl 260
law 12395
subst 12394 243 1387 1612 12396
subst 12336 12362 12337 12392 12397
subst 12336 12337 11939 12361 12398
refl 12333
law 12400
subst 12335 260 11939 12399 12401
* 1 5935
= 5936 12403
refl 288
law 12405
subst 12404 279 2099 2142 12406
subst 11965 12333 11966 12402 12407
subst 11965 11966 11963 12332 12408
subst 11964 288 11963 12409 12406
* 1387 11945
* 1387 11978
= 12412 1
+ 11945 11954
+ 11978 11987
= 12415 1
+ 11944 11954
+ 11918 12417
+ 11977 11987
+ 11967 12419
= 12420 12000
= 12419 1
+ 11943 11954
+ 11918 12423
+ 11976 11987
+ 11967 12425
= 12426 12000
= 12425 1
+ 11942 11954
+ 11918 12429
+ 11975 11987
+ 11967 12431
= 12432 12000
= 12431 1
+ 11941 11954
+ 11918 12435
+ 11974 11987
+ 11967 12437
= 12438 12000
= 12437 1
+ 11940 11954
+ 11918 12441
+ 11973 11987
+ 11967 12443
= 12444 12000
= 12443 1
+ 11918 12057
+ 11967 12058
= 12448 12000
refl 12447
law 12450
subst 12449 12057 11957 12070 12451
+ 11973 1
+ 11967 12017
= 12453 12454
spec 12010 11939 12011
spec 12455 11954 12456
subst 12446 12447 11958 12452 12457
refl 12442
law 12459
subst 12445 12441 11958 12458 12460
+ 11974 1
+ 11967 12453
= 12462 12463
spec 12010 11940 12011
spec 12464 11954 12465
subst 12440 12442 11959 12461 12466
refl 12436
law 12468
subst 12439 12435 11959 12467 12469
+ 11975 1
+ 11967 12462
= 12471 12472
spec 12010 11941 12011
spec 12473 11954 12474
subst 12434 12436 11960 12470 12475
refl 12430
law 12477
subst 12433 12429 11960 12476 12478
+ 11976 1
+ 11967 12471
= 12480 12481
spec 12010 11942 12011
spec 12482 11954 12483
subst 12428 12430 11961 12479 12484
refl 12424
law 12486
subst 12427 12423 11961 12485 12487
+ 11977 1
+ 11967 12480
= 12489 12490
spec 12010 11943 12011
spec 12491 11954 12492
subst 12422 12424 11962 12488 12493
refl 12418
law 12495
subst 12421 12417 11962 12494 12496
+ 11978 1
+ 11967 12489
= 12498 12499
spec 12010 11944 12011
spec 12500 11954 12501
subst 12416 12418 11963 12497 12502
* 51 11945
* 1386 11945
+ 12504 12505
* 51 11978
* 1386 11978
+ 12507 12508
= 12509 1
+ 11945 12505
+ 11978 12508
= 12512 12498
= 12508 1
+ 11945 11945
+ 11978 11978
= 12516 1
+ 11944 11945
+ 11918 12518
+ 11977 11978
+ 11967 12520
= 12521 12000
= 12520 1
+ 11943 11945
+ 11918 12524
+ 11976 11978
+ 11967 12526
= 12527 12000
= 12526 1
+ 11942 11945
+ 11918 12530
+ 11975 11978
+ 11967 12532
= 12533 12000
= 12532 1
+ 11941 11945
+ 11918 12536
+ 11974 11978
+ 11967 12538
= 12539 12000
= 12538 1
+ 11940 11945
+ 11918 12542
+ 11973 11978
+ 11967 12544
= 12545 12000
= 12544 1
+ 11918 12126
+ 11967 12127
= 12549 12000
refl 12548
law 12551
subst 12550 12126 11948 12139 12552
spec 12455 11945 12456
subst 12547 12548 11949 12553 12554
refl 12543
law 12556
subst 12546 12542 11949 12555 12557
spec 12464 11945 12465
subst 12541 12543 11950 12558 12559
refl 12537
law 12561
subst 12540 12536 11950 12560 12562
spec 12473 11945 12474
subst 12535 12537 11951 12563 12564
refl 12531
law 12566
subst 12534 12530 11951 12565 12567
spec 12482 11945 12483
subst 12529 12531 11952 12568 12569
refl 12525
law 12571
subst 12528 12524 11952 12570 12572
spec 12491 11945 12492
subst 12523 12525 11953 12573 12574
refl 12519
law 12576
subst 12522 12518 11953 12575 12577
spec 12500 11945 12501
subst 12517 12519 11954 12578 12579
+ 12504 12504
+ 12507 12507
= 12582 1
+ 11945 12504
+ 11978 12507
= 12585 12498
= 12507 1
* 51 11944
+ 12193 12588
* 51 11977
+ 12196 12590
= 12591 1
+ 11918 12588
+ 11967 12590
= 12594 12000
= 12590 1
* 51 11943
+ 12193 12597
* 51 11976
+ 12196 12599
= 12600 1
+ 11918 12597
+ 11967 12599
= 12603 12000
= 12599 1
* 51 11942
+ 12193 12606
* 51 11975
+ 12196 12608
= 12609 1
+ 11918 12606
+ 11967 12608
= 12612 12000
= 12608 1
* 51 11941
+ 12193 12615
* 51 11974
+ 12196 12617
= 12618 1
+ 11918 12615
+ 11967 12617
= 12621 12000
= 12617 1
* 51 11940
+ 12193 12624
* 51 11973
+ 12196 12626
= 12627 1
+ 11918 12624
+ 11967 12626
= 12630 12000
= 12626 1
+ 12193 12023
+ 12196 12026
= 12634 1
+ 11918 12023
+ 11967 12026
= 12637 12000
refl 12636
law 12639
subst 12638 12023 11939 12236 12640
= 12634 12240
refl 12633
law 12643
subst 12642 12193 11918 12210 12644
subst 12635 12636 11940 12641 12645
spec 12222 11939 12223
subst 12632 12633 11940 12646 12647
refl 12629
law 12649
subst 12631 12624 11940 12648 12650
+ 1 12626
= 12627 12652
refl 12625
law 12654
subst 12653 12193 11918 12210 12655
subst 12628 12629 11941 12651 12656
spec 12222 11940 12223
subst 12623 12625 11941 12657 12658
refl 12620
law 12660
subst 12622 12615 11941 12659 12661
+ 1 12617
= 12618 12663
refl 12616
law 12665
subst 12664 12193 11918 12210 12666
subst 12619 12620 11942 12662 12667
spec 12222 11941 12223
subst 12614 12616 11942 12668 12669
refl 12611
law 12671
subst 12613 12606 11942 12670 12672
+ 1 12608
= 12609 12674
refl 12607
law 12676
subst 12675 12193 11918 12210 12677
subst 12610 12611 11943 12673 12678
spec 12222 11942 12223
subst 12605 12607 11943 12679 12680
refl 12602
law 12682
subst 12604 12597 11943 12681 12683
+ 1 12599
= 12600 12685
refl 12598
law 12687
subst 12686 12193 11918 12210 12688
subst 12601 12602 11944 12684 12689
spec 12222 11943 12223
subst 12596 12598 11944 12690 12691
refl 12593
law 12693
subst 12595 12588 11944 12692 12694
+ 1 12590
= 12591 12696
refl 12589
law 12698
subst 12697 12193 11918 12210 12699
subst 12592 12593 11945 12695 12700
spec 12222 11944 12223
subst 12587 12589 11945 12701 12702
refl 12584
law 12704
subst 12586 12504 11945 12703 12705
+ 1 12507
= 12582 12707
refl 12581
law 12709
subst 12708 12504 11945 12703 12710
subst 12583 12584 12515 12706 12711
spec 5559 11945 5565
subst 12514 12581 12515 12712 12713
subst 12514 12515 11954 12580 12714
refl 12511
law 12716
subst 12513 12505 11954 12715 12717
+ 1 12508
= 12509 12719
refl 12506
law 12721
subst 12720 12504 11945 12703 12722
subst 12510 12511 12414 12718 12723
spec 5580 11945 5581
subst 12413 12506 12414 12724 12725
subst 12413 12414 11963 12503 12726
* 1387 286
* 1387 5914
= 12729 5578
= 5914 1
+ 257 257
+ 257 12732
+ 257 12733
+ 257 12734
+ 257 12735
+ 257 12736
+ 257 12737
+ 257 12738
* 12739 1
+ 329 329
+ 329 12741
+ 329 12742
+ 329 12743
+ 329 12744
+ 329 12745
+ 329 12746
+ 329 12747
* 12748 5
= 12749 1
* 12738 1
+ 259 12751
* 12747 5
+ 5934 12753
= 12754 1
+ 11918 12751
+ 11967 12753
= 12757 12000
= 12753 1
* 12737 1
+ 259 12760
* 12746 5
+ 5934 12762
= 12763 1
+ 11918 12760
+ 11967 12762
= 12766 12000
= 12762 1
* 12736 1
+ 259 12769
* 12745 5
+ 5934 12771
= 12772 1
+ 11918 12769
+ 11967 12771
= 12775 12000
= 12771 1
* 12735 1
+ 259 12778
* 12744 5
+ 5934 12780
= 12781 1
+ 11918 12778
+ 11967 12780
= 12784 12000
= 12780 1
* 12734 1
+ 259 12787
* 12743 5
+ 5934 12789
= 12790 1
+ 11918 12787
+ 11967 12789
= 12793 12000
= 12789 1
* 12733 1
+ 259 12796
* 12742 5
+ 5934 12798
= 12799 1
+ 11918 12796
+ 11967 12798
= 12802 12000
= 12798 1
* 12732 1
+ 259 12805
* 12741 5
+ 5934 12807
= 12808 1
+ 11918 12805
+ 11967 12807
= 12811 12000
= 12807 1
+ 259 259
+ 5934 5934
= 12815 1
+ 11918 259
+ 11967 5934
= 12818 12000
refl 12817
law 12820
subst 12819 259 11918 12389 12821
+ 1 5934
= 12815 12823
refl 12814
law 12825
subst 12824 259 11918 12389 12826
subst 12816 12817 11938 12822 12827
* 12741 1
+ 1750 1750
= 12829 12830
+ 582 5
* 12832 1
+ 5656 59
= 12833 12834
all 12835
spec 80 257 715
spec 12836 257 12837
spec 12831 1 12838
subst 12813 12814 11938 12828 12839
refl 12810
law 12841
subst 12812 12805 11938 12840 12842
+ 1 12807
= 12808 12844
refl 12806
law 12846
subst 12845 259 11918 12389 12847
subst 12809 12810 11939 12843 12848
* 12742 1
+ 1750 12829
= 12850 12851
spec 12836 12732 12837
spec 12852 1 12853
subst 12804 12806 11939 12849 12854
refl 12801
law 12856
subst 12803 12796 11939 12855 12857
+ 1 12798
= 12799 12859
refl 12797
law 12861
subst 12860 259 11918 12389 12862
subst 12800 12801 11940 12858 12863
* 12743 1
+ 1750 12850
= 12865 12866
spec 12836 12733 12837
spec 12867 1 12868
subst 12795 12797 11940 12864 12869
refl 12792
law 12871
subst 12794 12787 11940 12870 12872
+ 1 12789
= 12790 12874
refl 12788
law 12876
subst 12875 259 11918 12389 12877
subst 12791 12792 11941 12873 12878
* 12744 1
+ 1750 12865
= 12880 12881
spec 12836 12734 12837
spec 12882 1 12883
subst 12786 12788 11941 12879 12884
refl 12783
law 12886
subst 12785 12778 11941 12885 12887
+ 1 12780
= 12781 12889
refl 12779
law 12891
subst 12890 259 11918 12389 12892
subst 12782 12783 11942 12888 12893
* 12745 1
+ 1750 12880
= 12895 12896
spec 12836 12735 12837
spec 12897 1 12898
subst 12777 12779 11942 12894 12899
refl 12774
law 12901
subst 12776 12769 11942 12900 12902
+ 1 12771
= 12772 12904
refl 12770
law 12906
subst 12905 259 11918 12389 12907
subst 12773 12774 11943 12903 12908
* 12746 1
+ 1750 12895
= 12910 12911
spec 12836 12736 12837
spec 12912 1 12913
subst 12768 12770 11943 12909 12914
refl 12765
law 12916
subst 12767 12760 11943 12915 12917
+ 1 12762
= 12763 12919
refl 12761
law 12921
subst 12920 259 11918 12389 12922
subst 12764 12765 11944 12918 12923
* 12747 1
+ 1750 12910
= 12925 12926
spec 12836 12737 12837
spec 12927 1 12928
subst 12759 12761 11944 12924 12929
refl 12756
law 12931
subst 12758 12751 11944 12930 12932
+ 1 12753
= 12754 12934
refl 12752
law 12936
subst 12935 259 11918 12389 12937
subst 12755 12756 11945 12933 12938
* 12748 1
+ 1750 12925
= 12940 12941
spec 12836 12738 12837
spec 12942 1 12943
subst 12750 12752 11945 12939 12944
= 5914 64
= 5912 1
* 5798 5798
* 8378 8378
= 12949 1
+ 12733 12736
+ 12742 12745
= 12952 1
+ 12732 12736
+ 257 12954
+ 12741 12745
+ 329 12956
= 12957 1660
+ 12741 1
+ 329 1660
= 12959 12960
+ 12832 1
+ 582 8
= 12962 12963
all 12964
spec 23 257 715
spec 12965 257 12966
spec 12961 12736 12967
refl 12955
law 12969
subst 12958 12954 12738 12968 12970
+ 12742 1
+ 329 12959
= 12972 12973
spec 12965 12732 12966
spec 12974 12736 12975
subst 12953 12955 12739 12971 12976
* 5 5798
* 5797 5798
+ 12978 12979
* 17 8378
* 8377 8378
+ 12981 12982
= 12983 1
+ 12733 12979
+ 12742 12982
= 12986 12972
= 12982 1
+ 12733 12733
+ 12742 12742
= 12990 1
+ 12732 12733
+ 257 12992
+ 12741 12742
+ 329 12994
= 12995 1660
spec 12961 12733 12967
refl 12993
law 12998
subst 12996 12992 12735 12997 12999
spec 12974 12733 12975
subst 12991 12993 12736 13000 13001
+ 12978 12978
+ 12981 12981
= 13004 1
+ 12733 12978
+ 12742 12981
= 13007 12972
= 12981 1
* 5 5797
+ 257 13010
* 17 8377
+ 329 13012
= 13013 1660
* 17 25
+ 329 70
= 13015 13016
spec 3420 5 3421
spec 13017 5 13018
refl 13011
law 13020
subst 13014 13010 12732 13019 13021
spec 13017 5797 13018
subst 13009 13011 12733 13022 13023
refl 13006
law 13025
subst 13008 12978 12733 13024 13026
+ 1 12981
= 13004 13028
refl 13003
law 13030
subst 13029 12978 12733 13024 13031
subst 13005 13006 12989 13027 13032
spec 11899 5798 11900
subst 12988 13003 12989 13033 13034
subst 12988 12989 12736 13002 13035
refl 12985
law 13037
subst 12987 12979 12736 13036 13038
+ 1 12982
= 12983 13040
refl 12980
law 13042
subst 13041 12978 12733 13024 13043
subst 12984 12985 12951 13039 13044
spec 11914 5798 11915
subst 12950 12980 12951 13045 13046
subst 12950 12951 12739 12977 13047
* 5798 284
* 8378 5477
= 13050 11912
refl 13049
law 13052
subst 13051 284 5798 5851 13053
* 1 5477
= 5912 13055
refl 285
law 13057
subst 13056 284 5798 5851 13058
subst 12947 13049 12948 13054 13059
subst 12947 12948 12739 13048 13060
refl 286
law 13062
subst 12946 285 12739 13061 13063
subst 12731 12740 11945 12945 13064
refl 12728
law 13066
subst 12730 286 11945 13065 13067
* 1 5914
= 5915 13069
subst 13070 243 1387 1612 6011
subst 11937 12728 12411 13068 13071
subst 11937 12411 11963 12727 13072
subst 11937 11963 288 12410 13073
gen 13074
gen 13075
mp 291 11936 13076
intro 13077
= 5908 1
+ 1889 1889
+ 1889 13080
+ 1889 13081
+ 1889 13082
+ 1889 13083
+ 1889 13084
+ 1889 13085
+ 1889 13086
+ 1889 13087
+ 1889 13088
+ 1889 13089
+ 1889 13090
+ 1889 13091
+ 1889 13092
+ 1889 13093
+ 1889 13094
+ 1889 13095
+ 1889 13096
+ 1889 13097
+ 1889 13098
+ 1889 13099
+ 1889 13100
+ 1889 13101
+ 1889 13102
+ 1889 13103
+ 1889 13104
= 1 5922
= 5922 1
* 2099 13081
+ 1724 1724
+ 1724 13109
* 2099 13110
= 13111 1
+ 13081 13102
+ 1724 13110
+ 1724 13114
+ 1724 13115
+ 1724 13116
+ 1724 13117
+ 1724 13118
+ 1724 13119
+ 1724 13120
+ 1724 13121
+ 1724 13122
+ 1724 13123
+ 1724 13124
+ 1724 13125
+ 1724 13126
+ 1724 13127
+ 1724 13128
+ 1724 13129
+ 1724 13130
+ 1724 13131
+ 1724 13132
+ 1724 13133
+ 13110 13134
= 13135 1
+ 13080 13102
+ 1889 13137
+ 13109 13134
+ 1724 13139
= 13140 1900
+ 13109 1
+ 1724 1900
= 13142 13143
+ 1734 5
+ 13145 1
= 13146 2302
all 13147
spec 23 1889 715
spec 13148 1889 13149
spec 13144 13102 13150
refl 13138
law 13152
subst 13141 13137 13104 13151 13153
+ 13110 1
+ 1724 13142
= 13155 13156
spec 13148 13080 13149
spec 13157 13102 13158
subst 13136 13138 13105 13154 13159
* 51 13081
* 1392 13081
+ 13161 13162
* 51 13110
* 1392 13110
+ 13164 13165
= 13166 1
+ 13081 13162
+ 13110 13165
= 13169 13155
= 13165 1
+ 13081 13099
+ 13110 13131
= 13173 1
+ 13080 13099
+ 1889 13175
+ 13109 13131
+ 1724 13177
= 13178 1900
spec 13144 13099 13150
refl 13176
law 13181
subst 13179 13175 13101 13180 13182
spec 13157 13099 13158
subst 13174 13176 13102 13183 13184
* 1391 13081
+ 13161 13186
* 1391 13110
+ 13164 13188
= 13189 1
+ 13081 13186
+ 13110 13188
= 13192 13155
= 13188 1
+ 13081 13096
+ 13110 13128
= 13196 1
+ 13080 13096
+ 1889 13198
+ 13109 13128
+ 1724 13200
= 13201 1900
spec 13144 13096 13150
refl 13199
law 13204
subst 13202 13198 13098 13203 13205
spec 13157 13096 13158
subst 13197 13199 13099 13206 13207
* 1390 13081
+ 13161 13209
* 1390 13110
+ 13164 13211
= 13212 1
+ 13081 13209
+ 13110 13211
= 13215 13155
= 13211 1
+ 13081 13093
+ 13110 13125
= 13219 1
+ 13080 13093
+ 1889 13221
+ 13109 13125
+ 1724 13223
= 13224 1900
spec 13144 13093 13150
refl 13222
law 13227
subst 13225 13221 13095 13226 13228
spec 13157 13093 13158
subst 13220 13222 13096 13229 13230
* 1389 13081
+ 13161 13232
* 1389 13110
+ 13164 13234
= 13235 1
+ 13081 13232
+ 13110 13234
= 13238 13155
= 13234 1
+ 13081 13090
+ 13110 13122
= 13242 1
+ 13080 13090
+ 1889 13244
+ 13109 13122
+ 1724 13246
= 13247 1900
spec 13144 13090 13150
refl 13245
law 13250
subst 13248 13244 13092 13249 13251
spec 13157 13090 13158
subst 13243 13245 13093 13252 13253
* 1388 13081
+ 13161 13255
* 1388 13110
+ 13164 13257
= 13258 1
+ 13081 13255
+ 13110 13257
= 13261 13155
= 13257 1
+ 13081 13087
+ 13110 13119
= 13265 1
+ 13080 13087
+ 1889 13267
+ 13109 13119
+ 1724 13269
= 13270 1900
spec 13144 13087 13150
refl 13268
law 13273
subst 13271 13267 13089 13272 13274
spec 13157 13087 13158
subst 13266 13268 13090 13275 13276
* 1387 13081
+ 13161 13278
* 1387 13110
+ 13164 13280
= 13281 1
+ 13081 13278
+ 13110 13280
= 13284 13155
= 13280 1
+ 13081 13084
+ 13110 13116
= 13288 1
+ 13080 13084
+ 1889 13290
+ 13109 13116
+ 1724 13292
= 13293 1900
spec 13144 13084 13150
refl 13291
law 13296
subst 13294 13290 13086 13295 13297
spec 13157 13084 13158
subst 13289 13291 13087 13298 13299
* 1386 13081
+ 13161 13301
* 1386 13110
+ 13164 13303
= 13304 1
+ 13081 13301
+ 13110 13303
= 13307 13155
= 13303 1
+ 13081 13081
+ 13110 13110
= 13311 1
+ 13080 13081
+ 1889 13313
+ 13109 13110
+ 1724 13315
= 13316 1900
spec 13144 13081 13150
refl 13314
law 13319
subst 13317 13313 13083 13318 13320
spec 13157 13081 13158
subst 13312 13314 13084 13321 13322
+ 13161 13161
+ 13164 13164
= 13325 1
+ 13081 13161
+ 13110 13164
= 13328 13155
= 13164 1
* 51 1889
* 51 13080
+ 13331 13332
* 51 1724
* 51 13109
+ 13334 13335
= 13336 1
+ 1889 13332
+ 1724 13335
= 13339 1900
= 13335 1
+ 13331 13331
+ 13334 13334
= 13343 1
+ 1889 13331
+ 1724 13334
= 13346 1900
spec 56 1889 715
refl 13345
law 13349
subst 13347 13331 1889 13348 13350
+ 1 13334
= 13343 13352
refl 13342
law 13354
subst 13353 13331 1889 13348 13355
subst 13344 13345 13080 13351 13356
* 51 1900
+ 13334 55
= 13358 13359
spec 5543 1889 5544
spec 13360 1889 13361
subst 13341 13342 13080 13357 13362
refl 13338
law 13364
subst 13340 13332 13080 13363 13365
+ 1 13335
= 13336 13367
refl 13333
law 13369
subst 13368 13331 1889 13348 13370
subst 13337 13338 13081 13366 13371
spec 13360 13080 13361
subst 13330 13333 13081 13372 13373
refl 13327
law 13375
subst 13329 13161 13081 13374 13376
+ 1 13164
= 13325 13378
refl 13324
law 13380
subst 13379 13161 13081 13374 13381
subst 13326 13327 13310 13377 13382
spec 5559 13081 5565
subst 13309 13324 13310 13383 13384
subst 13309 13310 13084 13323 13385
refl 13306
law 13387
subst 13308 13301 13084 13386 13388
+ 1 13303
= 13304 13390
refl 13302
law 13392
subst 13391 13161 13081 13374 13393
subst 13305 13306 13287 13389 13394
spec 5580 13081 5581
subst 13286 13302 13287 13395 13396
subst 13286 13287 13087 13300 13397
refl 13283
law 13399
subst 13285 13278 13087 13398 13400
+ 1 13280
= 13281 13402
refl 13279
law 13404
subst 13403 13161 13081 13374 13405
subst 13282 13283 13264 13401 13406
spec 5596 13081 5597
subst 13263 13279 13264 13407 13408
subst 13263 13264 13090 13277 13409
refl 13260
law 13411
subst 13262 13255 13090 13410 13412
+ 1 13257
= 13258 13414
refl 13256
law 13416
subst 13415 13161 13081 13374 13417
subst 13259 13260 13241 13413 13418
spec 7746 13081 7747
subst 13240 13256 13241 13419 13420
subst 13240 13241 13093 13254 13421
refl 13237
law 13423
subst 13239 13232 13093 13422 13424
+ 1 13234
= 13235 13426
refl 13233
law 13428
subst 13427 13161 13081 13374 13429
subst 13236 13237 13218 13425 13430
spec 7762 13081 7763
subst 13217 13233 13218 13431 13432
subst 13217 13218 13096 13231 13433
refl 13214
law 13435
subst 13216 13209 13096 13434 13436
+ 1 13211
= 13212 13438
refl 13210
law 13440
subst 13439 13161 13081 13374 13441
subst 13213 13214 13195 13437 13442
spec 7778 13081 7779
subst 13194 13210 13195 13443 13444
subst 13194 13195 13099 13208 13445
refl 13191
law 13447
subst 13193 13186 13099 13446 13448
+ 1 13188
= 13189 13450
refl 13187
law 13452
subst 13451 13161 13081 13374 13453
subst 13190 13191 13172 13449 13454
spec 7794 13081 7795
subst 13171 13187 13172 13455 13456
subst 13171 13172 13102 13185 13457
refl 13168
law 13459
subst 13170 13162 13102 13458 13460
+ 1 13165
= 13166 13462
refl 13163
law 13464
subst 13463 13161 13081 13374 13465
subst 13167 13168 13113 13461 13466
spec 7810 13081 7811
subst 13112 13163 13113 13467 13468
subst 13112 13113 13105 13160 13469
* 2099 280
* 2099 316
= 13472 7808
= 316 1
* 1387 1889
* 1387 1724
= 13476 1
* 1386 1889
+ 13331 13478
* 1386 1724
+ 13334 13480
= 13481 1
+ 1889 13478
+ 1724 13480
= 13484 1900
= 13480 1
spec 5559 1889 5565
subst 13486 13342 13080 13357 13487
refl 13483
law 13489
subst 13485 13478 13080 13488 13490
+ 1 13480
= 13481 13492
refl 13479
law 13494
subst 13493 13331 1889 13348 13495
subst 13482 13483 13081 13491 13496
spec 5580 1889 5581
subst 13477 13479 13081 13497 13498
* 1387 266
* 1387 258
= 13501 5578
refl 13500
law 13503
subst 13502 266 1889 1917 13504
* 1 258
= 316 13506
refl 280
law 13508
subst 13507 243 1387 1612 13509
subst 13474 13500 13475 13505 13510
subst 13474 13475 13081 13499 13511
refl 13471
law 13513
subst 13473 280 13081 13512 13514
* 1 316
= 5922 13516
refl 281
law 13518
subst 13517 279 2099 2142 13519
subst 13107 13471 13108 13515 13520
subst 13107 13108 13105 13470 13521
subst 13106 281 13105 13522 13519
+ 262 262
+ 262 13524
+ 262 13525
+ 262 13526
+ 262 13527
+ 262 13528
+ 262 13529
+ 262 13530
+ 1 1
+ 1 13532
* 13531 13533
* 12739 5798
= 13535 1
* 262 13533
* 13530 13533
+ 13537 13538
* 257 5798
* 12738 5798
+ 13540 13541
= 13542 1
+ 13081 13538
+ 13110 13541
= 13545 13155
= 13541 1
* 13529 13533
+ 13537 13548
* 12737 5798
+ 13540 13550
= 13551 1
+ 13081 13548
+ 13110 13550
= 13554 13155
= 13550 1
* 13528 13533
+ 13537 13557
* 12736 5798
+ 13540 13559
= 13560 1
+ 13081 13557
+ 13110 13559
= 13563 13155
= 13559 1
* 13527 13533
+ 13537 13566
* 12735 5798
+ 13540 13568
= 13569 1
+ 13081 13566
+ 13110 13568
= 13572 13155
= 13568 1
* 13526 13533
+ 13537 13575
* 12734 5798
+ 13540 13577
= 13578 1
+ 13081 13575
+ 13110 13577
= 13581 13155
= 13577 1
* 13525 13533
+ 13537 13584
* 12733 5798
+ 13540 13586
= 13587 1
+ 13081 13584
+ 13110 13586
= 13590 13155
= 13586 1
* 13524 13533
+ 13537 13593
* 12732 5798
+ 13540 13595
= 13596 1
+ 13081 13593
+ 13110 13595
= 13599 13155
= 13595 1
+ 13537 13537
+ 13540 13540
= 13603 1
+ 13081 13537
+ 13110 13540
= 13606 13155
= 13540 1
* 262 13532
+ 266 13609
* 257 5797
+ 258 13611
= 13612 1
+ 1889 13609
+ 1724 13611
= 13615 1900
= 13611 1
+ 266 266
+ 258 258
= 13619 1
+ 1889 266
+ 1724 258
= 13622 1900
refl 13621
law 13624
subst 13623 266 1889 1917 13625
+ 1 258
= 13619 13627
refl 13618
law 13629
subst 13628 266 1889 1917 13630
subst 13620 13621 13080 13626 13631
* 257 8
+ 258 259
= 13633 13634
* 329 8
+ 5934 1750
= 13636 13637
all 13638
spec 74 262 715
spec 13639 1 13640
spec 13635 1 13641
subst 13617 13618 13080 13632 13642
refl 13614
law 13644
subst 13616 13609 13080 13643 13645
+ 1 13611
= 13612 13647
refl 13610
law 13649
subst 13648 266 1889 1917 13650
subst 13613 13614 13081 13646 13651
spec 13635 13532 13641
subst 13608 13610 13081 13652 13653
refl 13605
law 13655
subst 13607 13537 13081 13654 13656
+ 1 13540
= 13603 13658
refl 13602
law 13660
subst 13659 13537 13081 13654 13661
subst 13604 13605 13310 13657 13662
= 12805 12814
+ 329 5
* 13665 1
+ 1750 59
= 13666 13667
all 13668
spec 80 262 715
spec 13669 262 13670
spec 13664 13533 13671
subst 13601 13602 13310 13663 13672
subst 13601 13310 13084 13323 13673
refl 13598
law 13675
subst 13600 13593 13084 13674 13676
+ 1 13595
= 13596 13678
refl 13594
law 13680
subst 13679 13537 13081 13654 13681
subst 13597 13598 13287 13677 13682
= 12796 12806
spec 13669 13524 13670
spec 13684 13533 13685
subst 13592 13594 13287 13683 13686
subst 13592 13287 13087 13300 13687
refl 13589
law 13689
subst 13591 13584 13087 13688 13690
+ 1 13586
= 13587 13692
refl 13585
law 13694
subst 13693 13537 13081 13654 13695
subst 13588 13589 13264 13691 13696
= 12787 12797
spec 13669 13525 13670
spec 13698 13533 13699
subst 13583 13585 13264 13697 13700
subst 13583 13264 13090 13277 13701
refl 13580
law 13703
subst 13582 13575 13090 13702 13704
+ 1 13577
= 13578 13706
refl 13576
law 13708
subst 13707 13537 13081 13654 13709
subst 13579 13580 13241 13705 13710
= 12778 12788
spec 13669 13526 13670
spec 13712 13533 13713
subst 13574 13576 13241 13711 13714
subst 13574 13241 13093 13254 13715
refl 13571
law 13717
subst 13573 13566 13093 13716 13718
+ 1 13568
= 13569 13720
refl 13567
law 13722
subst 13721 13537 13081 13654 13723
subst 13570 13571 13218 13719 13724
= 12769 12779
spec 13669 13527 13670
spec 13726 13533 13727
subst 13565 13567 13218 13725 13728
subst 13565 13218 13096 13231 13729
refl 13562
law 13731
subst 13564 13557 13096 13730 13732
+ 1 13559
= 13560 13734
refl 13558
law 13736
subst 13735 13537 13081 13654 13737
subst 13561 13562 13195 13733 13738
= 12760 12770
spec 13669 13528 13670
spec 13740 13533 13741
subst 13556 13558 13195 13739 13742
subst 13556 13195 13099 13208 13743
refl 13553
law 13745
subst 13555 13548 13099 13744 13746
+ 1 13550
= 13551 13748
refl 13549
law 13750
subst 13749 13537 13081 13654 13751
subst 13552 13553 13172 13747 13752
= 12751 12761
spec 13669 13529 13670
spec 13754 13533 13755
subst 13547 13549 13172 13753 13756
subst 13547 13172 13102 13185 13757
refl 13544
law 13759
subst 13546 13538 13102 13758 13760
+ 1 13541
= 13542 13762
refl 13539
law 13764
subst 13763 13537 13081 13654 13765
subst 13543 13544 13113 13761 13766
= 12740 12752
spec 13669 13530 13670
spec 13768 13533 13769
subst 13536 13539 13113 13767 13770
subst 13536 13113 13105 13160 13771
* 13531 271
* 12739 284
= 13774 12740
= 284 1
= 5806 1
= 5810 1
+ 1 5557
= 5814 8
= 5809 1
= 5818 1
+ 1 55
= 5821 8
spec 56 1 715
refl 13783
law 13786
subst 13784 55 1 13785 13787
+ 1 5540
= 5818 13789
refl 5558
law 13791
subst 13790 55 1 13785 13792
subst 13782 13783 13532 13788 13793
spec 5559 1 5565
subst 13781 5558 13532 13794 13795
refl 13779
law 13797
subst 13780 5557 13532 13796 13798
+ 1 5809
= 5810 13800
refl 5579
law 13802
subst 13801 55 1 13785 13803
subst 13778 13779 13533 13799 13804
spec 5580 1 5581
subst 13777 5579 13533 13805 13806
= 284 64
refl 271
law 13809
subst 13808 243 1387 1612 13810
subst 13776 5578 13533 13807 13811
refl 13773
law 13813
subst 13775 271 13533 13812 13814
* 1 284
= 5908 13816
= 285 1
* 13533 13533
= 12948 1
+ 13525 13528
= 12951 1
+ 13524 13528
+ 262 13823
+ 257 1
= 12955 13825
+ 12732 1
+ 257 13825
= 13827 13828
+ 13665 1
+ 329 8
= 13830 13831
all 13832
spec 23 262 715
spec 13833 262 13834
spec 13829 13528 13835
refl 13824
law 13837
subst 13826 13823 13530 13836 13838
+ 12733 1
+ 257 13827
= 13840 13841
spec 13833 13524 13834
spec 13842 13528 13843
subst 13822 13824 13531 13839 13844
* 1 13533
* 13532 13533
+ 13846 13847
= 12980 1
+ 13525 13847
= 12985 13840
= 12979 1
+ 13525 13525
= 12989 1
+ 13524 13525
+ 262 13855
= 12993 13825
spec 13829 13525 13835
refl 13856
law 13859
subst 13857 13855 13527 13858 13860
spec 13842 13525 13843
subst 13854 13856 13528 13861 13862
+ 13846 13846
= 13003 1
+ 13525 13846
= 13006 13840
= 12978 1
* 1 13532
+ 262 13869
= 13011 13825
* 5 8
+ 257 59
= 13872 13873
spec 74 1 715
spec 73 1 13875
spec 13874 1 13876
refl 13870
law 13878
subst 13871 13869 13524 13877 13879
spec 13874 13532 13876
subst 13868 13870 13525 13880 13881
refl 13866
law 13883
subst 13867 13846 13525 13882 13884
+ 1 12978
= 13003 13886
refl 13864
law 13888
subst 13887 13846 13525 13882 13889
subst 13865 13866 13853 13885 13890
* 5797 1
+ 59 59
= 13892 13893
spec 80 1 715
spec 79 1 13895
spec 13894 13533 13896
subst 13852 13864 13853 13891 13897
subst 13852 13853 13528 13863 13898
refl 13850
law 13900
subst 13851 13847 13528 13899 13901
+ 1 12979
= 12980 13903
refl 13848
law 13905
subst 13904 13846 13525 13882 13906
subst 13849 13850 13821 13902 13907
* 5798 1
+ 59 13892
= 13909 13910
spec 79 13532 13895
spec 13911 13533 13912
subst 13820 13848 13821 13908 13913
subst 13820 13821 13531 13845 13914
* 13533 271
= 13049 13909
refl 13916
law 13918
subst 13917 271 13533 13812 13919
= 285 13816
refl 272
law 13922
subst 13921 271 13533 13812 13923
subst 13818 13916 13819 13920 13924
subst 13818 13819 13531 13915 13925
refl 273
law 13927
subst 13817 272 13531 13926 13928
subst 13079 13773 13534 13815 13929
subst 13079 13534 13105 13772 13930
subst 13079 13105 281 13523 13931
gen 13932
mp 283 13078 13933
intro 13934
* 18 18
* 13936 18
= 13937 1
+ 11918 1724
+ 11918 13939
+ 11918 13940
+ 11531 13941
+ 11531 13942
+ 11531 13943
+ 1889 13944
+ 330 5935
* 243 5943
+ 13946 13947
+ 13948 258
= 1 13949
= 13949 1
+ 13944 1889
+ 11967 1734
+ 11967 13953
+ 11967 13954
+ 11543 13955
+ 11543 13956
+ 11543 13957
+ 13958 1724
= 13959 1
+ 1889 13943
+ 11531 13961
+ 11543 1900
+ 1724 11555
= 13963 13964
+ 11766 1
+ 5 13966
= 11769 13967
all 13968
spec 34 11531 715
spec 13969 1889 13970
spec 13965 13943 13971
+ 13943 1889
+ 11531 13973
+ 13957 1724
+ 11543 13975
= 13976 11555
= 13975 1
+ 1889 13942
+ 11531 13979
spec 13965 13942 13971
+ 13942 1889
+ 11531 13982
+ 13956 1724
+ 11543 13984
= 13985 11555
= 13984 1
+ 1889 13941
+ 11531 13988
spec 13965 13941 13971
+ 13941 1889
+ 11531 13991
+ 13955 1724
+ 11543 13993
= 13994 11555
= 13993 1
+ 1889 13940
+ 11918 13997
+ 11967 1900
+ 1724 12000
= 13999 14000
+ 12005 1
+ 5 14002
= 12008 14003
all 14004
spec 34 11918 715
spec 14005 1889 14006
spec 14001 13940 14007
+ 13940 1889
+ 11918 14009
+ 13954 1724
+ 11967 14011
= 14012 12000
= 14011 1
+ 1889 13939
+ 11918 14015
spec 14001 13939 14007
+ 13939 1889
+ 11918 14018
+ 13953 1724
+ 11967 14020
= 14021 12000
= 14020 1
+ 1889 1724
+ 11918 14024
spec 14001 1724 14007
+ 1724 1889
+ 11918 14027
+ 1734 1724
+ 11967 14029
= 14030 12000
+ 1 1734
= 1736 14032
spec 15 1724 715
spec 14033 1889 14034
refl 14028
law 14036
subst 14031 14027 14024 14035 14037
+ 13953 1
+ 11967 1736
= 14039 14040
spec 12010 1724 12011
spec 14041 1889 14042
subst 14023 14028 14025 14038 14043
subst 14023 14025 14015 14026 14044
refl 14019
law 14046
subst 14022 14018 14015 14045 14047
+ 13954 1
+ 11967 14039
= 14049 14050
spec 12010 13939 12011
spec 14051 1889 14052
subst 14014 14019 14016 14048 14053
subst 14014 14016 13997 14017 14054
refl 14010
law 14056
subst 14013 14009 13997 14055 14057
+ 13955 1
+ 11967 14049
= 14059 14060
spec 12010 13940 12011
spec 14061 1889 14062
subst 13996 14010 13998 14058 14063
subst 13996 13998 13988 14008 14064
refl 13992
law 14066
subst 13995 13991 13988 14065 14067
+ 13956 1
+ 11543 14059
= 14069 14070
spec 11771 13941 11772
spec 14071 1889 14072
subst 13987 13992 13989 14068 14073
subst 13987 13989 13979 13990 14074
refl 13983
law 14076
subst 13986 13982 13979 14075 14077
+ 13957 1
+ 11543 14069
= 14079 14080
spec 11771 13942 11772
spec 14081 1889 14082
subst 13978 13983 13980 14078 14083
subst 13978 13980 13961 13981 14084
refl 13974
law 14086
subst 13977 13973 13961 14085 14087
+ 13958 1
+ 11543 14079
= 14089 14090
spec 11771 13943 11772
spec 14091 1889 14092
subst 13960 13974 13962 14088 14093
subst 13960 13962 13945 13972 14094
+ 13944 266
+ 13958 258
= 14097 14089
refl 14096
law 14099
subst 14098 266 1889 1917 14100
= 13949 13627
= 13948 1
+ 13941 11533
+ 13955 11749
= 14105 1
+ 11531 13940
+ 11531 14107
+ 11531 14108
+ 11918 14109
+ 11543 13954
+ 11543 14111
+ 11543 14112
+ 11967 14113
= 14114 1
+ 11918 14108
+ 11531 14116
+ 11967 14112
+ 11543 14118
= 14119 11555
= 14118 1
+ 11918 14107
+ 11531 14122
+ 11967 14111
+ 11543 14124
= 14125 11555
+ 11967 11555
+ 11543 12000
= 14127 14128
spec 14005 11531 14006
spec 14129 13940 14130
refl 14123
law 14132
subst 14126 14122 13942 14131 14133
spec 14129 14107 14130
subst 14121 14123 13943 14134 14135
refl 14117
law 14137
subst 14120 14116 13943 14136 14138
spec 14129 14108 14130
subst 14115 14117 13944 14139 14140
+ 13940 11533
+ 11918 14142
+ 13954 11749
+ 11967 14144
= 14145 12000
= 14144 1
+ 11531 13939
+ 11531 14148
+ 11531 14149
+ 11918 14150
+ 11543 13953
+ 11543 14152
+ 11543 14153
+ 11967 14154
= 14155 1
+ 11918 14149
+ 11531 14157
+ 11967 14153
+ 11543 14159
= 14160 11555
= 14159 1
+ 11918 14148
+ 11531 14163
+ 11967 14152
+ 11543 14165
= 14166 11555
spec 14129 13939 14130
refl 14164
law 14169
subst 14167 14163 14107 14168 14170
spec 14129 14148 14130
subst 14162 14164 14108 14171 14172
refl 14158
law 14174
subst 14161 14157 14108 14173 14175
spec 14129 14149 14130
subst 14156 14158 14109 14176 14177
+ 13939 11533
+ 11918 14179
+ 13953 11749
+ 11967 14181
= 14182 12000
= 14181 1
+ 11531 1724
+ 11531 14185
+ 11531 14186
+ 11918 14187
+ 11543 1734
+ 11543 14189
+ 11543 14190
+ 11967 14191
= 14192 1
+ 11918 14186
+ 11531 14194
+ 11967 14190
+ 11543 14196
= 14197 11555
= 14196 1
+ 11918 14185
+ 11531 14200
+ 11967 14189
+ 11543 14202
= 14203 11555
spec 14129 1724 14130
refl 14201
law 14206
subst 14204 14200 14148 14205 14207
spec 14129 14185 14130
subst 14199 14201 14149 14208 14209
refl 14195
law 14211
subst 14198 14194 14149 14210 14212
spec 14129 14186 14130
subst 14193 14195 14150 14213 14214
+ 1724 11533
+ 11918 14216
+ 1734 11749
+ 11967 14218
= 14219 12000
= 14218 1
+ 1724 11532
+ 11531 14222
+ 1734 11748
+ 11543 14224
= 14225 11555
= 14224 1
+ 1724 11531
+ 11531 14228
+ 1734 11543
+ 11543 14230
= 14231 11555
spec 14033 11531 14034
refl 14229
law 14234
subst 14232 14228 14185 14233 14235
+ 1734 11555
+ 11543 1736
= 14237 14238
+ 5668 8
+ 5 5670
= 14240 14241
all 14242
spec 34 1724 715
spec 14243 11531 14244
spec 14239 11531 14245
subst 14227 14229 14186 14236 14246
refl 14223
law 14248
subst 14226 14222 14186 14247 14249
spec 14239 11532 14245
subst 14221 14223 14187 14250 14251
refl 14217
law 14253
subst 14220 14216 14187 14252 14254
spec 14041 11533 14042
subst 14184 14217 14188 14255 14256
subst 14184 14188 14150 14215 14257
refl 14180
law 14259
subst 14183 14179 14150 14258 14260
spec 14051 11533 14052
subst 14147 14180 14151 14261 14262
subst 14147 14151 14109 14178 14263
refl 14143
law 14265
subst 14146 14142 14109 14264 14266
spec 14061 11533 14062
subst 14106 14143 14110 14267 14268
subst 14106 14110 13944 14141 14269
+ 13941 264
+ 13955 13947
= 14272 14059
= 13947 1
* 1387 263
* 1387 5943
= 14276 5578
refl 14275
law 14278
subst 14277 263 11531 11735 14279
= 13947 11739
refl 264
law 14282
subst 14281 243 1387 1612 14283
subst 14274 14275 11594 14280 14284
subst 14274 11594 11533 11640 14285
refl 14271
law 14287
subst 14273 264 11533 14286 14288
+ 1 13947
= 13948 14290
= 13946 1
+ 1724 11939
+ 1734 11969
= 14294 1
+ 1724 11938
+ 11918 14296
+ 1734 11968
+ 11967 14298
= 14299 12000
= 14298 1
+ 1724 11918
+ 11918 14302
+ 1734 11967
+ 11967 14304
= 14305 12000
spec 14033 11918 14034
refl 14303
law 14308
subst 14306 14302 13939 14307 14309
+ 1734 12000
= 14311 14040
spec 14243 11918 14244
spec 14312 11918 14313
subst 14301 14303 13940 14310 14314
refl 14297
law 14316
subst 14300 14296 13940 14315 14317
spec 14312 11938 14313
subst 14295 14297 13941 14318 14319
+ 1724 260
+ 1734 5935
= 14322 1736
refl 14321
law 14324
subst 14323 260 11939 12399 14325
+ 1 5935
= 13946 14327
refl 261
law 14329
subst 14328 258 1724 1759 14330
subst 14292 14321 14293 14326 14331
subst 14292 14293 13941 14320 14332
refl 265
law 14334
subst 14291 261 13941 14333 14335
subst 14103 14271 14104 14289 14336
subst 14103 14104 13944 14270 14337
refl 267
law 14339
subst 14102 265 13944 14338 14340
subst 13951 14096 13952 14101 14341
subst 13951 13952 13945 14095 14342
subst 13950 267 13945 14343 14340
+ 64 257
+ 64 14345
+ 262 14346
* 14347 13
+ 840 329
+ 840 14349
+ 257 14350
* 14351 2476
= 14352 1
+ 1889 11531
+ 14354 13943
+ 1724 11543
+ 14356 1
= 14357 13964
spec 13148 11531 13149
spec 14358 13943 14359
* 262 13
* 14346 13
+ 14361 14362
* 257 2476
* 14350 2476
+ 14364 14365
= 14366 1
+ 14354 14362
+ 14356 14365
= 14369 14357
= 14365 1
+ 11531 11918
+ 14372 14107
+ 11543 11967
+ 14374 14111
= 14375 1
+ 14374 1
= 14377 14128
spec 11771 11918 11772
spec 14378 14107 14379
subst 14376 14123 13943 14134 14380
* 64 13
* 14345 13
+ 14382 14383
* 840 2476
* 14349 2476
+ 14385 14386
= 14387 1
+ 14372 14383
+ 14374 14386
= 14390 14377
= 14386 1
+ 14372 13939
spec 14378 13939 14379
* 257 13
+ 14382 14395
* 329 2476
+ 14385 14397
= 14398 1
+ 14372 14395
+ 14374 14397
= 14401 14377
= 14397 1
+ 259 258
+ 5934 330
= 14405 1
+ 11918 258
+ 11967 330
= 14408 12000
refl 14407
law 14410
subst 14409 258 1724 1759 14411
+ 1 330
= 14405 14413
refl 14404
law 14415
subst 14414 259 11918 12389 14416
subst 14406 14407 13939 14412 14417
* 582 8
* 582 5
+ 14420 5656
= 14419 14421
all 14422
spec 74 257 715
spec 14423 1 14424
spec 13638 5 14425
subst 14403 14404 13939 14418 14426
refl 14400
law 14428
subst 14402 14395 13939 14427 14429
+ 1 14397
= 14398 14431
= 14385 1
+ 11717 12369
* 840 5
* 840 17
+ 14435 14436
= 14437 1
+ 11531 12369
+ 11543 14436
= 14440 11555
refl 14439
law 14442
subst 14441 12369 11918 12370 14443
+ 1 14436
= 14437 14445
= 14435 1
subst 14447 11711 11531 11716 11722
refl 14434
law 14449
subst 14446 11717 11531 14448 14450
subst 14438 14439 14372 14444 14451
* 840 8
+ 14435 11718
= 14453 14454
* 419 8
* 419 5
+ 14457 4573
= 14456 14458
all 14459
spec 74 64 715
spec 14460 1 14461
spec 14455 5 14462
subst 14433 14434 14372 14452 14463
refl 14396
law 14465
subst 14432 14382 14372 14464 14466
subst 14399 14400 14393 14430 14467
* 14349 1
+ 11718 1750
= 14469 14470
* 3306 1
+ 4573 59
= 14472 14473
all 14474
spec 80 64 715
spec 14475 257 14476
spec 14471 13 14477
subst 14392 14396 14393 14468 14478
subst 14392 14393 14107 14394 14479
refl 14389
law 14481
subst 14391 14383 14107 14480 14482
+ 1 14386
= 14387 14484
refl 14384
law 14486
subst 14485 14382 14372 14464 14487
subst 14388 14389 14373 14483 14488
* 14350 1
+ 11718 14469
= 14490 14491
spec 14475 14345 14476
spec 14492 13 14493
subst 14371 14384 14373 14489 14494
subst 14371 14373 13943 14381 14495
refl 14368
law 14497
subst 14370 14362 13943 14496 14498
+ 1 14365
= 14366 14500
= 14364 1
* 262 5
+ 266 14503
* 257 17
+ 258 14505
= 14506 1
+ 1889 14503
+ 1724 14505
= 14509 1900
spec 1914 5 1916
refl 14508
law 14512
subst 14510 14503 11531 14511 14513
+ 1 14505
= 14506 14515
refl 14504
law 14517
subst 14516 266 1889 1917 14518
subst 14507 14508 14354 14514 14519
spec 13635 5 13641
subst 14502 14504 14354 14520 14521
refl 14363
law 14523
subst 14501 14361 14354 14522 14524
subst 14367 14368 14355 14499 14525
* 14351 1
+ 259 14490
= 14527 14528
spec 13669 14346 13670
spec 14529 13 14530
subst 14353 14363 14355 14526 14531
subst 14353 14355 13945 14360 14532
* 14347 8
* 14351 18
= 14535 14527
= 25 42
spec 15 5 715
spec 14537 1 14538
refl 14534
law 14540
subst 14536 8 13 14539 14541
* 1 18
= 13937 14543
= 13936 1
* 13 13
* 2476 2476
= 14547 1
+ 262 64
+ 14549 14345
+ 257 840
+ 14551 1
+ 257 3264
= 14552 14553
spec 13833 64 13834
spec 14554 14345 14555
* 1 13
* 5 13
+ 14557 14558
* 5 2476
* 17 2476
+ 14560 14561
= 14562 1
+ 14549 14558
+ 14551 14561
= 14565 14552
= 14561 1
+ 59 257
+ 69 329
+ 1 329
= 14569 14570
refl 14568
law 14572
subst 14571 59 64 3413 14573
spec 72 5 3422
subst 14567 14568 14345 14574 14575
refl 14564
law 14577
subst 14566 14558 14345 14576 14578
+ 1 14561
= 14562 14580
spec 13874 5 13876
refl 14559
law 14583
subst 14581 14557 14549 14582 14584
subst 14563 14564 14550 14579 14585
* 2476 1
+ 59 70
= 14587 14588
spec 79 5 13895
spec 14589 13 14590
subst 14548 14559 14550 14586 14591
subst 14548 14550 14347 14556 14592
* 13 8
* 2476 18
= 14595 14587
refl 14594
law 14597
subst 14596 8 13 14539 14598
= 13936 14543
refl 255
law 14601
subst 14600 8 13 14539 14602
subst 14545 14594 14546 14599 14603
subst 14545 14546 14347 14593 14604
refl 256
law 14606
subst 14544 255 14347 14605 14607
subst 13938 14534 14348 14542 14608
subst 13938 14348 13945 14533 14609
subst 13938 13945 267 14344 14610
gen 14611
gen 14612
mp 270 13935 14613
intro 14614
+ 242 1
= 14616 5
imp 14617 89
all 14618
imp 14619 89
= 8 242
imp 14621 89
all 14622
imp 14623 89
spec 188 1 715
spec 187 242 14625
spec 240 1 715
spec 239 242 14627
mp 247 14628 715
mp 14624 14626 14629
imp 2635 89
imp 14631 14620
imp 194 14632
spec 180 51 715
spec 14633 1 14634
mp 194 14635 2586
refl 51
law 14637
subst 248 51 1 715 14638
mp 248 715 14639
intro 14640
mp 14631 14636 14641
mp 14620 14630 14642
intro 14643
intro 14644
intro 14645
gen 14646
mp 254 14615 14647
intro 14648
+ 17 51
+ 14650 1
+ 5 51
= 14651 14652
imp 14653 89
all 14654
imp 14655 89
= 1224 18
imp 14657 89
all 14658
imp 14659 89
= 118 17
imp 14661 89
all 14662
imp 14663 89
imp 14660 14664
all 14665
spec 144 5 715
spec 14666 1 14667
spec 142 51 14668
= 147 14652
imp 14670 89
all 14671
imp 14672 89
= 14651 146
imp 14674 89
all 14675
imp 14676 89
+ 102 51
+ 14678 1
= 14679 202
imp 14680 89
all 14681
imp 14682 89
+ 202 1
= 14684 5
imp 14685 89
all 14686
imp 14687 89
= 14679 5
imp 14689 89
all 14690
imp 14691 89
imp 14688 14692
imp 14683 14693
+ 117 51
+ 14695 1
= 14696 17
imp 14697 89
all 14698
imp 14699 89
= 14696 5
imp 14701 89
all 14702
imp 14703 89
imp 98 14704
imp 14700 14705
all 14706
spec 115 14652 715
spec 14707 6 14708
spec 14694 1796 14709
= 14652 6
= 14650 1
imp 14712 14692
spec 100 14652 715
spec 14713 6 14714
= 1 146
= 146 1
spec 14537 51 14538
= 1 14650
s 1827
+ 17 0
s 14721
= 14722 171
refl 14720
law 14724
subst 14723 1827 5 1829 14725
addS 5 0
law 14727
subst 14712 14720 6 14726 14728
refl 14652
law 14730
subst 14719 14652 6 14729 14731
subst 14717 14652 1431 14718 14732
refl 6
law 14734
subst 14716 6 1431 14733 14735
subst 14712 1431 6 14736 14718
mp 14711 14715 14737
mp 14677 14710 14738
= 7 14652
imp 14740 89
all 14741
imp 14742 89
= 14684 146
imp 14744 89
all 14745
imp 14746 89
imp 164 14688
imp 14747 14748
s 117
+ 14750 1
= 14751 17
imp 14752 89
all 14753
imp 14754 89
= 14751 5
imp 14756 89
all 14757
imp 14758 89
imp 98 14759
imp 14755 14760
all 14761
spec 115 6 715
spec 14762 171 14763
spec 14749 1796 14764
mp 151 14765 715
= 171 1796
= 6 1
imp 14768 164
spec 100 171 715
spec 14769 1796 14770
= 1 14652
spec 15 1 715
spec 14 51 14773
refl 1796
law 14775
subst 14772 1796 190 14774 14776
= 14652 1
s 2529
= 14720 171
refl 14779
law 14781
subst 14780 2529 1 2531 14782
addS 1 0
law 14784
subst 14778 14779 171 14783 14785
subst 14772 1796 171 14786 14776
subst 14768 1796 190 14774 14787
subst 14768 190 1796 14777 14788
mp 14767 14771 14789
mp 14743 14766 14790
mp 14673 14739 14791
mp 14656 14669 14792
intro 14793
gen 14794
gen 14795
mp 241 14649 14796
intro 14797
spec 195 1 715
mp 194 14799 715
= 7 117
imp 14801 89
all 14802
imp 14803 89
+ 125 1
= 14805 117
imp 14806 89
imp 14804 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
= 225 353
imp 14816 89
imp 224 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
subst 1861 5 171 715 1863
= 7 146
imp 14827 89
all 14828
imp 14829 89
* 146 1
+ 14831 5
= 14832 117
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 14830 14837
imp 14838 89
imp 14839 89
all 14840
spec 219 1 715
spec 218 17 14842
= 7 14750
imp 14844 89
all 14845
imp 14846 89
* 202 5
+ 14848 1
= 14849 353
imp 14850 89
imp 14847 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
s 353
= 7 14860
imp 14861 89
all 14862
imp 14863 89
* 14750 5
+ 14865 1
= 14866 433
imp 14867 89
imp 14864 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
spec 14874 1 715
= 147 202
imp 14878 89
all 14879
imp 14880 89
imp 14881 14834
imp 14882 89
spec 14854 5 715
mp 14881 715 715
mp 14833 14885 715
intro 14886
mp 14883 14884 14887
intro 14888
mp 14856 14877 14889
intro 14890
mp 14876 715 14891
intro 14892
gen 14893
mp 14835 715 14894
intro 14895
dne 14896
intro 14897
mp 14836 715 715
intro 14899
intro 14900
mp 14838 715 14901
intro 14902
dne 14903
mp 14836 14898 14904
intro 14905
mp 14830 715 715
intro 14907
intro 14908
mp 14838 715 14909
intro 14910
dne 14911
mp 14830 14906 14912
intro 14913
mp 14839 14914 715
mp 14859 715 14915
intro 14916
gen 14917
mp 14841 14843 14918
intro 14919
dne 14920
subst 14825 171 5 14826 14921
mp 14815 715 14922
intro 14923
gen 14924
mp 174 14800 14925
intro 14926
dne 14927
intro 14928
gen 14929
gen 14930
mp 238 14798 14931
intro 14932
= 208 146
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 206 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 218 14943
all 14944
= 14832 0
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14830 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
ind 218
+ 58 0
= 14957 0
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 200 14962
imp 14963 89
spec 14953 0 715
spec 200 1 715
mp 200 715 14966
* 171 0
+ 14968 0
= 14969 0
spec 14959 0 715
* 6 0
+ 14972 0
= 14973 1
mul0 171
law 14975
add0 14968
law 14977
subst 14974 14968 0 14976 14978
mp 14970 14971 14979
intro 14980
mp 14961 14967 14981
intro 14982
mp 14964 14965 14983
intro 14984
mp 14955 14956 14985
* 14750 1
+ 14987 5
= 14988 202
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14847 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
mp 212 715 715
intro 14999
intro 15000
mp 214 715 15001
intro 15002
dne 15003
* 14860 1
+ 15005 5
= 15006 14750
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 14864 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
= 6 202
imp 15017 89
s 146
+ 15019 1
= 15020 14750
imp 15021 89
all 15022
imp 15023 89
+ 14987 146
= 15025 202
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15024 15030
imp 15031 89
spec 15014 6 715
= 147 14750
imp 15034 89
all 15035
imp 15036 89
imp 14717 89
s 202
+ 15039 1
= 15040 5
imp 15041 89
all 15042
imp 15043 89
imp 15038 15044
imp 14688 15045
spec 180 6 715
spec 15046 202 15047
mp 15037 15048 715
mp 15018 15049 715
mp 15024 715 15050
+ 207 6
= 15052 146
spec 15027 1 715
+ 14865 146
= 15055 1
s 208
+ 14865 17
s 15058
= 15059 171
refl 15057
law 15061
subst 15060 208 17 715 15062
addS 207 5
law 15064
subst 15056 15057 146 15063 15065
mp 15053 15054 15066
intro 15067
mp 15029 15051 15068
intro 15069
mp 15032 15033 15070
intro 15071
mp 15016 715 15072
intro 15073
= 190 14750
imp 15075 89
all 15076
imp 15077 89
+ 14987 0
= 15079 202
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15078 15084
imp 15085 89
spec 15014 0 715
spec 200 102 715
mp 15078 715 15088
* 202 171
+ 15090 0
= 15091 146
spec 15081 171 715
* 14750 6
+ 15094 0
= 15095 1
+ 207 202
+ 14865 14750
= 15098 1
+ 64 1
+ 64 146
= 15100 15101
= 1 14750
subst 14716 6 202 715 14735
refl 202
law 15105
subst 15103 202 6 15104 15106
+ 58 6
refl 15108
law 15109
subst 15102 6 202 15107 15110
subst 15099 15052 146 15066 15111
mulS 202 1
law 15113
add0 15090
law 15115
subst 15096 15090 15097 15114 15116
subst 15096 15097 146 15112 15117
mp 15092 15093 15118
intro 15119
mp 15083 15089 15120
intro 15121
mp 15086 15087 15122
intro 15123
mp 15016 715 15124
intro 15125
mp 15018 15074 15126
intro 15127
dne 15128
mp 15016 715 15129
intro 15130
gen 15131
mp 211 15004 15132
intro 15133
dne 15134
intro 15135
mp 206 715 715
intro 15137
intro 15138
mp 214 715 15139
intro 15140
dne 15141
mp 206 15136 15142
mp 14998 715 15143
intro 15144
gen 15145
mp 217 715 15146
intro 15147
dne 15148
intro 15149
gen 15150
mp 14945 14986 15151
gen 15152
mp 220 14933 15153
intro 15154
imp 92 200
spec 153 0 715
spec 15156 1 15157
mp 92 15158 2581
gen 15159
mp 201 15155 15160
intro 15161
spec 176 1 715
spec 2548 1 2549
mp 194 15164 715
mp 2546 15165 1360
intro 15166
mp 170 15163 15167
intro 15168
gen 15169
mp 196 15162 15170
intro 15171
= 147 17
imp 15173 89
all 15174
imp 15175 89
spec 159 5 715
= 14684 17
imp 15178 89
all 15179
imp 15180 89
imp 98 14688
imp 15181 15182
spec 14762 1 14763
spec 15183 5 15184
= 17 1
imp 15186 89
imp 15187 14688
imp 111 15188
spec 180 5 715
spec 15189 1 15190
mp 98 15191 715
mp 165 15192 715
mp 164 15185 15193
mp 185 15194 715
mp 15176 15177 15195
intro 15196
dne 15197
intro 15198
intro 15199
gen 15200
gen 15201
mp 189 15172 15202
intro 15203
mp 170 15163 715
= 14751 102
imp 15206 89
all 15207
imp 15208 89
spec 15207 1 715
+ 14750 5
= 15211 1
= 1 387
refl 136
law 15214
subst 15213 136 17 715 15215
subst 5643 17 136 15216 5649
= 15211 118
+ 51 3444
+ 102 171
+ 117 6
= 1 15221
= 15221 1
+ 102 190
+ 117 1431
= 15225 1
+ 51 103
+ 51 876
= 15228 190
refl 15227
law 15230
subst 15229 103 3444 8102 15231
+ 117 190
+ 51 118
= 15233 15234
spec 6341 51 6342
spec 15235 1 15236
subst 15226 15227 15219 15232 15237
= 15221 118
refl 15220
law 15240
subst 15239 171 190 14788 15241
subst 15223 15224 15219 15238 15242
subst 15222 15220 15219 15243 15241
+ 51 102
+ 15245 1
+ 51 117
+ 15247 5
= 15248 1
+ 15247 1
= 15250 15234
spec 1435 102 1436
spec 15251 1 15252
subst 15249 15227 15219 15232 15253
= 15211 13
= 14750 1
spec 1194 51 1195
= 1 14695
= 14695 1
+ 102 0
s 15260
+ 117 0
s 15262
= 15263 171
add0 102
law 15265
refl 15261
law 15267
subst 15264 15260 102 15266 15268
addS 102 0
law 15270
subst 15259 15261 202 15269 15271
refl 14678
law 15273
subst 15258 14678 202 15272 15274
subst 15256 14678 15245 15257 15275
refl 14684
law 15277
subst 15255 202 15245 15276 15278
subst 15212 15246 15219 15254 15279
subst 15212 15219 15220 15244 15280
subst 15218 171 5 14826 15281
subst 15212 136 17 15217 15282
mp 15178 15210 15283
intro 15284
mp 15209 715 15285
intro 15286
gen 15287
mp 174 15205 15288
intro 15289
dne 15290
mp 15181 715 15291
intro 15292
= 102 1
= 102 103
= 1 15260
add0 17
law 15297
refl 14721
law 15299
subst 15296 14721 17 15298 15300
subst 15295 0 1 1360 15301
subst 15294 25 5 715 15302
mp 37 715 15303
intro 15304
dne 15305
mp 15181 715 15306
intro 15307
mp 170 15293 15308
intro 15309
dne 15310
mp 15181 715 15311
intro 15312
gen 15313
mp 97 715 15314
intro 15315
dne 15316
intro 15317
intro 15318
gen 15319
gen 15320
mp 181 15204 15321
intro 15322
= 171 0
imp 15324 89
= 6 171
imp 15326 89
all 15327
imp 15328 89
imp 15325 15329
imp 176 15330
all 15331
= 0 0
imp 15333 89
= 0 171
imp 15335 89
all 15336
imp 15337 89
imp 15334 15338
ind 176
mp 15333 715 2090
intro 15341
dne 15342
intro 15343
mp 15339 15340 15344
= 171 171
spec 15327 1 715
refl 171
law 15348
mp 15346 15347 15349
intro 15350
intro 15351
intro 15352
gen 15353
mp 15332 15345 15354
mp 177 15323 15355
intro 15356
mp 164 15185 715
spec 100 1 715
spec 99 5 15359
subst 1861 5 1 715 1863
mp 1357 15360 15361
mp 185 15358 15362
mp 15176 15177 15363
intro 15364
intro 15365
gen 15366
gen 15367
mp 168 15357 15368
intro 15369
nz 1
law 15371
+ 5 171
= 15373 1827
+ 1 6
= 15375 2529
= 6 0
imp 15376 15377
+ 1 146
= 15379 13
= 146 5
imp 15380 15381
all 15382
spec 46 171 715
spec 15383 0 15384
spec 15378 5 15385
+ 17 6
= 15387 1
+ 146 5
= 15389 1
= 1 14721
refl 1827
law 15392
subst 15391 1827 5 1829 15393
subst 15390 5 1827 15394 715
+ 51 13
= 1 15389
+ 2446 5
= 15398 1
+ 51 18
= 15400 190
refl 1433
law 15402
subst 15401 8 13 14539 15403
+ 2446 1
+ 51 25
= 15405 15406
spec 1435 5 1436
spec 15407 1 15408
subst 15399 1433 15396 15404 15409
= 15389 13
refl 7
law 15412
subst 15411 6 1431 14733 15413
subst 15390 1432 15396 15410 15414
subst 15397 7 15396 15415 15413
+ 5 190
+ 17 1431
= 15418 1
+ 17 190
= 15420 15406
spec 7869 51 7870
spec 15421 1 15422
subst 15419 1433 15396 15404 15423
= 15387 25
refl 15373
law 15426
subst 15425 171 190 14788 15427
subst 15388 15417 15396 15424 15428
subst 15388 15396 7 15416 15429
subst 15388 7 1827 15395 15430
mp 15374 15386 15431
mp 15324 15372 15432
mp 89 715 15433
intro 15434
gen 15435
mp 157 715 15436
intro 15437
dne 15438
intro 15439
gen 15440
mp 160 15370 15441
intro 15442
spec 14745 1 715
+ 202 5
= 15445 171
= 1 136
refl 25
law 15448
subst 15447 25 5 715 15449
subst 1861 5 25 15450 1863
= 15445 1
+ 51 42
s 25
s 136
= 1 15455
= 15455 1
+ 42 51
+ 3329 51
= 15459 1
+ 1 2446
= 15417 1433
spec 34 1 715
spec 33 51 15463
spec 15462 17 15464
+ 1 14650
+ 5 14678
= 15467 8
spec 3445 51 3446
refl 15466
law 15470
subst 15468 14650 2446 15469 15471
+ 3329 1
= 15473 7867
spec 23 1 715
spec 22 17 15475
spec 15474 51 15476
subst 15460 15466 15461 15472 15477
subst 15460 15461 15453 15465 15478
s 42
= 1 15459
+ 42 0
s 15482
+ 3329 0
s 15484
= 15485 171
add0 42
law 15487
refl 15483
law 15489
subst 15486 15482 42 15488 15490
addS 42 0
law 15492
subst 15460 15483 15480 15491 15493
refl 15458
law 15495
subst 15481 15458 15480 15494 15496
= 15455 171
refl 15454
law 15499
subst 15498 25 42 3447 15500
subst 15457 15480 15458 15497 15501
subst 15457 15458 15453 15479 15502
subst 15456 15454 15453 15503 15500
+ 15245 5
= 15505 1
+ 51 136
= 15507 190
refl 15406
law 15509
subst 15508 25 42 3447 15510
= 15246 15227
spec 1435 17 1436
spec 15512 1 15513
subst 15506 15406 15453 15511 15514
= 15445 13
= 202 1
= 1 14678
= 14678 1
= 15261 171
refl 14722
law 15521
subst 15520 14721 17 15298 15522
addS 17 0
law 15524
subst 15519 14722 146 15523 15525
refl 14650
law 15527
subst 15518 14650 146 15526 15528
subst 15517 14650 2446 15469 15529
refl 147
law 15531
subst 15516 146 2446 15530 15532
subst 15452 15405 15453 15515 15533
subst 15452 15453 15454 15504 15534
subst 15446 25 5 15451 15535
mp 148 15444 15536
intro 15537
mp 14747 715 15538
intro 15539
gen 15540
mp 97 715 15541
intro 15542
dne 15543
intro 15544
gen 15545
gen 15546
mp 154 15443 15547
intro 15548
spec 120 1 715
+ 103 5
= 15551 18
= 1224 103
= 876 102
imp 15553 15554
+ 2728 1
= 15556 8
= 2728 5
imp 15557 15558
all 15559
spec 40 103 715
spec 15560 17 15561
spec 15555 5 15562
+ 876 17
= 15564 1
+ 1 3329
+ 387 5
= 1 15567
= 15567 1
+ 495 5
= 15570 1
+ 5 3444
spec 32 102 7871
+ 17 876
= 15574 25
refl 7867
law 15576
subst 15575 103 3444 8102 15577
+ 495 1
= 15579 6384
spec 6438 102 6439
spec 15580 1 15581
subst 15571 7867 15572 15578 15582
subst 15571 15572 15566 15573 15583
= 15567 13
refl 137
law 15586
subst 15585 136 3329 5370 15587
subst 15569 15473 15566 15584 15588
subst 15568 137 15566 15589 15587
+ 3444 5
+ 3327 17
= 15592 1
+ 1 136
+ 5 387
= 15595 8
refl 15594
law 15597
subst 15596 136 3329 5370 15598
+ 3327 1
= 15600 1184
spec 22 102 15475
spec 15601 5 15602
subst 15593 15594 15566 15599 15603
= 15564 42
refl 15551
law 15606
subst 15605 103 3444 8102 15607
subst 15565 15591 15566 15604 15608
subst 15565 15566 137 15590 15609
subst 15565 137 18 715 15610
mp 15552 15563 15611
mp 104 15550 15612
intro 15613
mp 122 715 15614
intro 15615
gen 15616
mp 140 715 15617
intro 15618
dne 15619
intro 15620
gen 15621
gen 15622
gen 15623
mp 145 15549 15624
intro 15625
+ 454 1
= 15627 123
imp 15628 89
all 15629
imp 15630 89
+ 549 1
= 15632 454
imp 15633 89
all 15634
imp 15635 89
+ 4451 473
+ 454 15637
= 15638 123
spec 15634 15637 715
+ 549 3514
= 15641 3603
= 1 353
= 1 4030
refl 8109
law 15645
subst 15644 8109 117 715 15646
refl 117
law 15648
subst 15643 117 8109 15647 15649
* 4030 5
+ 417 15651
+ 549 15652
* 4030 1
= 15653 15654
= 1 876
refl 103
law 15657
subst 15656 103 17 715 15658
subst 5643 17 103 15659 5649
= 15653 1
+ 4451 3254
+ 1171 15662
+ 64 15663
* 8109 103
* 4030 876
= 1 15666
= 15666 1
+ 5 353
* 15669 3444
+ 17 433
* 15671 3327
= 15672 1
+ 64 4451
+ 1171 3254
+ 15674 15675
+ 1178 3505
+ 3250 15677
= 15678 1
+ 4451 15675
+ 64 15680
+ 417 15677
+ 840 15682
= 15683 3264
+ 417 1179
+ 417 1
+ 1178 15686
= 15685 15687
+ 3254 8
+ 5 3274
= 15689 15690
all 15691
spec 34 4451 715
spec 15692 1171 15693
spec 15688 3254 15694
refl 15681
law 15696
subst 15684 15680 15663 15695 15697
+ 3250 1
+ 840 15686
= 15699 15700
spec 3310 4451 3311
spec 15701 15675 15702
subst 15679 15681 15664 15698 15703
* 5 3444
* 353 3444
+ 15705 15706
* 17 3327
* 433 3327
+ 15708 15709
= 15710 1
+ 15674 15706
+ 3250 15709
= 15713 15699
= 15709 1
+ 356 454
+ 434 549
= 15717 1
+ 1171 454
+ 1178 549
= 15720 1179
spec 1199 102 1200
refl 15719
law 15723
subst 15721 454 3254 15722 15724
+ 1 549
= 15717 15726
refl 15716
law 15728
subst 15727 356 1171 1201 15729
subst 15718 15719 15675 15725 15730
* 528 8
+ 1125 1127
= 15732 15733
all 15734
spec 74 353 715
spec 15735 1 15736
spec 3395 102 15737
subst 15715 15716 15675 15731 15738
refl 15712
law 15740
subst 15714 15706 15675 15739 15741
+ 1 15709
= 15710 15743
= 15708 1
+ 59 4451
+ 69 417
+ 1 417
= 15747 15748
refl 15746
law 15750
subst 15749 59 64 3413 15751
spec 72 102 3422
subst 15745 15746 15674 15752 15753
refl 15707
law 15755
subst 15744 15705 15674 15754 15756
subst 15711 15712 15676 15742 15757
* 15671 1
+ 70 436
= 15759 15760
spec 3435 353 3436
spec 15761 3444 15762
subst 15673 15707 15676 15758 15763
subst 15673 15676 15664 15704 15764
* 15669 103
* 15671 876
= 15767 15759
refl 15766
law 15769
subst 15768 103 3444 8102 15770
* 1 876
= 15666 15772
spec 5151 5 5152
refl 15665
law 15775
subst 15773 8109 15669 15774 15776
subst 15668 15766 15670 15771 15777
subst 15668 15670 15664 15765 15778
subst 15667 15665 15664 15779 15776
+ 1171 4451
+ 64 15781
+ 3254 15782
+ 1178 417
+ 840 15784
+ 3505 15785
= 15786 1
+ 3254 15781
+ 64 15788
+ 3505 15784
+ 840 15790
= 15791 3264
= 15790 1
+ 3254 4451
+ 1171 15794
+ 3505 417
+ 1178 15796
= 15797 1179
+ 1 3505
= 3507 15799
spec 15 3254 715
spec 15800 4451 15801
refl 15795
law 15803
subst 15798 15794 15662 15802 15804
+ 3505 1179
+ 1178 3507
= 15806 15807
* 353 528
+ 15809 8
+ 15809 1
+ 5 15811
= 15810 15812
all 15813
spec 34 3254 715
spec 15814 1171 15815
spec 15808 4451 15816
subst 15793 15795 15663 15805 15817
refl 15789
law 15819
subst 15792 15788 15663 15818 15820
+ 3505 3264
+ 840 3507
= 15822 15823
spec 15814 64 15815
spec 15824 15781 15825
subst 15787 15789 15664 15821 15826
* 8109 1
+ 4451 15828
+ 3254 15829
+ 3505 15652
= 15831 3507
= 15652 1
+ 64 1171
+ 4451 15834
+ 840 1178
+ 417 15836
= 15837 1
+ 4451 1171
+ 64 15839
+ 417 1178
+ 840 15841
= 15842 3264
= 15686 15748
spec 15 4451 715
spec 15844 1171 15845
refl 15840
law 15847
subst 15843 15839 15781 15846 15848
+ 417 3264
= 15850 15700
spec 15692 64 15693
spec 15851 1171 15852
subst 15838 15840 15782 15849 15853
= 15652 15686
= 15651 1
* 15669 1
* 15671 5
= 15858 1
+ 59 356
+ 69 434
= 15861 1
+ 64 356
+ 840 434
= 15864 3264
refl 15863
law 15866
subst 15865 356 1171 1201 15867
= 15861 4841
refl 15860
law 15870
subst 15869 59 64 3413 15871
subst 15862 15863 15834 15868 15872
spec 15761 1 15762
subst 15859 15860 15834 15873 15874
= 15651 64
refl 15828
law 15877
subst 15876 8109 15669 15774 15878
subst 15856 15857 15834 15875 15879
refl 15829
law 15881
subst 15855 15828 15834 15880 15882
subst 15833 15835 15782 15854 15883
refl 15830
law 15885
subst 15832 15829 15782 15884 15886
+ 1 15652
= 15653 15888
+ 454 15829
refl 15890
law 15891
subst 15889 454 3254 15722 15892
subst 15661 15830 15783 15887 15893
subst 15661 15783 15664 15827 15894
subst 15661 15664 15665 15780 15895
subst 15655 103 17 15660 15896
subst 15642 8109 117 15650 15897
mp 15639 15640 15898
intro 15899
mp 15636 715 15900
intro 15901
gen 15902
mp 106 715 15903
intro 15904
dne 15905
mp 15631 715 15906
intro 15907
gen 15908
mp 121 715 15909
intro 15910
dne 15911
intro 15912
intro 15913
gen 15914
gen 15915
gen 15916
gen 15917
mp 135 15626 15918
intro 15919
= 1259 102
imp 15921 89
all 15922
imp 15923 89
= 1183 17
spec 15922 8 715
+ 353 18
= 15927 1
= 15927 13
= 1 117
= 1 2728
refl 876
law 15932
subst 15931 876 102 715 15933
refl 102
law 15935
subst 15930 102 876 15934 15936
+ 1 3327
+ 2728 5
= 1 15939
= 15939 1
+ 1000 5
= 15942 1
+ 5 1193
spec 32 117 7871
+ 17 8109
= 15946 25
spec 1261 1 1262
refl 1184
law 15949
subst 15947 118 1193 15948 15950
+ 1000 1
+ 17 1259
= 15952 15953
spec 6438 117 6439
spec 15954 1 15955
subst 15943 1184 15944 15951 15956
subst 15943 15944 15938 15945 15957
= 15939 13
refl 1224
law 15960
subst 15959 876 3327 3453 15961
subst 15941 15600 15938 15958 15962
subst 15940 1224 15938 15963 15961
+ 117 13
+ 353 2476
= 15966 1
+ 1 876
+ 5 2728
= 15969 8
refl 15968
law 15971
subst 15970 876 3327 3453 15972
spec 5040 1 5041
spec 6340 5 15974
subst 15967 15968 15938 15973 15975
= 15927 1259
refl 1183
law 15978
subst 15977 8 13 14539 15979
subst 15928 15965 15938 15976 15980
subst 15928 15938 1224 15964 15981
subst 15929 876 102 15937 15982
subst 15928 103 17 15660 15983
mp 15925 15926 15984
intro 15985
mp 15924 715 15986
intro 15987
gen 15988
mp 106 715 15989
intro 15990
dne 15991
mp 14664 715 15992
intro 15993
gen 15994
mp 106 715 15995
intro 15996
dne 15997
intro 15998
intro 15999
gen 16000
gen 16001
gen 16002
mp 116 15920 16003
intro 16004
= 1827 1
spec 96 0 715
= 14721 1
subst 16008 5 1 715 1829
mp 16006 16007 16009
intro 16010
intro 16011
gen 16012
gen 16013
mp 101 16005 16014
intro 16015
spec 90 1 715
mp 3 16017 2475
intro 16018
gen 16019
mp 93 16016 16020
intro 16021
* 69 171
* 5 171
* 17 16024
= 16023 16025
imp 84 16026
all 16027
* 59 0
* 5 1654
= 16029 16030
ind 84
* 69 0
= 16033 1
= 1394 70
= 1 1378
refl 1654
law 16037
subst 16036 1654 0 1950 16038
refl 1378
law 16040
subst 16035 0 1654 16039 16041
= 1 1394
subst 16043 1378 0 1686 16041
subst 2546 1378 16030 16042 16044
mul0 59
law 16046
subst 16034 0 16030 16045 16047
mp 16031 16032 16048
* 403 6
= 16050 1
+ 82 69
* 403 5
+ 16053 403
= 16054 1
+ 83 69
* 102 69
+ 16057 403
= 16058 1
+ 59 5
* 17 16060
+ 69 17
* 102 16062
= 16063 874
* 17 6
= 1 16065
mulS 5 1
law 16067
refl 16024
law 16069
subst 16066 16024 16060 16068 16070
refl 16061
law 16072
subst 16064 16060 16024 16071 16073
= 1 16063
* 102 225
+ 16057 874
= 16076 16077
spec 4543 59 4544
spec 16078 5 16079
subst 16075 16061 16056 16080 16073
subst 16059 16061 16025 16074 16081
+ 1 403
= 16054 16083
refl 16052
law 16085
subst 16084 82 83 715 16086
subst 16055 16056 16025 16082 16087
mulS 69 1
law 16089
subst 16051 16052 16025 16088 16090
intro 16091
gen 16092
mp 16028 16049 16093
gen 16094
gen 16095
mp 87 16022 16096
intro 16097
* 304 5
= 16099 1
* 5 304
= 16101 1
+ 1679 64
+ 4451 840
= 16104 1
+ 70 64
+ 125 840
= 16107 14805
spec 66 1 715
spec 65 5 16109
refl 16106
law 16111
subst 16108 64 59 16110 16112
+ 1 840
= 16104 16114
spec 65 17 16109
refl 16103
law 16117
subst 16115 1679 70 16116 16118
subst 16105 16106 77 16113 16119
* 5 103
+ 4451 59
= 16121 16122
spec 73 17 13875
spec 16123 5 16124
subst 16102 16103 77 16120 16125
* 304 1
* 1 304
= 16127 16128
spec 66 18 715
spec 16129 1 16130
subst 16100 14543 77 16126 16131
gen 16132
gen 16133
gen 16134
mp 81 16098 16135
intro 16136
* 17 15373
* 17 171
+ 69 16139
= 16138 16140
imp 72 16141
all 16142
* 5 2529
+ 59 1378
= 16144 16145
ind 72
* 17 1827
= 16148 1
= 69 1
+ 59 0
+ 69 0
= 16152 225
refl 16151
law 16154
subst 16153 0 1378 16044 16155
= 1 16152
add0 59
law 16158
subst 16157 16151 59 16159 16155
subst 16150 16151 16145 16156 16160
= 16148 70
refl 16144
law 16163
subst 16162 2529 1 2531 16164
subst 16149 59 16145 16161 16165
mp 16146 16147 16166
* 102 15387
= 16168 1
* 17 9
s 18
* 102 16171
= 16172 1
+ 68 17
* 102 18
+ 16175 102
= 16176 1
+ 71 17
+ 403 125
+ 16179 102
= 16180 1
+ 70 17
+ 69 16182
+ 125 102
+ 403 16184
+ 403 1
= 16185 16186
* 102 6
= 1 16188
mulS 17 1
law 16190
refl 16139
law 16192
subst 16189 16139 16182 16191 16193
refl 16183
law 16195
subst 16187 16182 16139 16194 16196
+ 16179 1
+ 403 14805
= 16198 16199
+ 586 5
+ 16201 1
+ 586 8
= 16202 16203
all 16204
spec 23 69 715
spec 16205 70 16206
spec 16200 17 16207
subst 16181 16183 16140 16197 16208
= 16176 3444
refl 16174
law 16211
subst 16210 68 71 715 16212
subst 16177 16178 16140 16209 16213
mulS 17 8
law 16215
subst 16173 16174 16140 16214 16216
= 16168 874
addS 5 1
law 16219
refl 16138
law 16221
subst 16218 15373 9 16220 16222
subst 16169 16170 16140 16217 16223
intro 16224
gen 16225
mp 16143 16167 16226
gen 16227
gen 16228
mp 75 16137 16229
intro 16230
* 171 5
= 16024 16232
imp 65 16233
all 16234
= 1654 48
ind 65
= 1378 1
= 1 1377
refl 48
law 16240
subst 16239 48 0 1943 16241
subst 16238 0 48 16242 1950
mp 16236 16237 16243
= 16065 1
= 16062 1
+ 64 5
* 6 17
= 1 16248
spec 62 1 715
spec 61 5 16250
refl 16232
law 16252
subst 16249 16232 16247 16251 16253
= 16062 42
refl 16060
law 16256
subst 16255 59 64 715 16257
subst 16246 16247 16232 16254 16258
subst 16245 16060 16232 16259 16068
intro 16260
gen 16261
mp 16235 16244 16262
gen 16263
mp 67 16231 16264
intro 16265
* 6 171
+ 16024 171
= 16267 16268
imp 61 16269
all 16270
+ 1654 0
= 14968 16272
ind 61
= 14972 1
+ 1378 0
= 1 16276
add0 1654
law 16278
refl 16272
law 16280
subst 16277 16272 1654 16279 16281
subst 2546 1654 16272 16282 16039
subst 16275 0 16272 16283 14976
mp 16273 16274 16284
* 146 6
= 16286 1
* 146 5
+ 16288 146
= 16289 1
+ 60 6
+ 69 5
+ 16292 146
= 16293 1
+ 60 5
s 16295
+ 16292 17
s 16297
= 16298 1
+ 16060 1
s 16300
+ 16062 5
s 16302
= 16303 1
+ 16060 171
+ 16062 6
= 16306 15375
refl 16305
law 16308
subst 16307 16060 16024 16071 16309
= 1 16306
addS 16060 1
law 16312
subst 16311 16305 16301 16313 16309
subst 16304 16305 16268 16310 16314
= 16298 171
+ 16292 1
+ 225 5
= 16317 16318
+ 403 5
+ 16320 1
+ 16186 5
= 16321 16322
all 16323
spec 29 59 715
spec 16324 1 16325
spec 16319 5 16326
refl 16296
law 16328
subst 16316 16295 16300 16327 16329
subst 16299 16301 16268 16315 16330
addS 60 5
law 16332
subst 16294 16296 16268 16331 16333
= 16289 15379
subst 16335 58 60 715 15110
subst 16290 16291 16268 16334 16336
mulS 6 1
law 16338
subst 16287 15108 16268 16337 16339
intro 16340
gen 16341
mp 16271 16285 16342
gen 16343
mp 63 16266 16344
intro 16345
* 51 171
= 16347 171
imp 56 16348
all 16349
* 51 0
= 16351 0
ind 56
mul0 51
law 16354
mp 16352 16353 16355
* 51 6
= 16357 1
+ 55 51
+ 5540 51
= 16360 1
+ 55 0
s 16362
+ 5540 0
s 16364
= 16365 1
s 55
s 5540
= 16368 171
refl 16367
law 16370
subst 16369 55 1 715 16371
= 16365 171
add0 55
law 16374
refl 16363
law 16376
subst 16373 16362 55 16375 16377
subst 16366 16367 171 16372 16378
addS 55 0
law 16380
subst 16361 16363 171 16379 16381
mulS 51 1
law 16383
subst 16358 16359 171 16382 16384
intro 16385
gen 16386
mp 16350 16356 16387
mp 57 16346 16388
intro 16389
= 2518 1
+ 1654 1
+ 1378 5
= 16393 1
= 16393 13
refl 16392
law 16396
subst 16395 1654 0 1950 16397
subst 16394 2 1 2475 16398
mulS 1 0
law 16400
subst 16391 16392 1 16399 16401
gen 16402
mp 54 16390 16403
intro 16404
* 0 171
= 16406 0
imp 49 16407
all 16408
= 1361 0
ind 49
mp 16410 16411 1663
* 0 6
= 16413 1
+ 48 0
+ 1377 0
= 16416 1
add0 48
law 16418
subst 16417 48 0 715 16419
mulS 0 1
law 16421
subst 16414 16415 0 16420 16422
intro 16423
gen 16424
mp 16409 16412 16425
mp 50 16405 16426
intro 16427
= 103 25
= 102 17
imp 16429 16430
= 118 8
= 117 5
imp 16432 16433
all 16434
spec 40 17 715
spec 16435 5 16436
spec 16431 1 16437
= 136 1
= 3329 1
spec 14 5 14773
subst 16440 13 8 16441 715
subst 16439 42 8 16442 3447
mp 36 16438 16443
intro 16444
gen 16445
gen 16446
gen 16447
mp 47 16428 16448
intro 16449
+ 17 171
= 16451 15373
imp 16452 37
imp 38 16453
all 16454
= 1827 2529
imp 16456 94
ind 38
subst 16008 2529 1 2531 715
subst 15186 1827 1 16459 15394
intro 16460
mp 16457 16458 16461
= 15454 9
inj 25 8
law 16464
+ 102 6
= 16466 1
subst 16467 15373 9 16220 715
= 1 16466
addS 17 1
law 16470
refl 16451
law 16472
subst 16469 16451 15454 16471 16473
subst 15457 16451 9 16468 16474
mp 16463 16465 16475
mp 36 715 16476
intro 16477
intro 16478
gen 16479
mp 16455 16462 16480
gen 16481
gen 16482
mp 41 16450 16483
intro 16484
+ 102 18
= 16486 1
= 305 1
+ 2476 1
+ 497 1
= 16490 6202
spec 6438 17 6439
spec 16491 1 16492
= 305 13
spec 3445 5 3446
refl 19
law 16496
subst 16494 18 2476 16495 16497
subst 16488 16489 31 16493 16498
= 1 305
+ 304 1
= 16501 6201
spec 1226 5 1227
spec 16502 1 16503
subst 16500 19 20 16504 16497
subst 16487 19 31 16499 16505
gen 16506
gen 16507
gen 16508
mp 35 16485 16509
intro 16510
+ 17 13
+ 136 17
= 1 16513
spec 1226 1 1227
spec 6437 5 16515
refl 26
law 16517
subst 16514 26 16512 16516 16518
= 16486 103
refl 20
law 16521
subst 16520 8 13 14539 16522
subst 16487 16512 26 16519 16523
subst 16488 20 26 16524 16504
gen 16525
gen 16526
gen 16527
mp 30 16511 16528
intro 16529
+ 18 171
+ 17 15373
= 16531 16532
imp 21 16533
all 16534
+ 8 0
+ 5 2529
= 16536 16537
ind 21
+ 18 0
= 16540 1
= 18 25
= 1 1827
refl 2529
law 16544
subst 16543 2529 1 2531 16545
refl 8
law 16547
subst 16542 1 2529 16546 16548
add0 8
law 16550
subst 16541 8 16537 16549 16551
mp 16538 16539 16552
+ 304 6
= 16554 1
s 19
s 305
= 16557 1
s 20
s 16486
= 16560 1
+ 17 9
+ 102 16171
= 16563 103
= 1 15387
subst 16565 15373 9 16220 15427
refl 16562
law 16567
subst 16564 9 15373 16566 16568
= 1 16563
addS 17 8
law 16571
subst 16570 16562 16559 16572 16568
subst 16561 16562 16532 16569 16573
= 16557 171
refl 16556
law 16576
subst 16575 19 20 715 16577
subst 16558 16559 16532 16574 16578
addS 18 1
law 16580
subst 16555 16556 16532 16579 16581
intro 16582
gen 16583
mp 16535 16553 16584
gen 16585
gen 16586
mp 24 16530 16587
intro 16588
+ 171 5
= 15373 16590
imp 14 16591
all 16592
= 2529 2
ind 14
+ 0 5
= 1 16596
refl 2
law 16598
subst 16597 2 1 2475 16599
subst 16006 1 2 16600 2531
mp 16594 16595 16601
= 16171 1
s 13
+ 6 17
= 1 16605
spec 11 1 715
spec 10 5 16607
refl 16590
law 16609
subst 16606 16590 16604 16608 16610
= 16171 171
refl 9
law 16613
subst 16612 8 13 715 16614
subst 16603 16604 16590 16611 16615
subst 15388 9 16590 16616 16220
intro 16617
gen 16618
mp 16593 16602 16619
gen 16620
mp 16 16589 16621
intro 16622
+ 6 171
s 15373
= 16624 16625
imp 10 16626
all 16627
+ 171 0
= 16629 14779
ind 10
+ 6 0
= 16632 1
subst 15326 1 2529 16546 15349
add0 171
law 16635
subst 16633 171 14779 16634 16636
mp 16630 16631 16637
+ 146 6
= 16639 1
s 7
s 15389
= 16642 1
s 9
s 16171
= 16645 171
refl 16644
law 16647
subst 16646 9 15373 16566 16648
= 16642 171
refl 16641
law 16651
subst 16650 7 9 715 16652
subst 16643 16644 16625 16649 16653
addS 6 1
law 16655
subst 16640 16641 16625 16654 16656
intro 16657
gen 16658
mp 16628 16638 16659
gen 16660
mp 12 16623 16661
intro 16662
+ 0 171
= 16664 171
imp 3 16665
all 16666
= 1644 0
ind 3
mp 16668 16669 1646
+ 0 6
= 16671 1
s 2
s 16596
= 16674 171
refl 16673
law 16676
subst 16675 2 1 715 16677
addS 0 1
law 16679
subst 16672 16673 171 16678 16680
intro 16681
gen 16682
mp 16667 16670 16683
mp 4 16663 16684"
run_cmd FLT3ResiduePA.PeanisMeta.Checked.install ``target ``certificate `FLT3ResidueReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FLT3ResiduePA.Peanis.Derives .pa [] target :=
  (FLT3ResiduePA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FLT3ResiduePA.Peanis.Env) : FLT3ResiduePA.Peanis.Holds ρ target :=
  FLT3ResiduePA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FLT3ResiduePA.Peanis.Derives .pa [] .bot := FLT3ResiduePA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) = n0) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) = 0) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) = (n0 + n1)) → False)) → False) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3)) = ((n1 + n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4))) → False)) → False) → False)) → False) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4))) → False)) → False) → False)) → False)))))))) → False)) → False) :=
  FLT3ResiduePA.Peanis.export_negative verified FLT3ResiduePA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) = n0)) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n1) = 0) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n3) = (n0 + n1))) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3)) = ((n1 + n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4))))) → (((∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4))))) → False) → (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n4))))))))))))) :=
  FLT3ResiduePA.Peanis.export_correct verified FLT3ResiduePA.Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FLT3ResidueReplay
