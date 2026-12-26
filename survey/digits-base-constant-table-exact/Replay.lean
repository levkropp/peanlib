-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis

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

end Peanis



namespace Peanis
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

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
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

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end Peanis.Export



namespace PeanisMeta.Direct
open Peanis Lean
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
  | term (t : Peanis.Term)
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

def termM : Peanis.Term → M Expr
  | .var n => do aM ``Peanis.Term.var #[← natM n]
  | .zero => cM ``Peanis.Term.zero
  | .succ x => do aM ``Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``Peanis.Term.mul #[← termM x,← termM y]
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

end PeanisMeta.Direct

open Peanis Lean
namespace PeanisMeta.Checked
open PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PeanisMeta.Checked

namespace PeanisMeta.Checked
open Peanis Lean Direct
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
end PeanisMeta.Checked



namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
= 32 0
imp 82 10
all 83
imp 84 10
* 31 26
s 86
= 25 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 14
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
imp 85 100
all 101
* 31 4
s 103
= 25 104
imp 105 10
all 106
imp 107 10
v n5
* 2 104
+ 110 14
= 109 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 108 116
imp 117 10
imp 85 118
all 119
= 3 109
imp 121 10
all 122
imp 123 10
* 1 40
s 125
= 25 126
imp 127 10
all 128
imp 129 10
v n9
* 2 126
+ 132 14
= 131 133
imp 134 10
all 135
imp 136 10
imp 137 10
imp 130 138
imp 139 10
* 1 26
s 141
= 32 142
imp 143 10
all 144
imp 145 10
* 2 142
+ 147 6
= 33 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
= 6 2
imp 155 156
imp 140 157
imp 124 158
all 159
all 160
all 161
imp 120 162
imp 102 163
all 164
all 165
all 166
all 167
all 168
all 169
imp 170 10
imp 81 171
imp 172 10"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 6 512
s 717
= 169 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 17
= 519 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
imp 423 731
all 732
= 169 425
imp 734 89
all 735
imp 736 89
* 1 425
+ 738 17
= 364 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
imp 423 746
all 747
= 665 364
imp 749 89
all 750
imp 751 89
* 283 690
s 753
= 169 754
imp 755 89
all 756
imp 757 89
v n9
* 1 754
+ 760 17
= 759 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 758 766
imp 767 89
* 283 512
s 769
= 7 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 5
= 519 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
imp 783 104
imp 768 784
imp 752 785
all 786
all 787
all 788
imp 748 789
imp 733 790
all 791
all 792
all 793
all 794
all 795
all 796
hyp
mp 716 798 798
mp 797 799 798
intro 800
intro 801
= 17 1
= 1 5
= 562 770
imp 805 89
all 806
imp 807 89
+ 775 127
= 519 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 808 814
imp 815 89
* 561 519
s 817
= 169 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 17
= 690 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
= 7 818
imp 832 89
all 833
imp 834 89
+ 823 5
= 690 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 835 841
imp 842 89
imp 843 104
imp 831 844
* 563 690
s 846
= 169 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 17
= 759 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 7 847
imp 861 89
all 862
imp 863 89
+ 852 5
= 759 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 864 870
imp 871 89
imp 872 104
imp 860 873
all 874
* 283 759
s 876
= 169 877
imp 878 89
all 879
imp 880 89
v n10
* 1 877
+ 883 17
= 882 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 881 889
imp 890 89
= 7 877
imp 892 89
all 893
imp 894 89
+ 883 5
= 882 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 895 901
imp 902 89
imp 903 104
imp 891 904
all 905
all 906
v n11
= 908 462
imp 909 89
all 910
imp 911 89
imp 912 89
imp 460 913
imp 914 89
= 908 617
imp 916 89
all 917
imp 918 89
imp 919 89
imp 616 920
imp 921 89
imp 922 104
imp 915 923
all 924
all 925
all 926
spec 630 512 798
spec 927 364 928
spec 907 17 929
spec 875 1 930
spec 845 112 931
mp 783 932 798
= 7 512
imp 934 89
all 935
imp 936 89
+ 563 1
* 6 519
s 939
= 938 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 364
= 690 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 937 953
spec 954 17 798
mp 752 955 798
mp 816 933 956
refl 1
law 958
subst 804 1 112 957 959
= 562 754
imp 961 89
all 962
imp 963 89
+ 760 127
= 759 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
* 561 759
s 973
= 665 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 882 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
= 7 974
imp 988 89
all 989
imp 990 89
+ 979 5
= 882 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 803
imp 987 1000
* 563 882
s 1002
= 169 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 17
= 908 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
= 7 1003
imp 1017 89
all 1018
imp 1019 89
+ 1008 5
= 908 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1020 1026
imp 1027 89
imp 1028 104
imp 1016 1029
all 1030
* 283 908
s 1032
= 169 1033
imp 1034 89
all 1035
imp 1036 89
v n12
* 1 1033
+ 1039 17
= 1038 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1037 1045
imp 1046 89
= 7 1033
imp 1048 89
all 1049
imp 1050 89
+ 1039 5
= 1038 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1051 1057
imp 1058 89
imp 1059 104
imp 1047 1060
all 1061
all 1062
v n13
= 1064 462
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 460 1069
imp 1070 89
= 1064 617
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 616 1076
imp 1077 89
imp 1078 104
imp 1071 1079
all 1080
all 1081
all 1082
spec 630 690 798
spec 1083 519 1084
spec 1063 17 1085
spec 1031 5 1086
spec 1001 112 1087
mp 768 1088 798
* 6 759
s 1090
= 938 1091
imp 1092 89
all 1093
imp 1094 89
* 1 1091
+ 1096 364
= 882 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1095 1102
imp 1103 89
imp 937 1104
spec 1105 17 798
mp 752 1106 798
mp 972 1089 1107
subst 803 112 1 960 1108
intro 1109
intro 1110
intro 1111
gen 1112
gen 1113
gen 1114
intro 1115
intro 1116
gen 1117
gen 1118
gen 1119
gen 1120
gen 1121
gen 1122
mp 797 802 1123
intro 1124
imp 363 268
imp 229 1126
all 1127
+ 364 17
+ 1129 1
= 1130 5
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
imp 1137 89
imp 229 1138
imp 1139 89
imp 1140 89
all 1141
+ 512 112
+ 1143 1
= 1144 5
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 271 1149
imp 1150 89
imp 1151 89
imp 229 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
spec 281 113 798
spec 1157 5 1158
* 563 5
s 1160
= 562 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
= 169 519
imp 1175 89
all 1176
imp 1177 89
* 168 690
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 759 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 325
imp 1178 1194
all 1195
all 1196
imp 1197 89
imp 1174 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 699 650
imp 683 1207
all 1208
all 1209
imp 1210 89
all 1211
+ 364 1
= 1213 5
imp 1214 89
all 1215
imp 1216 89
= 8 364
imp 1218 89
all 1219
imp 1220 89
imp 1221 268
imp 229 1222
all 1223
+ 512 1
= 1225 5
imp 1226 89
all 1227
imp 1228 89
imp 1193 650
imp 1178 1230
all 1231
all 1232
imp 1233 89
all 1234
imp 1235 89
imp 1229 1236
imp 1224 1237
imp 229 1238
+ 519 1
= 1240 5
imp 1241 89
all 1242
imp 1243 89
* 168 759
s 1245
= 7 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 5
= 882 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 650
imp 511 1260
all 1261
all 1262
imp 1263 89
all 1264
imp 1265 89
imp 1244 1266
imp 271 1267
imp 229 1268
all 1269
+ 690 1
= 1271 5
imp 1272 89
all 1273
imp 1274 89
= 908 521
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 518 1280
imp 1281 89
imp 1282 650
imp 511 1283
all 1284
all 1285
imp 1286 89
all 1287
imp 1288 89
imp 1275 1289
imp 271 1290
imp 229 1291
all 1292
all 1293
spec 663 127 798
spec 1294 112 1295
spec 1270 17 1296
spec 1239 1 1297
mp 229 1298 798
mp 1128 1299 798
= 1213 1129
imp 1301 89
all 1302
imp 1303 89
= 1225 1143
imp 1305 89
all 1306
imp 1307 89
imp 1148 1229
imp 1308 1309
= 1240 17
imp 1311 89
all 1312
imp 1313 89
imp 108 1244
imp 1314 1315
all 1316
+ 127 5
spec 125 127 798
spec 1317 1318 1319
spec 1310 1 1320
= 1318 1318
spec 1302 5 798
refl 1318
law 1324
mp 1322 1323 1325
intro 1326
mp 1304 1321 1327
mp 1134 1328 798
mp 1217 1300 1329
s 512
* 1331 5
s 1332
= 938 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 364
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
= 169 690
imp 1347 89
all 1348
imp 1349 89
imp 1259 325
imp 1350 1351
all 1352
all 1353
imp 1354 89
imp 1346 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 563 112
s 1364
= 562 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 127
= 5 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
= 7 381
imp 1379 89
all 1380
imp 1381 89
* 1 381
+ 1383 5
= 127 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
= 112 1384
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1382 1396
imp 1397 89
imp 1391 1398
imp 1178 1399
all 1400
all 1401
imp 1402 89
imp 1378 1403
imp 1404 89
imp 1405 89
all 1406
imp 1221 416
imp 229 1408
all 1409
= 8 512
imp 1411 89
all 1412
imp 1413 89
imp 1414 497
imp 229 1415
all 1416
* 1331 127
s 1418
= 169 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 17
= 5 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
= 364 521
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 518 1437
imp 1438 89
imp 1439 535
imp 1350 1440
all 1441
all 1442
imp 1443 89
imp 1432 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 264 1449
imp 1417 1450
imp 493 1451
imp 264 368
imp 229 1453
all 1454
= 169 384
imp 1456 89
all 1457
imp 1458 89
* 1 384
+ 1460 17
= 5 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
= 512 692
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 689 1473
imp 1474 89
= 112 692
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 689 1480
imp 1481 89
imp 1475 1482
imp 511 1483
all 1484
all 1485
imp 1486 89
imp 1468 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 363 1492
imp 1455 1493
imp 359 1494
all 1495
spec 551 1 798
spec 550 5 1497
spec 1496 112 1498
spec 1452 17 1499
mp 225 1500 798
mp 1410 1501 798
= 1144 17
imp 1503 89
all 1504
imp 1505 89
= 113 1143
imp 1507 89
all 1508
imp 1509 89
+ 519 127
= 128 1511
imp 1512 89
all 1513
imp 1514 89
+ 1511 1
= 1516 5
imp 1517 89
all 1518
imp 1519 89
imp 1520 635
imp 1515 1521
= 1213 17
imp 1523 89
all 1524
imp 1525 89
imp 108 1217
imp 1526 1527
all 1528
spec 125 17 798
spec 1529 1129 1530
spec 1522 5 1531
+ 17 364
= 1533 1129
spec 1508 364 798
+ 1 112
= 113 1536
spec 15 17 798
spec 1537 364 1538
mp 1534 1535 1539
intro 1540
mp 1510 1532 1541
mp 1506 1542 798
mp 117 1502 1543
+ 1331 1
s 519
* 1546 5
s 1547
= 1545 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 512
= 17 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
= 169 759
imp 1562 89
all 1563
imp 1564 89
* 168 882
s 1566
= 7 1567
imp 1568 89
all 1569
imp 1570 89
* 1 1567
+ 1572 5
= 908 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1571 1578
imp 1579 89
imp 1580 325
imp 1565 1581
all 1582
all 1583
imp 1584 89
imp 1561 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
spec 1591 1 798
imp 1193 1398
imp 1178 1595
all 1596
all 1597
imp 1598 89
imp 1378 1599
imp 1600 89
spec 1358 17 798
mp 1378 798 798
= 665 690
imp 1604 89
all 1605
imp 1606 89
= 364 776
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 774 1612
imp 1613 89
= 127 776
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 774 1619
imp 1620 89
imp 1614 1621
imp 1607 1622
= 364 692
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 689 1628
imp 1629 89
imp 1475 1630
imp 1565 1631
all 1632
spec 1633 5 798
spec 1623 1 1634
mp 1178 1635 798
imp 903 1614
imp 1607 1637
imp 1580 1475
imp 1565 1639
all 1640
spec 1641 5 798
spec 1638 1 1642
mp 1178 1643 798
mp 1193 1644 798
mp 1391 1636 1645
intro 1646
intro 1647
gen 1648
gen 1649
mp 1598 1603 1650
intro 1651
mp 1601 1602 1652
intro 1653
mp 1360 1594 1654
intro 1655
intro 1656
mp 1402 798 798
intro 1658
intro 1659
mp 1404 798 1660
intro 1661
dne 1662
mp 1402 1657 1663
intro 1664
intro 1603
intro 1666
mp 1404 798 1667
intro 1668
dne 1669
mp 1378 1665 1670
intro 1671
mp 1405 1672 798
mp 1593 798 1673
intro 1674
gen 1675
mp 1407 1544 1676
intro 1677
dne 1678
mp 1363 798 1679
intro 1680
gen 1681
mp 1212 1330 1682
intro 1683
dne 1684
intro 1685
mp 1134 798 798
intro 1687
intro 1688
mp 1136 798 1689
intro 1690
dne 1691
mp 1134 1686 1692
intro 1693
mp 1128 798 798
intro 1695
intro 1696
mp 1136 798 1697
intro 1698
dne 1699
mp 1128 1694 1700
intro 1701
mp 1137 798 798
intro 1703
intro 1704
mp 1139 798 1705
intro 1706
dne 1707
mp 1137 1702 1708
intro 1709
mp 229 798 798
intro 1711
intro 1712
mp 1139 798 1713
intro 1714
dne 1715
mp 229 1710 1716
intro 1717
mp 1140 1718 798
mp 1206 798 1719
intro 1720
gen 1721
mp 1142 1159 1722
intro 1723
dne 1724
gen 1725
gen 1726
gen 1727
gen 1728
mp 716 1125 1729
intro 1730
= 169 127
imp 1732 89
all 1733
imp 1734 89
imp 699 1398
imp 1735 1736
all 1737
all 1738
imp 1739 89
all 1740
imp 1741 89
imp 264 1742
all 1743
= 25 17
imp 1745 89
all 1746
imp 1747 89
spec 1743 5 798
spec 92 5 798
mp 1748 1749 1750
intro 1751
= 169 561
imp 1753 89
all 1754
imp 1755 89
imp 1756 1736
all 1757
all 1758
imp 1759 89
all 1760
imp 1761 89
imp 423 1762
imp 1743 1763
all 1764
= 2 17
imp 1766 89
all 1767
imp 1768 89
= 169 0
imp 1770 89
all 1771
imp 1772 89
imp 1773 651
all 1774
all 1775
imp 1776 89
all 1777
imp 1778 89
imp 1769 1779
ind 1743
= 512 1384
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1382 1786
imp 1787 89
= 0 318
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 307 1793
imp 1794 89
imp 1788 1795
imp 1773 1796
all 1797
all 1798
spec 1777 0 798
= 169 17
imp 1801 89
all 1802
imp 1803 89
spec 181 5 798
= 665 0
imp 1806 89
all 1807
imp 1808 89
= 665 5
imp 1810 89
all 1811
imp 1812 89
imp 97 1813
imp 1809 1814
= 562 17
imp 1816 89
all 1817
imp 1818 89
= 562 5
imp 1820 89
all 1821
imp 1822 89
imp 108 1823
imp 1819 1824
all 1825
spec 125 6 798
spec 1826 0 1827
spec 1815 5 1828
mp 1773 1829 798
spec 97 5 798
mp 1769 1830 1831
mp 1804 1805 1832
intro 1833
dne 1834
intro 1835
intro 1836
gen 1837
gen 1838
mp 1799 1800 1839
intro 1840
intro 1841
mp 1780 1781 1842
mp 264 798 798
= 169 563
imp 1845 89
all 1846
imp 1847 89
imp 1193 535
imp 1848 1849
all 1850
all 1851
imp 1852 89
all 1853
imp 1854 89
imp 783 89
all 1856
imp 699 89
all 1858
imp 1859 89
= 759 318
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 307 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
all 1870
spec 335 364 798
spec 1871 127 1872
spec 1860 5 1873
= 169 1331
imp 1875 89
all 1876
imp 1877 89
imp 1259 1482
imp 1878 1879
all 1880
all 1881
imp 1882 89
all 1883
imp 1884 89
* 561 364
s 1886
= 169 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 17
= 5 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
imp 1630 1482
imp 683 1901
all 1902
all 1903
imp 1904 89
imp 1900 1905
imp 1906 89
imp 1907 89
all 1908
= 216 364
imp 1910 89
all 1911
imp 1912 89
= 59 512
imp 1914 89
all 1915
imp 1916 89
imp 1221 1917
imp 229 1918
all 1919
* 563 512
s 1921
= 169 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 17
= 5 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
= 512 1186
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1184 1940
imp 1941 89
= 112 1186
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1184 1947
imp 1948 89
imp 1942 1949
imp 1178 1950
all 1951
all 1952
imp 1953 89
imp 1935 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1221 1959
imp 1920 1960
imp 1913 1961
= 216 512
imp 1963 89
all 1964
imp 1965 89
= 59 519
imp 1967 89
all 1968
imp 1969 89
imp 264 1970
imp 229 1971
all 1972
* 283 519
s 1974
= 169 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 17
= 5 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
= 519 1252
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1250 1993
imp 1994 89
= 112 1252
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1250 2000
imp 2001 89
imp 1995 2002
imp 511 2003
all 2004
all 2005
imp 2006 89
imp 1988 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1414 2012
imp 1973 2013
imp 1966 2014
all 2015
= 690 521
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 518 2021
imp 2022 89
imp 2023 535
imp 511 2024
all 2025
all 2026
imp 2027 89
imp 507 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 264 2033
imp 500 2034
imp 493 2035
all 2036
all 2037
spec 551 5 798
spec 2038 112 2039
spec 2016 17 2040
spec 1962 1 2041
mp 359 2042 798
= 8 519
imp 2044 89
all 2045
imp 2046 89
imp 2047 1917
imp 229 2048
spec 2049 1 798
mp 229 2050 798
= 128 512
imp 2052 89
all 2053
imp 2054 89
= 25 364
imp 2056 89
all 2057
imp 2058 89
imp 1217 108
imp 2059 2060
spec 125 1 798
spec 124 112 2062
spec 2061 364 2063
mp 363 2064 798
mp 2055 2065 798
mp 1414 2051 2066
intro 2067
intro 2068
gen 2069
mp 371 2043 2070
= 1240 127
imp 2072 89
all 2073
imp 2074 89
= 25 690
imp 2076 89
all 2077
imp 2078 89
imp 1275 108
imp 2079 2080
spec 124 512 2062
spec 2081 112 2082
= 8 690
imp 2084 89
all 2085
imp 2086 89
imp 843 2087
= 8 759
imp 2089 89
all 2090
imp 2091 89
imp 1193 2092
all 2093
= 882 318
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 307 2099
imp 2100 89
= 8 882
imp 2102 89
all 2103
imp 2104 89
imp 2101 2105
all 2106
all 2107
spec 556 512 798
spec 2108 364 2109
spec 2094 17 2110
spec 2088 1 2111
mp 783 2112 798
mp 2047 2083 2113
mp 2075 2114 798
mp 363 2071 2115
= 169 1546
imp 2117 89
all 2118
imp 2119 89
imp 1580 1949
imp 2120 2121
all 2122
all 2123
imp 2124 89
all 2125
imp 2126 89
spec 2125 1 798
= 5 364
imp 2129 89
= 665 519
imp 2131 89
all 2132
imp 2133 89
= 7 754
imp 2135 89
all 2136
imp 2137 89
+ 760 5
= 512 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
= 127 2139
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2138 2151
imp 2152 89
imp 2146 2153
imp 2134 2154
= 364 1252
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 1250 2160
imp 2161 89
imp 1995 2162
imp 1350 2163
all 2164
spec 2165 5 798
spec 2155 1 2166
mp 683 2167 798
* 283 882
s 2169
= 7 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 5
= 908 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2183 2146
imp 2134 2184
* 168 908
s 2186
= 7 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 5
= 1038 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
imp 2200 1995
imp 1350 2201
all 2202
spec 2203 5 798
spec 2185 1 2204
mp 683 2205 798
mp 1259 2206 798
mp 1630 2168 2207
intro 2208
= 25 512
imp 2210 89
all 2211
imp 2212 89
imp 803 89
imp 2214 1813
imp 121 2215
spec 210 5 798
spec 2216 364 2217
= 665 6
imp 2219 89
all 2220
imp 2221 89
imp 2222 121
spec 252 5 798
spec 2223 364 2224
mp 1878 2225 798
mp 2213 2218 2226
mp 2130 2227 798
mp 683 2209 2228
mp 1482 798 2229
intro 2230
* 6 690
s 2232
= 169 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 17
= 127 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
= 1 17
refl 5
law 2248
subst 2247 5 364 798 2249
* 1331 759
s 2251
= 7 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 5
= 882 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
* 1546 690
s 2266
= 7 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 5
= 127 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
= 562 2252
imp 2281 89
all 2282
imp 2283 89
+ 2257 127
= 882 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2284 2290
imp 2291 89
* 1546 882
s 2293
= 938 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 364
= 908 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
= 7 2294
imp 2308 89
all 2309
imp 2310 89
+ 2299 5
= 908 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
= 127 1
imp 2319 2320
imp 2307 2321
s 690
* 2323 908
s 2324
= 169 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 17
= 1038 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
= 7 2325
imp 2339 89
all 2340
imp 2341 89
+ 2330 5
= 1038 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2350 104
imp 2338 2351
all 2352
* 283 1038
s 2354
= 169 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 17
= 1064 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
= 7 2355
imp 2369 89
all 2370
imp 2371 89
+ 2360 5
= 1064 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2372 2378
imp 2379 89
imp 2380 104
imp 2368 2381
all 2382
all 2383
v n14
= 2385 462
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 460 2390
imp 2391 89
= 2385 617
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 616 2397
imp 2398 89
imp 2399 104
imp 2392 2400
all 2401
all 2402
all 2403
spec 630 759 798
spec 2404 690 2405
spec 2384 364 2406
spec 2353 112 2407
spec 2322 1 2408
mp 2292 2409 798
mp 2265 2410 798
subst 2280 112 1 2411 798
intro 2412
* 6 882
s 2414
= 169 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 17
= 908 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
= 1 512
refl 364
law 2430
subst 2429 364 5 2250 2431
subst 2428 5 364 2432 798
mp 2265 2413 2433
subst 2246 364 5 2250 2434
mp 1482 798 2435
intro 2436
mp 2130 2231 2437
intro 2438
dne 2439
intro 2440
intro 2441
gen 2442
gen 2443
mp 1882 2128 2444
intro 2445
intro 2446
mp 1904 798 798
intro 2448
intro 2449
mp 1906 798 2450
intro 2451
dne 2452
mp 1904 2447 2453
intro 2454
mp 1900 798 798
intro 2456
intro 2457
mp 1906 798 2458
intro 2459
dne 2460
mp 1900 2455 2461
intro 2462
mp 1907 2463 798
mp 2127 798 2464
intro 2465
gen 2466
mp 1909 2116 2467
intro 2468
dne 2469
mp 1885 798 2470
intro 2471
gen 2472
mp 1857 1874 2473
intro 2474
dne 2475
mp 1855 798 2476
intro 2477
gen 2478
mp 1741 1844 2479
intro 2480
dne 2481
intro 2482
= 25 168
imp 2484 89
all 2485
imp 2486 89
imp 186 108
imp 2487 2488
spec 124 193 2062
spec 2489 17 2490
spec 102 1 798
mp 102 2491 2492
mp 423 2493 798
mp 264 2483 2494
intro 2495
intro 2496
gen 2497
mp 1765 1843 2498
mp 1744 1752 2499
intro 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
mp 664 1731 2507
intro 2508
+ 470 5
= 2510 364
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 616 2515
imp 2516 89
+ 470 17
= 2518 364
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 460 2523
imp 2524 89
= 665 1887
imp 2526 89
all 2527
imp 2528 89
* 1887 1
+ 2530 112
= 2531 512
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
= 7 1887
imp 2539 89
all 2540
imp 2541 89
+ 2530 5
= 2543 512
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
imp 2550 803
imp 2538 2551
* 1922 1
+ 2553 17
= 2554 519
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 1926 2559
imp 2560 89
= 7 1922
imp 2562 89
all 2563
imp 2564 89
+ 2553 5
= 2566 519
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 2573 104
imp 2561 2574
all 2575
= 587 690
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 586 2581
imp 2582 89
= 289 690
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 287 2588
imp 2589 89
imp 2590 104
imp 2583 2591
all 2592
all 2593
spec 606 127 798
spec 2594 302 2595
spec 2576 5 2596
spec 2552 1 2597
+ 1892 5
= 512 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2542 2604
imp 2605 89
imp 2606 2550
* 514 1
+ 2608 5
= 2609 519
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 518 2614
imp 2615 89
imp 528 2616
all 2617
= 690 318
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 307 2623
imp 2624 89
= 309 690
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 307 2630
imp 2631 89
imp 2625 2632
all 2633
all 2634
spec 611 127 798
spec 2635 112 2636
spec 2618 17 2637
spec 2607 5 2638
mp 469 2639 798
mp 2525 2598 2640
spec 2607 1 2638
mp 624 2642 798
mp 2517 2641 2643
intro 2644
intro 2645
gen 2646
gen 2647
gen 2648
gen 2649
gen 2650
mp 631 2509 2651
intro 2652
mp 307 798 798
intro 2654
intro 2655
mp 324 798 2656
intro 2657
dne 2658
mp 307 798 2659
mp 322 798 798
intro 2661
intro 2662
mp 324 798 2663
intro 2664
dne 2665
spec 2520 1 798
* 428 5
+ 2668 17
= 2669 1
= 1 364
refl 127
law 2672
subst 2671 127 318 798 2673
= 2669 42
= 470 461
spec 66 303 798
spec 2676 1 2677
refl 309
law 2679
subst 2675 308 317 2678 2680
subst 2670 318 127 2674 2681
mp 310 2667 2682
intro 2683
mp 2522 798 2684
intro 2685
gen 2686
mp 321 2666 2687
intro 2688
dne 2689
mp 313 2660 2690
intro 2691
intro 2692
gen 2693
gen 2694
gen 2695
gen 2696
mp 612 2653 2697
intro 2698
imp 573 89
all 2700
= 112 17
+ 568 17
= 569 2703
+ 1 127
= 2705 1536
= 127 112
imp 2706 2707
+ 1 364
= 2709 13
= 364 5
imp 2710 2711
all 2712
spec 46 112 798
spec 2713 17 2714
spec 2708 568 2715
* 563 17
+ 2717 127
= 2718 1
= 512 1
* 563 1
+ 2721 112
+ 2717 112
= 2722 2723
imp 264 803
imp 121 2725
spec 214 5 798
spec 2726 1 2727
= 665 563
imp 2729 89
all 2730
imp 2731 89
= 562 1331
imp 2733 89
all 2734
imp 2735 89
+ 1160 112
= 2737 512
+ 2721 127
= 2739 512
imp 2740 204
imp 2738 2741
imp 2736 2742
= 938 1546
imp 2744 89
all 2745
imp 2746 89
+ 1332 127
= 2748 519
* 1331 1
+ 2750 364
= 2751 519
imp 2752 204
imp 2749 2753
imp 2747 2754
all 2755
= 1545 2323
imp 2757 89
all 2758
imp 2759 89
+ 1547 364
= 2761 690
* 1546 1
+ 2763 17
= 2764 690
imp 2765 204
imp 2762 2766
imp 2760 2767
all 2768
all 2769
s 759
= 562 2771
imp 2772 89
all 2773
imp 2774 89
* 2323 5
+ 2776 112
= 2777 759
* 2323 1
+ 2779 17
= 2780 759
imp 2781 204
imp 2778 2782
imp 2775 2783
all 2784
all 2785
all 2786
= 569 882
= 572 882
imp 2789 204
imp 2788 2790
imp 567 2791
all 2792
all 2793
all 2794
all 2795
spec 581 364 798
spec 2796 127 2797
spec 2787 17 2798
spec 2770 112 2799
spec 2756 1 2800
spec 2743 5 2801
mp 2732 2802 798
mp 573 2803 798
mp 570 2804 798
mp 108 2728 2805
= 938 1331
imp 2807 89
all 2808
imp 2809 89
= 2718 512
= 2722 512
imp 2812 264
imp 2811 2813
imp 2810 2814
= 1545 1546
imp 2816 89
all 2817
imp 2818 89
+ 1332 364
= 2820 519
+ 2750 127
= 2822 519
imp 2823 204
imp 2821 2824
imp 2819 2825
all 2826
+ 1546 1
= 2828 2323
imp 2829 89
all 2830
imp 2831 89
+ 1547 512
= 2833 690
imp 2834 2766
imp 2832 2835
all 2836
all 2837
spec 2787 112 2798
spec 2838 17 2839
spec 2827 5 2840
spec 2815 1 2841
mp 567 2842 798
mp 570 2843 798
mp 573 2844 798
mp 204 2806 2845
subst 2247 5 1 2846 2249
subst 804 1 5 2847 959
refl 2703
law 2849
subst 2724 5 1 2848 2850
= 1 2737
refl 572
law 2853
subst 2852 572 364 798 2854
subst 2720 572 2703 2851 2855
subst 2719 364 2703 2856 798
mp 2704 2716 2857
mp 2702 798 2858
intro 2859
gen 2860
mp 2701 798 2861
intro 2862
dne 2863
mp 37 798 2864
intro 2865
gen 2866
mp 590 798 2867
intro 2868
dne 2869
intro 2870
mp 598 798 798
intro 2872
intro 2873
mp 600 798 2874
intro 2875
dne 2876
mp 598 2871 2877
intro 2878
mp 287 798 798
intro 2880
intro 2881
mp 600 798 2882
intro 2883
dne 2884
mp 287 2879 2885
intro 2886
mp 601 2887 798
intro 2888
mp 591 798 798
intro 2890
intro 2891
mp 593 798 2892
intro 2893
dne 2894
mp 591 2889 2895
intro 2896
mp 586 798 798
intro 2898
intro 2899
mp 593 798 2900
intro 2901
dne 2902
mp 586 2897 2903
intro 2904
mp 594 2905 798
intro 2906
intro 2907
gen 2908
gen 2909
gen 2910
gen 2911
mp 607 2699 2912
intro 2913
s 2718
+ 2915 1
= 2916 2718
imp 2917 89
all 2918
imp 2919 89
spec 181 569 798
+ 2737 1
= 2922 2718
imp 2923 89
all 2924
imp 2925 89
= 2916 2737
imp 2927 89
all 2928
imp 2929 89
* 1331 112
+ 2931 364
s 2932
+ 2933 1
* 1331 17
+ 2935 127
= 2934 2936
imp 2937 89
all 2938
imp 2939 89
+ 2936 1
= 2941 5
imp 2942 89
all 2943
imp 2944 89
= 2934 5
imp 2946 89
all 2947
imp 2948 89
imp 2945 2949
imp 2940 2950
* 1546 127
+ 2952 512
s 2953
+ 2954 1
= 2955 17
imp 2956 89
all 2957
imp 2958 89
= 2955 5
imp 2960 89
all 2961
imp 2962 89
imp 108 2963
imp 2959 2964
all 2965
s 569
spec 125 2967 798
spec 2966 572 2968
spec 2951 569 2969
+ 2717 563
+ 2971 1
= 2972 2737
imp 2973 89
all 2974
imp 2975 89
= 2916 2971
imp 2977 89
all 2978
imp 2979 89
+ 2931 1331
= 2934 2981
imp 2982 89
all 2983
imp 2984 89
+ 2981 1
= 2986 5
imp 2987 89
all 2988
imp 2989 89
imp 2990 2949
imp 2985 2991
+ 568 561
spec 2966 2993 2968
spec 2992 572 2994
+ 2717 561
+ 2996 1
= 2997 2971
imp 2998 89
all 2999
imp 3000 89
= 2916 2996
imp 3002 89
all 3003
imp 3004 89
+ 2931 563
= 2934 3006
imp 3007 89
all 3008
imp 3009 89
+ 3006 1
= 3011 5
imp 3012 89
all 3013
imp 3014 89
imp 3015 2949
imp 3010 3016
+ 568 283
spec 2966 3018 2968
spec 3017 2993 3019
= 2967 3018
= 2915 1
imp 3022 2949
spec 110 2967 798
spec 3023 3018 3024
= 1 2996
addS 568 112
law 3027
refl 3018
law 3029
subst 3026 3018 2967 3028 3030
mp 3021 3025 3031
mp 3005 3020 3032
+ 2717 1
= 3034 2717
imp 3035 89
all 3036
imp 3037 89
+ 2931 1
= 3039 2931
imp 3040 89
all 3041
imp 3042 89
= 938 5
imp 3044 89
all 3045
imp 3046 89
+ 2931 5
= 3011 3048
imp 3049 89
all 3050
imp 3051 89
imp 3047 3052
imp 3043 3053
+ 2952 1
= 3055 2952
imp 3056 89
all 3057
imp 3058 89
+ 2952 17
+ 3060 1
+ 2952 5
= 3061 3062
imp 3063 89
all 3064
imp 3065 89
imp 108 3066
imp 3059 3067
all 3068
* 2323 364
+ 3070 1
= 3071 112
imp 3072 89
all 3073
imp 3074 89
+ 3070 17
+ 3076 1
= 3077 135
imp 3078 89
all 3079
imp 3080 89
imp 108 3081
imp 3075 3082
all 3083
all 3084
spec 144 568 798
spec 3085 568 3086
spec 3069 283 3087
spec 3054 561 3088
spec 92 568 798
mp 3038 3089 3090
mp 567 3091 798
mp 3001 3033 3092
mp 2980 2995 3093
+ 1160 1
= 3095 2737
imp 3096 89
all 3097
imp 3098 89
= 2972 1160
imp 3100 89
all 3101
imp 3102 89
= 2986 2935
imp 3104 89
all 3105
imp 3106 89
+ 2935 1
= 3108 5
imp 3109 89
all 3110
imp 3111 89
imp 3112 2990
imp 3107 3113
+ 2952 1546
+ 3115 1
= 3116 17
imp 3117 89
all 3118
imp 3119 89
= 3116 5
imp 3121 89
all 3122
imp 3123 89
imp 108 3124
imp 3120 3125
all 3126
spec 125 2993 798
spec 3127 571 3128
spec 3114 572 3129
* 563 168
+ 3131 1
= 3132 1160
imp 3133 89
all 3134
imp 3135 89
= 2972 3131
imp 3137 89
all 3138
imp 3139 89
* 1331 283
= 2986 3141
imp 3142 89
all 3143
imp 3144 89
+ 3141 1
= 3146 5
imp 3147 89
all 3148
imp 3149 89
imp 3150 2990
imp 3145 3151
* 561 6
spec 3127 3153 3128
spec 3152 571 3154
= 2993 3153
= 2971 1
imp 3157 2990
spec 110 2993 798
spec 3158 3153 3159
= 1 3131
mulS 561 5
law 3162
refl 3153
law 3164
subst 3161 3153 2993 3163 3165
mp 3156 3160 3166
mp 3140 3155 3167
= 938 563
imp 3169 89
all 3170
imp 3171 89
= 1545 1331
imp 3173 89
all 3174
imp 3175 89
= 3146 1332
imp 3177 89
all 3178
imp 3179 89
imp 1813 3180
imp 3176 3181
= 2828 1546
imp 3183 89
all 3184
imp 3185 89
* 1546 17
+ 3187 1
= 3188 1547
imp 3189 89
all 3190
imp 3191 89
imp 108 3192
imp 3186 3193
all 3194
+ 2323 1
= 3196 112
imp 3197 89
all 3198
imp 3199 89
* 2323 17
+ 3201 1
= 3202 148
imp 3203 89
all 3204
imp 3205 89
imp 108 3206
imp 3200 3207
all 3208
all 3209
spec 157 561 798
spec 3210 561 3211
spec 3195 6 3212
spec 3182 1 3213
spec 92 561 798
mp 3172 3214 3215
mp 186 3216 798
mp 3136 3168 3217
mp 3103 3130 3218
= 572 572
spec 3097 17 798
mp 3220 3221 2854
intro 3222
mp 3099 3219 3223
mp 2976 3094 3224
mp 2930 2970 3225
= 572 569
= 2737 1
imp 3228 2945
spec 110 572 798
spec 3229 569 3230
= 1 2718
refl 569
law 3233
subst 3232 569 364 798 3234
subst 3228 364 569 3235 798
mp 3227 3231 3236
mp 2926 3226 3237
mp 2920 2921 3238
intro 3239
imp 204 89
spec 559 1 798
spec 558 5 3242
mp 3241 3243 798
mp 186 3240 3244
intro 3245
dne 3246
intro 3247
intro 3248
intro 3249
gen 3250
gen 3251
gen 3252
gen 3253
gen 3254
gen 3255
mp 582 2914 3256
intro 3257
imp 804 89
spec 210 1 798
spec 209 5 3260
imp 272 264
spec 206 5 798
spec 3262 1 3263
mp 200 3264 798
mp 204 3261 3265
imp 803 121
spec 110 5 798
spec 3267 1 3268
subst 804 1 5 798 959
mp 104 3269 3270
mp 108 798 3271
intro 3272
mp 3259 3266 3273
intro 3274
gen 3275
gen 3276
mp 560 3258 3277
intro 3278
+ 5 317
= 3280 127
spec 2057 317 798
* 5 428
+ 17 3283
= 3284 1
= 25 42
spec 15 5 798
spec 3286 317 3287
subst 3285 318 127 2674 3288
mp 3281 3282 3289
intro 3290
mp 2059 798 3291
intro 3292
gen 3293
mp 321 2666 3294
intro 3295
dne 3296
intro 3297
gen 3298
gen 3299
gen 3300
gen 3301
mp 557 3279 3302
intro 3303
= 7 127
imp 3305 89
all 3306
imp 3307 89
* 6 364
s 3309
* 3310 1
* 1887 17
s 3312
= 3311 3313
imp 3314 89
all 3315
imp 3316 89
imp 3308 3317
all 3318
imp 3319 89
all 3320
imp 204 368
imp 229 3322
all 3323
* 718 1
* 770 17
s 3326
= 3325 3327
imp 3328 89
all 3329
imp 3330 89
imp 423 3331
all 3332
imp 3333 89
all 3334
imp 3335 89
imp 3324 3336
imp 359 3337
spec 442 17 798
spec 3338 5 3339
mp 493 3340 798
mp 500 3341 798
+ 1892 112
= 5 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 2529 3348
imp 3349 89
imp 699 1482
imp 683 3351
all 3352
all 3353
imp 3354 89
imp 3350 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
s 2668
* 427 364
+ 3362 17
* 3361 3363
+ 364 3364
= 3365 462
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 460 3370
imp 3371 89
* 1922 112
s 3373
* 1921 519
+ 3375 127
* 3374 3376
+ 519 3377
= 3378 521
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 518 3383
imp 3384 89
imp 528 3385
imp 511 3386
all 3387
all 3388
imp 3389 89
imp 3372 3390
imp 3391 89
s 308
* 302 127
+ 3394 5
* 3393 3395
+ 127 3396
spec 3358 3397 798
= 25 427
imp 3399 89
all 3400
imp 3401 89
imp 121 2222
spec 175 5 798
spec 3403 302 3404
= 128 427
imp 3406 89
all 3407
imp 3408 89
= 25 127
imp 3410 89
all 3411
imp 3412 89
= 113 364
imp 3414 89
all 3415
imp 3416 89
imp 1217 121
imp 3417 3418
= 128 17
imp 3420 89
all 3421
imp 3422 89
imp 108 635
imp 3423 3424
all 3425
spec 125 5 798
spec 3426 112 3427
spec 3419 302 3428
mp 3413 3429 798
* 51 127
+ 3431 1
= 3432 427
imp 3433 89
all 3434
imp 3435 89
= 128 3431
imp 3437 89
all 3438
imp 3439 89
* 51 364
= 1213 3441
imp 3442 89
all 3443
imp 3444 89
+ 3441 1
= 3446 5
imp 3447 89
all 3448
imp 3449 89
imp 3450 1217
imp 3445 3451
= 1225 17
imp 3453 89
all 3454
imp 3455 89
imp 108 1229
imp 3456 3457
all 3458
* 51 112
spec 125 112 798
spec 3459 3460 3461
spec 3452 302 3462
= 112 3460
imp 2320 1217
spec 110 112 798
spec 3465 3460 3466
= 1 3431
spec 56 112 798
refl 3460
law 3470
subst 3468 3460 112 3469 3471
mp 3464 3467 3472
mp 3440 3463 3473
= 128 127
imp 3475 89
all 3476
imp 3477 89
= 216 283
imp 3479 89
all 3480
imp 3481 89
= 216 561
imp 3483 89
all 3484
imp 3485 89
= 3446 568
imp 3487 89
all 3488
imp 3489 89
imp 1217 3490
imp 3486 3491
= 216 563
imp 3493 89
all 3494
imp 3495 89
* 51 17
+ 3497 1
= 3498 1160
imp 3499 89
all 3500
imp 3501 89
imp 108 3502
imp 3496 3503
all 3504
= 3498 148
imp 3506 89
all 3507
imp 3508 89
imp 108 3509
imp 493 3510
all 3511
all 3512
spec 157 51 798
spec 3513 168 3514
spec 3505 112 3515
spec 3492 112 3516
spec 220 17 798
mp 3482 3517 3518
spec 92 112 798
mp 3478 3519 3520
mp 3436 3474 3521
mp 3409 3430 3522
mp 3402 3405 3523
mp 460 798 3524
* 1 3395
+ 3526 127
* 3527 303
+ 3528 5
= 3397 3529
spec 3367 3527 798
s 470
* 3532 3363
+ 364 3533
* 1 3363
+ 3535 364
* 3536 428
+ 3537 17
= 3534 3538
s 2530
* 1886 512
+ 3541 5
* 3540 3542
+ 512 3543
* 1 3542
+ 3545 512
* 3546 1887
+ 3547 5
= 3544 3548
all 3549
s 2553
* 1921 17
+ 3552 5
* 3551 3553
+ 17 3554
* 1 3553
+ 3556 17
* 3557 1922
+ 3558 5
= 3555 3559
all 3560
all 3561
spec 455 302 798
spec 3562 127 3563
spec 3550 5 3564
spec 3539 1 3565
mp 3530 3531 3566
intro 3567
mp 3369 3525 3568
intro 3569
mp 3372 798 3570
= 2608 3377
imp 3572 89
all 3573
imp 3574 89
= 690 1981
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 1979 3580
imp 3581 89
* 1975 1
= 3583 5
imp 3584 89
all 3585
imp 3586 89
+ 690 5
= 3588 1981
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 1979 3593
imp 3594 89
imp 3587 3595
imp 3582 3596
+ 3541 112
* 3313 3598
* 561 690
s 3600
= 169 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 17
= 759 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
* 3601 1
= 3615 5
imp 3616 89
all 3617
imp 3618 89
+ 759 5
= 3620 3607
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3605 3625
imp 3626 89
imp 3619 3627
imp 3614 3628
all 3629
* 877 1
= 3631 5
imp 3632 89
all 3633
imp 3634 89
+ 882 5
= 3636 884
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 881 3641
imp 3642 89
imp 3635 3643
imp 891 3644
all 3645
all 3646
+ 908 5
= 3648 462
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 460 3653
imp 3654 89
imp 474 3655
imp 915 3656
all 3657
all 3658
all 3659
spec 488 512 798
spec 3660 364 3661
spec 3647 5 3662
spec 3630 1 3663
spec 3597 3599 3664
mp 528 3665 798
= 2608 3374
imp 3667 89
all 3668
imp 3669 89
* 1331 519
s 3671
* 3672 127
s 3673
= 3583 3674
imp 3675 89
all 3676
imp 3677 89
* 3674 5
= 3583 3679
imp 3680 89
all 3681
imp 3682 89
imp 3678 3683
= 3615 17
imp 3685 89
all 3686
imp 3687 89
= 3615 69
imp 3689 89
all 3690
imp 3691 89
imp 3688 3692
all 3693
spec 249 3310 798
spec 3694 3313 3695
spec 3684 3598 3696
* 940 1
= 3698 3674
imp 3699 89
all 3700
imp 3701 89
imp 937 3702
spec 3703 5 798
mp 511 3704 798
mp 3670 3697 3705
mp 3575 3666 3706
intro 3707
intro 3708
gen 3709
gen 3710
mp 3389 3571 3711
intro 3712
mp 3392 3398 3713
intro 3714
mp 3360 798 3715
intro 3716
gen 3717
mp 3321 3342 3718
intro 3719
dne 3720
intro 3721
intro 3722
intro 3723
gen 3724
gen 3725
gen 3726
gen 3727
mp 552 3304 3728
intro 3729
mp 460 798 798
intro 3731
intro 3732
mp 468 798 3733
intro 3734
dne 3735
mp 460 798 3736
mp 466 798 798
intro 3738
intro 3739
mp 468 798 3740
intro 3741
dne 3742
+ 512 17
= 3744 3343
imp 3745 89
all 3746
imp 3747 89
= 2530 17
imp 3749 89
all 3750
+ 519 112
+ 1927 127
= 3752 3753
imp 3754 89
all 3755
imp 3756 89
* 8 1887
+ 3758 112
= 3744 3759
spec 3755 8 798
* 18 1922
+ 3762 127
= 1536 3763
* 5 1887
+ 3765 112
= 1 519
refl 512
law 3768
subst 3767 512 3766 798 3769
* 17 1922
+ 3771 127
+ 3772 1
= 3773 3763
= 1 112
* 1922 5
= 1 3776
refl 2530
law 3778
subst 3777 2530 17 798 3779
refl 17
law 3781
subst 3775 17 2530 3780 3782
+ 3772 3776
= 3784 1
* 127 364
* 1 3786
* 1 364
* 5 3786
* 5 364
+ 3790 112
+ 3789 3791
+ 5 3792
+ 3788 3793
+ 3787 3794
+ 1 3795
= 1 3763
= 3763 1
+ 3789 3790
+ 5 3799
+ 3788 3800
+ 3787 3801
+ 1 3802
+ 3803 112
* 364 512
* 5 3805
* 5 512
* 17 3805
* 17 512
+ 3808 3809
+ 17 3810
+ 3807 3811
+ 3806 3812
+ 5 3813
+ 3814 127
= 3815 1
+ 3802 112
+ 1 3817
+ 3813 127
+ 5 3819
= 3820 8
= 3819 1
+ 3801 112
+ 3787 3823
+ 3812 127
+ 3806 3825
+ 3806 1
= 3826 3827
= 3825 1
+ 3800 112
+ 3788 3830
+ 3811 127
+ 3807 3832
+ 3807 1
= 3833 3834
= 3832 1
+ 3799 112
+ 5 3837
+ 3810 127
+ 17 3839
= 3840 25
+ 3810 1
+ 3809 1
+ 3808 3843
= 3842 3844
* 512 519
* 112 3846
+ 3847 5
+ 3848 1
+ 3847 8
= 3849 3850
all 3851
spec 23 3789 798
spec 3852 3790 3853
spec 3845 112 3854
refl 3838
law 3856
subst 3841 3837 3792 3855 3857
+ 3811 1
+ 17 3842
= 3859 3860
+ 112 8
= 159 3862
all 3863
spec 23 5 798
spec 3864 3799 3865
spec 3861 112 3866
subst 3836 3838 3793 3858 3867
refl 3831
law 3869
subst 3835 3830 3793 3868 3870
+ 3812 1
+ 3807 3859
= 3872 3873
* 17 519
+ 3875 5
+ 3876 1
+ 3875 8
= 3877 3878
all 3879
spec 23 3788 798
spec 3880 3800 3881
spec 3874 112 3882
subst 3829 3831 3794 3871 3883
refl 3824
law 3885
subst 3828 3823 3794 3884 3886
+ 3813 1
+ 3806 3872
= 3888 3889
* 17 3846
+ 3891 5
+ 3892 1
+ 3891 8
= 3893 3894
all 3895
spec 23 3787 798
spec 3896 3801 3897
spec 3890 112 3898
subst 3822 3824 3795 3887 3899
refl 3818
law 3901
subst 3821 3817 3795 3900 3902
+ 3814 1
+ 5 3888
= 3904 3905
spec 23 1 798
spec 22 3802 3907
spec 3906 112 3908
subst 3816 3818 3796 3903 3909
= 3763 2705
= 3762 1
+ 3786 364
+ 51 3913
* 13 3914
+ 5 17
+ 3805 512
+ 51 3917
* 3916 3918
= 3919 1
+ 3787 3788
+ 1 3921
+ 3922 3800
+ 3806 3807
+ 5 3924
+ 3925 3811
= 3926 1
+ 3921 3800
+ 1 3928
+ 3924 3811
+ 5 3930
= 3931 8
+ 3924 1
+ 3806 3834
= 3933 3934
spec 3896 3788 3897
spec 3935 3800 3936
refl 3929
law 3938
subst 3932 3928 3802 3937 3939
+ 3925 1
+ 5 3933
= 3941 3942
spec 22 3921 3907
spec 3943 3800 3944
subst 3927 3929 3803 3940 3945
* 1 3914
* 5 3914
+ 3947 3948
* 5 3918
* 17 3918
+ 3950 3951
= 3952 1
+ 3922 3948
+ 3925 3951
= 3955 3941
= 3951 1
* 5 51
* 5 3913
+ 3958 3959
* 17 51
* 17 3917
+ 3961 3962
= 3963 1
+ 5 3959
+ 17 3962
= 3966 25
+ 3805 1
* 17 3968
+ 3808 70
= 3969 3970
* 112 8
+ 148 238
= 3972 3973
all 3974
spec 74 5 798
spec 3975 3786 3976
spec 3971 364 3977
refl 3965
law 3979
subst 3967 3959 3799 3978 3980
+ 1 3962
= 3963 3982
spec 53 5 798
refl 3960
law 3985
subst 3983 3958 5 3984 3986
subst 3964 3965 3800 3981 3987
* 17 216
+ 3961 70
= 3989 3990
spec 3975 51 3976
spec 3991 3913 3992
subst 3957 3960 3800 3988 3993
refl 3954
law 3995
subst 3956 3948 3800 3994 3996
+ 1 3951
= 3952 3998
= 3950 1
* 1 3913
+ 52 4001
* 5 3917
+ 3958 4003
= 4004 1
+ 1 4001
+ 5 4003
= 4007 8
* 5 3968
+ 3806 59
= 4009 4010
spec 74 1 798
spec 73 3786 4012
spec 4011 364 4013
refl 4006
law 4015
subst 4008 4001 3921 4014 4016
+ 1 4003
= 4004 4018
spec 53 1 798
refl 4002
law 4021
subst 4019 52 1 4020 4022
subst 4005 4006 3922 4017 4023
* 5 216
+ 3958 59
= 4025 4026
spec 73 51 4012
spec 4027 3913 4028
subst 4000 4002 3922 4024 4029
refl 3949
law 4031
subst 3999 3947 3922 4030 4032
subst 3953 3954 3923 3997 4033
* 3916 1
+ 59 70
= 4035 4036
spec 80 1 798
spec 79 5 4038
spec 4037 3914 4039
subst 3920 3949 3923 4034 4040
subst 3920 3923 3803 3946 4041
* 13 1887
* 3916 1922
= 4044 4035
= 1922 1
+ 3913 51
+ 3917 51
= 4048 1
+ 51 364
+ 3786 4050
+ 3805 216
+ 51 3968
= 4052 4053
+ 3846 8
+ 3846 1
+ 5 4056
= 4055 4057
all 4058
spec 34 3786 798
spec 4059 51 4060
spec 4054 364 4061
+ 364 51
+ 3786 4063
+ 512 51
+ 3805 4065
= 4066 3968
+ 1 512
= 1225 4068
spec 15 364 798
spec 4069 51 4070
refl 4064
law 4072
subst 4067 4063 4050 4071 4073
+ 3917 1
+ 3805 1225
= 4075 4076
+ 3846 5
+ 4078 1
= 4079 4055
all 4080
spec 23 3786 798
spec 4081 364 4082
spec 4077 51 4083
subst 4049 4064 4051 4074 4084
subst 4049 4051 3914 4062 4085
s 3913
= 1 4048
+ 3913 0
s 4089
+ 3917 0
s 4091
= 4092 193
add0 3913
law 4094
refl 4090
law 4096
subst 4093 4089 3913 4095 4097
addS 3913 0
law 4099
subst 4049 4090 4087 4098 4100
refl 4047
law 4102
subst 4088 4047 4087 4101 4103
= 1922 193
= 1921 1
+ 51 127
* 4107 364
* 4050 512
= 4109 1
+ 364 3786
spec 4069 3786 4070
+ 3441 3786
* 51 512
+ 4114 3805
+ 1 3805
= 4115 4116
spec 56 364 798
refl 4113
law 4119
subst 4117 3441 364 4118 4120
* 4050 1
* 364 1
+ 55 4123
= 4122 4124
+ 51 5
* 4126 1
+ 55 59
= 4127 4128
all 4129
spec 80 51 798
spec 4130 127 4131
spec 4125 364 4132
subst 4110 4113 4111 4121 4133
subst 4110 4111 3913 4112 4134
* 1 512
= 1921 4136
= 563 1
+ 127 51
= 1213 2709
spec 15 127 798
spec 4140 51 4141
= 1 4063
= 4063 1
+ 127 0
s 4145
+ 364 0
s 4147
= 4148 193
add0 127
law 4150
refl 4146
law 4152
subst 4149 4145 127 4151 4153
addS 127 0
law 4155
subst 4144 4146 561 4154 4156
refl 4139
law 4158
subst 4143 4139 561 4157 4159
subst 4138 4139 4107 4142 4160
refl 1886
law 4162
subst 4137 561 4107 4161 4163
subst 4106 4108 3913 4135 4164
refl 1887
law 4166
subst 4105 1886 3913 4165 4167
subst 4046 4087 4047 4104 4168
subst 4046 4047 3914 4086 4169
refl 4043
law 4171
subst 4045 1887 3914 4170 4172
= 3762 1927
spec 3286 1 3287
refl 3758
law 4176
subst 4174 8 13 4175 4177
subst 3912 4043 3915 4173 4178
subst 3912 3915 3803 4042 4179
refl 3759
law 4181
subst 3911 3758 3803 4180 4182
subst 3798 3804 3796 3910 4183
subst 3797 3759 3796 4184 4182
+ 3793 3922
+ 3809 127
+ 3808 4187
+ 17 4188
+ 4189 3925
= 4190 1
+ 3788 3792
+ 3787 4192
+ 1 4193
+ 5 4194
+ 3807 4188
+ 3806 4196
+ 5 4197
+ 17 4198
= 4199 1
+ 5 4193
+ 1 4201
+ 17 4197
+ 5 4203
= 4204 8
= 4203 1
+ 5 4192
+ 3787 4207
+ 17 4196
+ 3806 4209
= 4210 3827
+ 17 3834
+ 3807 25
= 4212 4213
+ 5 113
= 3862 4215
all 4216
spec 34 5 798
spec 4217 3788 4218
spec 4214 3792 4219
refl 4208
law 4221
subst 4211 4207 3794 4220 4222
+ 17 3827
+ 3806 25
= 4224 4225
spec 4217 3787 4218
spec 4226 4192 4227
subst 4206 4208 3795 4223 4228
refl 4202
law 4230
subst 4205 4201 3795 4229 4231
spec 4217 1 4218
spec 32 4193 4233
subst 4200 4202 3796 4232 4234
+ 3792 3922
+ 5 4236
+ 4188 3925
+ 17 4238
= 4239 25
= 4238 1
+ 3788 3791
+ 3787 4242
+ 1 4243
+ 3789 4244
+ 3807 4187
+ 3806 4246
+ 5 4247
+ 3808 4248
= 4249 1
+ 3789 4243
+ 1 4251
+ 3808 4247
+ 5 4253
= 4254 8
= 4253 1
+ 3789 4242
+ 3787 4257
+ 3808 4246
+ 3806 4259
= 4260 3827
+ 3808 3834
+ 3808 1
+ 3807 4263
= 4262 4264
+ 3847 1
+ 5 4266
= 3850 4267
all 4268
spec 34 3789 798
spec 4269 3788 4270
spec 4265 3791 4271
refl 4258
law 4273
subst 4261 4257 4192 4272 4274
+ 3808 3827
+ 3806 4263
= 4276 4277
spec 4269 3787 4270
spec 4278 4242 4279
subst 4256 4258 4193 4275 4280
refl 4252
law 4282
subst 4255 4251 4193 4281 4283
+ 3808 8
+ 5 4263
= 4285 4286
spec 4269 1 4270
spec 4287 4243 4288
subst 4250 4252 4194 4284 4289
+ 3791 3922
+ 3789 4291
+ 4187 3925
+ 3808 4293
= 4294 4263
= 4293 1
+ 3788 112
+ 3787 4297
+ 1 4298
+ 3790 4299
+ 3807 127
+ 3806 4301
+ 5 4302
+ 3809 4303
= 4304 1
+ 3790 4298
+ 1 4306
+ 3809 4302
+ 5 4308
= 4309 8
= 4308 1
+ 3790 4297
+ 3787 4312
+ 3809 4301
+ 3806 4314
= 4315 3827
+ 3809 3834
+ 3807 3843
= 4317 4318
* 112 519
+ 4320 8
+ 4320 1
+ 5 4322
= 4321 4323
all 4324
spec 34 3790 798
spec 4325 3788 4326
spec 4319 112 4327
refl 4313
law 4329
subst 4316 4312 4242 4328 4330
+ 3809 3827
+ 3806 3843
= 4332 4333
spec 4325 3787 4326
spec 4334 4297 4335
subst 4311 4313 4243 4331 4336
refl 4307
law 4338
subst 4310 4306 4243 4337 4339
+ 3809 8
+ 5 3843
= 4341 4342
spec 4325 1 4326
spec 4343 4298 4344
subst 4305 4307 4244 4340 4345
+ 112 3922
+ 3790 4347
+ 127 3925
+ 3809 4349
= 4350 3843
= 4349 1
+ 112 3921
+ 1 4353
+ 127 3924
+ 5 4355
= 4356 8
= 4355 1
+ 112 3788
+ 3787 4359
+ 127 3807
+ 3806 4361
= 4362 3827
= 128 2705
spec 15 112 798
spec 4364 3788 4365
refl 4360
law 4367
subst 4363 4359 4297 4366 4368
+ 127 3827
+ 3806 128
= 4370 4371
+ 364 8
+ 5 1213
= 4373 4374
all 4375
spec 34 112 798
spec 4376 3787 4377
spec 4372 3788 4378
subst 4358 4360 4298 4369 4379
refl 4354
law 4381
subst 4357 4353 4298 4380 4382
+ 127 8
+ 5 128
= 4384 4385
spec 4376 1 4377
spec 4386 3921 4387
subst 4352 4354 4299 4383 4388
refl 4348
law 4390
subst 4351 4347 4299 4389 4391
+ 4187 1
+ 3809 128
= 4393 4394
+ 4320 5
+ 4396 1
= 4397 4321
all 4398
spec 23 3790 798
spec 4399 112 4400
spec 4395 3922 4401
subst 4296 4348 4300 4392 4402
subst 4296 4300 4244 4346 4403
refl 4292
law 4405
subst 4295 4291 4244 4404 4406
+ 4188 1
+ 3808 4393
= 4408 4409
spec 3852 3791 3853
spec 4410 3922 4411
subst 4241 4292 4245 4407 4412
subst 4241 4245 4194 4290 4413
refl 4237
law 4415
subst 4240 4236 4194 4414 4416
+ 4189 1
+ 17 4408
= 4418 4419
spec 3864 3792 3865
spec 4420 3922 4421
subst 4191 4237 4195 4417 4422
subst 4191 4195 3796 4235 4423
+ 3793 2530
+ 4189 3776
= 4426 4418
= 3776 1
* 3914 1
* 3918 5
= 4430 1
* 3913 1
+ 55 4432
* 51 5
* 3917 5
+ 4434 4435
= 4436 1
+ 1 4432
+ 5 4435
= 4439 8
= 4435 1
* 3786 1
+ 4442 4123
* 3805 5
* 512 5
+ 4444 4445
= 4446 1
+ 3787 4123
+ 3806 4445
= 4449 3827
* 512 1
= 4451 4136
spec 66 364 798
spec 4452 1 4453
refl 4448
law 4455
subst 4450 4123 3788 4454 4456
+ 1 4445
= 4446 4458
= 4444 1
* 127 3788
* 364 3807
= 4462 1
* 1 127
* 4464 364
* 3790 1
* 5 4123
= 4466 4467
spec 86 1 798
spec 85 127 4469
spec 4468 364 4470
* 127 1
* 4472 364
* 364 5
* 4474 512
= 4475 4136
= 4123 3788
spec 66 127 798
spec 4477 1 4478
refl 4473
law 4480
subst 4476 4472 4464 4479 4481
= 1 4475
* 4474 1
* 364 59
= 4484 4485
* 4445 1
* 512 59
= 4487 4488
all 4489
spec 86 127 798
spec 4490 1 4491
spec 4486 364 4492
subst 4483 4473 4461 4493 4481
subst 4463 4473 4465 4482 4494
subst 4463 4465 3787 4471 4495
* 127 4123
* 364 4445
= 4498 4123
refl 4497
law 4500
subst 4499 4123 3788 4454 4501
* 3805 1
* 364 4451
= 4503 4504
spec 4490 364 4491
spec 4505 1 4506
subst 4460 4497 4461 4502 4507
subst 4460 4461 3787 4496 4508
refl 4443
law 4510
subst 4459 4442 3787 4509 4511
subst 4447 4448 3921 4457 4512
* 3917 1
+ 4503 4451
= 4514 4515
* 4078 1
* 3846 1
+ 4518 59
= 4517 4519
all 4520
spec 80 3786 798
spec 4521 364 4522
spec 4516 1 4523
subst 4441 4443 3921 4513 4524
refl 4438
law 4526
subst 4440 4432 3921 4525 4527
+ 1 4435
= 4436 4529
spec 56 1 798
refl 4433
law 4532
subst 4530 55 1 4531 4533
subst 4437 4438 3922 4528 4534
* 3918 1
+ 55 4514
= 4536 4537
spec 4130 3913 4131
spec 4538 1 4539
subst 4431 4433 3922 4535 4540
= 3776 64
subst 4542 1887 3914 4170 3779
subst 4428 4429 3922 4541 4543
refl 4425
law 4545
subst 4427 2530 3922 4544 4546
+ 1 3776
= 3784 4548
= 3772 1
= 3772 2705
= 3771 1
= 3771 70
refl 3765
law 4554
subst 4553 1887 3914 4170 4555
subst 4552 3948 3800 3994 4556
refl 3766
law 4558
subst 4551 3765 3800 4557 4559
subst 4550 3830 3793 3868 4560
+ 3766 2530
refl 4562
law 4563
subst 4549 3766 3793 4561 4564
subst 3785 4425 4186 4547 4565
subst 3785 4186 3796 4424 4566
subst 3785 3796 3759 4185 4567
subst 3774 2530 17 3783 4568
subst 3764 3766 512 3770 4569
mp 3760 3761 4570
intro 4571
mp 3757 798 4572
intro 4573
gen 4574
mp 3751 798 4575
intro 4576
dne 4577
mp 3748 798 4578
intro 4579
gen 4580
mp 465 3743 4581
intro 4582
dne 4583
mp 479 3737 4584
intro 4585
intro 4586
intro 4587
gen 4588
gen 4589
gen 4590
gen 4591
gen 4592
mp 489 3730 4593
intro 4594
* 127 112
+ 4596 17
* 666 4597
+ 112 4598
= 4599 1
* 5 112
* 1 4601
* 17 112
* 1 4603
* 112 112
* 17 4605
* 1 4606
+ 17 4603
+ 5 4608
+ 4607 4609
+ 4604 4610
+ 4602 4611
+ 64 4612
* 5 4597
+ 4614 112
* 4615 561
+ 4616 17
= 1 4617
= 4617 1
+ 4607 4608
+ 4604 4620
+ 4602 4621
+ 64 4622
+ 4623 5
* 5 17
* 17 127
* 5 4626
* 112 127
* 5 4628
* 127 127
* 112 4630
* 5 4631
+ 112 4628
+ 4632 4633
+ 4629 4634
+ 4627 4635
+ 4625 4636
+ 4637 17
= 4638 1
+ 4622 5
+ 64 4640
+ 4636 17
+ 4625 4642
+ 4625 1
= 4643 4644
= 4642 1
+ 4621 5
+ 4602 4647
+ 4635 17
+ 4627 4649
+ 4627 1
= 4650 4651
= 4649 1
+ 4620 5
+ 4604 4654
+ 4634 17
+ 4629 4656
+ 4629 1
= 4657 4658
= 4656 1
+ 4608 5
+ 4607 4661
+ 4633 17
+ 4632 4663
+ 4632 1
= 4664 4665
= 4663 1
+ 5 4603
+ 17 4668
+ 112 25
+ 17 113
= 4670 4671
all 4386
spec 34 17 798
spec 4673 5 4674
spec 4672 4603 4675
+ 4603 5
+ 17 4677
+ 4628 17
+ 112 4679
= 4680 113
+ 4628 1
+ 1 4628
= 4682 4683
spec 15 4603 798
spec 4684 5 4685
refl 4678
law 4687
subst 4681 4677 4668 4686 4688
+ 4633 1
+ 112 4682
= 4690 4691
+ 1318 1
= 4693 4384
all 4694
spec 23 17 798
spec 4695 4603 4696
spec 4692 5 4697
subst 4667 4678 4669 4689 4698
subst 4667 4669 4609 4676 4699
refl 4662
law 4701
subst 4666 4661 4609 4700 4702
+ 4634 1
+ 4632 4690
= 4704 4705
* 364 364
* 127 4707
* 17 4708
+ 4709 5
+ 4710 1
+ 4709 8
= 4711 4712
all 4713
spec 23 4607 798
spec 4714 4608 4715
spec 4706 5 4716
subst 4660 4662 4610 4703 4717
refl 4655
law 4719
subst 4659 4654 4610 4718 4720
+ 4635 1
+ 4629 4704
= 4722 4723
* 17 3786
+ 4725 5
+ 4726 1
+ 4725 8
= 4727 4728
all 4729
spec 23 4604 798
spec 4730 4620 4731
spec 4724 5 4732
subst 4653 4655 4611 4721 4733
refl 4648
law 4735
subst 4652 4647 4611 4734 4736
+ 4636 1
+ 4627 4722
= 4738 4739
* 112 364
* 17 4741
+ 4742 5
+ 4743 1
+ 4742 8
= 4744 4745
all 4746
spec 23 4602 798
spec 4747 4621 4748
spec 4740 5 4749
subst 4646 4648 4612 4737 4750
refl 4641
law 4752
subst 4645 4640 4612 4751 4753
+ 4637 1
+ 4625 4738
= 4755 4756
+ 4677 1
+ 4603 8
= 4758 4759
all 4760
spec 23 64 798
spec 4761 4622 4762
spec 4757 5 4763
subst 4639 4641 4613 4754 4764
= 4617 42
= 4616 1
+ 4604 17
+ 64 4768
+ 51 112
* 4769 4770
+ 4629 112
+ 4625 4772
* 4773 4107
= 4774 1
+ 64 4602
+ 4776 4621
+ 4625 4627
+ 4778 1
+ 4625 4651
= 4779 4780
spec 4761 4602 4762
spec 4781 4621 4782
* 64 4770
* 4768 4770
+ 4784 4785
* 4625 4107
* 4772 4107
+ 4787 4788
= 4789 1
+ 4776 4785
+ 4778 4788
= 4792 4779
= 4788 1
+ 4604 4607
+ 4795 4608
+ 4629 4632
+ 4797 1
+ 4629 4665
= 4798 4799
spec 4730 4607 4731
spec 4800 4608 4801
* 4604 4770
* 17 4770
+ 4803 4804
* 4629 4107
* 112 4107
+ 4806 4807
= 4808 1
+ 4795 4804
+ 4797 4807
= 4811 4798
= 4807 1
+ 3961 4603
* 112 51
+ 4815 4628
= 4816 4683
spec 53 17 798
refl 4814
law 4819
subst 4817 3961 17 4818 4820
* 112 216
+ 4815 238
= 4822 4823
* 127 8
* 127 5
+ 4826 4472
= 4825 4827
all 4828
spec 74 17 798
spec 4829 51 4830
spec 4824 112 4831
subst 4813 4814 4608 4821 4832
refl 4810
law 4834
subst 4812 4804 4608 4833 4835
+ 1 4807
= 4808 4837
= 4806 1
* 4604 51
* 4604 112
+ 4840 4841
* 4629 51
* 4629 127
+ 4843 4844
= 4845 1
+ 4604 4841
+ 4629 4844
= 4848 4658
= 4844 1
* 4603 112
* 1 4851
* 4628 127
* 5 4853
= 4854 59
* 4628 1
* 112 4472
= 4856 4857
* 4826 1
* 127 59
= 4859 4860
all 4861
spec 86 17 798
spec 4862 112 4863
spec 4858 112 4864
refl 4852
law 4866
subst 4855 4851 4606 4865 4867
* 4629 1
* 5 4856
= 4869 4870
spec 85 4603 4469
spec 4871 112 4872
subst 4850 4852 4607 4868 4873
refl 4847
law 4875
subst 4849 4841 4607 4874 4876
+ 1 4844
= 4845 4878
spec 53 4604 798
refl 4842
law 4881
subst 4879 4840 4604 4880 4882
subst 4846 4847 4795 4877 4883
* 4629 216
+ 4843 4869
= 4885 4886
* 4725 8
* 4725 5
* 4725 1
+ 4889 4890
= 4888 4891
all 4892
spec 74 4604 798
spec 4893 51 4894
spec 4887 112 4895
subst 4839 4842 4795 4884 4896
refl 4805
law 4898
subst 4838 4803 4795 4897 4899
subst 4809 4810 4796 4836 4900
* 4772 1
+ 4869 238
= 4902 4903
* 4726 1
+ 4890 59
= 4905 4906
all 4907
spec 80 4604 798
spec 4908 17 4909
spec 4904 4770 4910
subst 4794 4805 4796 4901 4911
subst 4794 4796 4621 4802 4912
refl 4791
law 4914
subst 4793 4785 4621 4913 4915
+ 1 4788
= 4789 4917
= 4787 1
* 64 51
* 64 112
+ 4920 4921
* 4625 51
* 4625 127
+ 4923 4924
= 4925 1
+ 64 4921
+ 4625 4924
= 4928 4644
* 4625 1
* 5 70
= 4930 4931
spec 85 5 4469
spec 4932 112 4933
refl 4927
law 4935
subst 4929 4921 4602 4934 4936
+ 1 4924
= 4925 4938
spec 53 64 798
refl 4922
law 4941
subst 4939 4920 64 4940 4942
subst 4926 4927 4776 4937 4943
* 4625 216
+ 4923 4930
= 4945 4946
* 4603 8
* 4603 5
* 4603 1
+ 4949 4950
= 4948 4951
all 4952
spec 74 64 798
spec 4953 51 4954
spec 4947 112 4955
subst 4919 4922 4776 4944 4956
refl 4786
law 4958
subst 4918 4784 4776 4957 4959
subst 4790 4791 4777 4916 4960
* 4773 1
+ 4930 4902
= 4962 4963
* 4677 1
+ 4950 59
= 4965 4966
all 4967
spec 80 64 798
spec 4968 4768 4969
spec 4964 4770 4970
subst 4775 4786 4777 4961 4971
subst 4775 4777 4623 4783 4972
* 4769 283
* 4773 561
= 4975 4962
= 561 1
+ 112 51
spec 4364 51 4365
= 1 4139
= 4139 1
+ 112 0
s 4982
= 4146 193
add0 112
law 4985
refl 4983
law 4987
subst 4984 4982 112 4986 4988
addS 112 0
law 4990
subst 4981 4983 283 4989 4991
refl 4978
law 4993
subst 4980 4978 283 4992 4994
subst 4977 4978 4770 4979 4995
refl 4974
law 4997
subst 4976 283 4770 4996 4998
* 1 561
= 4616 5000
= 4615 1
+ 64 4604
+ 5003 17
+ 4625 4629
+ 5005 1
+ 4625 4658
= 5006 5007
spec 4761 4604 4762
spec 5008 17 5009
= 4615 1536
= 4614 1
* 1 4668
* 5 25
+ 4625 59
= 5014 5015
spec 73 5 4012
spec 5016 4603 5017
= 4614 59
= 4597 1
= 4597 42
= 4472 4464
spec 66 112 798
spec 5022 17 5023
refl 445
law 5025
subst 5021 348 4603 5024 5026
subst 5020 4677 4668 4686 5027
refl 448
law 5029
subst 5019 445 4668 5028 5030
subst 5012 5013 5003 5018 5031
refl 449
law 5033
subst 5011 448 5003 5032 5034
subst 5002 5004 4769 5010 5035
refl 450
law 5037
subst 5001 449 4769 5036 5038
subst 4767 4974 4771 4999 5039
subst 4767 4771 4623 4973 5040
refl 451
law 5042
subst 4766 450 4623 5041 5043
subst 4619 4624 4613 4765 5044
subst 4618 451 4613 5045 5043
+ 4607 4668
+ 4604 5047
+ 4602 5048
+ 64 5049
+ 17 5050
+ 17 4628
+ 4632 5052
+ 4629 5053
+ 4627 5054
+ 4625 5055
+ 112 5056
= 5057 1
+ 17 5049
+ 64 5059
+ 112 5055
+ 4625 5061
= 5062 4644
= 5061 1
+ 17 5048
+ 4602 5065
+ 112 5054
+ 4627 5067
= 5068 4651
= 5067 1
+ 17 5047
+ 4604 5071
+ 112 5053
+ 4629 5073
= 5074 4658
= 5073 1
+ 4607 4669
+ 112 5052
+ 4632 5078
= 5079 4665
refl 5077
law 5081
subst 5080 4669 4609 4676 5082
+ 112 4665
+ 4632 113
= 5084 5085
spec 4673 4607 4674
spec 5086 4668 5087
subst 5076 5077 4610 5083 5088
refl 5072
law 5090
subst 5075 5071 4610 5089 5091
+ 112 4658
+ 4629 113
= 5093 5094
spec 4673 4604 4674
spec 5095 5047 5096
subst 5070 5072 4611 5092 5097
refl 5066
law 5099
subst 5069 5065 4611 5098 5100
+ 112 4651
+ 4627 113
= 5102 5103
spec 4673 4602 4674
spec 5104 5048 5105
subst 5064 5066 4612 5101 5106
refl 5060
law 5108
subst 5063 5059 4612 5107 5109
+ 112 4644
+ 4625 113
= 5111 5112
spec 4673 64 4674
spec 5113 5049 5114
subst 5058 5060 4613 5110 5115
= 4599 113
= 4598 1
* 1 112
+ 1 5119
+ 51 5120
* 5121 4668
* 5 127
+ 5 5123
+ 51 5124
* 5125 5052
= 5126 1
+ 4602 4795
+ 64 5128
+ 4668 5129
+ 4627 4797
+ 4625 5131
+ 5052 5132
= 5133 1
+ 4607 4603
+ 4604 5135
+ 4602 5136
+ 64 5137
+ 5 5138
+ 4632 4628
+ 4629 5140
+ 4627 5141
+ 4625 5142
+ 17 5143
= 5144 1
+ 5 5137
+ 64 5146
+ 17 5142
+ 4625 5148
= 5149 4644
= 5148 1
+ 5 5136
+ 4602 5152
+ 17 5141
+ 4627 5154
= 5155 4651
= 5154 1
+ 5 5135
+ 4604 5158
+ 17 5140
+ 4629 5160
= 5161 4658
+ 17 4665
+ 4632 25
= 5163 5164
spec 4217 4607 4218
spec 5165 4603 5166
refl 5159
law 5168
subst 5162 5158 5047 5167 5169
+ 17 4658
+ 4629 25
= 5171 5172
spec 4217 4604 4218
spec 5173 5135 5174
subst 5157 5159 5048 5170 5175
refl 5153
law 5177
subst 5156 5152 5048 5176 5178
+ 17 4651
+ 4627 25
= 5180 5181
spec 4217 4602 4218
spec 5182 5136 5183
subst 5151 5153 5049 5179 5184
refl 5147
law 5186
subst 5150 5146 5049 5185 5187
+ 17 4644
+ 4625 25
= 5189 5190
spec 4217 64 4218
spec 5191 5137 5192
subst 5145 5147 5050 5188 5193
+ 4603 5129
+ 5 5195
+ 4628 5132
+ 17 5197
= 5198 25
= 5197 1
+ 4603 5128
+ 64 5201
+ 4628 5131
+ 4625 5203
= 5204 4644
= 5203 1
+ 4603 4795
+ 4602 5207
+ 4628 4797
+ 4627 5209
= 5210 4651
= 5209 1
+ 4603 4607
+ 4604 5213
+ 4628 4632
+ 4629 5215
= 5216 4658
spec 4684 4607 4685
refl 5214
law 5219
subst 5217 5213 5135 5218 5220
+ 4628 4658
+ 4629 4682
= 5222 5223
+ 3786 8
+ 3786 1
+ 5 5226
= 5225 5227
all 5228
spec 34 4603 798
spec 5229 4604 5230
spec 5224 4607 5231
subst 5212 5214 5136 5221 5232
refl 5208
law 5234
subst 5211 5207 5136 5233 5235
+ 4628 4651
+ 4627 4682
= 5237 5238
spec 5229 4602 5230
spec 5239 4795 5240
subst 5206 5208 5137 5236 5241
refl 5202
law 5243
subst 5205 5201 5137 5242 5244
+ 4628 4644
+ 4625 4682
= 5246 5247
spec 5229 64 5230
spec 5248 5128 5249
subst 5200 5202 5138 5245 5250
refl 5196
law 5252
subst 5199 5195 5138 5251 5253
+ 5052 1
+ 17 4682
= 5255 5256
spec 3864 4603 3865
spec 5257 5129 5258
subst 5134 5196 5139 5254 5259
subst 5134 5139 5050 5194 5260
* 51 4668
* 5120 4668
+ 5262 5263
* 51 5052
* 5124 5052
+ 5265 5266
= 5267 1
+ 4668 5263
+ 5052 5266
= 5270 5255
= 5266 1
+ 4602 4607
+ 5003 5273
+ 4627 4632
+ 5005 5275
= 5276 1
+ 4604 5273
+ 64 5278
+ 4629 5275
+ 4625 5280
= 5281 4644
+ 4629 4651
+ 4627 4658
= 5283 5284
+ 4725 1
+ 5 5286
= 4728 5287
all 5288
spec 34 4604 798
spec 5289 4602 5290
spec 5285 4607 5291
refl 5279
law 5293
subst 5282 5278 5128 5292 5294
spec 5008 5273 5009
subst 5277 5279 5129 5295 5296
* 5119 4668
+ 5013 5298
* 5 5052
* 5123 5052
+ 5300 5301
= 5302 1
+ 5003 5298
+ 5005 5301
= 5305 5006
= 5301 1
* 5119 5
* 5119 4603
+ 5308 5309
* 5123 17
* 5123 4628
+ 5311 5312
= 5313 1
+ 4602 5309
+ 4627 5312
= 5316 4651
= 5312 1
* 112 4603
* 1 5319
* 127 4628
* 5 5321
= 5322 59
= 5321 1
* 348 112
* 4596 127
= 5326 4464
refl 5325
law 5328
subst 5327 348 4603 5024 5329
= 1 5326
* 4596 1
* 127 238
= 5332 5333
all 4486
spec 86 112 798
spec 5335 17 5336
spec 5334 112 5337
subst 5331 5325 5319 5338 5329
subst 5324 5325 4851 5330 5339
subst 5324 4851 4606 4865 5340
refl 5320
law 5342
subst 5323 5319 4606 5341 5343
* 5123 1
* 5 4472
= 5345 5346
spec 85 112 4469
spec 5347 4603 5348
subst 5318 5320 4607 5344 5349
refl 5315
law 5351
subst 5317 5309 4607 5350 5352
+ 1 5312
= 5313 5354
= 5311 1
* 1 148
* 5 146
= 5358 59
spec 5022 5 5023
refl 5357
law 5361
subst 5359 148 4601 5360 5362
spec 5347 5 5348
subst 5356 5357 4602 5363 5364
refl 5310
law 5366
subst 5355 5308 4602 5365 5367
subst 5314 5315 5273 5353 5368
* 5123 25
+ 5311 5345
= 5370 5371
* 17 364
* 5373 8
* 5373 5
* 5373 1
+ 5375 5376
= 5374 5377
all 5378
spec 74 5119 798
spec 5379 5 5380
spec 5372 4603 5381
subst 5307 5310 5273 5369 5382
refl 5304
law 5384
subst 5306 5298 5273 5383 5385
+ 1 5301
= 5302 5387
refl 5299
law 5389
subst 5388 5013 5003 5018 5390
subst 5303 5304 5274 5386 5391
* 5124 1
+ 59 5345
= 5393 5394
spec 79 5119 4038
spec 5395 4668 5396
subst 5272 5299 5274 5392 5397
subst 5272 5274 5129 5297 5398
refl 5269
law 5400
subst 5271 5263 5129 5399 5401
+ 1 5266
= 5267 5403
= 5265 1
* 51 4603
+ 4434 5406
* 51 4628
+ 3497 5408
= 5409 1
+ 5 5406
+ 17 5408
= 5412 25
spec 56 4603 798
refl 5411
law 5415
subst 5413 5406 4603 5414 5416
+ 1 5408
= 5409 5418
spec 56 5 798
refl 5407
law 5421
subst 5419 4434 5 5420 5422
subst 5410 5411 4668 5417 5423
* 51 25
+ 3497 55
= 5425 5426
* 51 8
+ 4434 55
= 5428 5429
all 5430
spec 74 51 798
spec 5431 5 5432
spec 5427 4603 5433
subst 5405 5407 4668 5424 5434
refl 5264
law 5436
subst 5404 5262 4668 5435 5437
subst 5268 5269 5130 5402 5438
* 5125 1
+ 55 5393
= 5440 5441
spec 4130 5120 4131
spec 5442 4668 5443
subst 5127 5264 5130 5439 5444
subst 5127 5130 5050 5261 5445
* 5121 445
* 5125 4597
= 5448 5440
refl 5447
law 5450
subst 5449 445 4668 5028 5451
* 1 4597
= 4598 5453
= 666 1
+ 5120 51
+ 5124 51
= 5457 1
+ 51 5119
+ 1 5459
+ 5 216
+ 51 8
= 5461 5462
spec 34 1 798
spec 33 51 5464
spec 5463 5119 5465
+ 5119 51
+ 1 5467
+ 5123 51
+ 5 5469
= 5470 8
+ 5123 1
+ 1 5123
= 5472 5473
spec 15 5119 798
spec 5474 51 5475
refl 5468
law 5477
subst 5471 5467 5459 5476 5478
+ 5124 1
+ 5 5472
= 5480 5481
spec 22 5119 3907
spec 5482 51 5483
subst 5458 5468 5460 5479 5484
subst 5458 5460 5121 5466 5485
s 5120
= 1 5457
+ 5120 0
s 5489
+ 5124 0
s 5491
= 5492 193
add0 5120
law 5494
refl 5490
law 5496
subst 5493 5489 5120 5495 5497
addS 5120 0
law 5499
subst 5458 5490 5487 5498 5500
refl 5456
law 5502
subst 5488 5456 5487 5501 5503
= 666 193
= 568 1
* 4770 1
* 4107 5
= 5508 1
+ 55 238
+ 4434 4826
= 5511 1
+ 1 238
+ 5 4826
= 5514 8
spec 5022 1 5023
refl 5513
law 5517
subst 5515 238 5119 5516 5518
+ 1 4826
= 5511 5520
refl 5510
law 5522
subst 5521 55 1 4531 5523
subst 5512 5513 5120 5519 5524
* 4107 1
+ 55 4472
= 5526 5527
spec 4130 112 4131
spec 5528 1 5529
subst 5509 5510 5120 5525 5530
= 568 64
refl 288
law 5533
subst 5532 283 4770 4996 5534
subst 5506 5507 5120 5531 5535
refl 444
law 5537
subst 5505 288 5120 5536 5538
subst 5455 5487 5456 5504 5539
subst 5455 5456 5121 5486 5540
refl 446
law 5542
subst 5454 444 5121 5541 5543
subst 5118 5447 5122 5452 5544
subst 5118 5122 5050 5446 5545
refl 447
law 5547
subst 5117 446 5050 5546 5548
subst 4600 5051 4613 5116 5549
subst 4600 4613 451 5046 5550
gen 5551
gen 5552
gen 5553
gen 5554
mp 456 4595 5555
intro 5556
imp 423 3317
all 5558
imp 5559 89
all 5560
imp 5561 89
imp 204 5562
all 5563
spec 5563 1 798
spec 92 1 798
mp 92 5565 5566
intro 5567
imp 287 3317
all 5569
imp 5570 89
all 5571
imp 5572 89
imp 379 5573
imp 5563 5574
all 5575
= 7 0
imp 5577 89
all 5578
imp 5579 89
imp 5580 434
all 5581
imp 5582 89
all 5583
imp 5584 89
imp 97 5585
ind 5563
* 6 112
s 5588
* 5589 1
* 303 0
s 5591
= 5590 5592
imp 5593 89
all 5594
imp 5595 89
imp 5580 5596
all 5597
spec 5583 0 798
spec 181 1 798
imp 97 186
imp 1773 5601
= 665 17
imp 5603 89
all 5604
imp 5605 89
imp 108 1813
imp 5606 5607
all 5608
spec 125 193 798
spec 5609 0 5610
spec 5602 1 5611
mp 5580 5612 798
spec 97 1 798
mp 97 5613 5614
mp 180 5600 5615
intro 5616
dne 5617
intro 5618
gen 5619
mp 5598 5599 5620
intro 5621
intro 5622
mp 5586 5587 5623
spec 2489 5 2490
mp 102 5625 2492
mp 379 5626 798
mp 204 798 5627
= 7 561
imp 5629 89
all 5630
imp 5631 89
* 1922 17
s 5633
= 3325 5634
imp 5635 89
all 5636
imp 5637 89
imp 5632 5638
all 5639
imp 5640 89
all 5641
imp 5642 89
* 384 5
= 5644 3540
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
= 169 112
imp 5651 89
all 5652
imp 5653 89
= 113 112
imp 5655 89
all 5656
imp 5657 89
* 514 5
= 5659 3551
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 3308 5666
imp 3478 5667
imp 1920 5668
imp 1913 5669
imp 1414 1970
imp 229 5671
all 5672
* 685 5
s 3583
= 5674 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 379 5682
imp 2059 5683
imp 5673 5684
imp 1966 5685
all 5686
= 216 519
imp 5688 89
all 5689
imp 5690 89
= 59 690
imp 5692 89
all 5693
imp 5694 89
imp 363 5695
imp 229 5696
all 5697
* 1180 5
* 754 1
s 5700
= 5699 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 379 5708
imp 375 5709
imp 5698 5710
imp 5691 5711
all 5712
all 5713
spec 400 112 798
spec 5714 17 5715
spec 5687 17 5716
spec 5670 5 5717
mp 359 5718 798
mp 371 5719 798
spec 92 17 798
mp 5658 5720 5721
mp 5654 5722 798
= 7 563
imp 5724 89
all 5725
imp 5726 89
* 3672 17
s 5728
= 3698 5729
imp 5730 89
all 5731
imp 5732 89
imp 5727 5733
all 5734
imp 5735 89
all 5736
imp 5737 89
= 7 1331
imp 5739 89
all 5740
imp 5741 89
* 2233 1
* 2267 17
s 5744
= 5743 5745
imp 5746 89
all 5747
imp 5748 89
imp 5742 5749
all 5750
imp 5751 89
all 5752
imp 5753 89
* 127 5729
+ 5755 17
* 3672 5756
s 5757
= 3698 5758
imp 5759 89
all 5760
imp 5761 89
imp 5727 5762
all 5763
* 17 3540
+ 5765 1
spec 5752 5766 798
* 1180 1
= 5768 5
imp 5769 89
all 5770
imp 5771 89
s 3776
* 3374 5773
* 112 5773
+ 5775 5
* 1922 5776
s 5777
= 1 5758
* 3672 1
s 5780
* 127 5781
+ 5782 1
* 3672 5783
s 5784
* 3674 5781
= 5785 5786
* 2267 1
s 5788
* 5 5789
+ 5790 1
* 2267 5791
s 5792
* 2267 5
s 5794
* 5795 5789
= 5793 5796
all 5797
spec 411 1922 798
spec 5798 112 5799
spec 5787 5 5800
refl 5778
law 5802
subst 5779 5778 5774 5801 5803
= 1 127
imp 5805 89
* 3674 5729
= 3698 5807
imp 5808 89
all 5809
imp 5810 89
* 2267 364
s 5812
= 5768 5813
imp 5814 89
all 5815
imp 5816 89
* 5813 5
= 5768 5818
imp 5819 89
all 5820
imp 5821 89
imp 5817 5822
= 3631 17
imp 5824 89
all 5825
imp 5826 89
= 3631 69
imp 5828 89
all 5829
imp 5830 89
imp 5827 5831
all 5832
* 193 512
s 5834
spec 249 5835 798
spec 5833 3374 5836
spec 5823 5773 5837
= 7 364
imp 5839 89
all 5840
imp 5841 89
= 5743 5813
imp 5843 89
all 5844
imp 5845 89
imp 937 5846
spec 5847 1 798
spec 209 127 3260
spec 252 1 798
spec 251 127 5850
mp 5727 5851 798
mp 1221 5849 5852
mp 5806 5853 798
mp 5842 5848 5854
mp 3702 5838 5855
mp 5811 798 5856
intro 5857
* 2267 112
s 5859
* 5813 5860
= 5743 5861
imp 5862 89
all 5863
imp 5864 89
subst 804 1 127 798 959
* 1331 690
s 5867
* 5868 1
= 5869 5
imp 5870 89
all 5871
imp 5872 89
* 5773 3374
= 1 5807
* 3674 1
* 1 3674
= 5876 5877
spec 66 3374 798
spec 5878 5773 5879
refl 5774
law 5881
subst 5875 5774 5874 5880 5882
* 563 519
s 5884
* 5885 1
= 5886 5729
imp 5887 89
all 5888
imp 5889 89
= 5869 5860
imp 5891 89
all 5892
imp 5893 89
* 5860 5
= 5869 5895
imp 5896 89
all 5897
imp 5898 89
imp 5894 5899
* 1546 759
s 5901
* 5902 1
= 5903 17
imp 5904 89
all 5905
imp 5906 89
= 5903 69
imp 5908 89
all 5909
imp 5910 89
imp 5907 5911
all 5912
* 561 512
s 5914
spec 249 5915 798
spec 5913 5773 5916
spec 5900 3374 5917
* 5915 17
= 5919 5773
spec 5888 17 798
mp 5920 5921 798
intro 5922
mp 5890 5918 5923
subst 5873 5874 5774 5883 5924
subst 5865 127 1 5866 5925
mp 5811 798 5926
intro 5927
mp 5806 5858 5928
intro 5929
dne 5930
subst 5772 5774 5778 5804 5931
intro 5932
gen 5933
mp 5764 5767 5934
intro 5935
mp 5754 798 5936
intro 5937
gen 5938
mp 5647 798 5939
intro 5940
dne 5941
mp 5738 798 5942
intro 5943
gen 5944
mp 5650 5723 5945
intro 5946
dne 5947
mp 5643 798 5948
intro 5949
gen 5950
mp 5561 5628 5951
intro 5952
dne 5953
intro 5954
intro 5955
gen 5956
mp 5576 5624 5957
mp 5564 5568 5958
intro 5959
intro 5960
gen 5961
gen 5962
mp 443 5557 5963
intro 5964
s 148
* 17 5966
+ 5967 5
* 112 5968
s 5969
= 5970 1
* 17 17
* 5 5972
* 1 5973
* 1 17
+ 5975 4625
+ 5974 5976
+ 51 5977
s 348
* 5979 5966
= 1 5980
= 5980 1
+ 51 4625
+ 51 5975
* 5983 5984
+ 51 4603
+ 51 4601
* 5986 5987
= 5988 1
+ 5974 4625
+ 5984 5990
* 5 4606
+ 5992 4603
+ 5987 5993
= 5994 1
+ 5975 5990
+ 51 5996
+ 4601 5993
+ 51 5998
= 5999 216
+ 5992 1
+ 4601 6001
+ 4601 1
+ 5992 6003
= 6002 6004
+ 4626 8
+ 4626 1
+ 5 6007
= 6006 6008
all 6009
spec 34 5975 798
spec 6010 5974 6011
spec 6005 4625 6012
refl 5997
law 6014
subst 6000 5996 5977 6013 6015
+ 5987 1
+ 51 6003
= 6017 6018
+ 4126 1
= 6020 5462
all 6021
spec 23 51 798
spec 6022 5975 6023
spec 6019 5990 6024
subst 5995 5997 5978 6016 6025
* 51 5984
* 4625 5984
+ 6027 6028
* 51 5987
* 4603 5987
+ 6030 6031
= 6032 1
+ 5984 6028
+ 5987 6031
= 6035 6017
= 6031 1
+ 4625 5974
+ 4603 1
+ 1 4603
= 6039 6040
spec 15 4625 798
spec 6041 5974 6042
* 4625 5975
+ 4923 6044
* 4603 51
* 4603 4601
+ 6046 6047
= 6048 1
+ 4625 6044
+ 4603 6047
= 6051 6039
= 6047 1
* 1 5972
* 5 6054
* 5 4605
* 17 6056
= 6057 1
* 64 5972
spec 4932 5972 4933
* 59 5972
* 69 4605
* 1 4605
= 6062 6063
= 70 5975
spec 66 5 798
spec 6065 1 6066
refl 6061
law 6068
subst 6064 59 64 6067 6069
= 1 6062
* 148 1
* 112 59
= 6072 6073
all 6074
spec 86 5 798
spec 6075 1 6076
spec 84 5972 6077
subst 6071 6061 6055 6078 6069
subst 6058 6061 6059 6070 6079
subst 6058 6059 5974 6060 6080
* 17 5975
* 5 6082
* 112 4601
* 17 6084
= 6085 70
= 6084 1
* 5975 17
* 4601 1
* 5 238
= 6089 6090
spec 85 17 4469
spec 6091 17 6092
* 70 17
* 148 112
= 6095 5119
= 238 5119
spec 66 17 798
spec 6097 1 6098
refl 6094
law 6100
subst 6096 70 5975 6099 6101
= 1 6095
spec 4862 1 4863
spec 6074 17 6104
subst 6103 6094 6082 6105 6101
subst 6087 6094 6088 6102 6106
subst 6087 6088 6054 6093 6107
refl 6083
law 6109
subst 6086 6082 6054 6108 6110
* 17 238
= 4950 6112
spec 6075 17 6076
spec 6113 5975 6114
subst 6053 6083 6055 6111 6115
subst 6053 6055 5974 6081 6116
refl 6050
law 6118
subst 6052 6044 5974 6117 6119
+ 1 6047
= 6048 6121
spec 53 4625 798
refl 6045
law 6124
subst 6122 4923 4625 6123 6125
subst 6049 6050 6038 6120 6126
* 4603 216
+ 6046 4950
= 6128 6129
* 4628 8
* 4628 5
+ 6132 4856
= 6131 6133
all 6134
spec 74 4625 798
spec 6135 51 6136
spec 6130 5975 6137
subst 6037 6045 6038 6127 6138
subst 6037 6038 5990 6043 6139
refl 6034
law 6141
subst 6036 6028 5990 6140 6142
+ 1 6031
= 6032 6144
= 6030 1
* 51 51
* 51 5975
+ 6147 6148
* 51 4601
+ 6147 6150
= 6151 1
+ 51 6148
+ 51 6150
= 6154 216
spec 56 5975 798
refl 6153
law 6157
subst 6155 6148 5975 6156 6158
+ 1 6150
= 6151 6160
spec 56 51 798
refl 6149
law 6163
subst 6161 6147 51 6162 6164
subst 6152 6153 5984 6159 6165
* 51 216
+ 6147 55
= 6167 6168
spec 5431 51 5432
spec 6169 5975 6170
subst 6146 6149 5984 6166 6171
refl 6029
law 6173
subst 6145 6027 5984 6172 6174
subst 6033 6034 5991 6143 6175
* 5986 1
+ 55 4950
= 6177 6178
spec 4130 4625 4131
spec 6179 5984 6180
subst 5989 6029 5991 6176 6181
subst 5989 5991 5978 6026 6182
* 5983 402
* 5986 5966
= 6185 6177
= 5966 1
+ 5975 51
+ 1 4601
= 6003 6189
spec 15 5975 798
spec 6190 51 6191
s 5975
+ 4601 51
= 1 6194
= 6194 1
+ 5975 0
s 6197
+ 4601 0
s 6199
= 6200 193
add0 5975
law 6202
refl 6198
law 6204
subst 6201 6197 5975 6203 6205
addS 5975 0
law 6207
subst 6196 6198 6193 6206 6208
refl 6188
law 6210
subst 6195 6188 6193 6209 6211
= 5966 193
refl 402
law 6214
subst 6213 70 5975 6099 6215
subst 6187 6193 6188 6212 6216
subst 6187 6188 5984 6192 6217
refl 6184
law 6219
subst 6186 402 5984 6218 6220
* 1 5966
= 5980 6222
= 5979 1
+ 4625 51
spec 6041 51 6042
s 4625
+ 4603 51
= 1 6228
= 6228 1
+ 4625 0
s 6231
+ 4603 0
s 6233
= 6234 193
add0 4625
law 6236
refl 6232
law 6238
subst 6235 6231 4625 6237 6239
addS 4625 0
law 6241
subst 6230 6232 6227 6240 6242
refl 6225
law 6244
subst 6229 6225 6227 6243 6245
= 5979 193
spec 6097 5 6098
refl 407
law 6249
subst 6247 69 4625 6248 6250
subst 6224 6227 6225 6246 6251
subst 6224 6225 5983 6226 6252
refl 408
law 6254
subst 6223 407 5983 6253 6255
subst 5982 6184 5985 6221 6256
subst 5982 5985 5978 6183 6257
subst 5981 408 5978 6258 6255
+ 5977 51
+ 4601 4603
+ 5992 6261
+ 6262 51
= 6263 1
+ 51 5976
+ 5974 6265
+ 5992 216
+ 51 6001
= 6267 6268
* 17 4631
+ 6270 8
+ 6270 1
+ 5 6272
= 6271 6273
all 6274
spec 34 5974 798
spec 6275 51 6276
spec 6269 5976 6277
+ 5976 51
+ 5974 6279
+ 6261 51
+ 5992 6281
= 6282 6001
= 6281 1
+ 5975 5983
+ 4601 216
= 6286 6018
spec 6010 51 6011
spec 6287 4625 6288
+ 5975 6225
+ 4601 6228
= 6291 6003
refl 6290
law 6293
subst 6292 6225 5983 6226 6294
+ 6261 1
+ 4601 6039
= 6296 6297
+ 4626 5
+ 6299 1
= 6300 6006
all 6301
spec 23 5975 798
spec 6302 4625 6303
spec 6298 51 6304
subst 6284 6290 6285 6295 6305
subst 6284 6285 6265 6289 6306
refl 6280
law 6308
subst 6283 6279 6265 6307 6309
+ 6262 1
+ 5992 6296
= 6311 6312
+ 6270 5
+ 6314 1
= 6315 6271
all 6316
spec 23 5974 798
spec 6317 5976 6318
spec 6313 51 6319
subst 6264 6280 6266 6310 6320
subst 6264 6266 5978 6278 6321
s 5977
= 1 6263
+ 5977 0
s 6325
+ 6262 0
s 6327
= 6328 193
add0 5977
law 6330
refl 6326
law 6332
subst 6329 6325 5977 6331 6333
addS 5977 0
law 6335
subst 6264 6326 6323 6334 6336
refl 6260
law 6338
subst 6324 6260 6323 6337 6339
= 5970 193
= 5969 1
* 1 4625
+ 6343 5
+ 1 6344
* 17 6345
* 5 4603
+ 6347 17
+ 5 6348
* 112 6349
= 6350 1
* 17 6344
+ 70 6352
* 112 6348
+ 148 6354
= 6355 1
+ 5975 6352
+ 4601 6354
= 6358 6003
= 6354 1
* 17 6343
+ 6361 69
* 112 6347
+ 6363 348
= 6364 1
+ 5974 69
+ 5992 348
= 6367 6001
refl 6366
law 6369
subst 6368 69 4625 6248 6370
+ 1 348
= 6364 6372
= 6363 1
* 17 4625
* 1 6375
* 5 5319
= 6377 59
= 5319 1
* 4625 17
spec 6113 17 6114
* 69 17
= 5325 5119
refl 6382
law 6384
subst 6383 69 4625 6248 6385
= 1 5325
* 348 1
* 112 70
= 6388 6389
spec 4862 5 4863
spec 6390 17 6391
subst 6387 6382 6375 6392 6385
subst 6379 6382 6380 6386 6393
subst 6379 6380 5973 6381 6394
refl 6376
law 6396
subst 6378 6375 5973 6395 6397
* 5975 4625
spec 6091 4625 6092
* 70 4625
* 148 4603
= 6402 4604
refl 6401
law 6404
subst 6403 70 5975 6099 6405
= 1 6402
spec 6074 4625 6104
subst 6407 6401 6361 6408 6405
subst 6374 6401 6399 6406 6409
subst 6374 6399 6376 6400 6410
subst 6374 6376 5974 6398 6411
refl 6362
law 6413
subst 6373 6361 5974 6412 6414
subst 6365 6366 5990 6371 6415
+ 6347 1
* 112 6417
+ 6363 238
= 6418 6419
spec 4829 6343 4830
spec 6420 5 6421
subst 6360 6362 5990 6416 6422
refl 6357
law 6424
subst 6359 6352 5990 6423 6425
+ 1 6354
= 6355 6427
refl 6353
law 6429
subst 6428 70 5975 6099 6430
subst 6356 6357 5996 6426 6431
spec 4829 1 4830
spec 3974 6344 6433
subst 6351 6353 5996 6432 6434
subst 6351 5996 5977 6013 6435
= 5969 238
= 5968 1
+ 6344 1
+ 6348 5
= 6440 1
+ 6343 13
+ 6347 8
+ 5 6417
= 6443 6444
* 17 4628
+ 6446 8
+ 6446 1
+ 5 6448
= 6447 6449
all 6450
spec 34 6343 798
spec 6451 1 6452
spec 6445 5 6453
+ 6343 8
+ 6347 18
= 6456 6417
refl 6455
law 6458
subst 6457 8 13 4175 6459
+ 6348 1
+ 6347 25
= 6461 6462
+ 6446 5
+ 6464 1
= 6465 6447
all 6466
spec 23 6343 798
spec 6467 5 6468
spec 6463 1 6469
subst 6441 6455 6442 6460 6470
subst 6441 6442 6345 6454 6471
= 5968 13
= 5967 1
* 5 5984
* 17 5987
= 6476 1
+ 5 6343
spec 3286 6343 3287
* 5 5975
+ 3958 6480
* 17 4601
+ 3961 6482
= 6483 1
+ 5 6480
+ 17 6482
= 6486 25
= 6482 1
* 64 17
spec 4932 17 4933
* 59 17
* 69 112
= 6492 5119
refl 6491
law 6494
subst 6493 59 64 6067 6495
= 1 6492
spec 84 17 6077
subst 6497 6491 6480 6498 6495
subst 6488 6491 6489 6496 6499
subst 6488 6489 6343 6490 6500
refl 6485
law 6502
subst 6487 6480 6343 6501 6503
+ 1 6482
= 6483 6505
refl 6481
law 6507
subst 6506 3958 5 3984 6508
subst 6484 6485 6478 6504 6509
spec 3991 5975 3992
subst 6477 6481 6478 6510 6511
subst 6477 6478 6344 6479 6512
= 5967 70
refl 403
law 6515
subst 6514 402 5984 6218 6516
subst 6474 6475 6344 6513 6517
refl 404
law 6519
subst 6473 403 6344 6518 6520
subst 6438 6439 6345 6472 6521
refl 405
law 6523
subst 6437 404 6345 6522 6524
subst 6342 6346 5977 6436 6525
refl 406
law 6527
subst 6341 405 5977 6526 6528
subst 5971 6323 6260 6340 6529
subst 5971 6260 5978 6322 6530
subst 5971 5978 408 6259 6531
gen 6532
gen 6533
gen 6534
mp 412 5965 6535
intro 6536
* 770 5
* 5915 1
s 6539
= 6538 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
= 58 364
imp 6548 89
all 6549
spec 1919 193 798
spec 220 1 798
mp 220 6551 6552
= 113 127
imp 6554 89
all 6555
imp 6556 89
imp 635 186
imp 1735 6558
spec 5609 17 5610
spec 6559 112 6560
+ 193 5
= 6562 17
spec 421 5 798
+ 6 17
= 6565 1
+ 51 13
+ 168 5
= 1 6568
= 6568 1
+ 51 17
+ 6571 5
= 6572 1
+ 51 18
= 6574 216
refl 5462
law 6576
subst 6575 8 13 4175 6577
+ 6571 1
+ 51 25
= 6579 6580
spec 6022 5 6023
spec 6581 1 6582
subst 6573 5462 6567 6578 6583
= 6568 13
= 168 1
+ 5 51
spec 3286 51 3287
+ 17 51
= 1 6589
= 6589 1
+ 5 0
s 6592
+ 17 0
s 6594
= 6595 193
add0 5
law 6597
refl 6593
law 6599
subst 6596 6592 5 6598 6600
addS 5 0
law 6602
subst 6591 6593 6 6601 6603
refl 6587
law 6605
subst 6590 6587 6 6604 6606
subst 6586 6587 4126 6588 6607
refl 7
law 6609
subst 6585 6 4126 6608 6610
subst 6570 6020 6567 6584 6611
subst 6569 7 6567 6612 6610
+ 216 5
spec 6022 1 6023
spec 6021 5 6615
= 6565 42
= 6 1
+ 1 51
spec 15 1 798
spec 14 51 6620
= 1 6587
= 6587 1
+ 1 0
s 6624
= 6593 193
add0 1
law 6627
refl 6625
law 6629
subst 6626 6624 1 6628 6630
addS 1 0
law 6632
subst 6623 6625 193 6631 6633
refl 6619
law 6635
subst 6622 6619 193 6634 6636
subst 6618 6619 216 6621 6637
refl 6562
law 6639
subst 6617 193 216 6638 6640
subst 6566 6614 6567 6616 6641
subst 6566 6567 7 6613 6642
subst 6566 7 17 798 6643
mp 6563 6564 6644
intro 6645
mp 423 6561 6646
mp 6557 6647 798
mp 3308 6553 6648
* 818 5
s 5886
= 6650 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
* 770 1
* 769 769
* 769 6660
s 6661
= 6659 6662
imp 6663 89
all 6664
= 216 769
imp 6666 89
all 6667
imp 6668 89
spec 346 380 798
= 216 568
imp 6671 89
all 6672
imp 6673 89
imp 229 6674
imp 3486 6675
spec 236 168 798
spec 6676 364 6677
mp 3482 6678 3518
mp 1966 6679 798
mp 6669 6670 6680
* 847 5
s 5869
= 6682 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
* 561 17
* 561 817
* 6691 6692
+ 6693 5
* 818 6694
= 6695 6651
imp 6696 89
all 6697
imp 6698 89
* 283 5
* 283 769
* 6700 6701
+ 6702 1
spec 6688 6703 798
* 770 6703
* 5915 6702
s 6706
= 6705 6707
spec 6697 6702 798
= 6695 1
* 770 6702
+ 6711 6659
* 818 6693
+ 6713 6650
= 6714 1
+ 6711 6662
* 817 817
* 817 6717
s 6718
+ 6713 6719
= 6720 1
* 513 6702
s 6722
+ 6711 6723
* 1974 6693
s 6725
+ 6713 6726
= 6727 1
+ 770 513
* 6729 6702
s 6730
+ 818 1974
* 6732 6693
s 6733
* 1 6693
s 6735
= 6734 6736
= 1 5885
= 5885 1
+ 283 168
* 6740 512
s 6741
+ 561 283
* 6743 519
s 6744
= 6745 1
+ 769 513
s 6747
= 1 6732
+ 818 1
+ 817 1
s 6751
= 6750 6752
spec 11 769 798
spec 6753 513 6754
refl 6729
law 6756
subst 6749 6729 6748 6755 6757
= 6745 193
* 6743 1
+ 571 288
= 6760 6761
+ 563 5
* 6763 1
+ 2721 59
= 6764 6765
all 6766
spec 80 283 798
spec 6767 168 6768
spec 6762 512 6769
refl 6742
law 6771
subst 6759 6741 6747 6770 6772
subst 6746 6748 6729 6758 6773
* 1 519
s 6775
= 5885 6776
+ 283 17
s 6778
= 1 6743
addS 283 17
law 6781
refl 6740
law 6783
subst 6780 6740 6779 6782 6784
= 563 193
+ 561 112
= 1 6787
refl 6778
law 6789
subst 6788 6778 127 798 6790
refl 561
law 6792
subst 6786 127 6778 6791 6793
subst 4138 6779 6740 6785 6794
refl 5915
law 6796
subst 6777 561 6740 6795 6797
subst 6739 6742 6729 6774 6798
subst 6738 5915 6729 6799 6797
refl 6731
law 6801
subst 6737 6729 5915 6800 6802
+ 6711 6722
s 6804
+ 6713 6725
s 6806
= 6807 193
= 1 6733
* 6732 1
* 818 1
* 1974 1
+ 6811 6812
= 6810 6813
+ 847 5
* 6815 1
* 847 1
+ 6817 59
= 6816 6818
all 6819
spec 80 770 798
spec 6820 513 6821
spec 6814 6702 6822
refl 6730
law 6824
subst 6809 6730 6804 6823 6825
refl 6805
law 6827
subst 6808 6804 6730 6826 6828
addS 6711 6722
law 6830
subst 6728 6805 6731 6829 6831
subst 6728 6731 6707 6803 6832
+ 6713 193
= 6720 6834
= 1 6725
= 6725 1
* 168 6700
* 512 6701
* 6838 6839
* 519 6692
* 1 6841
= 6842 6718
* 283 6691
= 1 6844
= 6844 1
* 168 5
* 283 6847
* 283 17
* 561 6849
= 6850 571
refl 6848
law 6852
subst 6851 6847 512 798 6853
+ 6347 4601
+ 4625 6855
+ 5 6856
= 1 6850
= 6850 1
+ 5 4625
* 4770 6860
* 4107 4608
= 6862 1
+ 6860 6855
+ 4608 1
+ 17 6039
= 6865 6866
spec 3864 4625 3865
spec 6867 6855 6868
* 51 6860
* 112 6860
+ 6870 6871
* 51 4608
* 127 4608
+ 6873 6874
= 6875 1
+ 6860 6871
+ 4608 6874
= 6878 6865
= 6874 1
+ 4601 6347
+ 1 4626
= 6007 6882
spec 15 4601 798
spec 6883 6347 6884
* 112 4625
+ 148 6886
* 127 4603
+ 146 6888
= 6889 1
+ 4601 6886
+ 4626 6888
= 6892 6007
= 6888 1
* 5 348
* 17 4596
= 6896 70
refl 6895
law 6898
subst 6897 348 4603 5024 6899
* 4601 17
* 4626 1
* 17 4472
= 6902 6903
spec 6075 112 6076
spec 6904 17 6905
* 148 17
* 146 112
= 6908 5119
refl 6907
law 6910
subst 6909 148 4601 5360 6911
= 1 6908
* 146 1
* 127 70
= 6914 6915
spec 5335 5 5336
spec 6916 17 6917
subst 6913 6907 6886 6918 6911
subst 6894 6907 6901 6912 6919
subst 6894 6901 6895 6906 6920
subst 6894 6895 6347 6900 6921
refl 6891
law 6923
subst 6893 6886 6347 6922 6924
+ 1 6888
= 6889 6926
refl 6887
law 6928
subst 6927 148 4601 5360 6929
subst 6890 6891 6881 6925 6930
* 127 25
+ 146 4472
= 6932 6933
* 364 8
+ 4474 4123
= 6935 6936
all 6937
spec 74 112 798
spec 6938 5 6939
spec 6934 4625 6940
subst 6880 6887 6881 6931 6941
subst 6880 6881 6855 6885 6942
refl 6877
law 6944
subst 6879 6871 6855 6943 6945
+ 1 6874
= 6875 6947
= 6873 1
* 51 4625
+ 4434 6950
+ 3497 5406
= 6952 1
+ 5 6950
+ 17 5406
= 6955 25
spec 56 4625 798
refl 6954
law 6958
subst 6956 6950 4625 6957 6959
+ 1 5406
= 6952 6961
refl 6951
law 6963
subst 6962 4434 5 5420 6964
subst 6953 6954 6860 6960 6965
spec 5427 4625 5433
subst 6949 6951 6860 6966 6967
refl 6872
law 6969
subst 6948 6870 6860 6968 6970
subst 6876 6877 6864 6946 6971
spec 5528 6860 5529
subst 6863 6872 6864 6972 6973
subst 6863 6864 6857 6869 6974
* 4770 6847
* 4107 6849
= 6977 5526
= 6849 1
* 6571 5
* 4770 17
= 6981 1
+ 4434 69
+ 3497 348
= 6984 1
+ 5 69
+ 17 348
= 6987 25
refl 6986
law 6989
subst 6988 69 4625 6248 6990
= 6984 6372
refl 6983
law 6993
subst 6992 4434 5 5420 6994
subst 6985 6986 6860 6991 6995
= 5507 5510
spec 4130 17 4131
spec 6997 5 6998
subst 6982 6983 6860 6996 6999
= 6849 5975
= 283 1
spec 1537 51 1538
= 1 4978
= 4978 1
= 4983 193
add0 17
law 7007
refl 6595
law 7009
subst 7006 6594 17 7008 7010
addS 17 0
law 7012
subst 7005 6595 168 7011 7013
refl 6589
law 7015
subst 7004 6589 168 7014 7016
subst 7002 6589 6571 7003 7017
refl 6847
law 7019
subst 7001 168 6571 7018 7020
subst 6979 6980 6860 7000 7021
refl 6976
law 7023
subst 6978 6847 6860 7022 7024
* 1 6849
= 6850 7026
subst 7027 283 4770 4996 6853
subst 6859 6976 6861 7025 7028
subst 6859 6861 6857 6975 7029
subst 6858 6848 6857 7030 6853
+ 5 4601
* 6571 7032
+ 17 4626
* 4770 7034
= 7035 1
+ 4625 6347
+ 7032 7037
+ 4603 6446
+ 7034 7039
= 7040 1
+ 4601 7037
+ 5 7042
+ 4626 7039
+ 17 7044
= 7045 25
= 7044 1
+ 4625 6881
+ 4626 6446
+ 4603 7049
= 7050 6039
refl 7048
law 7052
subst 7051 6881 6855 6885 7053
+ 4626 6039
+ 4603 6007
= 7055 7056
+ 4741 8
+ 4741 1
+ 5 7059
= 7058 7060
all 7061
spec 34 4601 798
spec 7062 4625 7063
spec 7057 6347 7064
subst 7047 7048 6856 7054 7065
refl 7043
law 7067
subst 7046 7042 6856 7066 7068
+ 7034 1
+ 17 6007
= 7070 7071
spec 3864 4601 3865
spec 7072 7037 7073
subst 7041 7043 6857 7069 7074
* 51 7032
* 17 7032
+ 7076 7077
* 51 7034
* 112 7034
+ 7079 7080
= 7081 1
+ 7032 7077
+ 7034 7080
= 7084 7070
= 7080 1
+ 69 6482
* 112 4626
+ 348 7088
= 7089 1
+ 4625 6482
+ 4603 7088
= 7092 6039
= 7088 1
* 4625 112
spec 6113 112 6114
* 348 127
= 7097 4464
refl 6492
law 7099
subst 7098 69 4625 6248 7100
= 1 7097
spec 6390 112 6391
subst 7102 6492 6482 7103 7100
subst 7094 6492 7095 7101 7104
subst 7094 7095 6347 7096 7105
refl 7091
law 7107
subst 7093 6482 6347 7106 7108
+ 1 7088
= 7089 7110
refl 7087
law 7112
subst 7111 69 4625 6248 7113
subst 7090 7091 7037 7109 7114
* 112 25
+ 348 238
= 7116 7117
spec 4829 5 4830
spec 7118 4601 7119
subst 7086 7087 7037 7115 7120
refl 7083
law 7122
subst 7085 7077 7037 7121 7123
+ 1 7080
= 7081 7125
= 7079 1
+ 4434 6150
* 51 4626
+ 3497 7129
= 7130 1
+ 5 6150
+ 17 7129
= 7133 25
spec 56 4601 798
refl 7132
law 7136
subst 7134 6150 4601 7135 7137
+ 1 7129
= 7130 7139
refl 7128
law 7141
subst 7140 4434 5 5420 7142
subst 7131 7132 7032 7138 7143
spec 5427 4601 5433
subst 7127 7128 7032 7144 7145
refl 7078
law 7147
subst 7126 7076 7032 7146 7148
subst 7082 7083 7038 7124 7149
spec 6997 7032 6998
subst 7036 7078 7038 7150 7151
subst 7036 7038 6857 7075 7152
* 6571 6700
* 4770 6691
= 7155 5507
= 6691 1
* 4770 5
* 4107 17
= 7159 1
+ 4434 148
+ 3497 146
= 7162 1
+ 5 148
+ 17 146
= 7165 25
refl 7164
law 7167
subst 7166 148 4601 5360 7168
+ 1 146
= 7162 7170
refl 7161
law 7172
subst 7171 4434 5 5420 7173
subst 7163 7164 7032 7169 7174
spec 5528 5 5529
subst 7160 7161 7032 7175 7176
= 6691 5975
refl 6700
law 7179
subst 7178 283 4770 4996 7180
subst 7157 7158 7032 7177 7181
refl 7154
law 7183
subst 7156 6700 7032 7182 7184
* 1 6691
= 6844 7186
refl 6838
law 7188
subst 7187 168 6571 7018 7189
subst 6846 7154 7033 7185 7190
subst 6846 7033 6857 7153 7191
subst 6846 6857 6848 7031 7192
subst 6846 6848 769 6854 7193
subst 6845 6838 769 7194 7189
* 817 1
= 7196 6718
= 1 6841
= 6841 1
* 512 283
* 7200 769
* 519 561
* 7202 817
* 1 817
= 7203 7204
* 519 1
= 7206 6775
spec 66 512 798
spec 7207 283 7208
refl 7201
law 7210
subst 7205 7200 769 7209 7211
= 1 7203
* 7202 1
* 519 571
= 7214 7215
* 690 5
* 7217 1
* 690 59
= 7218 7219
all 7220
spec 86 512 798
spec 7221 283 7222
spec 7216 769 7223
subst 7213 7201 6839 7224 7211
subst 7199 7201 6660 7212 7225
refl 6839
law 7227
subst 7198 6839 6660 7226 7228
refl 6661
law 7230
subst 7197 6660 6839 7229 7231
subst 6843 769 6838 7195 7232
* 6691 1
* 1974 7234
* 6844 7206
= 7235 7236
* 3600 59
* 690 1
* 568 7239
= 7238 7240
all 7241
* 2717 59
* 1160 70
= 7243 7244
all 7245
all 7246
spec 354 168 798
spec 7247 512 7248
spec 7242 6700 7249
spec 7237 6701 7250
subst 6837 6840 6661 7233 7251
refl 6722
law 7253
subst 6836 6722 6661 7252 7254
refl 6716
law 7256
subst 6835 6661 6722 7255 7257
subst 6721 6724 6707 6833 7258
+ 6713 1
= 6714 7260
refl 6712
law 7262
subst 7261 6659 6662 798 7263
subst 6715 6716 6707 7259 7264
+ 6693 1
* 818 7266
+ 6713 6811
= 7267 7268
* 847 8
+ 6682 6817
= 7270 7271
all 7272
spec 74 770 798
spec 7273 6702 7274
spec 7269 1 7275
subst 6710 6712 6707 7265 7276
mp 6708 6709 7277
intro 7278
mp 6699 6704 7279
intro 7280
mp 6690 798 7281
intro 7282
gen 7283
mp 6665 6681 7284
intro 7285
dne 7286
mp 6658 798 7287
intro 7288
gen 7289
mp 6550 6649 7290
intro 7291
dne 7292
mp 6547 798 7293
intro 7294
gen 7295
mp 378 798 7296
intro 7297
dne 7298
intro 7299
intro 7300
intro 7301
intro 7302
gen 7303
gen 7304
gen 7305
gen 7306
mp 401 6537 7307
intro 7308
* 4596 69
= 7310 1
* 112 83
* 112 69
* 127 7313
= 7314 1
* 112 4931
* 146 148
= 1 7317
spec 6916 70 6917
refl 350
law 7320
subst 7318 350 7316 7319 7321
= 7314 4472
= 7313 1
* 17 148
= 1 7325
= 7325 1
= 7325 70
refl 4931
law 7329
subst 7328 70 5975 6099 7330
subst 7327 6480 6343 6501 7331
subst 7326 4931 6343 7332 7330
* 17 64
= 6886 1
* 1 69
= 6895 59
refl 7336
law 7338
subst 7337 69 4625 6248 7339
* 5975 5
spec 6091 5 6092
* 70 5
= 6907 5975
refl 7343
law 7345
subst 7344 70 5975 6099 7346
= 1 6907
spec 6074 5 6104
subst 7348 7343 7334 7349 7346
subst 7335 7343 7341 7347 7350
subst 7335 7341 7336 7342 7351
subst 7335 7336 6343 7340 7352
= 7313 238
refl 83
law 7355
subst 7354 59 64 6067 7356
subst 7324 7334 6343 7353 7357
subst 7324 6343 4931 7333 7358
refl 7312
law 7360
subst 7323 83 4931 7359 7361
subst 7315 7316 350 7322 7362
spec 5334 59 5337
subst 7311 7312 350 7363 7364
gen 7365
gen 7366
gen 7367
gen 7368
mp 355 7309 7369
intro 7370
spec 337 1 798
mp 229 7372 798
* 168 1
* 17 5972
s 7375
= 7374 7376
imp 7377 89
all 7378
imp 7379 89
s 59
* 6 7381
= 7382 341
spec 7378 7381 798
s 64
* 193 7385
* 1 1
* 1 7387
s 7388
= 7386 7389
subst 2247 5 193 798 2249
s 6
* 6 5
s 7393
* 7392 7394
= 7395 1
+ 7387 7388
+ 7387 7397
+ 7387 7398
+ 1 7399
+ 1 7400
+ 1 7401
+ 51 7402
+ 51 7403
* 193 193
* 193 7405
s 7406
* 6 6
* 6 7408
s 7409
= 1 7410
= 7410 1
+ 7403 51
+ 339 340
+ 339 7414
+ 339 7415
+ 5 7416
+ 5 7417
+ 5 7418
+ 51 7419
+ 7420 51
= 7421 1
+ 7402 51
+ 51 7423
+ 7419 51
+ 51 7425
= 7426 216
= 7425 1
+ 51 7401
+ 1 7429
spec 5463 7401 5465
+ 7401 51
+ 1 7432
+ 7418 51
+ 5 7434
= 7435 8
= 7434 1
+ 51 7400
+ 1 7438
spec 5463 7400 5465
+ 7400 51
+ 1 7441
+ 7417 51
+ 5 7443
= 7444 8
= 7443 1
+ 51 7399
+ 1 7447
spec 5463 7399 5465
+ 7399 51
+ 1 7450
+ 7416 51
+ 5 7452
= 7453 8
= 7452 1
+ 51 7398
+ 7387 7456
+ 339 216
+ 339 1
+ 51 7459
= 7458 7460
+ 5972 8
+ 5972 1
+ 5 7463
= 7462 7464
all 7465
spec 34 7387 798
spec 7466 51 7467
spec 7461 7398 7468
+ 7398 51
+ 7387 7470
+ 7415 51
+ 339 7472
= 7473 7459
= 7472 1
+ 51 7397
+ 7387 7476
spec 7461 7397 7468
+ 7397 51
+ 7387 7479
+ 7414 51
+ 339 7481
= 7482 7459
= 7481 1
+ 51 7388
+ 7387 7485
spec 7461 7388 7468
+ 7388 51
+ 7387 7488
+ 340 51
+ 339 7490
= 7491 7459
+ 340 1
+ 1 340
= 7493 7494
spec 15 7388 798
spec 7495 51 7496
refl 7489
law 7498
subst 7492 7488 7485 7497 7499
+ 7414 1
+ 339 7493
= 7501 7502
+ 5972 5
+ 7504 1
= 7505 7462
all 7506
spec 23 7387 798
spec 7507 7388 7508
spec 7503 51 7509
subst 7484 7489 7486 7500 7510
subst 7484 7486 7476 7487 7511
refl 7480
law 7513
subst 7483 7479 7476 7512 7514
+ 7415 1
+ 339 7501
= 7516 7517
spec 7507 7397 7508
spec 7518 51 7519
subst 7475 7480 7477 7515 7520
subst 7475 7477 7456 7478 7521
refl 7471
law 7523
subst 7474 7470 7456 7522 7524
+ 7416 1
+ 339 7516
= 7526 7527
spec 7507 7398 7508
spec 7528 51 7529
subst 7455 7471 7457 7525 7530
subst 7455 7457 7447 7469 7531
refl 7451
law 7533
subst 7454 7450 7447 7532 7534
+ 7417 1
+ 5 7526
= 7536 7537
spec 22 7399 3907
spec 7538 51 7539
subst 7446 7451 7448 7535 7540
subst 7446 7448 7438 7449 7541
refl 7442
law 7543
subst 7445 7441 7438 7542 7544
+ 7418 1
+ 5 7536
= 7546 7547
spec 22 7400 3907
spec 7548 51 7549
subst 7437 7442 7439 7545 7550
subst 7437 7439 7429 7440 7551
refl 7433
law 7553
subst 7436 7432 7429 7552 7554
+ 7419 1
+ 5 7546
= 7556 7557
spec 22 7401 3907
spec 7558 51 7559
subst 7428 7433 7430 7555 7560
subst 7428 7430 7403 7431 7561
refl 7424
law 7563
subst 7427 7423 7403 7562 7564
+ 7420 1
+ 51 7556
= 7566 7567
spec 6022 7402 6023
spec 7568 51 7569
subst 7422 7424 7404 7565 7570
s 7403
= 1 7421
+ 7403 0
s 7574
+ 7420 0
s 7576
= 7577 193
add0 7403
law 7579
refl 7575
law 7581
subst 7578 7574 7403 7580 7582
addS 7403 0
law 7584
subst 7422 7575 7572 7583 7585
refl 7413
law 7587
subst 7573 7413 7572 7586 7588
= 7410 193
= 7409 1
+ 1 7387
+ 1 7592
+ 51 7593
* 216 7594
+ 5 339
+ 5 7596
+ 51 7597
* 4126 7598
= 7599 1
+ 1 7398
+ 7594 7601
+ 5 7415
+ 7598 7603
= 7604 1
+ 7593 7601
+ 51 7606
+ 7597 7603
+ 51 7608
= 7609 216
= 7608 1
+ 7592 7601
+ 1 7612
+ 7596 7603
+ 5 7614
= 7615 8
= 7614 1
+ 7387 7601
+ 1 7618
+ 339 7603
+ 5 7620
= 7621 8
+ 339 8
+ 5 7459
= 7623 7624
spec 7466 1 7467
spec 7625 7398 7626
refl 7619
law 7628
subst 7622 7618 7400 7627 7629
+ 7596 1
= 7631 7624
spec 22 7387 3907
spec 7632 7601 7633
subst 7617 7619 7401 7630 7634
refl 7613
law 7636
subst 7616 7612 7401 7635 7637
+ 7597 1
+ 5 7631
= 7639 7640
spec 22 7592 3907
spec 7641 7601 7642
subst 7611 7613 7402 7638 7643
refl 7607
law 7645
subst 7610 7606 7402 7644 7646
+ 7598 1
+ 51 7639
= 7648 7649
spec 6022 7593 6023
spec 7650 7601 7651
subst 7605 7607 7403 7647 7652
* 51 7594
* 1 7594
+ 7654 7655
* 51 7598
* 5 7598
+ 7657 7658
= 7659 1
+ 7594 7655
+ 7598 7658
= 7662 7648
= 7658 1
* 1 7593
+ 52 7665
* 5 7597
+ 3958 7667
= 7668 1
+ 1 7665
+ 5 7667
= 7671 8
= 7667 1
* 1 7592
+ 7387 7674
* 5 7596
+ 339 7676
= 7677 7459
* 5 8
+ 339 59
= 7679 7680
spec 73 1 4012
spec 7681 7387 7682
refl 7675
law 7684
subst 7678 7674 7397 7683 7685
spec 7681 7592 7682
subst 7673 7675 7398 7686 7687
refl 7670
law 7689
subst 7672 7665 7398 7688 7690
+ 1 7667
= 7668 7692
refl 7666
law 7694
subst 7693 52 1 4020 7695
subst 7669 7670 7601 7691 7696
spec 4027 7593 4028
subst 7664 7666 7601 7697 7698
refl 7661
law 7700
subst 7663 7655 7601 7699 7701
+ 1 7658
= 7659 7703
= 7657 1
* 51 7593
+ 6147 7706
* 51 7597
+ 6147 7708
= 7709 1
+ 51 7706
+ 51 7708
= 7712 216
= 7708 1
* 51 7592
+ 55 7715
* 51 7596
+ 4434 7717
= 7718 1
+ 1 7715
+ 5 7717
= 7721 8
= 7717 1
* 51 7387
+ 55 7724
* 51 339
+ 4434 7726
= 7727 1
+ 1 7724
+ 5 7726
= 7730 8
spec 56 7387 798
refl 7729
law 7733
subst 7731 7724 7387 7732 7734
+ 1 7726
= 7727 7736
refl 7725
law 7738
subst 7737 55 1 4531 7739
subst 7728 7729 7592 7735 7740
spec 5431 1 5432
spec 5430 7387 7742
subst 7723 7725 7592 7741 7743
refl 7720
law 7745
subst 7722 7715 7592 7744 7746
+ 1 7717
= 7718 7748
refl 7716
law 7750
subst 7749 55 1 4531 7751
subst 7719 7720 7593 7747 7752
spec 5430 7592 7742
subst 7714 7716 7593 7753 7754
refl 7711
law 7756
subst 7713 7706 7593 7755 7757
+ 1 7708
= 7709 7759
refl 7707
law 7761
subst 7760 6147 51 6162 7762
subst 7710 7711 7594 7758 7763
spec 6169 7593 6170
subst 7705 7707 7594 7764 7765
refl 7656
law 7767
subst 7704 7654 7594 7766 7768
subst 7660 7661 7602 7702 7769
spec 4130 1 4131
spec 4129 7594 7771
subst 7600 7656 7602 7770 7772
subst 7600 7602 7403 7653 7773
* 216 7405
* 4126 7408
= 7776 4127
= 7408 1
* 216 216
* 4126 4126
= 7780 1
+ 216 7592
spec 6021 7592 6615
* 1 216
+ 6167 7784
* 51 4126
* 5 4126
+ 7786 7787
= 7788 1
+ 216 7784
+ 4126 7787
= 7791 6020
= 7787 1
+ 52 7387
+ 3958 339
+ 1 339
= 7795 7796
refl 7794
law 7798
subst 7797 52 1 4020 7799
spec 4027 1 4028
subst 7793 7794 7592 7800 7801
refl 7790
law 7803
subst 7792 7784 7592 7802 7804
+ 1 7787
= 7788 7806
= 7786 1
+ 6147 4434
= 7809 1
+ 51 55
+ 51 4434
= 7812 216
refl 7811
law 7814
subst 7813 55 1 4531 7815
+ 1 4434
= 7809 7817
refl 6168
law 7819
subst 7818 6147 51 6162 7820
subst 7810 7811 216 7816 7821
spec 6169 1 6170
subst 7808 6168 216 7822 7823
refl 7785
law 7825
subst 7807 6167 216 7824 7826
subst 7789 7790 7782 7805 7827
spec 4129 216 7771
subst 7781 7785 7782 7828 7829
subst 7781 7782 7594 7783 7830
* 216 193
* 4126 6
= 7833 4127
refl 7832
law 7835
subst 7834 193 216 6638 7836
* 1 6
= 7408 7838
refl 7405
law 7840
subst 7839 193 216 6638 7841
subst 7778 7832 7779 7837 7842
subst 7778 7779 7594 7831 7843
refl 7775
law 7845
subst 7777 7405 7594 7844 7846
* 1 7408
= 7409 7848
refl 7406
law 7850
subst 7849 193 216 6638 7851
subst 7591 7775 7595 7847 7852
subst 7591 7595 7403 7774 7853
refl 7407
law 7855
subst 7590 7406 7403 7854 7856
subst 7412 7572 7413 7589 7857
subst 7412 7413 7404 7571 7858
subst 7411 7407 7404 7859 7856
+ 51 216
+ 51 7592
* 7861 7862
+ 51 4126
+ 51 7596
* 7864 7865
= 7866 1
+ 1 7601
+ 51 7868
+ 7862 7869
+ 5 7603
+ 51 7871
+ 7865 7872
= 7873 1
+ 7592 7869
+ 51 7875
+ 7596 7872
+ 51 7877
= 7878 216
= 7877 1
+ 7387 7869
+ 1 7881
+ 339 7872
+ 5 7883
= 7884 8
= 7883 1
+ 7387 7868
+ 51 7887
+ 339 7871
+ 51 7889
= 7890 216
= 7889 1
spec 7625 7601 7626
subst 7892 7619 7401 7630 7893
refl 7888
law 7895
subst 7891 7887 7401 7894 7896
spec 7461 7868 7468
subst 7886 7888 7429 7897 7898
refl 7882
law 7900
subst 7885 7881 7429 7899 7901
spec 7632 7869 7633
subst 7880 7882 7430 7902 7903
subst 7880 7430 7403 7431 7904
refl 7876
law 7906
subst 7879 7875 7403 7905 7907
+ 7865 1
+ 51 7631
= 7909 7910
spec 6022 7592 6023
spec 7911 7869 7912
subst 7874 7876 7404 7908 7913
* 51 7862
* 216 7862
+ 7915 7916
* 51 7865
* 4126 7865
+ 7918 7919
= 7920 1
+ 7862 7916
+ 7865 7919
= 7923 7909
= 7919 1
+ 1 7397
+ 7862 7926
+ 5 7414
+ 7865 7928
= 7929 1
+ 7592 7926
+ 51 7931
+ 7596 7928
+ 51 7933
= 7934 216
= 7933 1
+ 7387 7926
+ 1 7937
+ 339 7928
+ 5 7939
= 7940 8
spec 7625 7397 7626
refl 7938
law 7943
subst 7941 7937 7601 7942 7944
spec 7632 7926 7633
subst 7936 7938 7868 7945 7946
refl 7932
law 7948
subst 7935 7931 7868 7947 7949
spec 7911 7926 7912
subst 7930 7932 7869 7950 7951
* 1 7862
+ 7915 7953
* 5 7865
+ 7918 7955
= 7956 1
+ 7862 7953
+ 7865 7955
= 7959 7909
= 7955 1
+ 52 7674
+ 3958 7676
= 7963 1
+ 1 7674
+ 5 7676
= 7966 8
refl 7965
law 7968
subst 7967 7674 7397 7683 7969
+ 1 7676
= 7963 7971
refl 7962
law 7973
subst 7972 52 1 4020 7974
subst 7964 7965 7926 7970 7975
spec 4027 7592 4028
subst 7961 7962 7926 7976 7977
refl 7958
law 7979
subst 7960 7953 7926 7978 7980
+ 1 7955
= 7956 7982
= 7918 1
+ 6147 7715
+ 6147 7717
= 7986 1
+ 51 7715
+ 51 7717
= 7989 216
refl 7988
law 7991
subst 7990 7715 7592 7744 7992
= 7986 7748
refl 7985
law 7995
subst 7994 6147 51 6162 7996
subst 7987 7988 7862 7993 7997
spec 6169 7592 6170
subst 7984 7985 7862 7998 7999
refl 7954
law 8001
subst 7983 7915 7862 8000 8002
subst 7957 7958 7927 7981 8003
spec 4129 7862 7771
subst 7925 7954 7927 8004 8005
subst 7925 7927 7869 7952 8006
refl 7922
law 8008
subst 7924 7916 7869 8007 8009
+ 1 7919
= 7920 8011
refl 7917
law 8013
subst 8012 7915 7862 8000 8014
subst 7921 7922 7870 8010 8015
* 7864 1
+ 55 4127
= 8017 8018
spec 4130 216 4131
spec 8019 7862 8020
subst 7867 7917 7870 8016 8021
subst 7867 7870 7404 7914 8022
* 193 1
s 8024
* 7861 8025
* 7864 7394
= 8027 8017
= 7394 1
+ 7592 51
+ 7596 51
= 8031 1
+ 51 7387
+ 1 8033
spec 5463 7387 5465
+ 7387 51
+ 1 8036
+ 339 51
+ 5 8038
= 8039 8
= 7459 7796
spec 15 7387 798
spec 8041 51 8042
refl 8037
law 8044
subst 8040 8036 8033 8043 8045
spec 7632 51 7633
subst 8032 8037 8034 8046 8047
subst 8032 8034 7862 8035 8048
s 7592
= 1 8031
+ 7592 0
s 8052
+ 7596 0
s 8054
= 8055 193
add0 7592
law 8057
refl 8053
law 8059
subst 8056 8052 7592 8058 8060
addS 7592 0
law 8062
subst 8032 8053 8050 8061 8063
refl 8030
law 8065
subst 8051 8030 8050 8064 8066
= 7394 193
= 7393 1
* 216 1
* 4126 5
= 8071 1
+ 55 7387
+ 4434 339
= 8074 7796
refl 8073
law 8076
subst 8075 55 1 4531 8077
spec 4129 1 7771
subst 8072 8073 7592 8078 8079
= 7393 64
refl 8024
law 8082
subst 8081 193 216 6638 8083
subst 8069 8070 7592 8080 8084
refl 8025
law 8086
subst 8068 8024 7592 8085 8087
subst 8029 8050 8030 8067 8088
subst 8029 8030 7862 8049 8089
refl 8026
law 8091
subst 8028 8025 7862 8090 8092
* 1 7394
= 7395 8094
s 193
= 7392 1
+ 216 51
+ 4126 51
= 8099 1
+ 51 6619
+ 51 6587
= 8102 216
refl 8101
law 8104
subst 8103 6619 216 6621 8105
spec 6021 51 6615
subst 8100 8101 7861 8106 8107
s 216
= 1 8099
+ 216 0
s 8111
+ 4126 0
s 8113
= 8114 193
add0 216
law 8116
refl 8112
law 8118
subst 8115 8111 216 8117 8119
addS 216 0
law 8121
subst 8100 8112 8109 8120 8122
refl 8098
law 8124
subst 8110 8098 8109 8123 8125
= 7392 193
refl 8096
law 8128
subst 8127 193 216 6638 8129
subst 8097 8109 8098 8126 8130
subst 8097 8098 7861 8108 8131
* 8096 8025
refl 8133
law 8134
subst 8095 8096 7861 8132 8135
subst 7396 8026 7863 8093 8136
subst 7396 7863 7404 8023 8137
subst 7396 7404 7407 7860 8138
subst 7390 193 5 7391 8139
mp 7383 7384 8140
intro 8141
mp 7380 798 8142
intro 8143
gen 8144
mp 196 7373 8145
intro 8146
dne 8147
intro 8148
gen 8149
mp 347 7371 8150
intro 8151
spec 198 1 798
= 0 1
imp 8154 89
imp 229 8155
spec 189 0 798
spec 8156 1 8157
mp 229 8158 798
subst 804 1 0 798 959
mp 8154 8159 8160
intro 8161
mp 192 8153 8162
intro 8163
gen 8164
mp 338 8152 8165
intro 8166
imp 316 89
all 8168
= 2510 17
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 616 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
* 193 5
spec 300 8180 798
spec 8179 17 8181
imp 624 89
all 8183
imp 8184 89
spec 8183 1 798
imp 2517 624
* 381 1
+ 8188 5
= 8189 512
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 1382 8194
imp 8195 89
imp 8196 1788
all 8197
= 309 519
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 307 8203
imp 8204 89
= 519 318
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 307 8210
imp 8211 89
imp 8205 8212
all 8213
all 8214
spec 329 112 798
spec 8215 17 8216
spec 8198 5 8217
spec 8187 1 8218
mp 316 8219 798
mp 325 8186 8220
intro 8221
mp 8185 798 8222
intro 8223
gen 8224
mp 8169 8182 8225
intro 8226
dne 8227
gen 8228
gen 8229
gen 8230
mp 336 8167 8231
intro 8232
mp 315 798 2656
intro 8234
dne 8235
mp 307 798 8236
mp 313 798 798
intro 8238
intro 8239
mp 315 798 8240
intro 8241
dne 8242
spec 464 1 798
= 364 1
= 1 2669
subst 8246 309 127 798 2680
subst 8245 309 318 2681 8247
mp 319 8244 8248
intro 8249
mp 466 798 8250
intro 8251
gen 8252
mp 312 8243 8253
intro 8254
dne 8255
mp 322 8237 8256
intro 8257
intro 8258
gen 8259
gen 8260
gen 8261
gen 8262
mp 330 8233 8263
intro 8264
= 289 168
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 287 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 299 8275
all 8276
= 7 168
imp 8278 89
all 8279
imp 8280 89
+ 7374 5
= 8282 0
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
ind 299
+ 58 0
= 8294 0
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 220 8299
imp 8300 89
spec 8290 0 798
mp 220 798 6552
* 193 0
+ 8304 0
= 8305 0
spec 8296 0 798
* 6 0
+ 8308 0
= 8309 1
mul0 193
law 8311
add0 8304
law 8313
subst 8310 8304 0 8312 8314
mp 8306 8307 8315
intro 8316
mp 8298 8303 8317
intro 8318
mp 8301 8302 8319
intro 8320
mp 8292 8293 8321
+ 571 5
= 8323 283
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 5632 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
mp 293 798 798
intro 8334
intro 8335
mp 295 798 8336
intro 8337
dne 8338
+ 2721 5
= 8340 561
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 5727 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
= 6 283
imp 8351 89
s 168
+ 8353 1
= 8354 561
imp 8355 89
all 8356
imp 8357 89
+ 571 168
= 8359 283
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
spec 8348 6 798
imp 6586 89
s 283
+ 8369 1
= 8370 5
imp 8371 89
all 8372
imp 8373 89
imp 8368 8374
imp 1813 8375
spec 210 6 798
spec 8376 283 8377
mp 1756 8378 798
mp 8352 8379 798
mp 8358 798 8380
+ 288 6
= 8382 168
spec 8361 1 798
+ 568 168
= 8385 1
s 289
s 2703
= 8388 193
refl 8387
law 8390
subst 8389 289 17 798 8391
addS 288 5
law 8393
subst 8386 8387 168 8392 8394
mp 8383 8384 8395
intro 8396
mp 8363 8381 8397
intro 8398
mp 8366 8367 8399
intro 8400
mp 8350 798 8401
intro 8402
+ 571 0
= 8404 283
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 3486 8409
imp 8410 89
spec 8348 0 798
spec 220 112 798
mp 3486 798 8413
* 283 193
+ 8415 0
= 8416 168
spec 8406 193 798
+ 3153 0
= 8419 1
+ 288 283
= 2993 1
+ 64 1
+ 64 168
= 8423 8424
= 1 561
= 1 168
refl 6
law 8428
subst 8427 6 283 798 8429
refl 283
law 8431
subst 8426 283 6 8430 8432
+ 58 6
refl 8434
law 8435
subst 8425 6 283 8433 8436
subst 8422 8382 168 8395 8437
mulS 283 1
law 8439
add0 8415
law 8441
subst 8420 8415 8421 8440 8442
subst 8420 8421 168 8438 8443
mp 8417 8418 8444
intro 8445
mp 8408 8414 8446
intro 8447
mp 8411 8412 8448
intro 8449
mp 8350 798 8450
intro 8451
mp 8352 8403 8452
intro 8453
dne 8454
mp 8350 798 8455
intro 8456
gen 8457
mp 292 8339 8458
intro 8459
dne 8460
intro 8461
mp 295 798 2882
intro 8463
dne 8464
mp 287 8462 8465
mp 8333 798 8466
intro 8467
gen 8468
mp 298 798 8469
intro 8470
dne 8471
intro 8472
gen 8473
mp 8277 8322 8474
gen 8475
mp 301 8265 8476
intro 8477
= 8 283
imp 8479 89
all 8480
imp 8481 89
imp 8482 268
imp 229 8483
all 8484
imp 8485 272
imp 8486 89
imp 8487 89
imp 229 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 280 8493
all 8494
= 8 0
imp 8496 89
all 8497
imp 8498 89
imp 8499 268
imp 229 8500
all 8501
imp 8502 200
imp 8503 89
imp 8504 89
imp 229 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
ind 280
= 59 168
imp 8512 89
all 8513
imp 8514 89
imp 8499 8515
imp 229 8516
all 8517
imp 102 89
imp 8518 8519
imp 8520 89
imp 8521 89
imp 220 8522
imp 8523 89
spec 8508 193 798
= 216 0
imp 8526 89
all 8527
imp 8528 89
spec 181 0 798
imp 108 229
imp 225 8531
all 8532
spec 125 51 798
spec 8533 1 8534
spec 8532 0 8535
mp 229 8536 798
mp 8499 8537 798
mp 8529 8530 8538
intro 8539
dne 8540
intro 8541
intro 8542
gen 8543
mp 8518 798 8544
mp 102 8545 2492
intro 8546
mp 8521 8303 8547
intro 8548
mp 8524 8525 8549
intro 8550
mp 8510 8511 8551
= 8 561
imp 8553 89
all 8554
imp 8555 89
imp 8556 268
imp 229 8557
all 8558
imp 635 89
imp 8559 8560
imp 8561 89
imp 8562 89
imp 229 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
* 5 168
= 216 8569
imp 8570 89
all 8571
imp 8572 89
* 17 283
= 59 8574
imp 8575 89
all 8576
imp 8577 89
imp 8482 8578
imp 229 8579
all 8580
= 113 8569
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8581 8586
imp 8587 89
imp 8588 89
imp 8573 8589
imp 8590 89
spec 8566 7838 798
= 216 168
imp 8593 89
all 8594
imp 8595 89
spec 236 1 798
spec 235 6 8597
mp 229 8598 798
spec 220 5 798
mp 8596 8599 8600
mp 8573 798 8601
imp 8427 89
= 70 112
imp 8604 89
all 8605
imp 8606 89
= 70 148
imp 8608 89
all 8609
imp 8610 89
imp 8607 8611
spec 249 1 798
spec 248 5 8613
spec 8612 168 8614
imp 363 416
imp 229 8616
spec 8617 1 798
mp 229 8618 798
spec 251 17 5850
spec 209 168 3260
mp 8482 8621 798
mp 8603 8622 798
mp 287 8620 8623
mp 264 8619 8624
mp 268 8615 8625
mp 8578 798 8626
intro 8627
= 64 8569
spec 8576 5 798
= 5975 8574
subst 804 1 168 798 959
* 1 283
= 288 8633
spec 66 168 798
spec 8634 5 8635
subst 8631 168 1 8632 8636
mp 8629 8630 8637
intro 8638
mp 8578 798 8639
intro 8640
mp 8603 8628 8641
intro 8642
dne 8643
intro 8644
intro 8645
gen 8646
mp 8581 798 8647
= 8 8569
imp 8649 89
all 8650
imp 8651 89
spec 1529 1 1530
spec 3425 7838 8653
mp 121 8654 798
spec 259 1 798
spec 258 6 8656
mp 8596 8657 8600
mp 8652 8655 8658
mp 8585 8648 8659
intro 8660
mp 8588 8602 8661
intro 8662
mp 8591 8592 8663
intro 8664
intro 8665
mp 121 798 798
intro 8667
intro 8668
mp 273 798 8669
intro 8670
dne 8671
mp 121 8666 8672
intro 8673
mp 271 798 798
intro 8675
intro 8676
mp 273 798 8677
intro 8678
dne 8679
mp 271 8674 8680
intro 8681
mp 274 798 798
intro 8683
intro 8684
mp 276 798 8685
intro 8686
dne 8687
mp 274 8682 8688
intro 8689
mp 276 798 1713
intro 8691
dne 8692
mp 229 8690 8693
intro 8694
mp 277 8695 798
mp 8568 798 8696
intro 8697
gen 8698
mp 279 798 8699
intro 8700
dne 8701
intro 8702
gen 8703
mp 8495 8552 8704
gen 8705
mp 282 8478 8706
intro 8707
+ 3961 1
= 8709 69
imp 8710 89
all 8711
imp 8712 89
= 25 3961
imp 8714 89
all 8715
imp 8716 89
= 113 4815
imp 8718 89
all 8719
imp 8720 89
+ 4815 1
= 8722 5
imp 8723 89
all 8724
imp 8725 89
imp 8726 121
imp 8721 8727
spec 3426 3958 3427
spec 8728 59 8729
= 5 3958
spec 3267 3958 3268
= 1 3961
refl 3958
law 8734
subst 8733 3958 5 3984 8735
mp 8731 8732 8736
mp 8717 8730 8737
= 8722 148
imp 8739 89
all 8740
imp 8741 89
imp 229 8742
imp 5658 8743
= 147 4826
imp 8745 89
all 8746
imp 8747 89
imp 108 8748
imp 3478 8749
all 8750
= 1213 112
imp 8752 89
all 8753
imp 8754 89
* 364 17
+ 8756 1
= 8757 148
imp 8758 89
all 8759
imp 8760 89
imp 108 8761
imp 8755 8762
all 8763
all 8764
spec 157 5 798
spec 8765 5 8766
spec 8751 51 8767
spec 8744 1 8768
mp 1748 8769 1750
mp 229 8770 798
mp 8713 8738 8771
intro 8772
gen 8773
gen 8774
mp 260 8708 8775
intro 8776
+ 6589 1
= 8778 6587
imp 8779 89
all 8780
imp 8781 89
= 4693 18
imp 8783 89
all 8784
imp 8785 89
imp 8786 3423
all 8787
spec 166 5 798
spec 8788 1 8789
spec 164 51 8790
= 169 6587
imp 8792 89
all 8793
imp 8794 89
= 8778 168
imp 8796 89
all 8797
imp 8798 89
+ 4978 1
= 8800 283
imp 8801 89
all 8802
imp 8803 89
= 8800 5
imp 8805 89
all 8806
imp 8807 89
imp 1813 8808
imp 8804 8809
+ 4139 1
= 8811 17
imp 8812 89
all 8813
imp 8814 89
= 8811 5
imp 8816 89
all 8817
imp 8818 89
imp 108 8819
imp 8815 8820
all 8821
spec 125 6587 798
spec 8822 6 8823
spec 8810 6619 8824
= 6587 6
imp 6591 8808
spec 110 6587 798
spec 8827 6 8828
subst 8427 6 4126 6608 8429
subst 6591 4126 6 8830 6588
mp 8826 8829 8831
mp 8799 8825 8832
= 7 6587
imp 8834 89
all 8835
imp 8836 89
= 665 168
imp 8838 89
all 8839
imp 8840 89
imp 186 1813
imp 8841 8842
spec 1826 193 1827
spec 8843 6619 8844
mp 173 8845 798
= 193 6619
imp 6618 186
spec 110 193 798
spec 8848 6619 8849
subst 6622 6619 216 6621 6636
subst 6618 216 6619 8851 6638
mp 8847 8850 8852
mp 8837 8846 8853
mp 8795 8833 8854
mp 8782 8791 8855
intro 8856
gen 8857
gen 8858
mp 253 8777 8859
intro 8860
= 4472 348
imp 8862 89
all 8863
imp 8864 89
* 112 64
= 8866 69
spec 8863 64 798
* 127 4625
= 8869 1
* 238 5
* 4826 17
= 8872 5975
refl 8871
law 8874
subst 8873 238 17 798 8875
= 1 8872
spec 5335 1 5336
spec 4861 5 8878
subst 8877 8871 8866 8879 8875
subst 8870 8871 69 8876 8880
mp 8867 8868 8881
intro 8882
mp 8865 798 8883
intro 8884
gen 8885
mp 241 798 8886
intro 8887
dne 8888
intro 8889
gen 8890
gen 8891
gen 8892
mp 250 8861 8893
intro 8894
+ 6147 1
= 8896 69
imp 8897 89
all 8898
imp 8899 89
= 216 6147
imp 8901 89
all 8902
imp 8903 89
= 8896 5
imp 8905 89
all 8906
imp 8907 89
imp 8908 229
imp 8904 8909
spec 8533 6147 8534
spec 8910 59 8911
= 51 6147
= 51 1
imp 8914 229
spec 110 51 798
spec 8915 6147 8916
= 1 6147
refl 6147
law 8919
subst 8918 6147 51 6162 8920
mp 8913 8917 8921
mp 8904 8912 8922
= 8896 148
imp 8924 89
all 8925
imp 8926 89
imp 229 8927
imp 493 8928
= 3498 4826
imp 8930 89
all 8931
imp 8932 89
imp 108 8933
imp 359 8934
all 8935
spec 3513 5 3514
spec 8936 51 8937
spec 8929 1 8938
mp 225 8939 798
mp 229 8940 798
mp 8900 8923 8941
intro 8942
intro 8943
gen 8944
gen 8945
mp 237 8895 8946
intro 8947
imp 97 220
spec 175 0 798
spec 8949 1 8950
mp 97 8951 5614
gen 8952
mp 221 8948 8953
intro 8954
spec 1826 1 1827
spec 5608 5 8956
spec 2216 1 2217
mp 108 8958 798
mp 187 8959 798
mp 186 8957 8960
mp 204 8961 798
mp 1804 1805 8962
intro 8963
dne 8964
intro 8965
intro 8966
gen 8967
gen 8968
mp 215 8955 8969
intro 8970
mp 192 8153 798
= 562 112
imp 8973 89
all 8974
imp 8975 89
spec 8974 1 798
+ 561 5
= 8978 1
= 1 133
refl 135
law 8981
subst 8980 135 17 798 8982
subst 3775 17 135 8983 3782
= 8978 128
+ 51 1536
+ 112 193
+ 127 6
= 1 8988
= 8988 1
+ 112 216
+ 127 4126
= 8992 1
+ 51 113
+ 51 1318
= 8995 216
spec 4364 1 4365
refl 8994
law 8998
subst 8996 113 1536 8997 8999
+ 127 216
+ 51 128
= 9001 9002
spec 4376 51 4377
spec 9003 1 9004
subst 8993 8994 8986 9000 9005
= 8988 128
refl 8987
law 9008
subst 9007 193 216 6638 9009
subst 8990 8991 8986 9006 9010
subst 8989 8987 8986 9011 9009
+ 4770 1
+ 4107 5
= 9014 1
+ 4107 1
= 9016 9002
spec 6022 112 6023
spec 9017 1 9018
subst 9015 8994 8986 9000 9019
= 8978 13
refl 665
law 9022
subst 9021 283 4770 4996 9023
subst 8979 9013 8986 9020 9024
subst 8979 8986 8987 9012 9025
subst 8985 193 5 7391 9026
subst 8979 135 17 8984 9027
mp 5603 8977 9028
intro 9029
mp 8976 798 9030
intro 9031
gen 9032
mp 196 8972 9033
intro 9034
dne 9035
mp 5606 798 9036
intro 9037
= 112 1
= 112 113
= 1 4982
refl 6594
law 9042
subst 9041 6594 17 7008 9043
subst 9040 0 1 8160 9044
subst 9039 25 5 798 9045
mp 37 798 9046
intro 9047
dne 9048
mp 5606 798 9049
intro 9050
mp 192 9038 9051
intro 9052
dne 9053
mp 5606 798 9054
intro 9055
gen 9056
mp 107 798 9057
intro 9058
dne 9059
intro 9060
intro 9061
gen 9062
gen 9063
mp 211 8971 9064
intro 9065
imp 186 89
= 8 168
imp 9068 89
all 9069
imp 9070 89
imp 9067 9071
all 9072
imp 206 9073
all 9074
imp 97 89
imp 9076 8499
all 9077
ind 206
mp 97 798 5614
intro 9080
dne 9081
intro 9082
gen 9083
mp 9078 9079 9084
= 25 283
imp 9086 89
all 9087
imp 9088 89
spec 175 1 798
spec 174 17 9090
imp 8560 363
spec 9092 1 798
= 562 6
imp 9094 89
all 9095
imp 9096 89
imp 635 9097
spec 175 17 798
spec 9098 1 9099
mp 121 9100 798
subst 1823 193 5 7391 9101
mp 5606 798 9102
intro 9103
mp 272 9093 9104
mp 264 9091 9105
subst 8556 193 5 7391 9106
mp 9089 798 9107
intro 9108
gen 9109
mp 196 8972 9110
intro 9111
dne 9112
mp 9071 798 9113
intro 9114
spec 97 6 798
subst 8482 0 1 8160 9116
mp 9071 798 9117
intro 9118
mp 192 9115 9119
intro 9120
dne 9121
intro 9122
gen 9123
intro 9124
gen 9125
mp 9075 9085 9126
mp 207 9066 9127
intro 9128
= 193 0
imp 9130 89
= 6 193
imp 9132 89
all 9133
imp 9134 89
imp 9131 9135
imp 198 9136
all 9137
= 0 0
imp 9139 89
= 0 193
imp 9141 89
all 9142
imp 9143 89
imp 9140 9144
ind 198
refl 0
law 9147
mp 9139 798 9148
intro 9149
dne 9150
intro 9151
mp 9145 9146 9152
= 193 193
spec 9133 1 798
refl 193
law 9156
mp 9154 9155 9157
intro 9158
intro 9159
intro 9160
gen 9161
mp 9138 9153 9162
mp 199 9129 9163
intro 9164
mp 186 8957 798
spec 110 1 798
spec 109 5 9167
subst 2247 5 1 798 2249
mp 804 9168 9169
mp 204 9166 9170
mp 1804 1805 9171
intro 9172
intro 9173
gen 9174
gen 9175
mp 190 9165 9176
intro 9177
nz 1
law 9179
+ 5 193
= 9181 6592
+ 1 6
= 9183 6624
= 6 0
imp 9184 9185
+ 1 168
= 9187 13
= 168 5
imp 9188 9189
all 9190
spec 46 193 798
spec 9191 0 9192
spec 9186 5 9193
+ 17 6
= 9195 1
= 1 6594
refl 6592
law 9198
subst 9197 6592 5 6598 9199
subst 6570 5 6592 9200 798
+ 17 4126
= 9202 1
+ 17 216
= 9204 6580
spec 4217 51 4218
spec 9205 1 9206
subst 9203 5462 6567 6578 9207
= 9195 25
refl 9181
law 9210
subst 9209 193 216 6638 9211
subst 9196 5461 6567 9208 9212
subst 9196 6567 7 6613 9213
subst 9196 7 6592 9201 9214
mp 9182 9194 9215
mp 9130 9180 9216
mp 89 798 9217
intro 9218
gen 9219
mp 179 798 9220
intro 9221
dne 9222
intro 9223
gen 9224
mp 182 9178 9225
intro 9226
spec 8839 1 798
+ 283 5
= 9229 193
= 1 135
refl 25
law 9232
subst 9231 25 5 798 9233
subst 2247 5 25 9234 2249
= 9229 1
+ 51 42
s 25
s 135
= 1 9239
= 9239 1
+ 42 51
+ 5 112
+ 9243 51
= 9244 1
+ 1 6571
spec 5463 17 5465
+ 1 6589
+ 5 4978
= 9249 8
refl 9248
law 9251
subst 9250 6589 6571 7003 9252
+ 9243 1
= 9254 4215
spec 22 17 3907
spec 9255 51 9256
subst 9245 9248 9246 9253 9257
subst 9245 9246 9237 9247 9258
s 42
= 1 9244
+ 42 0
s 9262
+ 9243 0
s 9264
= 9265 193
add0 42
law 9267
refl 9263
law 9269
subst 9266 9262 42 9268 9270
addS 42 0
law 9272
subst 9245 9263 9260 9271 9273
refl 9242
law 9275
subst 9261 9242 9260 9274 9276
= 9239 193
spec 1537 1 1538
refl 9238
law 9280
subst 9278 25 42 9279 9281
subst 9241 9260 9242 9277 9282
subst 9241 9242 9237 9259 9283
subst 9240 9238 9237 9284 9281
+ 4770 5
= 9286 1
+ 51 135
= 9288 216
refl 6580
law 9290
subst 9289 25 42 9279 9291
= 9013 8994
spec 6022 17 6023
spec 9293 1 9294
subst 9287 6580 9237 9292 9295
= 9229 13
refl 169
law 9298
subst 9297 168 6571 7018 9299
subst 9236 6579 9237 9296 9300
subst 9236 9237 9238 9285 9301
subst 9230 25 5 9235 9302
mp 170 9228 9303
intro 9304
mp 8841 798 9305
intro 9306
gen 9307
mp 107 798 9308
intro 9309
dne 9310
intro 9311
gen 9312
gen 9313
mp 176 9227 9314
intro 9315
spec 130 1 798
+ 113 5
= 9318 18
= 4693 113
= 1318 112
imp 9320 9321
= 1130 8
= 1129 5
imp 9323 9324
all 9325
spec 40 113 798
spec 9326 17 9327
spec 9322 5 9328
+ 1318 17
= 9330 1
+ 1 9243
+ 133 5
= 1 9333
= 9333 1
+ 17 127
+ 9336 5
= 9337 1
+ 5 1536
spec 32 112 4233
+ 17 1318
= 9341 25
refl 4215
law 9343
subst 9342 113 1536 8997 9344
+ 9336 1
+ 17 128
= 9346 9347
spec 3864 112 3865
spec 9348 1 9349
subst 9338 4215 9339 9345 9350
subst 9338 9339 9332 9340 9351
= 9333 13
spec 4364 5 4365
refl 159
law 9355
subst 9353 135 9243 9354 9356
subst 9335 9254 9332 9352 9357
subst 9334 159 9332 9358 9356
+ 1536 5
+ 5 127
+ 9361 17
= 9362 1
+ 1 135
+ 5 133
= 9365 8
refl 9364
law 9367
subst 9366 135 9243 9354 9368
+ 9361 1
= 9370 4385
spec 22 112 3907
spec 9371 5 9372
subst 9363 9364 9332 9369 9373
= 9330 42
refl 9318
law 9376
subst 9375 113 1536 8997 9377
subst 9331 9360 9332 9374 9378
subst 9331 9332 159 9359 9379
subst 9331 159 18 798 9380
mp 9319 9329 9381
mp 114 9317 9382
intro 9383
mp 132 798 9384
intro 9385
gen 9386
mp 162 798 9387
intro 9388
dne 9389
intro 9390
gen 9391
gen 9392
gen 9393
mp 167 9316 9394
intro 9395
* 364 112
+ 9397 1
= 9398 146
imp 9399 89
all 9400
imp 9401 89
* 512 127
+ 9403 1
= 9404 9397
imp 9405 89
all 9406
imp 9407 89
+ 4601 4472
+ 9397 9409
= 9410 146
spec 9406 9409 798
+ 4626 64
+ 9403 9413
= 9414 5119
= 1 3744
refl 475
law 9417
subst 9416 475 127 798 9418
subst 2671 127 475 9419 2673
* 3744 5
+ 4626 9421
+ 9403 9422
* 3744 1
= 9423 9424
= 1 1318
refl 113
law 9427
subst 9426 113 17 798 9428
subst 3775 17 113 9429 3782
= 9423 1
+ 4601 4741
+ 3788 9432
+ 64 9433
* 475 113
* 3744 1318
= 1 9436
= 9436 1
+ 5 364
* 9439 1536
+ 17 512
* 9441 9361
= 9442 1
+ 64 4601
+ 3788 4741
+ 9444 9445
+ 4625 4626
* 127 512
+ 3807 9448
+ 9447 9449
= 9450 1
+ 4601 9445
+ 64 9452
+ 4626 9449
+ 4625 9454
= 9455 4644
+ 4626 3834
+ 3807 6007
= 9457 9458
spec 7062 3788 7063
spec 9459 4741 9460
refl 9453
law 9462
subst 9456 9452 9433 9461 9463
+ 9447 1
+ 4625 6007
= 9465 9466
spec 4761 4601 4762
spec 9467 9445 9468
subst 9451 9453 9434 9464 9469
* 5 1536
* 364 1536
+ 9471 9472
* 17 9361
* 512 9361
+ 9474 9475
= 9476 1
+ 9444 9472
+ 9447 9475
= 9479 9465
= 9475 1
+ 4123 9397
+ 4445 9403
= 9483 1
+ 3788 9397
+ 3807 9403
= 9486 3834
spec 4452 112 4453
refl 9485
law 9489
subst 9487 9397 4741 9488 9490
+ 1 9403
= 9483 9492
refl 9482
law 9494
subst 9493 4123 3788 4454 9495
subst 9484 9485 9445 9491 9496
* 512 8
+ 4445 4451
= 9498 9499
* 519 8
* 519 5
+ 9502 7206
= 9501 9503
all 9504
spec 74 364 798
spec 9505 1 9506
spec 9500 112 9507
subst 9481 9482 9445 9497 9508
refl 9478
law 9510
subst 9480 9472 9445 9509 9511
+ 1 9475
= 9476 9513
= 9474 1
+ 59 4601
+ 69 4626
= 9517 6882
refl 9516
law 9519
subst 9518 59 64 6067 9520
spec 3975 1 3976
spec 72 112 9522
subst 9515 9516 9444 9521 9523
refl 9473
law 9525
subst 9514 9471 9444 9524 9526
subst 9477 9478 9446 9512 9527
* 9441 1
+ 70 4451
= 9529 9530
* 135 1
+ 238 59
= 9532 9533
all 9534
spec 80 5 798
spec 9535 364 9536
spec 9531 1536 9537
subst 9443 9473 9446 9528 9538
subst 9443 9446 9434 9470 9539
* 9439 113
* 9441 1318
= 9542 9529
refl 9541
law 9544
subst 9543 113 1536 8997 9545
* 1 1318
= 9436 9547
spec 4069 5 4070
refl 9435
law 9550
subst 9548 475 9439 9549 9551
subst 9438 9541 9440 9546 9552
subst 9438 9440 9434 9540 9553
subst 9437 9435 9434 9554 9551
+ 3788 4601
+ 64 9556
+ 4741 9557
+ 3807 4626
+ 4625 9559
+ 9448 9560
= 9561 1
+ 4741 9556
+ 64 9563
+ 9448 9559
+ 4625 9565
= 9566 4644
= 9565 1
+ 4741 4601
+ 3788 9569
+ 9448 4626
+ 3807 9571
= 9572 3834
+ 9448 1
+ 1 9448
= 9574 9575
spec 15 4741 798
spec 9576 4601 9577
refl 9570
law 9579
subst 9573 9569 9432 9578 9580
+ 9448 3834
+ 3807 9574
= 9582 9583
* 364 519
+ 9585 8
+ 9585 1
+ 5 9587
= 9586 9588
all 9589
spec 34 4741 798
spec 9590 3788 9591
spec 9584 4601 9592
subst 9568 9570 9433 9581 9593
refl 9564
law 9595
subst 9567 9563 9433 9594 9596
+ 9448 4644
+ 4625 9574
= 9598 9599
spec 9590 64 9591
spec 9600 9556 9601
subst 9562 9564 9434 9597 9602
* 475 1
+ 4601 9604
+ 4741 9605
+ 9448 9422
= 9607 9574
= 9422 1
+ 64 3788
+ 4601 9610
+ 4625 3807
+ 4626 9612
= 9613 1
+ 4601 3788
+ 64 9615
+ 4626 3807
+ 4625 9617
= 9618 4644
spec 6883 3788 6884
refl 9616
law 9621
subst 9619 9615 9556 9620 9622
+ 4626 4644
= 9624 9466
spec 7062 64 7063
spec 9625 3788 9626
subst 9614 9616 9557 9623 9627
= 9422 6007
= 9421 1
* 9439 1
* 9441 5
= 9632 1
+ 59 4123
+ 69 4445
= 9635 1
+ 64 4123
+ 4625 4445
= 9638 4644
refl 9637
law 9640
subst 9639 4123 3788 4454 9641
= 9635 4458
refl 9634
law 9644
subst 9643 59 64 6067 9645
subst 9636 9637 9610 9642 9646
spec 9531 1 9537
subst 9633 9634 9610 9647 9648
= 9421 64
refl 9604
law 9651
subst 9650 475 9439 9549 9652
subst 9630 9631 9610 9649 9653
refl 9605
law 9655
subst 9629 9604 9610 9654 9656
subst 9609 9611 9557 9628 9657
refl 9606
law 9659
subst 9608 9605 9557 9658 9660
+ 1 9422
= 9423 9662
+ 9397 9605
refl 9664
law 9665
subst 9663 9397 4741 9488 9666
subst 9431 9606 9558 9661 9667
subst 9431 9558 9434 9603 9668
subst 9431 9434 9435 9555 9669
subst 9425 113 17 9430 9670
subst 9415 475 127 9420 9671
mp 9411 9412 9672
intro 9673
mp 9408 798 9674
intro 9675
gen 9676
mp 116 798 9677
intro 9678
dne 9679
mp 9402 798 9680
intro 9681
gen 9682
mp 131 798 9683
intro 9684
dne 9685
intro 9686
intro 9687
gen 9688
gen 9689
gen 9690
gen 9691
mp 158 9396 9692
intro 9693
+ 364 112
+ 9695 1
= 9696 133
imp 9697 89
all 9698
imp 9699 89
+ 512 127
+ 9701 1
= 9702 9695
imp 9703 89
all 9704
imp 9705 89
+ 9695 8
= 9707 133
spec 9704 8 798
+ 9701 18
= 9710 1536
+ 3744 1
= 9710 9712
= 9710 1
+ 112 364
+ 5 9715
+ 1 9716
+ 475 113
+ 3744 1318
= 1 9719
= 9719 1
+ 9439 1536
+ 9441 9361
= 9723 1
+ 1 9715
+ 5 9725
spec 32 9715 4233
+ 364 1536
+ 5 9728
+ 512 9361
+ 17 9730
= 9731 25
= 9730 1
+ 1 9695
+ 5 9701
= 9735 8
spec 4069 112 4070
refl 9734
law 9738
subst 9736 9695 9715 9737 9739
+ 512 8
+ 5 1225
= 9741 9742
+ 519 8
+ 5 1240
= 9744 9745
all 9746
spec 34 364 798
spec 9747 1 9748
spec 9743 112 9749
subst 9733 9734 9725 9740 9750
refl 9729
law 9752
subst 9732 9728 9725 9751 9753
+ 9441 1
+ 17 1225
= 9755 9756
spec 3864 364 3865
spec 9757 1536 9758
subst 9724 9729 9726 9754 9759
subst 9724 9726 9717 9727 9760
+ 9439 113
+ 9441 1318
= 9763 9755
refl 9762
law 9765
subst 9764 113 1536 8997 9766
+ 1 1318
= 9719 9768
refl 9718
law 9770
subst 9769 475 9439 9549 9771
subst 9721 9762 9722 9767 9772
subst 9721 9722 9717 9761 9773
subst 9720 9718 9717 9774 9771
+ 9715 13
+ 127 512
+ 9777 3916
= 9778 1
+ 1 9439
+ 112 9780
+ 5 9441
+ 127 9782
= 9783 1
+ 112 9439
+ 1 9785
+ 127 9441
+ 5 9787
= 9788 8
+ 127 25
= 9790 9347
spec 4376 5 4377
spec 9791 364 9792
refl 9786
law 9794
subst 9789 9785 9716 9793 9795
spec 4386 9439 4387
subst 9784 9786 9717 9796 9797
+ 364 13
+ 112 9799
+ 512 3916
+ 127 9801
= 9802 128
= 9801 1
+ 1 475
+ 5 3744
= 9806 8
refl 9805
law 9808
subst 9807 475 9439 9549 9809
spec 9743 5 9749
subst 9804 9805 9780 9810 9811
refl 9800
law 9813
subst 9803 9799 9780 9812 9814
+ 9777 1
+ 127 1225
= 9816 9817
+ 475 1
= 9819 4373
all 9820
spec 23 112 798
spec 9821 364 9822
spec 9818 13 9823
subst 9779 9800 9781 9815 9824
subst 9779 9781 9717 9798 9825
+ 9715 8
+ 9777 18
= 9828 9816
refl 9827
law 9830
subst 9829 8 13 4175 9831
+ 1 18
= 9710 9833
refl 9707
law 9835
subst 9834 9695 9715 9737 9836
subst 9714 9827 9776 9832 9837
subst 9714 9776 9717 9826 9838
subst 9714 9717 9718 9775 9839
subst 9713 113 17 9430 9840
subst 9711 475 127 9420 9841
mp 9708 9709 9842
intro 9843
mp 9706 798 9844
intro 9845
gen 9846
mp 116 798 9847
intro 9848
dne 9849
mp 9700 798 9850
intro 9851
gen 9852
mp 131 798 9853
intro 9854
dne 9855
intro 9856
intro 9857
gen 9858
gen 9859
gen 9860
gen 9861
mp 145 9694 9862
intro 9863
= 4384 17
spec 8753 8 798
+ 364 18
= 9867 1
= 9867 13
= 1 1129
subst 9870 1318 112 798 1325
refl 112
law 9872
subst 5805 112 1318 9871 9873
+ 1 9361
+ 1129 5
= 1 9876
= 9876 1
+ 1533 5
= 9879 1
+ 5 2705
spec 32 127 4233
+ 17 475
= 9883 25
spec 4140 1 4141
refl 4385
law 9886
subst 9884 128 2705 9885 9887
+ 1533 1
+ 17 1213
= 9889 9890
spec 3864 127 3865
spec 9891 1 9892
subst 9880 4385 9881 9888 9893
subst 9880 9881 9875 9882 9894
= 9876 13
spec 4140 5 4141
refl 4693
law 9898
subst 9896 1318 9361 9897 9899
subst 9878 9370 9875 9895 9900
subst 9877 4693 9875 9901 9899
+ 127 13
+ 364 3916
= 9904 1
+ 5 1129
= 9906 8
refl 9768
law 9908
subst 9907 1318 9361 9897 9909
all 9743
spec 34 127 798
spec 9911 1 9912
spec 4375 5 9913
subst 9905 9768 9875 9910 9914
= 9867 1213
refl 4384
law 9917
subst 9916 8 13 4175 9918
subst 9868 9903 9875 9915 9919
subst 9868 9875 4693 9902 9920
subst 9869 1318 112 9874 9921
subst 9868 113 17 9430 9922
mp 9865 9866 9923
intro 9924
mp 8755 798 9925
intro 9926
gen 9927
mp 116 798 9928
intro 9929
dne 9930
mp 3423 798 9931
intro 9932
gen 9933
mp 116 798 9934
intro 9935
dne 9936
intro 9937
intro 9938
gen 9939
gen 9940
gen 9941
mp 126 9864 9942
intro 9943
= 6592 1
spec 106 0 798
= 6594 1
subst 9947 5 1 798 6598
mp 9945 9946 9948
intro 9949
intro 9950
gen 9951
gen 9952
mp 111 9944 9953
intro 9954
= 6619 193
spec 100 51 798
= 1 6
subst 9958 193 216 6638 9157
subst 6623 216 193 9959 6621
mp 9956 9957 9960
intro 9961
gen 9962
mp 103 9955 9963
intro 9964
spec 95 1 798
spec 3 1 798
mp 3 9966 9967
intro 9968
gen 9969
mp 98 9965 9970
intro 9971
= 6624 1
spec 90 0 798
mp 9973 9974 6628
intro 9975
gen 9976
mp 93 9972 9977
intro 9978
* 69 193
* 5 193
* 17 9981
= 9980 9982
imp 84 9983
all 9984
* 59 0
* 1 0
* 5 9987
= 9986 9988
ind 84
* 69 0
= 9991 1
* 5 0
* 17 0
= 9994 70
= 1 9993
mul0 1
law 9997
refl 9987
law 9999
subst 9996 9987 0 9998 10000
refl 9993
law 10002
subst 9995 0 9987 10001 10003
= 1 9994
mul0 5
law 10006
subst 10005 9993 0 10007 10003
subst 8154 9993 9988 10004 10008
mul0 59
law 10010
subst 9992 0 9988 10009 10011
mp 9989 9990 10012
* 348 6
= 10014 1
+ 82 69
* 348 5
+ 10017 348
= 10018 1
+ 83 69
+ 7313 348
= 10021 1
+ 59 5
* 17 10023
+ 69 17
* 112 10025
= 10026 238
* 17 6
= 1 10028
mulS 5 1
law 10030
refl 9981
law 10032
subst 10029 9981 10023 10031 10033
refl 10024
law 10035
subst 10027 10023 9981 10034 10036
= 1 10026
+ 69 1
* 112 10039
+ 7313 238
= 10040 10041
spec 4829 59 4830
spec 10042 5 10043
subst 10038 10024 10020 10044 10036
subst 10022 10024 9982 10037 10045
= 10018 6372
refl 10016
law 10048
subst 10047 82 83 798 10049
subst 10019 10020 9982 10046 10050
mulS 69 1
law 10052
subst 10015 10016 9982 10051 10053
intro 10054
gen 10055
mp 9985 10013 10056
gen 10057
gen 10058
mp 87 9979 10059
intro 10060
+ 112 17
* 10062 5
= 10063 1
* 1 18
* 5 10062
= 10066 1
+ 5975 64
+ 4601 4625
= 10069 1
+ 70 64
+ 148 4625
+ 148 1
= 10072 10073
spec 66 1 798
spec 65 5 10075
refl 10071
law 10077
subst 10074 64 59 10076 10078
+ 1 4625
= 10069 10080
spec 65 17 10075
refl 10068
law 10083
subst 10081 5975 70 10082 10084
subst 10070 10071 77 10079 10085
* 5 113
+ 4601 59
= 10087 10088
spec 73 17 4012
spec 10089 5 10090
subst 10067 10068 77 10086 10091
* 10062 1
* 1 10062
= 10093 10094
spec 66 18 798
spec 10095 1 10096
subst 10064 10065 77 10092 10097
gen 10098
gen 10099
gen 10100
mp 81 10061 10101
intro 10102
* 17 9181
* 17 193
+ 69 10105
= 10104 10106
imp 72 10107
all 10108
* 5 6624
+ 59 9993
= 10110 10111
ind 72
* 17 6592
= 10114 1
= 69 1
+ 59 0
+ 69 0
= 10118 10039
refl 10117
law 10120
subst 10119 0 9993 10008 10121
= 1 10118
add0 59
law 10124
subst 10123 10117 59 10125 10121
subst 10116 10117 10111 10122 10126
= 10114 70
refl 10110
law 10129
subst 10128 6624 1 6628 10130
subst 10115 59 10111 10127 10131
mp 10112 10113 10132
* 112 9195
= 10134 1
* 17 9
s 18
* 112 10137
= 10138 1
+ 68 17
* 112 18
+ 10141 112
= 10142 1
+ 71 17
+ 348 148
+ 10145 112
= 10146 1
+ 70 17
+ 69 10148
+ 148 112
+ 348 10150
+ 348 1
= 10151 10152
* 112 6
= 1 10154
mulS 17 1
law 10156
refl 10105
law 10158
subst 10155 10105 10148 10157 10159
refl 10149
law 10161
subst 10153 10148 10105 10160 10162
+ 10145 1
+ 348 10073
= 10164 10165
+ 4596 5
+ 10167 1
+ 4596 8
= 10168 10169
all 10170
spec 23 69 798
spec 10171 70 10172
spec 10166 17 10173
subst 10147 10149 10106 10163 10174
= 10142 1536
refl 10140
law 10177
subst 10176 68 71 798 10178
subst 10143 10144 10106 10175 10179
mulS 17 8
law 10181
subst 10139 10140 10106 10180 10182
= 10134 238
addS 5 1
law 10185
refl 10104
law 10187
subst 10184 9181 9 10186 10188
subst 10135 10136 10106 10183 10189
intro 10190
gen 10191
mp 10109 10133 10192
gen 10193
gen 10194
mp 75 10103 10195
intro 10196
= 9981 8180
imp 65 10198
all 10199
= 9987 48
ind 65
= 9993 1
* 0 5
= 1 10204
spec 49 1 798
refl 48
law 10207
subst 10205 48 0 10206 10208
subst 10203 0 48 10209 9998
mp 10201 10202 10210
= 10028 1
= 10025 1
+ 64 5
* 6 17
= 1 10215
spec 62 1 798
spec 61 5 10217
refl 8180
law 10219
subst 10216 8180 10214 10218 10220
= 10025 42
refl 10023
law 10223
subst 10222 59 64 798 10224
subst 10213 10214 8180 10221 10225
subst 10212 10023 8180 10226 10031
intro 10227
gen 10228
mp 10200 10211 10229
gen 10230
mp 67 10197 10231
intro 10232
* 6 193
+ 9981 193
= 10234 10235
imp 61 10236
all 10237
+ 9987 0
= 8304 10239
ind 61
= 8308 1
+ 9993 0
= 1 10243
add0 9987
law 10245
refl 10239
law 10247
subst 10244 10239 9987 10246 10248
subst 8154 9987 10239 10249 10001
subst 10242 0 10239 10250 8312
mp 10240 10241 10251
* 168 6
= 10253 1
+ 6847 168
= 10255 1
+ 60 6
+ 69 5
+ 10258 168
= 10259 1
+ 60 5
s 10261
+ 10258 17
s 10263
= 10264 1
+ 10023 1
s 10266
+ 10025 5
s 10268
= 10269 1
+ 10023 193
+ 10025 6
= 10272 9183
refl 10271
law 10274
subst 10273 10023 9981 10034 10275
= 1 10272
addS 10023 1
law 10278
subst 10277 10271 10267 10279 10275
subst 10270 10271 10235 10276 10280
= 10264 193
+ 10258 1
+ 10039 5
= 10283 10284
+ 445 1
+ 10152 5
= 10286 10287
all 10288
spec 29 59 798
spec 10289 1 10290
spec 10285 5 10291
refl 10262
law 10293
subst 10282 10261 10266 10292 10294
subst 10265 10267 10235 10281 10295
addS 60 5
law 10297
subst 10260 10262 10235 10296 10298
= 10255 9187
subst 10300 58 60 798 8436
subst 10256 10257 10235 10299 10301
mulS 6 1
law 10303
subst 10254 8434 10235 10302 10304
intro 10305
gen 10306
mp 10238 10252 10307
gen 10308
mp 63 10233 10309
intro 10310
* 51 193
= 10312 193
imp 56 10313
all 10314
* 51 0
= 10316 0
ind 56
mul0 51
law 10319
mp 10317 10318 10320
* 51 6
= 10322 1
+ 55 51
+ 4434 51
= 10325 1
+ 55 0
s 10327
+ 4434 0
s 10329
= 10330 1
s 55
s 4434
= 10333 193
refl 10332
law 10335
subst 10334 55 1 798 10336
= 10330 193
add0 55
law 10339
refl 10328
law 10341
subst 10338 10327 55 10340 10342
subst 10331 10332 193 10337 10343
addS 55 0
law 10345
subst 10326 10328 193 10344 10346
mulS 51 1
law 10348
subst 10323 10324 193 10347 10349
intro 10350
gen 10351
mp 10315 10321 10352
mp 57 10311 10353
intro 10354
= 3958 1
+ 9987 1
+ 9993 5
= 10358 1
= 10358 13
refl 10357
law 10361
subst 10360 9987 0 9998 10362
subst 10359 2 1 9967 10363
mulS 1 0
law 10365
subst 10356 10357 1 10364 10366
gen 10367
mp 54 10355 10368
intro 10369
* 0 193
= 10371 0
imp 49 10372
all 10373
* 0 0
= 10375 0
ind 49
mul0 0
law 10378
mp 10376 10377 10379
* 0 6
= 10381 1
+ 48 0
+ 10204 0
= 10384 1
add0 48
law 10386
subst 10385 48 0 798 10387
mulS 0 1
law 10389
subst 10382 10383 0 10388 10390
intro 10391
gen 10392
mp 10374 10380 10393
mp 50 10370 10394
intro 10395
= 113 25
imp 10397 2702
= 128 8
= 127 5
imp 10399 10400
all 10401
spec 40 17 798
spec 10402 5 10403
spec 10398 1 10404
= 135 1
= 9243 1
spec 14 5 6620
subst 10407 13 8 10408 798
subst 10406 42 8 10409 9279
mp 36 10405 10410
intro 10411
gen 10412
gen 10413
gen 10414
mp 47 10396 10415
intro 10416
+ 17 193
= 10418 9181
imp 10419 37
imp 38 10420
all 10421
= 6592 6624
imp 10423 104
ind 38
subst 9947 6624 1 6628 798
subst 803 6592 1 10426 9200
intro 10427
mp 10424 10425 10428
= 9238 9
inj 25 8
law 10431
+ 112 6
= 10433 1
subst 10434 9181 9 10186 798
= 1 10433
addS 17 1
law 10437
refl 10418
law 10439
subst 10436 10418 9238 10438 10440
subst 9241 10418 9 10435 10441
mp 10430 10432 10442
mp 36 798 10443
intro 10444
intro 10445
gen 10446
mp 10422 10429 10447
gen 10448
gen 10449
mp 41 10417 10450
intro 10451
+ 112 18
= 10453 1
+ 10062 5
= 10455 1
+ 3916 1
+ 17 112
+ 10458 1
= 10459 4671
spec 3864 17 3865
spec 10460 1 10461
= 10455 13
spec 1537 5 1538
refl 19
law 10465
subst 10463 18 3916 10464 10466
subst 10456 10457 31 10462 10467
= 1 10455
+ 10062 1
= 10470 4670
spec 4695 5 4696
spec 10471 1 10472
subst 10469 19 20 10473 10466
subst 10454 19 31 10468 10474
gen 10475
gen 10476
gen 10477
mp 35 10452 10478
intro 10479
+ 17 13
+ 135 17
= 1 10482
spec 4695 1 4696
spec 3863 5 10484
refl 26
law 10486
subst 10483 26 10481 10485 10487
= 10453 113
refl 20
law 10490
subst 10489 8 13 4175 10491
subst 10454 10481 26 10488 10492
subst 10456 20 26 10493 10473
gen 10494
gen 10495
gen 10496
mp 30 10480 10497
intro 10498
+ 18 193
+ 17 9181
= 10500 10501
imp 21 10502
all 10503
+ 8 0
+ 5 6624
= 10505 10506
ind 21
+ 18 0
= 10509 1
= 18 25
= 1 6592
refl 6624
law 10513
subst 10512 6624 1 6628 10514
refl 8
law 10516
subst 10511 1 6624 10515 10517
add0 8
law 10519
subst 10510 8 10506 10518 10520
mp 10507 10508 10521
+ 10062 6
= 10523 1
s 19
s 10455
= 10526 1
s 20
s 10453
= 10529 1
+ 17 9
+ 112 10137
= 10532 113
= 1 9195
subst 10534 9181 9 10186 9211
refl 10531
law 10536
subst 10533 9 9181 10535 10537
= 1 10532
addS 17 8
law 10540
subst 10539 10531 10528 10541 10537
subst 10530 10531 10501 10538 10542
= 10526 193
refl 10525
law 10545
subst 10544 19 20 798 10546
subst 10527 10528 10501 10543 10547
addS 18 1
law 10549
subst 10524 10525 10501 10548 10550
intro 10551
gen 10552
mp 10504 10522 10553
gen 10554
gen 10555
mp 24 10499 10556
intro 10557
= 9181 6562
imp 14 10559
all 10560
= 6624 2
ind 14
+ 0 5
= 1 10564
refl 2
law 10566
subst 10565 2 1 9967 10567
subst 9945 1 2 10568 6628
mp 10562 10563 10569
= 10137 1
s 13
= 1 6565
spec 11 1 798
spec 10 5 10574
subst 10573 6562 10572 10575 6640
= 10137 193
refl 9
law 10578
subst 10577 8 13 798 10579
subst 10571 10572 6562 10576 10580
subst 9196 9 6562 10581 10186
intro 10582
gen 10583
mp 10561 10570 10584
gen 10585
mp 16 10558 10586
intro 10587
+ 6 193
s 9181
= 10589 10590
imp 10 10591
all 10592
+ 193 0
= 10594 6625
ind 10
+ 6 0
= 10597 1
subst 9132 1 6624 10515 9157
add0 193
law 10600
subst 10598 193 6625 10599 10601
mp 10595 10596 10602
+ 168 6
= 10604 1
s 7
s 6568
= 10607 1
s 9
s 10137
= 10610 193
refl 10609
law 10612
subst 10611 9 9181 10535 10613
= 10607 193
refl 10606
law 10616
subst 10615 7 9 798 10617
subst 10608 10609 10590 10614 10618
addS 6 1
law 10620
subst 10605 10606 10590 10619 10621
intro 10622
gen 10623
mp 10593 10603 10624
gen 10625
mp 12 10588 10626
intro 10627
+ 0 193
= 10629 193
imp 3 10630
all 10631
+ 0 0
= 10633 0
ind 3
add0 0
law 10636
mp 10634 10635 10637
+ 0 6
= 10639 1
s 2
s 10564
= 10642 193
refl 10641
law 10644
subst 10643 2 1 798 10645
addS 0 1
law 10647
subst 10640 10641 193 10646 10648
intro 10649
gen 10650
mp 10632 10638 10651
mp 4 10628 10652"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + n5)) → False)) → False) → False)) → False))) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n6) * n3))) + n5)) → False)) → False) → False)) → False))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + n5)))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n6) * n3))) + n5)))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → (n7 = n8)))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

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
end Replay
