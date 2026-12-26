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
  peanis_table% "v n1
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
= 1 8
imp 9 4
s 8
+ 11 1
* 11 0
s 13
= 12 14
imp 15 4
all 16
imp 17 4
v n2
* 1 14
+ 20 8
= 19 21
imp 22 4
all 23
imp 24 4
imp 25 4
imp 18 26
imp 27 4
s 11
v n3
* 29 30
s 31
+ 32 1
s 30
* 34 0
s 35
= 33 36
imp 37 4
all 38
imp 39 4
* 1 36
+ 41 31
= 19 42
imp 43 4
all 44
imp 45 4
imp 46 4
imp 40 47
imp 48 4
+ 34 1
v n6
= 50 51
imp 52 4
all 53
imp 54 4
s 19
+ 56 1
v n4
* 34 58
s 59
= 57 60
imp 61 4
all 62
imp 63 4
v n5
* 1 60
+ 66 19
= 65 67
imp 68 4
all 69
imp 70 4
imp 71 4
imp 64 72
imp 73 4
s 0
+ 75 1
s 34
* 77 58
s 78
= 76 79
imp 80 4
all 81
imp 82 4
* 1 79
+ 84 0
= 65 85
imp 86 4
all 87
imp 88 4
imp 89 4
imp 83 90
imp 91 4
* 34 1
= 93 51
imp 94 4
all 95
imp 96 4
+ 0 56
= 1 98
imp 97 99
imp 97 4
= 1 0
imp 101 102
imp 103 4
imp 100 104
imp 105 4
imp 92 106
imp 74 107
imp 55 108
all 109
all 110
all 111
imp 112 4
imp 49 113
imp 114 4
imp 115 4
imp 28 116
imp 117 4
imp 118 4
all 119
imp 120 4
imp 121 4
all 122
imp 123 4
imp 124 4
imp 10 125
imp 126 4
imp 127 4
imp 7 128
imp 129 4
+ 29 1
= 131 14
imp 132 4
all 133
imp 134 4
+ 20 11
= 19 136
imp 137 4
all 138
imp 139 4
imp 140 4
imp 135 141
imp 142 4
v n7
= 57 144
imp 145 4
all 146
imp 147 4
* 56 30
s 149
= 76 150
imp 151 4
all 152
imp 153 4
* 1 150
+ 155 0
= 58 156
imp 157 4
all 158
imp 159 4
imp 160 4
imp 154 161
imp 162 4
* 0 29
s 164
+ 165 1
s 56
* 167 30
s 168
= 166 169
imp 170 4
all 171
imp 172 4
* 1 169
+ 174 164
= 58 175
imp 176 4
all 177
imp 178 4
imp 179 4
imp 173 180
imp 181 4
imp 163 182
imp 148 183
all 184
all 185
s 58
+ 187 1
s 65
* 189 0
s 190
= 188 191
imp 192 4
all 193
imp 194 4
* 1 191
+ 196 58
= 19 197
imp 198 4
all 199
imp 200 4
imp 201 4
imp 195 202
imp 203 4
imp 204 4
imp 186 205
imp 206 4
imp 207 4
imp 143 208
imp 209 4
imp 210 4
all 211
imp 212 4
imp 213 4
all 214
imp 215 4
= 131 0
imp 217 4
all 218
imp 219 4
* 0 1
= 221 19
imp 222 4
all 223
imp 224 4
= 1 11
imp 226 4
imp 227 102
imp 225 228
all 229
imp 230 4
imp 220 231
imp 232 4
s 1
* 29 0
= 234 235
= 30 221
imp 237 4
imp 236 238
imp 239 4
imp 240 4
imp 233 241
imp 242 4
imp 243 4
imp 216 244
imp 245 4
imp 246 4
all 247
imp 248 4
imp 249 4
all 250
imp 251 4
imp 252 4
all 253
imp 254 4
imp 130 255
imp 255 130
imp 257 4
imp 256 258
imp 259 4
all 260"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 62 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 8
imp 97 92
all 98
imp 99 92
all 100
= 62 1
imp 102 92
all 103
imp 104 92
all 105
= 11 8
imp 107 92
all 108
imp 109 92
all 110
= 5 8
imp 112 92
all 113
imp 114 92
all 115
= 11 9
imp 117 92
all 118
imp 119 92
all 120
= 8 0
= 28 8
imp 123 92
all 124
imp 125 92
imp 122 126
all 127
all 128
v n3
+ 130 0
= 131 20
imp 132 92
all 133
imp 134 92
= 131 8
imp 136 92
all 137
imp 138 92
imp 126 139
imp 135 140
all 141
all 142
all 143
v n4
+ 145 0
= 146 130
imp 147 92
all 148
imp 149 92
+ 145 20
+ 151 0
+ 130 8
= 152 153
imp 154 92
all 155
imp 156 92
imp 126 157
imp 150 158
all 159
all 160
all 161
all 162
* 145 20
+ 164 0
* 130 8
= 165 166
imp 167 92
all 168
imp 169 92
imp 126 170
imp 150 171
all 172
all 173
all 174
all 175
+ 153 0
= 177 21
imp 178 92
all 179
imp 180 92
imp 181 135
all 182
all 183
all 184
s 20
+ 186 0
= 187 9
imp 188 92
all 189
imp 190 92
imp 126 191
all 192
all 193
= 10 8
imp 195 92
all 196
imp 197 92
imp 198 92
all 199
= 187 8
imp 201 92
all 202
imp 203 92
imp 122 92
imp 204 205
all 206
all 207
= 0 1
imp 209 92
s 0
= 8 211
imp 212 92
all 213
imp 214 92
imp 210 215
all 216
imp 126 92
= 11 20
imp 219 92
all 220
imp 221 92
imp 218 222
all 223
all 224
imp 205 204
imp 126 226
all 227
all 228
imp 222 122
imp 126 230
all 231
all 232
= 11 1
imp 234 209
all 235
all 236
* 20 211
* 8 211
= 238 239
imp 240 40
imp 135 241
all 242
all 243
all 244
all 241
all 246
all 247
imp 191 126
all 249
all 250
+ 54 0
= 252 8
imp 253 92
all 254
imp 255 92
imp 256 215
all 257
= 252 9
imp 259 92
all 260
imp 261 92
all 262
s 130
= 10 264
imp 265 92
all 266
imp 267 92
* 264 0
+ 269 8
= 270 20
imp 271 92
all 272
imp 273 92
imp 274 92
imp 268 275
imp 276 92
imp 277 92
all 278
imp 279 92
all 280
all 281
= 10 130
imp 283 92
all 284
imp 285 92
+ 72 0
= 287 130
imp 288 92
imp 286 289
imp 290 92
imp 291 92
all 292
imp 293 92
imp 294 92
all 295
imp 296 92
imp 256 297
all 298
all 299
= 20 1
= 8 1
imp 301 302
= 252 130
imp 304 92
all 305
imp 306 92
= 10 145
imp 308 92
all 309
imp 310 92
* 130 20
+ 312 0
= 313 145
imp 314 92
imp 311 315
imp 316 92
imp 317 92
all 318
imp 319 92
imp 307 320
imp 321 92
imp 303 322
imp 323 92
imp 291 324
all 325
all 326
all 327
all 328
imp 302 209
= 252 20
imp 331 92
all 332
imp 333 92
imp 334 294
imp 335 92
imp 330 336
imp 337 92
imp 338 92
all 339
imp 340 92
all 341
all 342
= 0 130
imp 301 344
* 130 0
+ 346 8
= 347 145
imp 348 92
all 349
imp 350 92
imp 351 92
imp 286 352
imp 353 92
imp 307 354
imp 355 92
imp 345 356
imp 357 92
imp 291 358
all 359
all 360
all 361
all 362
= 0 20
imp 302 364
= 10 20
imp 366 92
all 367
imp 368 92
+ 73 8
= 370 130
imp 371 92
all 372
imp 373 92
imp 374 92
imp 369 375
imp 376 92
imp 334 377
imp 378 92
imp 365 379
imp 380 92
imp 381 92
all 382
imp 383 92
all 384
all 385
s 54
= 387 1
= 0 8
imp 388 389
= 252 387
imp 391 92
all 392
imp 393 92
= 10 387
imp 395 92
all 396
imp 397 92
* 387 0
+ 399 8
= 400 20
imp 401 92
all 402
imp 403 92
imp 404 92
imp 398 405
imp 406 92
imp 394 407
imp 408 92
imp 390 409
imp 410 92
= 0 54
imp 210 412
imp 411 413
all 414
all 415
+ 0 0
= 8 417
imp 418 92
all 419
imp 420 92
= 399 8
imp 422 92
all 423
imp 424 92
imp 421 425
imp 425 421
imp 427 92
imp 426 428
imp 429 92
all 430
imp 234 92
all 432
imp 433 92
imp 434 209
all 435
= 346 20
imp 437 92
all 438
imp 439 92
= 346 21
imp 441 92
all 442
imp 443 92
= 346 8
imp 445 92
all 446
imp 447 92
imp 444 448
imp 440 449
all 450
all 451
all 452
imp 444 440
imp 448 454
all 455
all 456
all 457
+ 20 166
+ 1 346
= 459 460
imp 461 92
all 462
imp 463 92
imp 464 92
all 465
imp 466 92
= 73 8
imp 468 92
all 469
imp 470 92
imp 467 471
all 472
all 473
* 145 8
+ 130 475
* 145 0
+ 20 477
= 476 478
imp 479 92
all 480
imp 481 92
imp 482 92
all 483
imp 484 92
+ 20 475
+ 130 477
= 486 487
imp 488 92
all 489
imp 490 92
imp 491 92
all 492
imp 493 92
imp 485 494
all 495
all 496
all 497
imp 218 369
all 499
all 500
s 145
+ 502 0
v n5
s 504
= 503 505
imp 506 92
all 507
imp 508 92
* 502 8
+ 510 130
= 511 504
* 502 0
+ 513 20
= 514 504
imp 515 222
imp 512 516
imp 509 517
all 518
all 519
all 520
all 521
all 522
all 523
+ 264 0
= 525 504
imp 526 92
all 527
imp 528 92
* 145 130
+ 530 20
= 531 504
imp 532 92
imp 529 533
imp 534 92
= 10 504
imp 536 92
all 537
imp 538 92
+ 475 0
= 540 504
imp 541 92
imp 539 542
imp 543 92
= 130 8
= 20 0
imp 546 92
imp 545 547
imp 548 92
imp 544 549
imp 535 550
all 551
all 552
all 553
all 554
all 555
all 556
imp 358 291
imp 324 558
imp 307 559
all 560
all 561
all 562
all 563
imp 358 288
imp 324 565
all 566
all 567
all 568
all 569
+ 145 346
= 459 571
imp 572 92
all 573
imp 574 92
imp 575 92
all 576
imp 577 92
imp 381 578
all 579
all 580
all 581
= 28 72
imp 583 92
all 584
imp 585 92
imp 256 586
all 587
all 588
imp 210 126
imp 471 590
all 591
all 592
+ 20 145
* 504 8
+ 594 595
+ 20 130
* 504 0
+ 597 598
= 596 599
imp 600 92
all 601
imp 602 92
imp 603 92
all 604
imp 605 92
+ 145 595
+ 130 598
= 607 608
imp 609 92
all 610
imp 611 92
imp 612 92
all 613
imp 614 92
imp 606 615
all 616
all 617
all 618
all 619
imp 615 606
all 621
all 622
all 623
all 624
imp 471 467
all 626
all 627
+ 130 20
+ 629 477
= 476 630
imp 631 92
all 632
imp 633 92
imp 634 92
all 635
imp 636 92
imp 637 448
imp 448 637
imp 639 92
imp 638 640
imp 641 92
all 642
all 643
all 644
+ 597 0
= 646 8
imp 647 92
all 648
imp 649 92
imp 204 650
imp 485 651
all 652
all 653
all 654
+ 8 130
= 187 656
imp 657 92
all 658
imp 659 92
imp 660 126
imp 485 661
all 662
all 663
all 664
= 187 130
imp 666 92
all 667
imp 668 92
imp 286 122
imp 669 670
imp 485 671
all 672
all 673
all 674
+ 130 595
+ 20 598
= 676 677
imp 678 92
all 679
imp 680 92
imp 681 92
all 682
imp 683 92
= 607 677
imp 685 92
all 686
imp 687 92
imp 688 92
all 689
imp 690 92
imp 684 691
imp 615 692
all 693
all 694
all 695
all 696
+ 20 346
= 459 698
imp 699 92
all 700
imp 701 92
imp 702 92
all 703
imp 704 92
all 705
all 706
* 1 8
+ 130 708
+ 20 51
= 709 710
imp 711 92
all 712
imp 713 92
imp 714 92
all 715
imp 716 92
imp 717 122
imp 122 717
imp 719 92
imp 718 720
imp 721 92
all 722
all 723
= 145 1
= 8 130
imp 725 726
= 252 504
imp 728 92
all 729
imp 730 92
= 187 504
imp 732 92
all 733
imp 734 92
+ 598 20
= 736 145
imp 737 92
all 738
imp 739 92
imp 740 92
imp 735 741
imp 742 92
imp 731 743
imp 744 92
imp 727 745
imp 746 92
imp 725 364
+ 598 8
= 749 130
imp 750 92
all 751
imp 752 92
imp 753 92
imp 539 754
imp 755 92
imp 731 756
imp 757 92
imp 748 758
imp 759 92
v n6
* 761 8
+ 504 762
* 761 0
+ 145 764
= 763 765
imp 766 92
all 767
imp 768 92
imp 769 92
all 770
imp 771 92
imp 772 122
imp 122 772
imp 774 92
imp 773 775
imp 776 92
imp 760 777
imp 747 778
all 779
all 780
all 781
all 782
all 783
imp 301 726
+ 346 20
= 786 145
imp 787 92
all 788
imp 789 92
imp 790 92
imp 669 791
imp 792 92
imp 307 793
imp 794 92
imp 785 795
imp 796 92
imp 358 122
imp 797 798
all 799
all 800
all 801
all 802
= 370 1
imp 804 92
all 805
imp 806 92
imp 807 92
imp 369 808
imp 809 92
imp 334 810
imp 811 92
imp 330 812
imp 813 92
imp 814 209
all 815
all 816
= 73 130
imp 818 92
all 819
imp 820 92
imp 209 821
imp 821 209
imp 823 92
imp 822 824
imp 825 92
imp 381 826
all 827
all 828
all 829
+ 145 72
+ 130 73
= 831 832
imp 833 92
all 834
imp 835 92
imp 836 92
all 837
imp 838 92
imp 302 344
= 370 145
imp 841 92
all 842
imp 843 92
imp 844 92
imp 369 845
imp 846 92
imp 334 847
imp 848 92
imp 840 849
imp 850 92
imp 851 364
all 852
imp 204 853
imp 839 854
all 855
all 856
all 857
imp 411 209
all 859
imp 421 860
imp 860 421
imp 862 92
imp 861 863
imp 864 92
all 865
imp 421 92
imp 411 412
all 868
imp 867 869
imp 869 867
imp 871 92
imp 870 872
imp 873 92
all 874
* 387 8
+ 876 54
= 399 877
imp 878 92
all 879
all 880
imp 880 92
imp 882 92
all 883
= 877 417
imp 885 92
all 886
imp 887 92
imp 888 92
all 889
+ 399 54
= 8 891
imp 892 92
all 893
imp 894 92
imp 867 895
imp 895 867
imp 897 92
imp 896 898
imp 899 92
all 900
imp 895 92
imp 902 421
imp 421 902
imp 904 92
imp 903 905
imp 906 92
all 907
= 252 72
imp 909 92
all 910
imp 911 92
imp 256 912
imp 334 913
all 914
all 915
= 346 72
imp 917 92
all 918
imp 919 92
imp 440 920
all 921
all 922
all 923
= 11 130
imp 925 92
all 926
imp 927 92
= 62 20
imp 929 92
all 930
imp 931 92
imp 928 932
imp 256 933
all 934
imp 139 92
imp 935 936
imp 937 92
imp 938 92
imp 256 939
imp 940 92
imp 941 92
all 942
imp 943 92
all 944
all 945
* 186 130
s 947
= 10 948
imp 949 92
all 950
imp 951 92
* 948 0
+ 953 8
= 954 145
imp 955 92
all 956
imp 957 92
imp 958 92
imp 952 959
imp 960 92
* 0 948
+ 962 8
= 145 963
imp 964 92
all 965
imp 966 92
imp 967 92
imp 952 968
imp 969 92
imp 961 970
all 971
all 972
all 973
all 974
imp 970 92
all 976
imp 977 92
all 978
all 979
all 980
* 8 8
* 8 982
s 983
= 61 984
imp 985 92
all 986
imp 987 92
imp 256 988
all 989
* 312 62
* 166 73
= 991 992
all 993
all 994
all 995
all 996
= 252 145
imp 998 92
all 999
imp 1000 92
= 11 145
imp 1002 92
all 1003
imp 1004 92
= 62 504
imp 1006 92
all 1007
imp 1008 92
imp 1005 1009
imp 256 1010
all 1011
= 28 130
imp 1013 92
all 1014
imp 1015 92
* 186 504
s 1017
* 1018 8
* 264 504
s 1020
* 1021 0
s 1022
= 1019 1023
imp 1024 92
all 1025
imp 1026 92
imp 1027 92
all 1028
imp 1029 92
imp 369 1030
imp 1016 1031
imp 1012 1032
imp 1001 1033
all 1034
all 1035
all 1036
all 1037
s 73
* 8 1039
+ 1040 0
* 20 1041
s 1042
s 72
* 1044 1039
= 1043 1045
all 1046
all 1047
all 1048
= 62 130
imp 1050 92
all 1051
imp 1052 92
imp 222 1053
imp 256 1054
all 1055
* 9 145
s 1057
* 1058 0
* 264 145
s 1060
* 1061 20
s 1062
= 1059 1063
imp 1064 92
all 1065
imp 1066 92
imp 286 1067
all 1068
imp 1069 92
all 1070
imp 1071 92
imp 1056 1072
imp 334 1073
all 1074
all 1075
s 269
+ 312 8
* 1077 1078
+ 20 1079
* 0 1078
+ 1081 20
* 1082 264
+ 1083 8
= 1080 1084
all 1085
all 1086
all 1087
all 1088
= 187 1061
imp 1090 92
all 1091
imp 1092 92
* 0 1061
+ 1094 20
= 504 1095
imp 1096 92
all 1097
imp 1098 92
imp 1099 92
imp 1093 1100
imp 1101 92
* 1061 0
= 1103 8
imp 1104 92
all 1105
imp 1106 92
+ 504 8
= 1108 1095
imp 1109 92
all 1110
imp 1111 92
imp 1112 92
imp 1093 1113
imp 1114 92
imp 1107 1115
imp 1102 1116
all 1117
all 1118
all 1119
all 1120
all 1121
= 62 145
imp 1123 92
all 1124
imp 1125 92
imp 928 1126
imp 256 1127
all 1128
= 8 1095
imp 1130 92
all 1131
imp 1132 92
imp 1133 92
imp 1093 1134
imp 1135 92
* 186 761
s 1137
= 10 1138
imp 1139 92
all 1140
imp 1141 92
v n7
* 0 1138
+ 1144 8
= 1143 1145
imp 1146 92
all 1147
imp 1148 92
imp 1149 92
imp 1142 1150
imp 1151 92
= 130 1145
imp 1153 92
all 1154
imp 1155 92
imp 1156 92
imp 1142 1157
imp 1158 92
imp 1152 1159
imp 735 1160
all 1161
all 1162
imp 1163 92
imp 1136 1164
imp 1165 92
imp 1166 92
all 1167
imp 1168 92
imp 928 1169
imp 1129 1170
imp 307 1171
all 1172
all 1173
all 1174
all 1175
imp 970 1005
all 1177
all 1178
all 1179
all 1180
= 187 264
imp 1182 92
all 1183
imp 1184 92
+ 269 20
= 1186 145
imp 1187 92
all 1188
imp 1189 92
imp 1190 92
imp 1185 1191
imp 1192 92
= 270 145
imp 1194 92
all 1195
imp 1196 92
imp 1197 92
imp 268 1198
imp 1199 92
imp 1200 122
imp 1193 1201
all 1202
all 1203
all 1204
all 1205
imp 970 961
all 1207
all 1208
all 1209
all 1210
= 10 1061
imp 1212 92
all 1213
imp 1214 92
+ 1094 8
= 504 1216
imp 1217 92
all 1218
imp 1219 92
imp 1220 92
imp 1215 1221
imp 1222 92
imp 1223 122
imp 1102 1224
all 1225
all 1226
all 1227
all 1228
all 1229
= 146 8
imp 1231 92
all 1232
imp 1233 92
* 186 145
s 1235
= 10 1236
imp 1237 92
all 1238
imp 1239 92
* 0 1236
+ 1241 8
= 130 1242
imp 1243 92
all 1244
imp 1245 92
imp 1246 92
imp 1240 1247
imp 1248 92
imp 1152 1249
imp 735 1250
all 1251
all 1252
imp 1253 92
all 1254
imp 1255 92
imp 1234 1256
imp 935 1257
imp 256 1258
all 1259
all 1260
all 1261
all 1262
s 510
= 525 1264
imp 1265 92
all 1266
imp 1267 92
* 0 1264
+ 1269 130
= 20 1270
imp 1271 92
all 1272
imp 1273 92
imp 1274 92
imp 1268 1275
imp 1276 92
= 187 761
imp 1278 92
all 1279
imp 1280 92
* 186 1143
s 1282
= 10 1283
imp 1284 92
all 1285
imp 1286 92
v n8
* 0 1283
+ 1289 8
= 1288 1290
imp 1291 92
all 1292
imp 1293 92
imp 1294 92
imp 1287 1295
imp 1296 92
imp 1297 970
imp 1281 1298
all 1299
all 1300
imp 1301 92
imp 1277 1302
imp 1303 92
imp 1304 92
all 1305
imp 1306 92
imp 1307 92
all 1308
imp 1309 92
all 1310
all 1311
all 1312
all 1313
* 186 1288
s 1315
= 10 1316
imp 1317 92
all 1318
imp 1319 92
v n9
* 0 1316
+ 1322 8
= 1321 1323
imp 1324 92
all 1325
imp 1326 92
imp 1327 92
imp 1320 1328
imp 1329 92
imp 1330 1152
imp 735 1331
all 1332
all 1333
= 504 1242
imp 1335 92
all 1336
imp 1337 92
imp 1338 92
imp 1240 1339
imp 1340 92
imp 1341 1152
imp 669 1342
imp 1334 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
+ 387 0
* 54 8
s 1353
= 1352 1354
imp 1355 92
all 1356
imp 1357 92
* 0 1354
+ 1359 54
= 20 1360
imp 1361 92
all 1362
imp 1363 92
imp 1364 92
imp 1358 1365
imp 1366 92
* 8 1143
s 1368
+ 1369 0
s 186
* 1371 130
s 1372
= 1370 1373
imp 1374 92
all 1375
imp 1376 92
* 0 1373
+ 1378 1368
= 145 1379
imp 1380 92
all 1381
imp 1382 92
imp 1383 92
imp 1377 1384
imp 1385 92
imp 970 1386
imp 1281 1387
all 1388
all 1389
imp 1277 92
imp 1390 1391
imp 1392 92
imp 1393 92
imp 1367 1394
imp 1395 92
imp 1396 92
all 1397
imp 1398 92
imp 1399 92
all 1400
imp 1401 92
s 761
= 187 1403
imp 1404 92
all 1405
imp 1406 92
imp 1407 1387
all 1408
all 1409
* 130 504
s 1411
+ 1412 0
s 502
* 1414 8
s 1415
= 1413 1416
imp 1417 92
all 1418
imp 1419 92
* 0 1416
+ 1421 1411
= 20 1422
imp 1423 92
all 1424
imp 1425 92
imp 1426 92
imp 1420 1427
imp 1428 92
imp 1429 92
imp 1410 1430
imp 1431 92
imp 1432 92
imp 1367 1433
imp 1434 92
imp 1435 92
all 1436
imp 1437 92
imp 1438 92
all 1439
imp 1440 92
imp 1402 1441
all 1442
all 1443
all 1444
= 187 1
imp 1446 92
all 1447
imp 1448 92
* 8 504
s 1450
+ 1451 0
= 1452 1373
imp 1453 92
all 1454
imp 1455 92
+ 1378 1450
= 145 1457
imp 1458 92
all 1459
imp 1460 92
imp 1461 92
imp 1456 1462
imp 1463 92
imp 970 1464
imp 1449 1465
all 1466
all 1467
imp 1367 92
imp 1468 1469
imp 1470 92
imp 1471 92
imp 1367 1472
imp 1473 92
imp 1474 92
all 1475
imp 1476 92
imp 1477 92
all 1478
imp 1479 92
all 1480
= 187 1143
imp 1482 92
all 1483
imp 1484 92
* 8 387
s 1486
+ 1487 0
= 1488 1373
imp 1489 92
all 1490
imp 1491 92
+ 1378 1486
= 145 1493
imp 1494 92
all 1495
imp 1496 92
imp 1497 92
imp 1492 1498
imp 1499 92
imp 970 1500
imp 1485 1501
all 1502
all 1503
* 505 8
s 1505
= 503 1506
imp 1507 92
all 1508
imp 1509 92
* 0 1506
+ 1511 145
= 20 1512
imp 1513 92
all 1514
imp 1515 92
imp 1516 92
imp 1510 1517
imp 1518 92
imp 1519 92
imp 1504 1520
imp 1521 92
imp 1522 92
imp 1367 1523
imp 1524 92
imp 1525 92
all 1526
imp 1527 92
imp 1528 92
all 1529
imp 1530 92
= 130 62
imp 1532 92
imp 895 1533
imp 1534 92
imp 1535 92
imp 1531 1536
imp 1537 92
imp 1538 92
all 1539
imp 1540 92
imp 1541 92
all 1542
imp 1543 92
imp 1544 92
all 1545
imp 1546 92
imp 210 1547
all 1548
* 8 761
s 1550
+ 1551 0
= 1552 1373
imp 1553 92
all 1554
imp 1555 92
+ 1378 1550
= 145 1557
imp 1558 92
all 1559
imp 1560 92
imp 1561 92
imp 1556 1562
imp 1563 92
imp 970 1564
imp 1449 1565
all 1566
all 1567
= 525 1354
imp 1569 92
all 1570
imp 1571 92
+ 1359 130
= 20 1573
imp 1574 92
all 1575
imp 1576 92
imp 1577 92
imp 1572 1578
imp 1579 92
imp 1580 92
imp 1568 1581
imp 1582 92
imp 1583 92
imp 1367 1584
imp 1585 92
imp 1586 92
all 1587
imp 1588 92
imp 1589 92
all 1590
imp 1591 92
imp 1592 412
all 1593
all 1594
= 525 1416
imp 1596 92
all 1597
imp 1598 92
+ 1421 130
= 20 1600
imp 1601 92
all 1602
imp 1603 92
imp 1604 92
imp 1599 1605
imp 1606 92
imp 1607 92
imp 1410 1608
imp 1609 92
imp 1610 92
imp 1367 1611
imp 1612 92
imp 1613 92
all 1614
imp 1615 92
imp 1616 92
all 1617
imp 1618 92
* 8 1288
s 1620
+ 1621 0
= 1622 1373
imp 1623 92
all 1624
imp 1625 92
+ 1378 1620
= 145 1627
imp 1628 92
all 1629
imp 1630 92
imp 1631 92
imp 1626 1632
imp 1633 92
imp 970 1634
imp 1485 1635
all 1636
all 1637
= 525 1506
imp 1639 92
all 1640
imp 1641 92
+ 1511 130
= 20 1643
imp 1644 92
all 1645
imp 1646 92
imp 1647 92
imp 1642 1648
imp 1649 92
imp 1650 92
imp 1638 1651
imp 1652 92
imp 1653 92
imp 1367 1654
imp 1655 92
imp 1656 92
all 1657
imp 1658 92
imp 1659 92
all 1660
imp 1661 92
* 0 130
= 8 1663
imp 1664 92
imp 1662 1665
imp 1666 92
imp 1667 92
all 1668
imp 1669 92
imp 1619 1670
all 1671
all 1672
all 1673
imp 1402 256
all 1675
all 1676
imp 256 1677
all 1678
= 252 1354
imp 1680 92
all 1681
imp 1682 92
+ 1359 1
= 20 1684
imp 1685 92
all 1686
imp 1687 92
imp 1688 92
imp 1683 1689
imp 1690 92
= 525 1
imp 1692 92
all 1693
imp 1694 92
s 264
* 1696 145
s 1697
= 10 1698
imp 1699 92
all 1700
imp 1701 92
* 0 1698
+ 1703 8
= 504 1704
imp 1705 92
all 1706
imp 1707 92
imp 1708 92
imp 1702 1709
imp 1710 92
= 269 761
imp 1712 92
all 1713
imp 1714 92
+ 8 186
= 0 1716
imp 1715 1717
imp 1715 92
imp 1719 389
imp 1720 92
imp 1718 1721
imp 1722 92
imp 1711 1723
imp 1102 1724
imp 1695 1725
all 1726
all 1727
all 1728
imp 1729 92
imp 1691 1730
imp 1731 92
imp 1732 92
imp 1691 1733
imp 1734 92
imp 1735 92
all 1736
imp 1737 92
imp 1738 92
all 1739
imp 1740 92
all 1741
= 525 1288
imp 1743 92
all 1744
imp 1745 92
= 269 1321
imp 1747 92
all 1748
imp 1749 92
imp 1750 1717
imp 1750 92
imp 1752 389
imp 1753 92
imp 1751 1754
imp 1755 92
imp 1711 1756
imp 1102 1757
imp 1746 1758
all 1759
all 1760
all 1761
imp 1762 92
imp 1519 1763
imp 1764 92
imp 1765 92
imp 1691 1766
imp 1767 92
imp 1768 92
all 1769
imp 1770 92
imp 1771 92
all 1772
imp 1773 92
= 269 145
imp 1775 92
all 1776
imp 1777 92
imp 1778 1717
imp 1778 92
imp 1780 389
imp 1781 92
imp 1779 1782
imp 1783 92
s 505
* 1785 8
s 1786
= 525 1787
imp 1788 92
all 1789
imp 1790 92
* 0 1787
+ 1792 130
= 20 1793
imp 1794 92
all 1795
imp 1796 92
imp 1797 92
imp 1791 1798
imp 1799 92
s 1288
= 525 1801
imp 1802 92
all 1803
imp 1804 92
imp 1805 1758
all 1806
all 1807
all 1808
imp 1809 92
imp 1800 1810
imp 1811 92
imp 1812 92
imp 1691 1813
imp 1814 92
imp 1815 92
all 1816
imp 1817 92
imp 1818 92
all 1819
imp 1820 92
imp 1784 1821
imp 1774 1822
all 1823
all 1824
all 1825
all 1826
= 525 1143
imp 1828 92
all 1829
imp 1830 92
= 269 1288
imp 1832 92
all 1833
imp 1834 92
imp 1835 1717
imp 1835 92
imp 1837 389
imp 1838 92
imp 1836 1839
imp 1840 92
imp 1711 1841
imp 1102 1842
imp 1831 1843
all 1844
all 1845
all 1846
imp 1847 92
imp 1277 1848
imp 1849 92
imp 1850 92
imp 1691 1851
imp 1852 92
imp 1853 92
all 1854
imp 1855 92
imp 1856 92
all 1857
imp 1858 92
imp 1859 92
all 1860
imp 1861 92
all 1862
all 1863
imp 1650 1763
imp 1865 92
imp 1866 92
imp 1691 1867
imp 1868 92
imp 1869 92
all 1870
imp 1871 92
imp 1872 92
all 1873
imp 1874 92
imp 1875 122
imp 1774 1876
all 1877
all 1878
all 1879
all 1880
= 264 891
imp 1882 92
all 1883
imp 1884 92
imp 1885 92
imp 1715 1886
imp 1887 92
imp 1888 1717
imp 1888 92
imp 1890 389
imp 1891 92
imp 1889 1892
imp 1893 92
imp 1711 1894
imp 1102 1895
imp 1695 1896
all 1897
all 1898
all 1899
imp 1900 92
imp 1691 1901
imp 1902 92
imp 1903 92
imp 1691 1904
imp 1905 92
imp 1906 92
all 1907
imp 1908 92
imp 1909 92
all 1910
imp 1911 92
all 1912
imp 1750 1886
imp 1914 92
imp 1915 1717
imp 1915 92
imp 1917 389
imp 1918 92
imp 1916 1919
imp 1920 92
imp 1711 1921
imp 1102 1922
imp 1746 1923
all 1924
all 1925
all 1926
imp 1927 92
imp 1519 1928
imp 1929 92
imp 1930 92
imp 1691 1931
imp 1932 92
imp 1933 92
all 1934
imp 1935 92
imp 1936 92
all 1937
imp 1938 92
imp 1778 1886
imp 1940 92
imp 1941 1717
imp 1941 92
imp 1943 389
imp 1944 92
imp 1942 1945
imp 1946 92
imp 1805 1923
all 1948
all 1949
all 1950
imp 1951 92
imp 1800 1952
imp 1953 92
imp 1954 92
imp 1691 1955
imp 1956 92
imp 1957 92
all 1958
imp 1959 92
imp 1960 92
all 1961
imp 1962 92
imp 1947 1963
imp 1939 1964
all 1965
all 1966
all 1967
all 1968
imp 1835 1886
imp 1970 92
imp 1971 1717
imp 1971 92
imp 1973 389
imp 1974 92
imp 1972 1975
imp 1976 92
imp 1711 1977
imp 1102 1978
imp 1831 1979
all 1980
all 1981
all 1982
imp 1983 92
imp 1277 1984
imp 1985 92
imp 1986 92
imp 1691 1987
imp 1988 92
imp 1989 92
all 1990
imp 1991 92
imp 1992 92
all 1993
imp 1994 92
imp 1995 92
all 1996
imp 1997 92
all 1998
all 1999
imp 425 92
imp 895 2001
all 2002
imp 471 448
imp 440 2004
all 2005
all 2006
all 2007
= 20 891
imp 2009 92
all 2010
imp 2011 92
imp 471 2012
imp 895 2013
all 2014
all 2015
= 145 891
imp 2017 92
all 2018
imp 2019 92
imp 1650 1928
imp 2021 92
imp 2022 92
imp 1691 2023
imp 2024 92
imp 2025 92
all 2026
imp 2027 92
imp 2028 92
all 2029
imp 2030 92
imp 2031 122
imp 1774 2032
imp 2020 2033
all 2034
all 2035
all 2036
all 2037
= 269 1143
imp 2039 92
all 2040
imp 2041 92
imp 2042 1717
imp 2042 92
imp 2044 389
imp 2045 92
imp 2043 2046
imp 2047 92
imp 1711 2048
imp 1102 2049
imp 1831 2050
all 2051
all 2052
all 2053
imp 2054 92
imp 1277 2055
imp 2056 92
imp 2057 92
imp 1691 2058
imp 2059 92
imp 2060 92
all 2061
imp 2062 92
imp 2063 92
all 2064
imp 2065 92
imp 2042 1886
imp 2067 92
imp 2068 1717
imp 2068 92
imp 2070 389
imp 2071 92
imp 2069 2072
imp 2073 92
imp 1711 2074
imp 1102 2075
imp 1831 2076
all 2077
all 2078
all 2079
imp 2080 92
imp 1277 2081
imp 2082 92
imp 2083 92
imp 1691 2084
imp 2085 92
imp 2086 92
all 2087
imp 2088 92
imp 2089 92
all 2090
imp 2091 92
imp 2066 2092
imp 2012 2093
all 2094
all 2095
imp 1402 92
all 2097
imp 2098 92
all 2099
all 2100
imp 301 92
* 312 0
= 2103 166
imp 2104 92
all 2105
imp 2106 92
imp 2107 471
imp 2102 2108
all 2109
all 2110
all 2111
imp 471 2107
all 2113
all 2114
all 2115
+ 505 0
* 387 761
s 2118
* 2119 8
s 2120
= 2117 2121
imp 2122 92
all 2123
imp 2124 92
* 0 2121
+ 2126 504
= 20 2127
imp 2128 92
all 2129
imp 2130 92
imp 2131 92
imp 2125 2132
imp 2133 92
* 387 1321
= 525 2135
imp 2136 92
all 2137
imp 2138 92
= 269 2135
imp 2140 92
all 2141
imp 2142 92
imp 2143 1717
imp 2143 92
imp 2145 389
imp 2146 92
imp 2144 2147
imp 2148 92
imp 1711 2149
imp 1102 2150
imp 2139 2151
all 2152
all 2153
all 2154
imp 2155 92
imp 2134 2156
imp 2157 92
imp 2158 92
imp 1691 2159
imp 2160 92
imp 2161 92
all 2162
imp 2163 92
imp 2164 92
all 2165
imp 2166 92
* 1403 8
s 2168
= 503 2169
imp 2170 92
all 2171
imp 2172 92
* 0 2169
+ 2174 145
= 20 2175
imp 2176 92
all 2177
imp 2178 92
imp 2179 92
imp 2173 2180
imp 2181 92
= 525 1321
imp 2183 92
all 2184
imp 2185 92
imp 2186 1758
all 2187
all 2188
all 2189
imp 2190 92
imp 2182 2191
imp 2192 92
imp 2193 92
imp 1691 2194
imp 2195 92
imp 2196 92
all 2197
imp 2198 92
imp 2199 92
all 2200
imp 2201 92
= 525 2121
imp 2203 92
all 2204
imp 2205 92
+ 2126 130
= 20 2207
imp 2208 92
all 2209
imp 2210 92
imp 2211 92
imp 2206 2212
imp 2213 92
imp 2143 1886
imp 2215 92
imp 2216 1717
imp 2216 92
imp 2218 389
imp 2219 92
imp 2217 2220
imp 2221 92
imp 1711 2222
imp 1102 2223
imp 2139 2224
all 2225
all 2226
all 2227
imp 2228 92
imp 2214 2229
imp 2230 92
imp 2231 92
imp 1691 2232
imp 2233 92
imp 2234 92
all 2235
imp 2236 92
imp 2237 92
all 2238
imp 2239 92
+ 876 0
= 20 2241
imp 2240 2242
imp 2202 2243
imp 2167 2244
all 2245
all 2246
all 2247
all 2248
imp 932 932
imp 105 2250
all 2251
imp 2252 92
imp 95 2253
imp 2254 92
imp 2255 92
imp 105 2256
imp 2257 92
all 2258
imp 1053 932
imp 1126 2260
all 2261
imp 2262 92
imp 932 2263
imp 2264 92
imp 2265 92
imp 1053 2266
imp 2267 92
imp 1126 932
imp 1053 2269
all 2270
imp 2271 92
imp 1053 2272
imp 2273 92
imp 2274 92
imp 932 2275
imp 2276 92
imp 2268 2277
all 2278
all 2279
all 2280
= 477 130
imp 2282 92
all 2283
imp 2284 92
imp 485 684
imp 2285 2286
all 2287
all 2288
all 2289
all 2290
imp 1009 932
imp 1126 2292
all 2293
imp 2294 92
imp 1126 2295
imp 2296 92
imp 2297 92
imp 1053 2298
imp 2299 92
imp 1053 2292
all 2301
imp 2302 92
imp 1126 2303
imp 2304 92
imp 2305 92
imp 932 2306
imp 2307 92
imp 2300 2308
imp 615 2309
all 2310
all 2311
all 2312
all 2313
= 130 1
= 8 20
imp 2315 2316
= 187 145
imp 2318 92
all 2319
imp 2320 92
+ 477 20
= 2322 130
imp 2323 92
all 2324
imp 2325 92
imp 2326 92
imp 2321 2327
imp 2328 92
imp 1001 2329
imp 2330 92
imp 2317 2331
imp 2332 92
imp 1009 2269
all 2334
imp 2335 92
imp 1053 2336
imp 2337 92
imp 2338 92
imp 1126 2339
imp 2340 92
imp 2308 2341
imp 2333 2342
all 2343
all 2344
all 2345
all 2346
imp 2268 92
all 2348
imp 2349 92
imp 1016 2350
all 2351
all 2352
all 2353
all 2350
all 2355
= 346 504
imp 2357 92
all 2358
imp 2359 92
= 346 145
imp 2361 92
all 2362
imp 2363 92
= 62 761
imp 2365 92
all 2366
imp 2367 92
imp 1009 1126
imp 2368 2369
all 2370
imp 2371 92
imp 2364 2372
imp 2373 92
imp 2374 92
imp 2360 2375
imp 2376 92
* 20 504
= 62 2378
imp 2379 92
all 2380
imp 2381 92
* 20 145
= 62 2383
imp 2384 92
all 2385
imp 2386 92
* 20 130
= 62 2388
imp 2389 92
all 2390
imp 2391 92
imp 2387 2392
imp 2382 2393
imp 2377 2394
all 2395
all 2396
all 2397
all 2398
all 2399
imp 122 471
all 2401
all 2402
imp 932 412
imp 1053 2404
all 2405
= 58 20
imp 2407 92
all 2408
imp 2409 92
= 62 54
imp 2411 92
all 2412
imp 2413 92
imp 932 2414
imp 1053 2415
all 2416
imp 2417 92
imp 100 2418
imp 2419 92
imp 2420 92
imp 2410 2421
imp 2422 92
imp 2406 2423
all 2424
all 2425
imp 1053 412
imp 932 2427
all 2428
= 62 312
imp 2430 92
all 2431
imp 2432 92
imp 2433 1053
imp 1053 2433
imp 2435 92
imp 2434 2436
imp 2437 92
imp 2429 2438
all 2439
all 2440
all 2441
imp 2406 2429
all 2443
all 2444
= 51 8
imp 2446 92
all 2447
imp 2448 92
imp 2449 209
all 2450
imp 932 122
imp 471 2452
all 2453
all 2454
imp 2414 412
all 2456
+ 312 54
= 62 2458
imp 2459 92
all 2460
imp 2461 92
imp 2462 2404
all 2463
all 2464
all 2465
= 62 387
imp 2467 92
all 2468
imp 2469 92
imp 2470 2404
all 2471
imp 2472 895
imp 895 2472
imp 2474 92
imp 2473 2475
imp 2476 92
all 2477
imp 2470 412
imp 932 2479
all 2480
imp 2481 895
imp 895 2481
imp 2483 92
imp 2482 2484
imp 2485 92
all 2486
* 387 20
= 62 2488
imp 2489 92
all 2490
imp 2491 92
imp 2492 932
imp 932 2492
imp 2494 92
imp 2493 2495
imp 2496 92
imp 895 2497
all 2498
all 2499
imp 1746 2224
all 2501
all 2502
all 2503
imp 2504 92
imp 1519 2505
imp 2506 92
imp 2507 92
imp 1691 2508
imp 2509 92
imp 2510 92
all 2511
imp 2512 92
imp 2513 92
all 2514
imp 2515 92
imp 2516 2032
all 2517
all 2518
all 2519
all 2520
imp 302 92
+ 504 130
s 2523
* 2524 8
s 2525
= 503 2526
imp 2527 92
all 2528
imp 2529 92
* 0 2526
+ 2531 145
= 20 2532
imp 2533 92
all 2534
imp 2535 92
imp 2536 92
imp 2530 2537
imp 2538 92
+ 1288 761
= 525 2540
imp 2541 92
all 2542
imp 2543 92
imp 2544 1979
all 2545
all 2546
all 2547
imp 2548 92
imp 2539 2549
imp 2550 92
imp 2551 92
imp 1691 2552
imp 2553 92
imp 2554 92
all 2555
imp 2556 92
imp 2557 92
all 2558
imp 2559 92
all 2560
imp 2092 2561
imp 2522 2562
all 2563
all 2564
imp 1746 1979
all 2566
all 2567
all 2568
imp 2569 92
imp 1519 2570
imp 2571 92
imp 2572 92
imp 1691 2573
imp 2574 92
imp 2575 92
all 2576
imp 2577 92
imp 2578 92
all 2579
imp 2580 92
* 387 504
s 2582
* 2583 8
s 2584
= 525 2585
imp 2586 92
all 2587
imp 2588 92
* 0 2585
+ 2590 130
= 20 2591
imp 2592 92
all 2593
imp 2594 92
imp 2595 92
imp 2589 2596
imp 2597 92
* 387 1288
= 525 2599
imp 2600 92
all 2601
imp 2602 92
= 269 2599
imp 2604 92
all 2605
imp 2606 92
imp 2607 1886
imp 2608 92
imp 2609 1717
imp 2609 92
imp 2611 389
imp 2612 92
imp 2610 2613
imp 2614 92
imp 1711 2615
imp 1102 2616
imp 2603 2617
all 2618
all 2619
all 2620
imp 2621 92
imp 2598 2622
imp 2623 92
imp 2624 92
imp 1691 2625
imp 2626 92
imp 2627 92
all 2628
imp 2629 92
imp 2630 92
all 2631
imp 2632 92
imp 2633 389
imp 2581 2634
imp 2102 2635
all 2636
all 2637
all 2638
imp 2315 92
= 525 2169
imp 2641 92
all 2642
imp 2643 92
+ 2174 130
= 20 2645
imp 2646 92
all 2647
imp 2648 92
imp 2649 92
imp 2644 2650
imp 2651 92
imp 2186 1923
all 2653
all 2654
all 2655
imp 2656 92
imp 2652 2657
imp 2658 92
imp 2659 92
imp 1691 2660
imp 2661 92
imp 2662 92
all 2663
imp 2664 92
imp 2665 92
all 2666
imp 2667 92
imp 2668 2242
imp 2202 2669
imp 2167 2670
imp 2640 2671
all 2672
all 2673
all 2674
all 2675
= 1 891
imp 2677 92
all 2678
imp 2679 92
imp 2680 92
imp 1638 1520
imp 2682 92
imp 2683 92
imp 1367 2684
imp 2685 92
imp 2686 92
all 2687
imp 2688 92
imp 2689 92
all 2690
imp 2691 92
imp 1662 122
imp 2692 2693
all 2694
all 2695
all 2696
all 2697
* 145 1143
s 2699
* 2700 8
s 2701
= 525 2702
imp 2703 92
all 2704
imp 2705 92
* 0 2702
+ 2707 130
= 20 2708
imp 2709 92
all 2710
imp 2711 92
imp 2712 92
imp 2706 2713
imp 2714 92
v n10
* 1143 2716
= 525 2717
imp 2718 92
all 2719
imp 2720 92
= 269 2717
imp 2722 92
all 2723
imp 2724 92
imp 2725 1717
imp 2725 92
imp 2727 389
imp 2728 92
imp 2726 2729
imp 2730 92
imp 1711 2731
imp 1102 2732
imp 2721 2733
all 2734
all 2735
all 2736
imp 2737 92
imp 2715 2738
imp 2739 92
imp 2740 92
imp 1691 2741
imp 2742 92
imp 2743 92
all 2744
imp 2745 92
imp 2746 92
all 2747
imp 2748 92
+ 0 130
* 876 130
= 2750 2751
+ 1403 0
= 2753 2702
imp 2754 92
all 2755
imp 2756 92
+ 2707 761
= 20 2758
imp 2759 92
all 2760
imp 2761 92
imp 2762 92
imp 2757 2763
imp 2764 92
imp 2725 1886
imp 2766 92
imp 2767 1717
imp 2767 92
imp 2769 389
imp 2770 92
imp 2768 2771
imp 2772 92
imp 1711 2773
imp 1102 2774
imp 2721 2775
all 2776
all 2777
all 2778
imp 2779 92
imp 2765 2780
imp 2781 92
imp 2782 92
imp 1691 2783
imp 2784 92
imp 2785 92
all 2786
imp 2787 92
imp 2788 92
all 2789
imp 2790 92
imp 2791 92
imp 2752 2792
imp 2793 92
imp 2749 2794
imp 1531 2795
all 2796
all 2797
all 2798
imp 2066 2799
imp 2012 2800
all 2801
all 2802
= 503 130
imp 2804 92
all 2805
imp 2806 92
s 164
+ 2808 0
= 2809 166
imp 2810 92
all 2811
imp 2812 92
imp 126 2813
imp 334 2814
imp 2807 2815
all 2816
all 2817
all 2818
all 2819
* 8 1321
s 2821
+ 2822 0
= 2823 1373
imp 2824 92
all 2825
imp 2826 92
+ 1378 2821
= 145 2828
imp 2829 92
all 2830
imp 2831 92
imp 2832 92
imp 2827 2833
imp 2834 92
imp 970 2835
imp 1281 2836
all 2837
all 2838
imp 2839 1391
imp 2840 92
imp 2841 92
imp 1367 2842
imp 2843 92
imp 2844 92
all 2845
imp 2846 92
imp 2847 92
all 2848
imp 2849 92
= 187 2540
imp 2851 92
all 2852
imp 2853 92
imp 2854 2836
all 2855
all 2856
* 504 130
s 2858
+ 2859 0
+ 761 145
s 2861
* 2862 8
s 2863
= 2860 2864
imp 2865 92
all 2866
imp 2867 92
* 0 2864
+ 2869 2858
= 20 2870
imp 2871 92
all 2872
imp 2873 92
imp 2874 92
imp 2868 2875
imp 2876 92
imp 2877 92
imp 2857 2878
imp 2879 92
imp 2880 92
imp 1367 2881
imp 2882 92
imp 2883 92
all 2884
imp 2885 92
imp 2886 92
all 2887
imp 2888 92
imp 2850 2889
all 2890
all 2891
imp 1402 2892
all 2893
all 2894
all 2895
= 187 1288
imp 2897 92
all 2898
imp 2899 92
imp 2900 2836
all 2901
all 2902
imp 2182 92
imp 2903 2904
imp 2905 92
imp 2906 92
imp 1367 2907
imp 2908 92
imp 2909 92
all 2910
imp 2911 92
imp 2912 92
all 2913
imp 2914 92
imp 1485 2836
all 2916
all 2917
imp 2918 1651
imp 2919 92
imp 2920 92
imp 1367 2921
imp 2922 92
imp 2923 92
all 2924
imp 2925 92
imp 2926 92
all 2927
imp 2928 92
imp 2929 471
imp 2915 2930
imp 150 2931
all 2932
all 2933
all 2934
all 2935
all 2936
imp 2929 126
imp 2915 2938
imp 150 2939
imp 731 2940
all 2941
all 2942
all 2943
all 2944
all 2945
= 145 417
imp 2947 92
all 2948
imp 2949 92
imp 1532 2102
imp 895 2951
imp 1531 2952
imp 2950 2953
all 2954
all 2955
all 2956
all 2957
= 187 54
imp 2959 92
all 2960
imp 2961 92
imp 2962 1465
all 2963
all 2964
s 876
= 525 2966
imp 2967 92
all 2968
imp 2969 92
* 0 2966
+ 2971 130
= 20 2972
imp 2973 92
all 2974
imp 2975 92
imp 2976 92
imp 2970 2977
imp 2978 92
imp 2979 92
imp 2965 2980
imp 2981 92
imp 2982 92
imp 1367 2983
imp 2984 92
imp 2985 92
all 2986
imp 2987 92
imp 2988 92
all 2989
imp 2990 92
all 2991
= 130 186
imp 2652 2191
imp 2994 92
imp 2995 92
imp 1691 2996
imp 2997 92
imp 2998 92
all 2999
imp 3000 92
imp 3001 92
all 3002
imp 3003 92
= 0 656
imp 3004 3005
imp 1774 3006
imp 2993 3007
all 3008
all 3009
all 3010
all 3011
= 20 54
imp 1847 3013
imp 2979 3014
imp 1691 3015
imp 1001 3016
all 3017
all 3018
all 3019
all 3020
all 3021
imp 1784 126
all 3023
all 3024
all 3025
all 3026
+ 504 0
= 3028 761
imp 3029 92
all 3030
imp 3031 92
= 269 2716
imp 3033 92
all 3034
imp 3035 92
imp 3036 1717
imp 3036 92
imp 3038 389
imp 3039 92
imp 3037 3040
imp 3041 92
imp 1711 3042
imp 1102 3043
imp 2186 3044
all 3045
all 3046
all 3047
imp 3048 150
imp 3032 3049
imp 2652 3050
imp 1519 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
+ 761 0
= 3060 504
imp 3061 92
all 3062
imp 3063 92
= 3028 1143
imp 3065 92
all 3066
imp 3067 92
= 525 2716
imp 3069 92
all 3070
imp 3071 92
v n11
= 269 3073
imp 3074 92
all 3075
imp 3076 92
imp 3077 1717
imp 3077 92
imp 3079 389
imp 3080 92
imp 3078 3081
imp 3082 92
imp 1711 3083
imp 1102 3084
imp 3072 3085
all 3086
all 3087
all 3088
imp 3089 150
imp 1650 3090
imp 2182 3091
imp 3068 3092
imp 3064 3093
all 3094
all 3095
all 3096
all 3097
all 3098
all 3099
all 3100
all 3101
= 1352 20
imp 3103 92
all 3104
imp 3105 92
= 73 145
imp 3107 92
all 3108
imp 3109 92
imp 1875 204
imp 3110 3111
imp 2321 3112
imp 3106 3113
imp 2993 3114
all 3115
all 3116
all 3117
all 3118
= 1352 130
imp 3120 92
all 3121
imp 3122 92
= 20 9
imp 412 92
imp 3125 364
imp 1053 3126
imp 1859 3127
imp 3124 3128
imp 3123 3129
all 3130
all 3131
all 3132
imp 3125 344
imp 1126 3134
all 3135
imp 3136 92
imp 3123 3137
imp 3138 92
imp 412 3139
imp 1859 3140
imp 3124 3141
imp 3123 3142
all 3143
all 3144
all 3145
* 387 130
s 3147
+ 3148 0
* 264 8
s 3150
= 3149 3151
imp 3152 92
all 3153
imp 3154 92
* 0 3151
+ 3156 3147
= 20 3157
imp 3158 92
all 3159
imp 3160 92
imp 3161 92
imp 3155 3162
imp 3163 92
= 525 761
imp 3165 92
all 3166
imp 3167 92
imp 3168 1725
all 3169
all 3170
all 3171
imp 3172 92
imp 3164 3173
imp 3174 92
imp 3175 92
imp 1691 3176
imp 3177 92
imp 3178 92
all 3179
imp 3180 92
imp 3181 92
all 3182
imp 3183 92
= 1352 8
imp 3185 92
all 3186
imp 3187 92
imp 3125 389
imp 932 3189
all 3190
imp 3191 92
imp 3188 3192
imp 3193 92
= 211 876
imp 3195 1533
imp 3196 92
imp 3197 92
imp 3194 3198
imp 3199 92
imp 3200 92
imp 1531 3201
imp 3202 92
imp 3203 92
all 3204
imp 3205 92
imp 3206 92
all 3207
imp 3208 92
imp 3209 92
all 3210
imp 3211 92
imp 3184 3212
imp 210 3213
imp 421 3214
all 3215
imp 3195 2102
imp 3194 3217
imp 1531 3218
all 3219
all 3220
all 3221
= 72 417
imp 3223 92
all 3224
imp 3225 92
imp 3195 3226
imp 3194 3227
imp 1531 3228
all 3229
all 3230
all 3231
imp 3195 895
all 3233
all 3234
imp 1859 412
imp 3124 3236
imp 3139 3237
all 3238
all 3239
all 3240
all 3127
imp 3242 92
imp 3106 3243
imp 3244 92
+ 54 8
= 0 3246
imp 2066 3247
imp 3245 3248
all 3249
all 3250
* 387 530
s 3252
+ 3253 0
s 530
* 3255 8
s 3256
= 3254 3257
imp 3258 92
all 3259
imp 3260 92
* 0 3257
+ 3262 3252
= 20 3263
imp 3264 92
all 3265
imp 3266 92
imp 3267 92
imp 3261 3268
imp 3269 92
* 1143 761
= 525 3271
imp 3272 92
all 3273
imp 3274 92
= 269 3271
imp 3276 92
all 3277
imp 3278 92
imp 3279 1717
imp 3279 92
imp 3281 389
imp 3282 92
imp 3280 3283
imp 3284 92
imp 1711 3285
imp 1102 3286
imp 3275 3287
all 3288
all 3289
all 3290
imp 3291 92
imp 3270 3292
imp 3293 92
imp 3294 92
imp 1691 3295
imp 3296 92
imp 3297 92
all 3298
imp 3299 92
imp 3300 92
all 3301
imp 3302 92
imp 3303 92
imp 103 3304
imp 3305 92
imp 3195 3306
imp 3194 3307
imp 1531 3308
all 3309
all 3310
all 3311
imp 3184 92
imp 210 3313
imp 3314 92
imp 3315 92
imp 421 3316
imp 3317 92
imp 3212 3318
imp 3318 3212
hyp
spec 3215 0 3321
mp 421 3322 3321
mp 210 3323 3321
mp 3184 3324 3321
intro 3325
mp 3184 3321 3321
intro 3327
intro 3328
mp 3314 3321 3329
intro 3330
dne 3331
mp 3184 3326 3332
intro 3333
mp 210 3321 3321
intro 3335
intro 3336
mp 3314 3321 3337
intro 3338
dne 3339
mp 210 3334 3340
intro 3341
mp 3315 3321 3321
intro 3343
intro 3344
mp 3317 3321 3345
intro 3346
dne 3347
mp 3315 3342 3348
intro 3349
mp 421 3321 3321
intro 3351
intro 3352
mp 3317 3321 3353
intro 3354
dne 3355
mp 421 3350 3356
intro 3357
mp 3318 3358 3321
intro 3359
mp 3320 3321 3360
= 20 417
imp 3362 92
all 3363
imp 3364 92
* 387 145
s 3366
+ 3367 0
= 3368 1264
imp 3369 92
all 3370
imp 3371 92
+ 1269 3366
= 20 3373
imp 3374 92
all 3375
imp 3376 92
imp 3377 92
imp 3372 3378
imp 3379 92
imp 3380 2055
imp 3381 92
imp 3382 92
imp 1691 3383
imp 3384 92
imp 3385 92
all 3386
imp 3387 92
imp 3388 92
all 3389
imp 3390 92
imp 3391 92
imp 2522 3392
imp 3393 92
imp 3394 92
imp 3365 3395
imp 3396 92
= 130 417
imp 3398 92
all 3399
imp 3400 92
+ 2583 0
= 3402 1506
imp 3403 92
all 3404
imp 3405 92
+ 1511 2582
= 20 3407
imp 3408 92
all 3409
imp 3410 92
imp 3411 92
imp 3406 3412
imp 3413 92
imp 1746 1843
all 3415
all 3416
all 3417
imp 3418 92
imp 3414 3419
imp 3420 92
imp 3421 92
imp 1691 3422
imp 3423 92
imp 3424 92
all 3425
imp 3426 92
imp 3427 92
all 3428
imp 3429 92
imp 3430 92
imp 2102 3431
imp 3432 92
imp 3433 92
imp 3401 3434
imp 3435 92
+ 2119 0
= 3437 2169
imp 3438 92
all 3439
imp 3440 92
+ 2174 2118
= 20 3442
imp 3443 92
all 3444
imp 3445 92
imp 3446 92
imp 3441 3447
imp 3448 92
imp 3449 2191
imp 3450 92
imp 3451 92
imp 1691 3452
imp 3453 92
imp 3454 92
all 3455
imp 3456 92
imp 3457 92
all 3458
imp 3459 92
imp 3460 92
imp 2640 3461
imp 3462 92
imp 3463 92
imp 2950 3464
imp 3465 92
= 0 145
refl 130
law 3468
subst 3467 130 62 3321 3469
imp 2900 1501
all 3471
all 3472
= 2117 2169
imp 3474 92
all 3475
imp 3476 92
+ 2174 504
= 20 3478
imp 3479 92
all 3480
imp 3481 92
imp 3482 92
imp 3477 3483
imp 3484 92
imp 3485 92
imp 3473 3486
imp 3487 92
imp 3488 92
imp 1367 3489
imp 3490 92
imp 3491 92
all 3492
imp 3493 92
imp 3494 92
all 3495
imp 3496 92
= 211 2488
= 166 417
imp 3499 92
all 3500
imp 3501 92
imp 3498 3502
imp 3194 3503
imp 3497 3504
= 187 1321
imp 3506 92
all 3507
imp 3508 92
imp 3509 1501
all 3510
all 3511
s 1143
* 3513 8
s 3514
= 503 3515
imp 3516 92
all 3517
imp 3518 92
* 0 3515
+ 3520 145
= 20 3521
imp 3522 92
all 3523
imp 3524 92
imp 3525 92
imp 3519 3526
imp 3527 92
imp 3528 92
imp 3512 3529
imp 3530 92
imp 3531 92
imp 1367 3532
imp 3533 92
imp 3534 92
all 3535
imp 3536 92
imp 3537 92
all 3538
imp 3539 92
imp 3540 3228
all 3541
spec 3231 20 3321
spec 3542 8 3543
spec 3505 0 3544
mp 1531 3545 3321
mp 3194 3546 3321
mp 3195 3547 3321
mp 3226 3321 3548
= 73 1
imp 3550 92
* 387 2858
s 3552
+ 3553 0
* 2859 8
s 3555
= 3554 3556
imp 3557 92
all 3558
imp 3559 92
* 0 3556
+ 3561 3552
= 20 3562
imp 3563 92
all 3564
imp 3565 92
imp 3566 92
imp 3560 3567
imp 3568 92
* 1288 761
= 525 3570
imp 3571 92
all 3572
imp 3573 92
= 269 3570
imp 3575 92
all 3576
imp 3577 92
imp 3578 1717
imp 3578 92
imp 3580 389
imp 3581 92
imp 3579 3582
imp 3583 92
imp 1711 3584
imp 1102 3585
imp 3574 3586
all 3587
all 3588
all 3589
imp 3590 92
imp 3569 3591
imp 3592 92
imp 3593 92
imp 1691 3594
imp 3595 92
imp 3596 92
all 3597
imp 3598 92
imp 3599 92
all 3600
imp 3601 92
imp 3602 92
imp 3551 3603
imp 3604 92
imp 3498 3605
imp 3194 3606
imp 3497 3607
imp 3540 3308
all 3609
spec 3311 20 3321
spec 3610 8 3611
spec 3608 0 3612
mp 1531 3613 3321
mp 3194 3614 3321
mp 3195 3615 3321
mp 3306 3549 3616
intro 3617
subst 3318 62 130 3470 3618
intro 3619
mp 1532 3321 3321
intro 3621
intro 3622
mp 3196 3321 3623
intro 3624
dne 3625
mp 1532 3620 3626
intro 3627
mp 3195 3321 3321
intro 3629
intro 3630
mp 3196 3321 3631
intro 3632
dne 3633
mp 3195 3628 3634
intro 3635
mp 3197 3321 3321
intro 3637
intro 3638
mp 3199 3321 3639
intro 3640
dne 3641
mp 3197 3636 3642
intro 3643
mp 3194 3321 3321
intro 3645
intro 3646
mp 3199 3321 3647
intro 3648
dne 3649
mp 3194 3644 3650
intro 3651
mp 3200 3321 3321
intro 3653
intro 3654
mp 3202 3321 3655
intro 3656
dne 3657
mp 3200 3652 3658
intro 3659
mp 1531 3321 3321
intro 3661
intro 3662
mp 3202 3321 3663
intro 3664
dne 3665
mp 1531 3660 3666
intro 3667
mp 3203 3668 3321
mp 3466 3321 3669
intro 3670
gen 3671
mp 3205 3321 3672
intro 3673
dne 3674
mp 3436 3321 3675
intro 3676
gen 3677
mp 3208 3321 3678
intro 3679
dne 3680
mp 3397 3321 3681
intro 3682
gen 3683
mp 3211 3321 3684
intro 3685
dne 3686
intro 3687
mp 3319 3361 3688
intro 3689
gen 3690
intro 3691
= 1 62
= 1 0
imp 3694 92
imp 256 3695
spec 207 1 3321
spec 3696 62 3697
= 252 166
imp 3699 92
all 3700
imp 3701 92
imp 256 3702
imp 307 3703
spec 915 8 3321
spec 3704 0 3705
imp 2652 92
imp 3473 3707
imp 3708 92
imp 3709 92
imp 1367 3710
imp 3711 92
imp 3712 92
all 3713
imp 3714 92
imp 3715 92
all 3716
imp 3717 92
imp 3718 256
imp 1281 1501
all 3720
all 3721
imp 3722 1391
imp 3723 92
imp 3724 92
imp 1367 3725
imp 3726 92
imp 3727 92
all 3728
imp 3729 92
imp 3730 92
all 3731
imp 3732 92
imp 3733 256
all 3734
spec 1678 387 3321
spec 262 54 3321
mp 394 3736 3737
spec 3735 20 3738
spec 3719 8 3739
mp 1531 3740 3321
mp 334 3706 3741
imp 3695 256
imp 115 3743
spec 228 1 3321
spec 3744 0 3745
spec 115 0 3321
mp 115 3746 3747
spec 3696 0 3697
imp 3188 256
imp 394 3750
imp 126 256
imp 334 3752
all 3753
spec 143 54 3321
spec 3754 387 3755
spec 3751 0 3756
mp 394 3757 3737
mp 3188 3321 3321
intro 3759
intro 3760
mp 3193 3321 3761
intro 3762
dne 3763
mp 3188 3758 3764
mp 256 3749 3765
refl 0
law 3767
subst 389 0 1 3321 3768
mp 3694 3766 3769
intro 3770
refl 1
law 3772
subst 209 1 0 3321 3773
mp 209 3771 3774
intro 3775
mp 3695 3748 3776
mp 256 3742 3777
mp 912 3698 3778
= 0 72
refl 62
law 3781
subst 3780 62 1 3321 3782
mp 3693 3779 3783
intro 3784
mp 103 3321 3785
* 504 145
s 3787
* 3788 8
s 3789
= 525 3790
imp 3791 92
all 3792
imp 3793 92
* 0 3790
+ 3795 130
= 20 3796
imp 3797 92
all 3798
imp 3799 92
imp 3800 92
imp 3794 3801
imp 3802 92
* 1288 1143
= 525 3804
imp 3805 92
all 3806
imp 3807 92
= 269 3804
imp 3809 92
all 3810
imp 3811 92
imp 3812 1717
imp 3812 92
imp 3814 389
imp 3815 92
imp 3813 3816
imp 3817 92
imp 1711 3818
imp 1102 3819
imp 3808 3820
all 3821
all 3822
all 3823
imp 3824 92
imp 3803 3825
imp 3826 92
imp 3827 92
imp 1691 3828
imp 3829 92
imp 3830 92
all 3831
imp 3832 92
imp 3833 92
all 3834
imp 3835 92
imp 3836 92
all 3837
* 1321 1288
= 269 3839
imp 3840 92
all 3841
imp 3842 92
imp 3843 1717
imp 3843 92
imp 3845 389
imp 3846 92
imp 3844 3847
imp 3848 92
imp 1711 3849
imp 1102 3850
imp 1831 3851
all 3852
all 3853
all 3854
imp 3855 92
imp 1277 3856
imp 3857 92
imp 3858 92
imp 1691 3859
imp 3860 92
imp 3861 92
all 3862
imp 3863 92
imp 3864 92
all 3865
imp 3866 92
imp 3867 92
all 3868
imp 3869 92
spec 1863 62 3321
spec 3870 62 3871
* 387 3787
s 3873
+ 3874 0
= 3875 3790
imp 3876 92
all 3877
imp 3878 92
+ 3795 3873
= 20 3880
imp 3881 92
all 3882
imp 3883 92
imp 3884 92
imp 3879 3885
imp 3886 92
imp 3887 3825
imp 3888 92
imp 3889 92
imp 1691 3890
imp 3891 92
imp 3892 92
all 3893
imp 3894 92
imp 3895 92
all 3896
imp 3897 92
* 761 504
s 3899
* 3900 8
s 3901
= 525 3902
imp 3903 92
all 3904
imp 3905 92
* 0 3902
+ 3907 130
= 20 3908
imp 3909 92
all 3910
imp 3911 92
imp 3912 92
imp 3906 3913
imp 3914 92
= 525 3839
imp 3916 92
all 3917
imp 3918 92
imp 3919 3851
all 3920
all 3921
all 3922
imp 3923 92
imp 3915 3924
imp 3925 92
imp 3926 92
imp 1691 3927
imp 3928 92
imp 3929 92
all 3930
imp 3931 92
imp 3932 92
all 3933
imp 3934 92
* 387 72
+ 9 3936
= 10 3937
* 387 312
+ 0 3939
= 16 3940
= 8 3939
imp 3941 3942
spec 49 0 3321
spec 48 3936 3944
spec 3943 9 3945
+ 186 8
= 3947 0
+ 0 9
= 1716 0
* 2488 9
* 3147 186
= 3952 0
* 2488 8
+ 3954 2488
* 3147 20
+ 3956 3147
= 3957 0
+ 3954 9
+ 3956 186
= 3960 0
* 8 20
+ 3962 3962
+ 8 3963
+ 54 3964
+ 186 3939
= 0 3966
= 3966 0
+ 3246 3963
+ 54 20
+ 3970 0
+ 54 28
= 3971 3972
+ 3246 0
+ 54 11
= 3974 3975
all 3976
spec 26 54 3321
spec 3977 8 3978
spec 3973 3963 3979
+ 3246 3936
+ 3970 3939
= 3982 3971
= 3939 0
+ 54 54
* 3985 3962
* 3985 2388
= 3987 0
* 54 3962
+ 3989 3989
* 54 2388
+ 3991 3991
= 3992 0
+ 3962 3989
+ 2388 3991
+ 2388 0
= 3995 3996
spec 59 3962 3321
refl 3994
law 3999
subst 3997 3989 3962 3998 4000
+ 0 3991
= 3992 4002
refl 3990
law 4004
subst 4003 3989 3962 3998 4005
subst 3993 3994 3963 4001 4006
* 3985 0
+ 58 58
= 4008 4009
* 3246 0
+ 58 62
= 4011 4012
all 4013
spec 83 54 3321
spec 4014 54 4015
spec 4010 3962 4016
subst 3988 3990 3963 4007 4017
* 3985 72
* 3985 312
= 4020 4008
= 346 1663
spec 69 20 3321
spec 4022 8 4023
refl 4019
law 4025
subst 4021 72 3962 4024 4026
* 0 312
= 3939 4028
= 0 3985
= 3985 0
+ 54 1
s 4032
= 4033 211
add0 54
law 4035
refl 4033
law 4037
subst 4034 4032 54 4036 4038
addS 54 1
law 4040
subst 4031 4033 387 4039 4041
refl 3985
law 4043
subst 4030 3985 387 4042 4044
refl 3936
law 4046
subst 4029 387 3985 4045 4047
subst 3984 4019 3986 4027 4048
subst 3984 3986 3963 4018 4049
refl 3981
law 4051
subst 3983 3936 3963 4050 4052
= 3966 3940
= 186 0
+ 8 54
= 28 45
spec 18 8 3321
spec 4057 54 4058
+ 20 54
= 0 4060
= 4060 0
+ 8 1
s 4063
+ 20 1
s 4065
= 4066 211
add0 8
law 4068
refl 4064
law 4070
subst 4067 4063 8 4069 4071
addS 8 1
law 4073
subst 4062 4064 9 4072 4074
refl 4056
law 4076
subst 4061 4056 9 4075 4077
subst 4055 4056 3246 4059 4078
refl 3937
law 4080
subst 4054 9 3246 4079 4081
subst 3968 3981 3969 4053 4082
subst 3968 3969 3965 3980 4083
subst 3967 3937 3965 4084 4081
+ 3963 3246
+ 2388 2388
+ 4087 3970
= 4088 0
+ 8 3962
+ 54 4090
+ 3962 4091
+ 20 2388
+ 54 4093
+ 2388 4094
= 4095 0
+ 3962 4090
+ 54 4097
+ 2388 4093
+ 54 4099
= 4100 252
+ 2388 28
+ 20 3996
= 4102 4103
* 130 145
+ 4105 11
+ 4105 0
+ 8 4107
= 4106 4108
all 4109
spec 37 3962 3321
spec 4110 8 4111
spec 4104 3962 4112
refl 4098
law 4114
subst 4101 4097 3964 4113 4115
+ 2388 252
+ 54 3996
= 4117 4118
spec 4110 54 4111
spec 4119 4090 4120
subst 4096 4098 3965 4116 4121
+ 3962 3246
+ 3962 4123
+ 2388 3970
+ 2388 4125
= 4126 3996
= 4125 0
+ 3962 8
+ 54 4129
+ 2388 20
+ 54 4131
= 4132 252
+ 0 2388
= 3996 4134
spec 18 3962 3321
spec 4135 8 4136
refl 4130
law 4138
subst 4133 4129 4090 4137 4139
spec 4119 8 4120
subst 4128 4130 4091 4140 4141
refl 4124
law 4143
subst 4127 4123 4091 4142 4144
+ 4087 0
+ 2388 3996
= 4146 4147
+ 4105 8
+ 4149 0
= 4150 4106
all 4151
spec 26 3962 3321
spec 4152 3962 4153
spec 4148 3246 4154
subst 4089 4124 4092 4145 4155
subst 4089 4092 3965 4122 4156
+ 3963 9
+ 4087 186
= 4159 4146
refl 4158
law 4161
subst 4160 9 3246 4079 4162
+ 0 186
= 3960 4164
= 3956 0
+ 20 20
* 4167 8
+ 130 130
* 4169 20
= 4170 0
+ 72 72
+ 312 312
= 4173 0
+ 3962 72
+ 2388 312
= 4176 3996
refl 4175
law 4178
subst 4177 72 3962 4024 4179
+ 0 312
= 4173 4181
refl 4172
law 4183
subst 4182 72 3962 4024 4184
subst 4174 4175 3963 4180 4185
* 4169 0
+ 346 346
= 4187 4188
+ 145 8
* 4190 0
+ 477 62
= 4191 4192
all 4193
spec 83 20 3321
spec 4194 20 4195
spec 4189 8 4196
subst 4171 4172 3963 4186 4197
* 0 20
= 3956 4199
= 3147 0
* 3985 20
* 3985 130
= 4203 0
* 54 20
+ 4205 4205
* 54 130
+ 4207 4207
= 4208 0
+ 20 4205
+ 130 4207
= 4211 131
spec 59 20 3321
refl 4210
law 4214
subst 4212 4205 20 4213 4215
+ 0 4207
= 4208 4217
refl 4206
law 4219
subst 4218 4205 20 4213 4220
subst 4209 4210 4167 4216 4221
spec 4010 20 4016
subst 4204 4206 4167 4222 4223
= 3147 1663
refl 2488
law 4226
subst 4225 387 3985 4045 4227
subst 4201 4202 4167 4224 4228
refl 3954
law 4230
subst 4200 2488 4167 4229 4231
subst 4166 4168 3963 4198 4232
refl 3959
law 4234
subst 4165 3954 3963 4233 4235
subst 3961 4158 4086 4163 4236
subst 3961 4086 3965 4157 4237
subst 3961 3965 3937 4085 4238
+ 3956 0
= 3957 4240
= 0 186
refl 9
law 4243
subst 4242 9 2488 3321 4244
refl 3955
law 4246
subst 4241 2488 9 4245 4247
subst 3958 3959 3937 4239 4248
+ 3962 4167
+ 3962 4250
= 0 3957
+ 3963 4167
spec 4148 4167 4154
+ 3963 2488
+ 4087 3147
= 4256 4146
refl 4255
law 4258
subst 4257 2488 4167 4229 4259
+ 0 3147
= 3957 4261
subst 4262 3954 3963 4233 4247
subst 3958 4255 4253 4260 4263
subst 3958 4253 4251 4254 4264
subst 4252 3955 4251 4265 4247
* 4167 3246
* 4169 3970
= 4268 0
+ 3962 20
+ 4270 4270
+ 2388 130
+ 4272 4272
= 4273 0
+ 20 4270
+ 3962 4275
+ 130 4272
+ 2388 4277
= 4278 3996
+ 130 3996
+ 2388 131
= 4280 4281
+ 145 11
+ 8 146
= 4283 4284
all 4285
spec 37 20 3321
spec 4286 3962 4287
spec 4282 20 4288
refl 4276
law 4290
subst 4279 4275 4250 4289 4291
+ 4272 0
= 4293 4281
spec 4152 20 4153
spec 4294 4270 4295
subst 4274 4276 4251 4292 4296
* 20 3246
+ 4298 4298
* 130 3970
+ 4300 4300
= 4301 0
+ 4270 4298
+ 4272 4300
= 4304 4293
= 4300 0
+ 20 3962
= 131 2750
spec 18 20 3321
spec 4308 3962 4309
* 20 54
+ 4311 72
* 130 54
+ 4313 312
= 4314 0
+ 20 72
+ 130 312
= 4317 131
refl 4316
law 4319
subst 4318 72 3962 4024 4320
= 4314 4181
spec 56 20 3321
refl 4312
law 4324
subst 4322 4311 20 4323 4325
subst 4315 4316 4307 4321 4326
* 130 252
+ 4313 346
= 4328 4329
* 145 11
+ 475 477
= 4331 4332
all 4333
spec 77 20 3321
spec 4334 54 4335
spec 4330 8 4336
subst 4306 4312 4307 4327 4337
subst 4306 4307 4270 4310 4338
refl 4303
law 4340
subst 4305 4298 4270 4339 4341
+ 0 4300
= 4301 4343
refl 4299
law 4345
subst 4344 4298 4270 4339 4346
subst 4302 4303 4271 4342 4347
spec 4189 3246 4196
subst 4269 4299 4271 4348 4349
subst 4269 4271 4251 4297 4350
* 4167 9
* 4169 186
= 4353 4187
refl 4352
law 4355
subst 4354 9 3246 4079 4356
* 0 186
= 3952 4358
refl 3951
law 4360
subst 4359 2488 4167 4229 4361
subst 3953 4352 4267 4357 4362
subst 3953 4267 4251 4351 4363
subst 3953 4251 3955 4266 4364
subst 3953 3955 3937 4249 4365
= 3949 3951
+ 1414 0
= 4368 3790
imp 4369 92
all 4370
imp 4371 92
+ 3795 502
= 20 4373
imp 4374 92
all 4375
imp 4376 92
imp 4377 92
imp 4372 4378
imp 4379 92
imp 3812 1886
imp 4381 92
imp 4382 1717
imp 4382 92
imp 4384 389
imp 4385 92
imp 4383 4386
imp 4387 92
imp 1711 4388
imp 1102 4389
imp 3808 4390
all 4391
all 4392
all 4393
imp 4394 92
imp 4380 4395
imp 4396 92
imp 4397 92
imp 1691 4398
imp 4399 92
imp 4400 92
all 4401
imp 4402 92
imp 4403 92
all 4404
imp 4405 92
imp 4406 92
imp 4367 4407
= 2753 3515
imp 4409 92
all 4410
imp 4411 92
+ 3520 761
= 20 4413
imp 4414 92
all 4415
imp 4416 92
imp 4417 92
imp 4412 4418
imp 4419 92
imp 4420 92
imp 3512 4421
imp 4422 92
imp 4423 92
imp 1367 4424
imp 4425 92
imp 4426 92
all 4427
imp 4428 92
imp 4429 92
all 4430
imp 4431 92
= 4164 3952
+ 1785 0
= 4434 3902
imp 4435 92
all 4436
imp 4437 92
+ 3907 505
= 20 4439
imp 4440 92
all 4441
imp 4442 92
imp 4443 92
imp 4438 4444
imp 4445 92
imp 3843 1886
imp 4447 92
imp 4448 1717
imp 4448 92
imp 4450 389
imp 4451 92
imp 4449 4452
imp 4453 92
imp 1711 4454
imp 1102 4455
imp 3919 4456
all 4457
all 4458
all 4459
imp 4460 92
imp 4446 4461
imp 4462 92
imp 4463 92
imp 1691 4464
imp 4465 92
imp 4466 92
all 4467
imp 4468 92
imp 4469 92
all 4470
imp 4471 92
imp 4472 92
imp 4433 4473
imp 4474 92
imp 3935 4475
imp 4432 4476
= 187 2716
imp 4478 92
all 4479
imp 4480 92
imp 4481 1501
all 4482
all 4483
* 1801 8
s 4485
= 503 4486
imp 4487 92
all 4488
imp 4489 92
* 0 4486
+ 4491 145
= 20 4492
imp 4493 92
all 4494
imp 4495 92
imp 4496 92
imp 4490 4497
imp 4498 92
imp 4499 92
imp 4484 4500
imp 4501 92
imp 4502 92
imp 1367 4503
imp 4504 92
imp 4505 92
all 4506
imp 4507 92
imp 4508 92
all 4509
imp 4510 92
* 145 761
s 4512
* 4513 8
s 4514
= 525 4515
imp 4516 92
all 4517
imp 4518 92
* 0 4515
+ 4520 130
= 20 4521
imp 4522 92
all 4523
imp 4524 92
imp 4525 92
imp 4519 4526
imp 4527 92
* 1143 1321
= 525 4529
imp 4530 92
all 4531
imp 4532 92
= 269 4529
imp 4534 92
all 4535
imp 4536 92
imp 4537 1717
imp 4537 92
imp 4539 389
imp 4540 92
imp 4538 4541
imp 4542 92
imp 1711 4543
imp 1102 4544
imp 4533 4545
all 4546
all 4547
all 4548
imp 4549 92
imp 4528 4550
imp 4551 92
imp 4552 92
imp 1691 4553
imp 4554 92
imp 4555 92
all 4556
imp 4557 92
imp 4558 92
all 4559
imp 4560 92
+ 0 264
* 876 264
= 4562 4563
s 1403
+ 4565 0
= 4566 4515
imp 4567 92
all 4568
imp 4569 92
+ 4520 1403
= 20 4571
imp 4572 92
all 4573
imp 4574 92
imp 4575 92
imp 4570 4576
imp 4577 92
imp 4537 1886
imp 4579 92
imp 4580 1717
imp 4580 92
imp 4582 389
imp 4583 92
imp 4581 4584
imp 4585 92
imp 1711 4586
imp 1102 4587
imp 4533 4588
all 4589
all 4590
all 4591
imp 4592 92
imp 4578 4593
imp 4594 92
imp 4595 92
imp 1691 4596
imp 4597 92
imp 4598 92
all 4599
imp 4600 92
imp 4601 92
all 4602
imp 4603 92
imp 4604 92
imp 4564 4605
imp 4606 92
imp 4561 4607
imp 4511 4608
all 4609
+ 0 502
* 876 502
= 4611 4612
s 3513
+ 4614 0
= 4615 2702
imp 4616 92
all 4617
imp 4618 92
+ 2707 3513
= 20 4620
imp 4621 92
all 4622
imp 4623 92
imp 4624 92
imp 4619 4625
imp 4626 92
imp 4627 2780
imp 4628 92
imp 4629 92
imp 1691 4630
imp 4631 92
imp 4632 92
all 4633
imp 4634 92
imp 4635 92
all 4636
imp 4637 92
imp 4638 92
imp 4613 4639
imp 4640 92
imp 2749 4641
imp 1531 4642
all 4643
all 4644
= 4368 1264
imp 4646 92
all 4647
imp 4648 92
+ 1269 502
= 20 4650
imp 4651 92
all 4652
imp 4653 92
imp 4654 92
imp 4649 4655
imp 4656 92
imp 4657 2055
imp 4658 92
imp 4659 92
imp 1691 4660
imp 4661 92
imp 4662 92
all 4663
imp 4664 92
imp 4665 92
all 4666
imp 4667 92
= 130 891
imp 4669 92
all 4670
imp 4671 92
imp 1650 3419
imp 4673 92
imp 4674 92
imp 1691 4675
imp 4676 92
imp 4677 92
all 4678
imp 4679 92
imp 4680 92
all 4681
imp 4682 92
* 145 1288
s 4684
* 4685 8
s 4686
= 525 4687
imp 4688 92
all 4689
imp 4690 92
* 0 4687
+ 4692 130
= 20 4693
imp 4694 92
all 4695
imp 4696 92
imp 4697 92
imp 4691 4698
imp 4699 92
* 1143 3073
= 525 4701
imp 4702 92
all 4703
imp 4704 92
= 269 4701
imp 4706 92
all 4707
imp 4708 92
imp 4709 1717
imp 4709 92
imp 4711 389
imp 4712 92
imp 4710 4713
imp 4714 92
imp 1711 4715
imp 1102 4716
imp 4705 4717
all 4718
all 4719
all 4720
imp 4721 92
imp 4700 4722
imp 4723 92
imp 4724 92
imp 1691 4725
imp 4726 92
imp 4727 92
all 4728
imp 4729 92
imp 4730 92
all 4731
imp 4732 92
= 2753 4687
imp 4734 92
all 4735
imp 4736 92
+ 4692 761
= 20 4738
imp 4739 92
all 4740
imp 4741 92
imp 4742 92
imp 4737 4743
imp 4744 92
imp 4709 1886
imp 4746 92
imp 4747 1717
imp 4747 92
imp 4749 389
imp 4750 92
imp 4748 4751
imp 4752 92
imp 1711 4753
imp 1102 4754
imp 4705 4755
all 4756
all 4757
all 4758
imp 4759 92
imp 4745 4760
imp 4761 92
imp 4762 92
imp 1691 4763
imp 4764 92
imp 4765 92
all 4766
imp 4767 92
imp 4768 92
all 4769
imp 4770 92
imp 4771 92
imp 2752 4772
imp 4773 92
imp 4733 4774
imp 1531 4775
all 4776
all 4777
all 4778
imp 4683 4779
imp 4672 4780
spec 2802 8 3321
spec 4781 9 4782
= 9 2488
= 211 3147
imp 4785 895
spec 3234 20 3321
spec 4786 8 4787
mp 4784 4788 3321
mp 2012 4783 4789
imp 4683 92
all 4791
imp 1831 1758
all 4793
all 4794
all 4795
imp 4796 92
imp 1277 4797
imp 4798 92
imp 4799 92
imp 1691 4800
imp 4801 92
imp 4802 92
all 4803
imp 4804 92
imp 4805 92
all 4806
imp 4807 92
imp 4808 92
all 4809
imp 4810 92
spec 1863 8 3321
spec 4811 8 4812
= 4434 1506
imp 4814 92
all 4815
imp 4816 92
+ 1511 505
= 20 4818
imp 4819 92
all 4820
imp 4821 92
imp 4822 92
imp 4817 4823
imp 4824 92
imp 4825 3419
imp 4826 92
imp 4827 92
imp 1691 4828
imp 4829 92
imp 4830 92
all 4831
imp 4832 92
imp 4833 92
all 4834
imp 4835 92
= 0 264
= 264 0
spec 4308 54 4309
+ 130 54
= 0 4840
= 4840 0
+ 130 1
s 4843
= 4844 211
add0 20
law 4846
refl 4066
law 4848
subst 4845 4065 20 4847 4849
addS 20 1
law 4851
subst 4842 4066 186 4850 4852
refl 4060
law 4854
subst 4841 4060 186 4853 4855
subst 4838 4060 3970 4839 4856
refl 186
law 4858
subst 4837 186 3970 4857 4859
= 1352 145
imp 4861 92
all 4862
imp 4863 92
imp 3125 3467
imp 1009 4865
all 4866
imp 4867 92
imp 4864 4868
imp 4869 92
+ 54 130
= 0 4871
imp 3004 4872
imp 4870 4873
spec 3250 20 3321
spec 4874 0 4875
mp 3139 4876 3321
mp 4683 4877 3321
subst 122 3970 186 4860 4878
subst 3004 0 186 4879 3321
mp 4836 3321 4880
intro 4881
gen 4882
mp 4792 4813 4883
intro 4884
dne 4885
mp 4668 4790 4886
spec 4645 130 4887
spec 4610 20 4888
spec 4477 0 4889
mp 3497 4890 3321
mp 3836 4891 3321
mp 4367 3321 3321
intro 4893
intro 4894
mp 4408 4892 4895
intro 4896
dne 4897
subst 3950 3951 3937 4366 4898
+ 54 16
+ 0 3246
+ 8 252
= 4902 3975
spec 37 0 3321
spec 36 54 4904
spec 4903 8 4905
= 1716 11
refl 3949
law 4908
subst 4907 9 3246 4079 4909
subst 3950 4901 4900 4906 4910
subst 1717 3949 4900 4911 4909
+ 3970 8
= 4913 0
+ 54 21
= 4915 252
spec 4057 0 4058
refl 3975
law 4918
subst 4916 11 16 4917 4919
spec 3973 0 3979
subst 4914 3975 4900 4920 4921
= 3947 16
refl 10
law 4924
subst 4923 9 3246 4079 4925
subst 3948 3974 4900 4922 4926
subst 3948 4900 3949 4912 4927
subst 3948 3949 3937 4899 4928
mp 3938 3946 4929
subst 3935 0 3936 4930 3321
mp 3898 3321 4931
intro 4932
gen 4933
mp 3838 3872 4934
intro 4935
dne 4936
mp 3303 3786 4937
intro 4938
intro 4939
intro 4940
intro 4941
gen 4942
gen 4943
gen 4944
mp 3312 3692 4945
intro 4946
= 20 211
imp 4948 92
all 4949
spec 257 8 3321
spec 3751 8 3756
mp 394 4952 3737
mp 3106 3321 3321
intro 4954
intro 4955
mp 3244 3321 4956
intro 4957
dne 4958
mp 3106 4953 4959
mp 334 4951 4960
= 8 3970
imp 1831 3044
all 4963
all 4964
all 4965
imp 4966 92
imp 1277 4967
imp 4968 92
imp 4969 92
imp 1691 4970
imp 4971 92
imp 4972 92
all 4973
imp 4974 92
imp 4975 92
all 4976
imp 4977 92
imp 4978 92
all 4979
imp 4980 92
spec 1863 20 3321
spec 4981 0 4982
= 20 4871
= 130 0
+ 8 145
+ 0 145
= 4986 4987
= 130 9
= 1352 504
imp 4990 92
all 4991
imp 4992 92
= 0 504
imp 3125 4994
imp 2368 4995
all 4996
imp 4997 92
imp 4993 4998
imp 4999 92
= 145 186
imp 1746 3044
all 5002
all 5003
all 5004
imp 5005 92
imp 1650 5006
imp 5007 92
imp 5008 92
imp 1691 5009
imp 5010 92
imp 5011 92
all 5012
imp 5013 92
imp 5014 92
all 5015
imp 5016 92
imp 5017 412
imp 5001 5018
imp 5000 5019
= 1352 761
imp 5021 92
all 5022
imp 5023 92
= 62 1143
imp 5025 92
all 5026
imp 5027 92
= 0 761
imp 3125 5029
imp 5028 5030
all 5031
imp 5032 92
imp 5024 5033
imp 5034 92
= 504 9
imp 1831 3085
all 5037
all 5038
all 5039
imp 5040 92
imp 1277 5041
imp 5042 92
imp 5043 92
imp 1691 5044
imp 5045 92
imp 5046 92
all 5047
imp 5048 92
imp 5049 92
all 5050
imp 5051 92
imp 5052 412
imp 5036 5053
imp 5035 5054
all 5055
spec 3240 130 3321
spec 5056 8 5057
spec 5020 0 5058
mp 4870 5059 3321
mp 4989 5060 3321
mp 4808 5061 3321
refl 2750
law 5063
subst 4988 0 54 5062 5064
imp 3485 2191
imp 5066 92
imp 5067 92
imp 1691 5068
imp 5069 92
imp 5070 92
all 5071
imp 5072 92
imp 5073 92
all 5074
imp 5075 92
imp 1519 5006
imp 5077 92
imp 5078 92
imp 1691 5079
imp 5080 92
imp 5081 92
all 5082
imp 5083 92
imp 5084 92
all 5085
imp 5086 92
= 525 3515
imp 5088 92
all 5089
imp 5090 92
+ 3520 130
= 20 5092
imp 5093 92
all 5094
imp 5095 92
imp 5096 92
imp 5091 5097
imp 5098 92
imp 3072 3044
all 5100
all 5101
all 5102
imp 5103 92
imp 5099 5104
imp 5105 92
imp 5106 92
imp 1691 5107
imp 5108 92
imp 5109 92
all 5110
imp 5111 92
imp 5112 92
all 5113
imp 5114 92
= 0 4986
imp 5115 5116
imp 5087 5117
imp 5001 5118
= 504 264
imp 2186 3085
all 5121
all 5122
all 5123
imp 5124 92
imp 2182 5125
imp 5126 92
imp 5127 92
imp 1691 5128
imp 5129 92
imp 5130 92
all 5131
imp 5132 92
imp 5133 92
all 5134
imp 5135 92
= 525 4486
imp 5137 92
all 5138
imp 5139 92
+ 4491 130
= 20 5141
imp 5142 92
all 5143
imp 5144 92
imp 5145 92
imp 5140 5146
imp 5147 92
= 525 3073
imp 5149 92
all 5150
imp 5151 92
imp 5152 3085
all 5153
all 5154
all 5155
imp 5156 92
imp 5148 5157
imp 5158 92
imp 5159 92
imp 1691 5160
imp 5161 92
imp 5162 92
all 5163
imp 5164 92
imp 5165 92
all 5166
imp 5167 92
+ 8 504
= 0 5169
imp 5168 5170
imp 5136 5171
imp 5120 5172
all 5173
= 761 186
v n12
= 269 5176
imp 5177 92
all 5178
imp 5179 92
imp 5180 1717
imp 5180 92
imp 5182 389
imp 5183 92
imp 5181 5184
imp 5185 92
imp 1711 5186
imp 1102 5187
imp 1746 5188
all 5189
all 5190
all 5191
imp 5192 92
imp 1519 5193
imp 5194 92
imp 5195 92
imp 1691 5196
imp 5197 92
imp 5198 92
all 5199
imp 5200 92
imp 5201 92
all 5202
imp 5203 92
s 1321
* 5205 8
s 5206
= 525 5207
imp 5208 92
all 5209
imp 5210 92
* 0 5207
+ 5212 130
= 20 5213
imp 5214 92
all 5215
imp 5216 92
imp 5217 92
imp 5211 5218
imp 5219 92
= 525 5176
imp 5221 92
all 5222
imp 5223 92
imp 5224 5188
all 5225
all 5226
all 5227
imp 5228 92
imp 5220 5229
imp 5230 92
imp 5231 92
imp 1691 5232
imp 5233 92
imp 5234 92
all 5235
imp 5236 92
imp 5237 92
all 5238
imp 5239 92
+ 8 761
= 0 5241
imp 5240 5242
imp 5204 5243
imp 5175 5244
all 5245
all 5246
spec 3011 130 3321
spec 5247 8 5248
spec 5174 0 5249
spec 5119 20 5250
mp 4989 5251 3321
mp 4808 5252 3321
mp 5076 5253 3321
subst 4985 2750 4871 5065 5254
mp 4984 3321 5255
intro 5256
gen 5257
mp 4810 4983 5258
intro 5259
dne 5260
mp 4962 3321 5261
intro 5262
gen 5263
mp 4950 4961 5264
intro 5265
dne 5266
intro 5267
intro 5268
gen 5269
gen 5270
mp 3251 4947 5271
intro 5272
= 8 54
imp 2315 301
imp 2640 3013
imp 5276 92
imp 5275 5277
= 146 145
imp 5279 92
all 5280
imp 5281 92
= 3028 504
imp 5283 92
all 5284
imp 5285 92
* 505 20
s 5287
= 10 5288
imp 5289 92
all 5290
imp 5291 92
* 0 5288
+ 5293 8
= 130 5294
imp 5295 92
all 5296
imp 5297 92
imp 5298 92
imp 5292 5299
imp 5300 92
imp 725 209
imp 725 92
imp 5303 412
imp 5304 92
imp 5302 5305
imp 5306 92
imp 5301 5307
imp 5286 5308
= 28 761
imp 5310 92
all 5311
imp 5312 92
imp 2522 412
imp 5314 92
imp 330 5315
imp 5316 92
imp 970 5317
imp 5313 5318
all 5319
= 10 1373
imp 5321 92
all 5322
imp 5323 92
+ 1378 8
= 145 5325
imp 5326 92
all 5327
imp 5328 92
imp 5329 92
imp 5324 5330
imp 5331 92
= 9 1
imp 5333 209
imp 5333 92
imp 5335 412
imp 5336 92
imp 5334 5337
imp 5338 92
imp 5332 5339
imp 1281 5340
all 5341
imp 5320 5342
all 5343
= 5 504
imp 5345 92
all 5346
imp 5347 92
s 4205
= 10 5349
imp 5350 92
all 5351
imp 5352 92
* 0 5349
+ 5354 8
= 130 5355
imp 5356 92
all 5357
imp 5358 92
imp 5359 92
imp 5353 5360
imp 5361 92
= 1 1
imp 5363 209
imp 5363 92
imp 5365 412
imp 5366 92
imp 5364 5367
imp 5368 92
imp 5362 5369
imp 5348 5370
all 5371
ind 5320
= 252 5349
imp 5374 92
all 5375
imp 5376 92
+ 5354 1
= 130 5378
imp 5379 92
all 5380
imp 5381 92
imp 5382 92
imp 5377 5383
imp 5384 92
s 4207
= 187 5386
imp 5387 92
all 5388
imp 5389 92
* 0 5386
+ 5391 20
= 145 5392
imp 5393 92
all 5394
imp 5395 92
imp 5396 92
imp 5390 5397
imp 5398 92
= 10 5386
imp 5400 92
all 5401
imp 5402 92
+ 5391 8
= 145 5404
imp 5405 92
all 5406
imp 5407 92
imp 5408 92
imp 5403 5409
imp 5410 92
imp 5411 122
imp 5399 5412
* 54 145
s 5414
= 187 5415
imp 5416 92
all 5417
imp 5418 92
* 0 5415
+ 5420 20
= 504 5421
imp 5422 92
all 5423
imp 5424 92
imp 5425 92
imp 5419 5426
imp 5427 92
= 10 5415
imp 5429 92
all 5430
imp 5431 92
+ 5420 8
= 504 5433
imp 5434 92
all 5435
imp 5436 92
imp 5437 92
imp 5432 5438
imp 5439 92
imp 5440 122
imp 5428 5441
all 5442
= 187 1021
imp 5444 92
all 5445
imp 5446 92
* 0 1021
+ 5448 20
= 761 5449
imp 5450 92
all 5451
imp 5452 92
imp 5453 92
imp 5447 5454
imp 5455 92
= 10 1021
imp 5457 92
all 5458
imp 5459 92
+ 5448 8
= 761 5461
imp 5462 92
all 5463
imp 5464 92
imp 5465 92
imp 5460 5466
imp 5467 92
imp 5468 122
imp 5456 5469
all 5470
all 5471
= 1143 1095
imp 5473 92
all 5474
imp 5475 92
imp 5476 92
imp 1093 5477
imp 5478 92
= 1143 1216
imp 5480 92
all 5481
imp 5482 92
imp 5483 92
imp 1215 5484
imp 5485 92
imp 5486 122
imp 5479 5487
all 5488
all 5489
all 5490
spec 1229 20 3321
spec 5491 8 5492
spec 5472 1 5493
spec 5443 0 5494
spec 5413 1 5495
mp 5362 5496 3321
mp 5385 5497 3321
intro 5498
mp 5364 3321 5499
mp 5363 3321 3773
intro 5501
dne 5502
intro 5503
mp 5366 5500 5504
intro 5505
intro 5506
intro 5507
gen 5508
mp 5372 5373 5509
imp 1223 92
all 5511
= 10 1018
imp 5513 92
all 5514
imp 5515 92
* 0 1018
+ 5517 8
= 761 5518
imp 5519 92
all 5520
imp 5521 92
imp 5522 92
imp 5516 5523
imp 5524 92
imp 5525 92
all 5526
imp 5527 92
= 1143 963
imp 5529 92
all 5530
imp 5531 92
imp 5532 92
imp 952 5533
imp 5534 92
imp 5535 92
all 5536
imp 5537 92
all 5538
spec 980 130 3321
spec 5539 20 5540
spec 5528 8 5541
= 186 1
imp 5543 302
imp 5543 92
imp 5545 5274
imp 5546 92
imp 5544 5547
imp 5548 92
= 1 186
= 252 264
imp 5551 92
all 5552
imp 5553 92
spec 3696 186 3697
spec 262 20 3321
mp 5554 5555 5556
subst 4837 186 1 3321 4859
mp 5550 5557 5558
intro 5559
mp 5543 5560 3321
intro 5561
dne 5562
intro 5563
mp 5544 3321 5564
imp 301 209
imp 2102 412
imp 5567 92
imp 5566 5568
= 131 1143
imp 5570 92
all 5571
imp 5572 92
= 146 1288
imp 5574 92
all 5575
imp 5576 92
* 502 504
s 5578
= 10 5579
imp 5580 92
all 5581
imp 5582 92
* 0 5579
+ 5584 8
= 761 5585
imp 5586 92
all 5587
imp 5588 92
imp 5589 92
imp 5583 5590
imp 5591 92
imp 2315 209
imp 2640 412
imp 5594 92
imp 5593 5595
imp 5596 92
imp 5592 5597
imp 5577 5598
spec 5599 0 3321
= 131 264
imp 5601 92
all 5602
imp 5603 92
= 146 502
imp 5605 92
all 5606
imp 5607 92
= 503 8
imp 5609 92
all 5610
imp 5611 92
imp 5612 1234
imp 5608 5613
= 3028 20
imp 5615 92
all 5616
imp 5617 92
= 3028 8
imp 5619 92
all 5620
imp 5621 92
imp 126 5622
imp 5618 5623
all 5624
spec 143 20 3321
spec 5625 186 5626
spec 5614 761 5627
spec 120 20 3321
mp 5604 5628 5629
mp 1831 5630 3321
mp 5573 5600 5631
mp 1223 5632 3321
mp 5567 3321 3321
intro 5634
intro 5635
mp 5569 5633 5636
intro 5637
dne 5638
mp 2102 5639 3321
= 8 4164
imp 1835 5641
imp 1837 122
imp 5643 92
imp 5642 5644
= 187 1698
imp 5646 92
all 5647
imp 5648 92
+ 1703 20
= 504 5650
imp 5651 92
all 5652
imp 5653 92
imp 5654 92
imp 5649 5655
imp 5656 92
= 503 1288
imp 5658 92
all 5659
imp 5660 92
= 187 5579
imp 5662 92
all 5663
imp 5664 92
+ 5584 20
= 761 5666
imp 5667 92
all 5668
imp 5669 92
imp 5670 92
imp 5665 5671
imp 5672 92
* 1414 504
s 5674
= 10 5675
imp 5676 92
all 5677
imp 5678 92
* 0 5675
+ 5680 8
= 761 5681
imp 5682 92
all 5683
imp 5684 92
imp 5685 92
imp 5679 5686
imp 5687 92
= 513 1321
imp 5689 92
all 5690
imp 5691 92
+ 8 264
= 0 5693
imp 5692 5694
imp 5692 92
imp 5696 389
imp 5697 92
imp 5695 5698
imp 5699 92
imp 5688 5700
imp 5673 5701
imp 5661 5702
= 2117 1321
imp 5704 92
all 5705
imp 5706 92
* 505 761
s 5708
= 187 5709
imp 5710 92
all 5711
imp 5712 92
* 0 5709
+ 5714 20
= 1143 5715
imp 5716 92
all 5717
imp 5718 92
imp 5719 92
imp 5713 5720
imp 5721 92
* 1785 761
s 5723
= 10 5724
imp 5725 92
all 5726
imp 5727 92
* 0 5724
+ 5729 8
= 1143 5730
imp 5731 92
all 5732
imp 5733 92
imp 5734 92
imp 5728 5735
imp 5736 92
* 505 0
= 5738 2716
imp 5739 92
all 5740
imp 5741 92
+ 8 502
= 0 5743
imp 5742 5744
imp 5742 92
imp 5746 389
imp 5747 92
imp 5745 5748
imp 5749 92
imp 5737 5750
imp 5722 5751
imp 5707 5752
all 5753
* 264 1143
s 5755
= 187 5756
imp 5757 92
all 5758
imp 5759 92
* 0 5756
+ 5761 20
= 1288 5762
imp 5763 92
all 5764
imp 5765 92
imp 5766 92
imp 5760 5767
imp 5768 92
* 1696 1143
s 5770
= 10 5771
imp 5772 92
all 5773
imp 5774 92
* 0 5771
+ 5776 8
= 1288 5777
imp 5778 92
all 5779
imp 5780 92
imp 5781 92
imp 5775 5782
imp 5783 92
imp 5784 3083
imp 5769 5785
imp 3072 5786
all 5787
all 5788
spec 5789 20 3321
spec 5754 0 5790
spec 5703 8 5791
mp 1831 5792 3321
mp 1223 5793 3321
mp 5657 5794 3321
mp 5643 3321 3321
intro 5796
intro 5797
mp 5645 5795 5798
intro 5799
dne 5800
+ 1696 0
= 5802 264
imp 5803 92
all 5804
imp 5805 92
spec 199 186 3321
+ 1288 0
= 5808 264
imp 5809 92
all 5810
imp 5811 92
= 5802 1288
imp 5813 92
all 5814
imp 5815 92
= 4368 1321
imp 5817 92
all 5818
imp 5819 92
+ 1321 0
= 5821 8
imp 5822 92
all 5823
imp 5824 92
= 4368 8
imp 5826 92
all 5827
imp 5828 92
imp 5825 5829
imp 5820 5830
= 4434 20
imp 5832 92
all 5833
imp 5834 92
= 4434 8
imp 5836 92
all 5837
imp 5838 92
imp 126 5839
imp 5835 5840
all 5841
spec 143 1371 3321
spec 5842 1143 5843
spec 5831 186 5844
+ 3513 0
= 5846 1288
imp 5847 92
all 5848
imp 5849 92
= 5802 3513
imp 5851 92
all 5852
imp 5853 92
= 4368 1801
imp 5855 92
all 5856
imp 5857 92
+ 1801 0
= 5859 8
imp 5860 92
all 5861
imp 5862 92
imp 5863 5829
imp 5858 5864
spec 5842 1403 5843
spec 5865 1143 5866
= 4368 9
imp 5868 92
all 5869
imp 5870 92
imp 5612 5871
spec 193 186 3321
spec 5872 761 5873
mp 1831 5874 3321
mp 5854 5867 5875
= 1403 1143
= 3513 0
imp 5878 5863
spec 128 1403 3321
spec 5879 1143 5880
= 0 1288
refl 1143
law 5883
subst 5882 1143 1403 3321 5884
mp 5877 5881 5885
mp 5850 5876 5886
mp 5816 5845 5887
= 1143 186
= 1288 0
imp 5890 5825
spec 128 1143 3321
spec 5891 186 5892
= 186 54
imp 5894 92
= 62 1321
imp 5896 92
all 5897
imp 5898 92
imp 3125 5882
imp 5899 5900
= 1352 1288
imp 5902 92
all 5903
imp 5904 92
all 5901
imp 5906 92
imp 5905 5907
mp 5906 3321 3321
intro 5909
intro 5910
mp 5908 3321 5911
intro 5912
dne 5913
spec 5901 186 5914
mp 1835 5915 3321
= 1352 54
imp 5917 92
all 5918
imp 5919 92
spec 199 54 3321
= 525 54
imp 5922 92
all 5923
imp 5924 92
= 1352 264
imp 5926 92
all 5927
imp 5928 92
= 1352 502
imp 5930 92
all 5931
imp 5932 92
imp 5612 3188
imp 5933 5934
imp 126 3188
imp 3106 5936
all 5937
spec 143 387 3321
spec 5938 186 5939
spec 5935 54 5940
= 1352 9
imp 5942 92
all 5943
imp 5944 92
imp 256 5945
spec 193 54 3321
spec 5946 20 5947
= 1 20
imp 5949 92
= 5 130
imp 5951 92
all 5952
imp 5953 92
spec 3744 20 3745
spec 115 20 3321
mp 5954 5955 5956
subst 209 1 20 3321 3773
mp 301 3321 5958
intro 5959
mp 5950 5957 5960
mp 307 5948 5961
mp 5929 5941 5962
imp 4838 5612
spec 128 186 3321
spec 5964 54 5965
mp 5894 5966 3321
mp 5925 5963 5967
mp 5920 5921 5968
intro 5969
mp 5895 5916 5970
subst 4837 186 1143 5971 4859
mp 5889 5893 5972
mp 5812 5888 5973
mp 5806 5807 5974
intro 5975
mp 1837 5801 5976
subst 546 0 54 5640 5977
mp 5274 3321 5978
intro 5979
= 5693 0
+ 1 186
+ 1 264
= 5983 0
+ 1 54
spec 6 54 3321
+ 1 211
= 5983 5987
refl 5982
law 5989
subst 5988 20 1 3321 5990
subst 5984 5985 54 5986 5991
= 5693 4562
mp 5566 3321 3321
intro 5994
intro 5995
mp 5569 5633 5996
intro 5997
dne 5998
mp 301 5999 3321
refl 4164
law 6001
subst 5993 0 1 6000 6002
subst 5981 5982 54 5992 6003
mp 5642 3321 3321
intro 6005
intro 6006
mp 5645 5795 6007
intro 6008
dne 6009
= 61 1321
imp 6011 92
all 6012
imp 6013 92
refl 20
law 6015
subst 344 20 1 3321 6016
spec 100 1143 3321
subst 6014 1 20 6017 6018
mp 1835 6010 6019
subst 546 4164 54 6004 6020
mp 5274 3321 6021
intro 6022
mp 2102 5980 6023
intro 6024
dne 6025
intro 6026
mp 5546 5565 6027
intro 6028
mp 5549 3321 6029
intro 6030
gen 6031
mp 5512 5542 6032
intro 6033
dne 6034
intro 6035
intro 6036
gen 6037
intro 6038
gen 6039
mp 5344 5510 6040
spec 5320 130 6041
spec 5309 20 6042
spec 110 130 3321
mp 5282 6043 6044
mp 1277 6045 3321
mp 5276 3321 3321
intro 6047
intro 6048
mp 5278 6046 6049
intro 6050
dne 6051
= 3028 54
imp 6053 92
all 6054
imp 6055 92
= 3060 8
imp 6057 92
all 6058
imp 6059 92
imp 6060 3188
imp 5024 6061
spec 5938 145 5939
spec 6062 54 6063
mp 4993 3321 3321
intro 6065
intro 6066
mp 4999 3321 6067
intro 6068
dne 6069
mp 4993 6064 6070
= 145 54
= 504 0
imp 6073 6060
spec 128 145 3321
spec 6074 54 6075
= 502 211
refl 264
law 6078
subst 6077 130 1 3321 6079
subst 6073 264 54 6080 3321
mp 6072 6076 6081
mp 6056 6071 6082
mp 5920 5921 6083
intro 6084
mp 2640 6052 6085
intro 6086
mp 1847 3321 3321
intro 6088
intro 6089
mp 1849 3321 6090
intro 6091
dne 6092
mp 1847 6087 6093
intro 6094
mp 1277 3321 3321
intro 6096
intro 6097
mp 1849 3321 6098
intro 6099
dne 6100
mp 1277 6095 6101
intro 6102
mp 1850 3321 3321
intro 6104
intro 6105
mp 1852 3321 6106
intro 6107
dne 6108
mp 1850 6103 6109
intro 6110
mp 1691 3321 3321
intro 6112
intro 6113
mp 1852 3321 6114
intro 6115
dne 6116
mp 1691 6111 6117
intro 6118
mp 1853 6119 3321
mp 3013 3321 6120
intro 6121
gen 6122
mp 1855 3321 6123
intro 6124
dne 6125
mp 5274 3321 6126
intro 6127
gen 6128
mp 1858 3321 6129
intro 6130
dne 6131
intro 6132
intro 6133
intro 6134
gen 6135
gen 6136
gen 6137
mp 3241 5273 6138
intro 6139
spec 900 0 3321
mp 896 3321 3321
intro 6142
intro 6143
mp 899 6141 6144
intro 6145
dne 6146
= 186 417
imp 6148 92
all 6149
imp 6150 92
= 186 891
imp 6152 92
all 6153
imp 6154 92
imp 6151 92
imp 6156 6155
imp 6155 6156
imp 6158 92
imp 6157 6159
spec 900 9 3321
mp 6158 3321 3321
intro 6162
intro 6163
mp 6160 6161 6164
intro 6165
dne 6166
= 9 891
spec 6153 0 3321
s 417
+ 8 8
s 6171
= 6172 0
+ 54 417
= 0 877
= 877 0
+ 417 54
+ 6171 54
= 6178 0
+ 0 252
spec 4903 0 4905
+ 0 54
+ 0 6182
+ 8 4056
= 6184 11
spec 18 0 3321
spec 17 54 6186
refl 6183
law 6188
subst 6185 6182 252 6187 6189
+ 6171 0
+ 8 11
= 6191 6192
spec 26 0 3321
spec 25 0 6194
spec 6193 54 6195
subst 6179 6183 6180 6190 6196
subst 6179 6180 6174 6181 6197
= 877 6182
= 876 0
* 3985 8
= 6201 0
+ 1353 1353
= 6203 0
+ 0 58
+ 8 1353
= 6206 11
spec 59 0 3321
refl 6205
law 6209
subst 6207 58 0 6208 6210
+ 0 1353
= 6203 6212
refl 4009
law 6214
subst 6213 58 0 6208 6215
subst 6204 6205 417 6211 6216
spec 4010 0 4016
subst 6202 4009 417 6217 6218
= 876 67
refl 399
law 6221
subst 6220 387 3985 4045 6222
subst 6200 4008 417 6219 6223
refl 891
law 6225
subst 6199 399 417 6224 6226
subst 6176 6177 6174 6198 6227
subst 6175 891 6174 6228 6226
= 0 6178
+ 417 1
s 6231
+ 6171 1
s 6233
= 6234 211
add0 417
law 6236
refl 6232
law 6238
subst 6235 6231 417 6237 6239
addS 417 1
law 6241
subst 6179 6232 6170 6240 6242
refl 6177
law 6244
subst 6230 6177 6170 6243 6245
subst 6173 6177 6174 6198 6246
subst 6173 6174 891 6229 6247
= 186 211
subst 6249 8 417 3321 4244
subst 4055 6170 891 6248 6250
mp 6168 6169 6251
intro 6252
mp 6155 6167 6253
= 9 4167
spec 6149 20 3321
subst 4055 2488 4167 4229 3321
mp 6255 6256 6257
intro 6258
mp 6151 6254 6259
mp 92 3321 6260
intro 6261
gen 6262
mp 420 3321 6263
intro 6264
dne 6265
intro 6266
mp 867 6147 6267
intro 6268
gen 6269
gen 6270
mp 3235 6140 6271
intro 6272
= 130 211
imp 6274 92
all 6275
spec 257 20 3321
imp 3498 2640
imp 3194 6278
imp 3497 6279
imp 3195 5303
imp 3194 6281
imp 3540 6282
all 6283
spec 3221 20 3321
spec 6284 8 6285
spec 6280 0 6286
mp 1531 6287 3321
mp 3194 6288 3321
mp 3195 6289 3321
mp 301 6290 5958
intro 6291
mp 5950 5957 6292
mp 307 6277 6293
= 312 417
imp 6295 92
all 6296
imp 6297 92
imp 3733 92
all 6299
imp 6300 92
spec 2100 387 3321
spec 6301 0 6302
= 530 417
imp 6304 92
all 6305
imp 6306 92
* 0 387
= 130 6308
+ 4199 4199
= 312 6310
spec 6305 4199 3321
= 530 0
* 6308 20
* 1486 130
= 6315 0
* 417 20
* 6171 0
+ 62 62
= 6318 6319
spec 83 0 3321
spec 82 0 6321
spec 6320 20 6322
= 6315 1663
= 1486 0
* 0 3985
* 8 3985
= 6327 0
+ 55 55
* 8 54
+ 6330 6330
= 6331 0
+ 0 55
+ 8 6330
= 6334 11
spec 56 0 3321
refl 6333
law 6337
subst 6335 55 0 6336 6338
+ 0 6330
= 6331 6340
refl 6329
law 6342
subst 6341 55 0 6336 6343
subst 6332 6333 417 6339 6344
* 8 252
+ 6330 62
= 6346 6347
spec 77 0 3321
spec 76 54 6349
spec 6348 54 6350
subst 6328 6329 417 6345 6351
= 1486 62
refl 6308
law 6354
subst 6353 387 3985 4045 6355
subst 6325 6326 417 6352 6356
refl 6314
law 6358
subst 6324 6308 417 6357 6359
subst 6316 6317 6310 6323 6360
= 530 1663
refl 312
law 6363
subst 6362 130 6308 3321 6364
subst 6313 6314 6310 6361 6365
mp 6311 6312 6366
intro 6367
intro 6368
imp 1407 1501
all 6370
all 6371
* 130 387
s 6373
+ 6374 0
= 6375 1416
imp 6376 92
all 6377
imp 6378 92
+ 1421 6373
= 20 6380
imp 6381 92
all 6382
imp 6383 92
imp 6384 92
imp 6379 6385
imp 6386 92
imp 6387 92
imp 6372 6388
imp 6389 92
imp 6390 92
imp 1367 6391
imp 6392 92
imp 6393 92
all 6394
imp 6395 92
imp 6396 92
all 6397
imp 6398 92
= 2753 1416
imp 6400 92
all 6401
imp 6402 92
+ 1421 761
= 20 6404
imp 6405 92
all 6406
imp 6407 92
imp 6408 92
imp 6403 6409
imp 6410 92
imp 6411 92
imp 6372 6412
imp 6413 92
imp 6414 92
imp 1367 6415
imp 6416 92
imp 6417 92
all 6418
imp 6419 92
imp 6420 92
all 6421
imp 6422 92
= 187 3513
imp 6424 92
all 6425
imp 6426 92
imp 6427 1501
all 6428
all 6429
= 5846 1787
imp 6431 92
all 6432
imp 6433 92
+ 1792 1143
= 20 6435
imp 6436 92
all 6437
imp 6438 92
imp 6439 92
imp 6434 6440
imp 6441 92
imp 6442 92
imp 6430 6443
imp 6444 92
imp 6445 92
imp 1367 6446
imp 6447 92
imp 6448 92
all 6449
imp 6450 92
imp 6451 92
all 6452
imp 6453 92
imp 1800 92
imp 6430 6455
imp 6456 92
imp 6457 92
imp 1367 6458
imp 6459 92
imp 6460 92
all 6461
imp 6462 92
imp 6463 92
all 6464
imp 6465 92
= 145 0
imp 6466 6467
imp 6454 6468
= 187 1801
imp 6470 92
all 6471
imp 6472 92
imp 6473 1501
all 6474
all 6475
* 4565 8
s 6477
= 503 6478
imp 6479 92
all 6480
imp 6481 92
* 0 6478
+ 6483 145
= 20 6484
imp 6485 92
all 6486
imp 6487 92
imp 6488 92
imp 6482 6489
imp 6490 92
imp 6491 92
imp 6476 6492
imp 6493 92
imp 6494 92
imp 1367 6495
imp 6496 92
imp 6497 92
all 6498
imp 6499 92
imp 6500 92
all 6501
imp 6502 92
= 525 6478
imp 6504 92
all 6505
imp 6506 92
+ 6483 130
= 20 6508
imp 6509 92
all 6510
imp 6511 92
imp 6512 92
imp 6507 6513
imp 6514 92
imp 6515 92
imp 6476 6516
imp 6517 92
imp 6518 92
imp 1367 6519
imp 6520 92
imp 6521 92
all 6522
imp 6523 92
imp 6524 92
all 6525
imp 6526 92
imp 6527 122
imp 6503 6528
all 6529
imp 1504 1651
imp 6531 92
imp 6532 92
imp 1367 6533
imp 6534 92
imp 6535 92
all 6536
imp 6537 92
imp 6538 92
all 6539
imp 6540 92
imp 6541 122
imp 1531 6542
all 6543
all 6544
spec 2697 387 3321
spec 6545 9 6546
spec 6530 130 6547
spec 6469 6308 6548
imp 735 1501
all 6550
all 6551
= 5846 3151
imp 6553 92
all 6554
imp 6555 92
+ 3156 1143
= 20 6557
imp 6558 92
all 6559
imp 6560 92
imp 6561 92
imp 6556 6562
imp 6563 92
imp 6564 92
imp 6552 6565
imp 6566 92
imp 6567 92
imp 1367 6568
imp 6569 92
imp 6570 92
all 6571
imp 6572 92
imp 6573 92
all 6574
imp 6575 92
subst 6576 145 9 3321 3321
mp 6423 6549 6577
= 6375 1787
imp 6579 92
all 6580
imp 6581 92
+ 1792 6373
= 20 6583
imp 6584 92
all 6585
imp 6586 92
imp 6587 92
imp 6582 6588
imp 6589 92
imp 6590 92
imp 6430 6591
imp 6592 92
imp 6593 92
imp 1367 6594
imp 6595 92
imp 6596 92
all 6597
imp 6598 92
imp 6599 92
all 6600
imp 6601 92
imp 6541 6602
imp 3733 6399
all 6604
spec 1444 387 3321
spec 6605 8 6606
spec 6603 0 6607
mp 3733 6608 3321
mp 6399 6578 6609
mp 6309 6369 6610
mp 6307 3321 6611
intro 6612
gen 6613
mp 6300 6303 6614
intro 6615
dne 6616
mp 6298 3321 6617
intro 6618
gen 6619
mp 6276 6294 6620
intro 6621
dne 6622
intro 6623
intro 6624
intro 6625
gen 6626
gen 6627
gen 6628
mp 3232 6273 6629
intro 6630
= 11 54
imp 6632 92
all 6633
imp 6634 92
spec 5938 0 5939
spec 5937 54 6636
mp 3188 6637 3764
spec 250 0 3321
spec 249 54 6639
= 211 387
= 9 0
imp 6642 204
spec 128 211 3321
spec 6643 387 6644
= 2488 0
* 387 54
= 6647 0
= 0 387
refl 387
law 6650
subst 6649 387 3985 4045 6651
* 3985 54
= 6653 0
* 54 54
+ 6655 6655
= 6656 0
+ 54 6655
= 6658 252
spec 59 54 3321
refl 6658
law 6661
subst 6659 6655 54 6660 6662
+ 0 6655
= 6656 6664
refl 6656
law 6666
subst 6665 6655 54 6660 6667
subst 6657 6658 3985 6663 6668
spec 4010 54 4016
subst 6654 6656 3985 6669 6670
= 6647 55
refl 6647
law 6673
subst 6672 387 3985 4045 6674
subst 6648 6653 3985 6671 6675
subst 6648 3985 387 6652 6676
= 2488 399
imp 1449 1501
all 6679
all 6680
= 503 1354
imp 6682 92
all 6683
imp 6684 92
+ 1359 145
= 20 6686
imp 6687 92
all 6688
imp 6689 92
imp 6690 92
imp 6685 6691
imp 6692 92
imp 6693 92
imp 6681 6694
imp 6695 92
imp 6696 92
imp 1367 6697
imp 6698 92
imp 6699 92
all 6700
imp 6701 92
imp 6702 92
all 6703
imp 6704 92
imp 6681 1581
imp 6706 92
imp 6707 92
imp 1367 6708
imp 6709 92
imp 6710 92
all 6711
imp 6712 92
imp 6713 92
all 6714
imp 6715 92
imp 6716 412
spec 1594 387 3321
spec 6717 8 6718
= 2117 3151
imp 6720 92
all 6721
imp 6722 92
+ 3156 504
= 20 6724
imp 6725 92
all 6726
imp 6727 92
imp 6728 92
imp 6723 6729
imp 6730 92
imp 6731 92
imp 6552 6732
imp 6733 92
imp 6734 92
imp 1367 6735
imp 6736 92
imp 6737 92
all 6738
imp 6739 92
imp 6740 92
all 6741
imp 6742 92
subst 6743 20 1 3321 3321
mp 6705 6719 6744
refl 876
law 6746
subst 6678 8 54 6745 6747
subst 6646 6647 387 6677 6748
subst 6642 876 387 6749 3321
mp 6641 6645 6750
mp 398 6640 6751
mp 6635 6638 6752
mp 5920 5921 6753
intro 6754
intro 6755
intro 6756
intro 6757
gen 6758
gen 6759
gen 6760
mp 3222 6631 6761
intro 6762
spec 1548 0 3321
mp 210 6764 3321
= 145 62
imp 6766 92
imp 3195 6767
imp 6768 92
imp 6769 92
imp 3194 6770
imp 6771 92
imp 6772 92
imp 1531 6773
imp 6774 92
imp 6775 92
all 6776
imp 6777 92
imp 6778 92
all 6779
imp 6780 92
imp 6781 92
all 6782
imp 6783 92
= 504 62
imp 6785 92
imp 3195 6786
imp 6787 92
imp 6788 92
imp 3194 6789
imp 6790 92
imp 6791 92
imp 1531 6792
imp 6793 92
imp 6794 92
all 6795
imp 6796 92
imp 6797 92
all 6798
imp 6799 92
imp 6800 92
all 6801
imp 6802 92
= 761 62
imp 6804 92
imp 3195 6805
imp 6806 92
imp 6807 92
imp 3194 6808
imp 6809 92
imp 6810 92
imp 1531 6811
imp 6812 92
imp 6813 92
all 6814
imp 6815 92
imp 6816 92
all 6817
imp 6818 92
imp 6819 92
all 6820
imp 6821 92
= 2488 211
imp 6823 92
all 6824
= 252 2488
imp 6826 92
all 6827
imp 6828 92
spec 257 876 3321
= 252 876
imp 6831 92
all 6832
imp 6833 92
imp 256 6834
imp 394 6835
spec 915 387 3321
spec 6836 8 6837
mp 394 6838 3737
mp 334 6839 3741
mp 6829 6830 6840
= 1143 62
imp 6842 92
imp 3195 6843
imp 6844 92
imp 6845 92
imp 3194 6846
imp 6847 92
imp 6848 92
imp 1531 6849
imp 6850 92
imp 6851 92
all 6852
imp 6853 92
imp 6854 92
all 6855
imp 6856 92
imp 6857 92
all 6858
imp 6859 92
= 1288 62
imp 6861 92
imp 3195 6862
imp 6863 92
imp 6864 92
imp 3194 6865
imp 6866 92
imp 6867 92
imp 1531 6868
imp 6869 92
imp 6870 92
all 6871
imp 6872 92
imp 6873 92
all 6874
imp 6875 92
imp 6876 92
all 6877
imp 6878 92
= 73 4272
imp 6880 92
all 6881
imp 6882 92
= 73 2388
imp 6884 92
all 6885
imp 6886 92
= 346 4105
imp 6888 92
all 6889
imp 6890 92
= 346 4149
imp 6892 92
all 6893
imp 6894 92
imp 6895 448
imp 6891 6896
= 477 20
imp 6898 92
all 6899
imp 6900 92
= 477 21
imp 6902 92
all 6903
imp 6904 92
= 477 8
imp 6906 92
all 6907
imp 6908 92
imp 6905 6909
imp 6901 6910
all 6911
spec 452 8 3321
spec 6912 3962 6913
spec 6897 20 6914
= 3962 3962
spec 6885 20 3321
refl 3962
law 6918
mp 6916 6917 6919
intro 6920
mp 6887 6915 6921
= 62 4270
spec 6881 0 3321
= 72 0
= 2118 0
= 3252 0
* 3366 130
= 6928 0
* 9 20
= 947 0
* 3246 20
* 3970 130
= 6933 0
+ 4205 3962
+ 4207 2388
= 6936 4134
refl 6935
law 6938
subst 6937 4205 20 4213 6939
* 3970 0
+ 58 73
= 6941 6942
spec 4014 8 4015
spec 6943 20 6944
subst 6934 6935 4307 6940 6945
subst 6934 4307 4270 4310 6946
= 947 1663
refl 6930
law 6949
subst 6948 9 3246 4079 6950
subst 6931 6932 4270 6947 6951
= 6928 1663
subst 4242 9 3147 3321 4244
refl 3956
law 6955
subst 6953 3147 9 6954 6956
subst 6929 6930 4270 6952 6957
= 0 6928
+ 145 145
* 6960 130
= 6961 0
+ 530 530
= 6963 0
+ 4105 530
= 6965 4107
* 0 145
= 477 6967
spec 69 130 3321
spec 6968 20 6969
refl 4176
law 6971
subst 6966 312 2388 6970 6972
+ 0 530
= 6963 6974
refl 4173
law 6976
subst 6975 312 2388 6970 6977
subst 6964 4176 4087 6973 6978
* 6960 0
+ 477 477
= 6980 6981
* 1108 0
+ 598 62
= 6983 6984
all 6985
spec 83 130 3321
spec 6986 130 6987
spec 6982 20 6988
subst 6962 4173 4087 6979 6989
= 3366 0
* 3985 145
= 6992 0
+ 5414 5414
= 6994 0
+ 145 5414
= 6996 146
spec 59 130 3321
refl 4211
law 6999
subst 6997 4207 130 6998 7000
+ 0 5414
= 6994 7002
refl 4208
law 7004
subst 7003 4207 130 6998 7005
subst 6995 4211 4169 7001 7006
spec 4010 130 4016
subst 6993 4208 4169 7007 7008
= 3366 6967
refl 3147
law 7011
subst 7010 387 3985 4045 7012
subst 6991 4203 4169 7009 7013
subst 6953 3147 4169 7014 6956
subst 6929 4170 4087 6990 7015
subst 6959 3956 4087 7016 6956
* 3985 4105
= 7018 0
* 54 4105
+ 7020 7020
= 7021 0
+ 4105 7020
= 7023 4107
spec 59 2388 3321
refl 3995
law 7026
subst 7024 3991 2388 7025 7027
+ 0 7020
= 7021 7029
refl 3992
law 7031
subst 7030 3991 2388 7025 7032
subst 7022 3995 4087 7028 7033
spec 4010 2388 4016
subst 7019 3992 4087 7034 7035
* 3985 530
= 7037 4008
refl 4020
law 7039
subst 7038 312 2388 6970 7040
* 0 530
= 3252 7042
refl 3939
law 7044
subst 7043 387 3985 4045 7045
subst 6927 4020 3987 7041 7046
subst 6927 3987 4087 7036 7047
subst 6927 4087 3956 7017 7048
subst 6927 3956 4270 6958 7049
= 2118 399
refl 2582
law 7052
subst 7051 504 312 3321 7053
subst 6926 3939 4270 7050 7054
= 0 2118
+ 0 2582
+ 0 62
= 7057 7058
+ 0 2118
+ 0 72
= 7060 7061
= 2118 72
imp 7062 7063
* 387 1143
+ 0 7065
= 7066 16
= 7065 8
imp 7067 7068
all 7069
spec 49 2582 3321
spec 7070 62 7071
spec 7064 0 7072
+ 8 2118
= 7074 0
+ 2582 0
+ 2118 8
= 7077 0
* 3147 0
* 3366 8
= 7080 0
* 186 8
= 7082 0
+ 0 67
+ 8 72
= 0 7085
= 7085 11
= 73 4199
spec 69 8 3321
spec 7088 0 7089
refl 7058
law 7091
subst 7087 62 67 7090 7092
subst 7086 7058 7084 7093 7092
* 3970 8
= 7095 0
+ 1353 72
= 7097 0
= 7097 7061
refl 4012
law 7100
subst 7099 58 0 6208 7101
subst 7098 7058 7084 7093 7102
spec 6943 0 6944
subst 7096 4012 7084 7103 7104
= 7082 67
refl 61
law 7107
subst 7106 9 3246 4079 7108
subst 7083 4011 7084 7105 7109
subst 7083 7084 7058 7094 7110
= 7080 67
refl 7079
law 7113
subst 7112 3147 9 6954 7114
subst 7081 61 7058 7111 7115
= 7076 7079
imp 3915 4461
imp 7118 92
imp 7119 92
imp 1691 7120
imp 7121 92
imp 7122 92
all 7123
imp 7124 92
imp 7125 92
all 7126
imp 7127 92
imp 7128 92
imp 7117 7129
s 2599
+ 7131 0
= 7132 3902
imp 7133 92
all 7134
imp 7135 92
+ 3907 2599
= 20 7137
imp 7138 92
all 7139
imp 7140 92
imp 7141 92
imp 7136 7142
imp 7143 92
imp 7144 3924
imp 7145 92
imp 7146 92
imp 1691 7147
imp 7148 92
imp 7149 92
all 7150
imp 7151 92
imp 7152 92
all 7153
imp 7154 92
= 5846 4486
imp 7156 92
all 7157
imp 7158 92
+ 4491 1143
= 20 7160
imp 7161 92
all 7162
imp 7163 92
imp 7164 92
imp 7159 7165
imp 7166 92
imp 7167 92
imp 4484 7168
imp 7169 92
imp 7170 92
imp 1367 7171
imp 7172 92
imp 7173 92
all 7174
imp 7175 92
imp 7176 92
all 7177
imp 7178 92
s 3271
* 7180 8
s 7181
= 525 7182
imp 7183 92
all 7184
imp 7185 92
* 0 7182
+ 7187 130
= 20 7188
imp 7189 92
all 7190
imp 7191 92
imp 7192 92
imp 7186 7193
imp 7194 92
* 2716 1321
= 525 7196
imp 7197 92
all 7198
imp 7199 92
= 269 7196
imp 7201 92
all 7202
imp 7203 92
imp 7204 1717
imp 7204 92
imp 7206 389
imp 7207 92
imp 7205 7208
imp 7209 92
imp 1711 7210
imp 1102 7211
imp 7200 7212
all 7213
all 7214
all 7215
imp 7216 92
imp 7195 7217
imp 7218 92
imp 7219 92
imp 1691 7220
imp 7221 92
imp 7222 92
all 7223
imp 7224 92
imp 7225 92
all 7226
imp 7227 92
= 16 7080
= 503 7182
imp 7230 92
all 7231
imp 7232 92
+ 7187 145
= 20 7234
imp 7235 92
all 7236
imp 7237 92
imp 7238 92
imp 7233 7239
imp 7240 92
imp 7204 1886
imp 7242 92
imp 7243 1717
imp 7243 92
imp 7245 389
imp 7246 92
imp 7244 7247
imp 7248 92
imp 1711 7249
imp 1102 7250
imp 7200 7251
all 7252
all 7253
all 7254
imp 7255 92
imp 7241 7256
imp 7257 92
imp 7258 92
imp 1691 7259
imp 7260 92
imp 7261 92
all 7262
imp 7263 92
imp 7264 92
all 7265
imp 7266 92
imp 7267 92
imp 7229 7268
imp 7269 92
imp 7228 7270
imp 7179 7271
= 187 3073
imp 7273 92
all 7274
imp 7275 92
imp 7276 1501
all 7277
all 7278
= 503 5207
imp 7280 92
all 7281
imp 7282 92
+ 5212 145
= 20 7284
imp 7285 92
all 7286
imp 7287 92
imp 7288 92
imp 7283 7289
imp 7290 92
imp 7291 92
imp 7279 7292
imp 7293 92
imp 7294 92
imp 1367 7295
imp 7296 92
imp 7297 92
all 7298
imp 7299 92
imp 7300 92
all 7301
imp 7302 92
* 876 20
= 45 7304
= 2117 2702
imp 7306 92
all 7307
imp 7308 92
+ 2707 504
= 20 7310
imp 7311 92
all 7312
imp 7313 92
imp 7314 92
imp 7309 7315
imp 7316 92
imp 7317 2780
imp 7318 92
imp 7319 92
imp 1691 7320
imp 7321 92
imp 7322 92
all 7323
imp 7324 92
imp 7325 92
all 7326
imp 7327 92
imp 7328 92
imp 7305 7329
imp 7330 92
imp 2749 7331
imp 7303 7332
all 7333
* 145 1321
s 7335
* 7336 8
s 7337
= 525 7338
imp 7339 92
all 7340
imp 7341 92
* 0 7338
+ 7343 130
= 20 7344
imp 7345 92
all 7346
imp 7347 92
imp 7348 92
imp 7342 7349
imp 7350 92
* 1143 5176
= 525 7352
imp 7353 92
all 7354
imp 7355 92
= 269 7352
imp 7357 92
all 7358
imp 7359 92
imp 7360 1717
imp 7360 92
imp 7362 389
imp 7363 92
imp 7361 7364
imp 7365 92
imp 1711 7366
imp 1102 7367
imp 7356 7368
all 7369
all 7370
all 7371
imp 7372 92
imp 7351 7373
imp 7374 92
imp 7375 92
imp 1691 7376
imp 7377 92
imp 7378 92
all 7379
imp 7380 92
imp 7381 92
all 7382
imp 7383 92
= 2753 7338
imp 7385 92
all 7386
imp 7387 92
+ 7343 761
= 20 7389
imp 7390 92
all 7391
imp 7392 92
imp 7393 92
imp 7388 7394
imp 7395 92
imp 7360 1886
imp 7397 92
imp 7398 1717
imp 7398 92
imp 7400 389
imp 7401 92
imp 7399 7402
imp 7403 92
imp 1711 7404
imp 1102 7405
imp 7356 7406
all 7407
all 7408
all 7409
imp 7410 92
imp 7396 7411
imp 7412 92
imp 7413 92
imp 1691 7414
imp 7415 92
imp 7416 92
all 7417
imp 7418 92
imp 7419 92
all 7420
imp 7421 92
imp 7422 92
imp 2752 7423
imp 7424 92
imp 7384 7425
imp 1531 7426
all 7427
all 7428
all 7429
imp 3004 7430
imp 2020 7431
spec 2802 20 3321
spec 7432 0 7433
mp 4672 7434 3321
mp 4683 7435 3321
spec 4778 145 7436
spec 7334 130 7437
spec 7272 2582 7438
mp 4432 7439 3321
s 2135
+ 7441 0
= 7442 3151
imp 7443 92
all 7444
imp 7445 92
+ 3156 2135
= 20 7447
imp 7448 92
all 7449
imp 7450 92
imp 7451 92
imp 7446 7452
imp 7453 92
imp 7454 3173
imp 7455 92
imp 7456 92
imp 1691 7457
imp 7458 92
imp 7459 92
all 7460
imp 7461 92
imp 7462 92
all 7463
imp 7464 92
subst 7465 504 312 3321 3321
mp 7155 7440 7466
mp 7117 3321 3321
intro 7468
intro 7469
mp 7130 7467 7470
intro 7471
dne 7472
subst 7078 7079 7058 7116 7473
+ 504 504
+ 0 7475
= 0 7077
+ 7475 0
+ 761 761
+ 7479 8
= 7480 0
+ 0 504
+ 504 7482
+ 761 11
+ 8 3060
= 7484 7485
+ 1143 11
+ 1143 0
+ 8 7488
= 7487 7489
all 7490
spec 37 504 3321
spec 7491 0 7492
spec 7486 504 7493
+ 504 3028
+ 761 8
+ 761 7496
= 7497 3060
+ 0 761
= 3060 7499
spec 18 504 3321
spec 7500 0 7501
refl 7495
law 7503
subst 7498 3028 7482 7502 7504
+ 7479 0
+ 761 3060
= 7506 7507
+ 1143 8
+ 7509 0
= 7510 7487
all 7511
spec 26 504 3321
spec 7512 504 7513
spec 7508 0 7514
subst 7481 7495 7483 7505 7515
subst 7481 7483 7476 7494 7516
= 7077 16
* 3985 504
* 3985 761
= 7520 0
* 54 504
+ 7522 7522
* 54 761
+ 7524 7524
= 7525 0
+ 504 7522
+ 761 7524
= 7528 3060
spec 59 504 3321
refl 7527
law 7531
subst 7529 7522 504 7530 7532
+ 0 7524
= 7525 7534
refl 7523
law 7536
subst 7535 7522 504 7530 7537
subst 7526 7527 7475 7533 7538
spec 4010 504 4016
subst 7521 7523 7475 7539 7540
* 0 761
= 2118 7542
subst 7543 387 3985 4045 7053
subst 6926 7519 7475 7541 7544
refl 7076
law 7546
subst 7518 2582 7475 7545 7547
subst 7078 7478 7476 7517 7548
subst 7477 7076 7476 7549 7547
= 7074 11
refl 7057
law 7552
subst 7551 2582 7475 7545 7553
subst 7075 7476 7076 7550 7554
subst 7075 7076 7058 7474 7555
mp 7059 7073 7556
subst 7056 2582 62 7557 7053
subst 6925 2582 4270 7055 7558
mp 6923 6924 7559
intro 7560
mp 6883 6922 7561
= 1321 62
imp 7563 92
imp 3195 7564
imp 7565 92
imp 7566 92
imp 3194 7567
imp 7568 92
imp 7569 92
imp 1531 7570
imp 7571 92
imp 7572 92
all 7573
imp 7574 92
imp 7575 92
all 7576
imp 7577 92
imp 7578 92
all 7579
imp 7580 92
= 145 211
imp 7582 92
all 7583
spec 257 130 3321
= 1 130
imp 7586 92
= 5 145
imp 7588 92
all 7589
imp 7590 92
spec 3744 130 3745
spec 115 130 3321
mp 7591 7592 7593
subst 895 130 1 3321 3321
mp 2680 3321 7595
intro 7596
subst 209 1 130 3321 3773
mp 2315 7597 7598
intro 7599
mp 7587 7594 7600
mp 1001 7585 7601
= 2716 62
imp 7603 92
imp 3195 7604
imp 7605 92
imp 7606 92
imp 3194 7607
imp 7608 92
imp 7609 92
imp 1531 7610
imp 7611 92
imp 7612 92
all 7613
imp 7614 92
imp 7615 92
all 7616
imp 7617 92
imp 7618 92
all 7619
imp 7620 92
imp 5052 92
all 7622
imp 1831 5188
all 7624
all 7625
all 7626
imp 7627 92
imp 1277 7628
imp 7629 92
imp 7630 92
imp 1691 7631
imp 7632 92
imp 7633 92
all 7634
imp 7635 92
imp 7636 92
all 7637
imp 7638 92
imp 7639 92
all 7640
imp 7641 92
spec 1863 145 3321
spec 7642 0 7643
= 3073 62
imp 7645 92
imp 3195 7646
imp 7647 92
imp 7648 92
imp 3194 7649
imp 7650 92
imp 7651 92
imp 1531 7652
imp 7653 92
imp 7654 92
all 7655
imp 7656 92
imp 7657 92
all 7658
imp 7659 92
imp 7660 92
all 7661
imp 7662 92
v n14
= 187 7664
imp 7665 92
all 7666
imp 7667 92
imp 7668 1501
all 7669
all 7670
s 5176
* 7672 8
s 7673
= 503 7674
imp 7675 92
all 7676
imp 7677 92
* 0 7674
+ 7679 145
= 20 7680
imp 7681 92
all 7682
imp 7683 92
imp 7684 92
imp 7678 7685
imp 7686 92
imp 7687 92
imp 7671 7688
imp 7689 92
imp 7690 92
imp 1367 7691
imp 7692 92
imp 7693 92
all 7694
imp 7695 92
imp 7696 92
all 7697
imp 7698 92
imp 7699 7610
imp 7700 92
imp 7701 92
all 7702
imp 7703 92
imp 7704 92
all 7705
imp 7706 92
spec 7661 1143 3321
v n13
= 187 7709
imp 7710 92
all 7711
imp 7712 92
imp 7713 1501
all 7714
all 7715
s 2716
+ 7717 0
s 3073
* 7719 8
s 7720
= 7718 7721
imp 7722 92
all 7723
imp 7724 92
* 0 7721
+ 7726 2716
= 20 7727
imp 7728 92
all 7729
imp 7730 92
imp 7731 92
imp 7725 7732
imp 7733 92
imp 7734 92
imp 7716 7735
imp 7736 92
imp 7737 92
imp 1367 7738
imp 7739 92
imp 7740 92
all 7741
imp 7742 92
imp 7743 92
all 7744
imp 7745 92
= 211 7065
* 1143 0
= 1321 7748
imp 7749 92
imp 7747 7750
imp 7751 92
imp 7752 92
imp 3194 7753
imp 7754 92
imp 7755 92
imp 7746 7756
imp 7757 92
imp 7758 92
all 7759
imp 7760 92
spec 7705 761 3321
= 187 5176
imp 7763 92
all 7764
imp 7765 92
imp 7766 1501
all 7767
all 7768
+ 5205 0
* 7717 8
s 7771
= 7770 7772
imp 7773 92
all 7774
imp 7775 92
* 0 7772
+ 7777 1321
= 20 7778
imp 7779 92
all 7780
imp 7781 92
imp 7782 92
imp 7776 7783
imp 7784 92
imp 7785 92
imp 7769 7786
imp 7787 92
imp 7788 92
imp 1367 7789
imp 7790 92
imp 7791 92
all 7792
imp 7793 92
imp 7794 92
all 7795
imp 7796 92
= 502 2118
* 761 145
= 1288 7799
imp 7800 92
imp 7798 7801
imp 7802 92
imp 7803 92
imp 5000 7804
imp 7805 92
imp 7806 92
imp 7797 7807
imp 7808 92
spec 7759 145 3321
mp 7797 3321 3321
= 761 0
= 2858 0
* 145 54
spec 56 145 3321
= 2858 598
+ 504 20
= 7817 3028
= 2750 16
imp 7819 545
= 4987 16
= 145 8
imp 7821 7822
all 7823
spec 49 20 3321
spec 7824 0 7825
spec 7820 504 7826
+ 761 130
= 7828 0
= 0 7496
refl 3028
law 7831
subst 7830 3028 7482 7502 7832
= 2753 4486
imp 7834 92
all 7835
imp 7836 92
+ 4491 761
= 20 7838
imp 7839 92
all 7840
imp 7841 92
imp 7842 92
imp 7837 7843
imp 7844 92
imp 7845 5157
imp 7846 92
imp 7847 92
imp 1691 7848
imp 7849 92
imp 7850 92
all 7851
imp 7852 92
imp 7853 92
all 7854
imp 7855 92
= 1143 264
= 269 7709
imp 7858 92
all 7859
imp 7860 92
imp 7861 1717
imp 7861 92
imp 7863 389
imp 7864 92
imp 7862 7865
imp 7866 92
imp 1711 7867
imp 1102 7868
imp 2186 7869
all 7870
all 7871
all 7872
imp 7873 92
imp 2182 7874
imp 7875 92
imp 7876 92
imp 1691 7877
imp 7878 92
imp 7879 92
all 7880
imp 7881 92
imp 7882 92
all 7883
imp 7884 92
= 525 7772
imp 7886 92
all 7887
imp 7888 92
+ 7777 130
= 20 7890
imp 7891 92
all 7892
imp 7893 92
imp 7894 92
imp 7889 7895
imp 7896 92
= 525 7709
imp 7898 92
all 7899
imp 7900 92
imp 7901 7869
all 7902
all 7903
all 7904
imp 7905 92
imp 7897 7906
imp 7907 92
imp 7908 92
imp 1691 7909
imp 7910 92
imp 7911 92
all 7912
imp 7913 92
imp 7914 92
all 7915
imp 7916 92
+ 8 1143
= 0 7918
imp 7917 7919
imp 7885 7920
imp 7857 7921
all 7922
= 1288 186
= 269 7664
imp 7925 92
all 7926
imp 7927 92
imp 7928 1717
imp 7928 92
imp 7930 389
imp 7931 92
imp 7929 7932
imp 7933 92
imp 1711 7934
imp 1102 7935
imp 1746 7936
all 7937
all 7938
all 7939
imp 7940 92
imp 1519 7941
imp 7942 92
imp 7943 92
imp 1691 7944
imp 7945 92
imp 7946 92
all 7947
imp 7948 92
imp 7949 92
all 7950
imp 7951 92
= 525 7721
imp 7953 92
all 7954
imp 7955 92
+ 7726 130
= 20 7957
imp 7958 92
all 7959
imp 7960 92
imp 7961 92
imp 7956 7962
imp 7963 92
= 525 7664
imp 7965 92
all 7966
imp 7967 92
imp 7968 7936
all 7969
all 7970
all 7971
imp 7972 92
imp 7964 7973
imp 7974 92
imp 7975 92
imp 1691 7976
imp 7977 92
imp 7978 92
all 7979
imp 7980 92
imp 7981 92
all 7982
imp 7983 92
+ 8 1288
= 0 7985
imp 7984 7986
imp 7952 7987
imp 7924 7988
all 7989
all 7990
spec 3011 504 3321
spec 7991 8 7992
spec 7923 0 7993
spec 5245 130 7994
mp 5036 7995 3321
mp 5052 7996 3321
mp 7856 7997 3321
subst 6467 7482 3028 7833 7998
= 504 211
imp 8000 92
all 8001
spec 216 145 3321
= 1 145
spec 3696 145 3697
s 387
+ 8006 0
= 8007 504
imp 8008 92
all 8009
imp 8010 92
= 252 8006
imp 8012 92
all 8013
imp 8014 92
= 8007 8
imp 8016 92
all 8017
imp 8018 92
imp 8019 256
imp 8015 8020
spec 3754 8006 3755
spec 8021 145 8022
+ 54 387
= 8024 8006
spec 8013 387 3321
= 8024 0
+ 54 3985
= 0 8006
= 8006 0
+ 3985 54
+ 3985 0
+ 54 252
= 8032 8033
spec 3977 54 3978
spec 8034 54 8035
s 3985
= 0 8031
= 8031 0
+ 3985 1
s 8040
= 8041 211
add0 3985
law 8043
refl 8041
law 8045
subst 8042 8040 3985 8044 8046
addS 3985 1
law 8048
subst 8039 8041 8037 8047 8049
refl 8031
law 8051
subst 8038 8031 8037 8050 8052
= 8006 211
refl 8006
law 8055
subst 8054 387 3985 4045 8056
subst 8030 8037 8031 8053 8057
subst 8030 8031 8028 8036 8058
subst 8029 8006 8028 8059 8056
= 8024 252
refl 8024
law 8062
subst 8061 387 3985 4045 8063
subst 8027 8028 8006 8060 8064
mp 8025 8026 8065
intro 8066
mp 8015 8023 8067
s 8006
+ 8069 0
= 8070 505
imp 8071 92
all 8072
imp 8073 92
= 8070 9
imp 8075 92
all 8076
imp 8077 92
imp 8078 8019
spec 250 8006 3321
spec 8079 145 8080
= 8070 8
imp 8082 92
all 8083
imp 8084 92
= 0 505
refl 502
law 8087
subst 8086 502 2118 3321 8088
* 387 387
+ 8090 0
= 8091 7065
imp 8092 92
all 8093
imp 8094 92
= 8070 8090
imp 8096 92
all 8097
imp 8098 92
= 8091 8
imp 8100 92
all 8101
imp 8102 92
imp 8103 8085
imp 8099 8104
= 8070 20
imp 8106 92
all 8107
imp 8108 92
imp 126 8085
imp 8109 8110
all 8111
spec 143 8069 3321
spec 8112 8090 8113
spec 8105 2118 8114
= 8069 8090
= 8069 0
imp 8117 8085
spec 128 8069 3321
spec 8118 8090 8119
+ 54 8028
= 0 8090
= 8090 0
* 3985 3985
= 8124 0
+ 3985 3985
spec 8034 3985 8035
* 54 3985
+ 8128 8128
= 8129 0
+ 3985 8128
= 8131 8032
= 8128 0
* 54 252
+ 6655 58
= 8134 8135
* 54 11
+ 1353 58
= 8137 8138
all 8139
spec 77 54 3321
spec 8140 54 8141
spec 8136 54 8142
subst 8133 6656 3985 6669 8143
refl 8131
law 8145
subst 8132 8128 3985 8144 8146
+ 0 8128
= 8129 8148
refl 8129
law 8150
subst 8149 8128 3985 8144 8151
subst 8130 8131 8126 8147 8152
spec 4010 3985 4016
subst 8125 8129 8126 8153 8154
subst 8125 8126 8121 8127 8155
* 3985 387
= 8157 4008
refl 8157
law 8159
subst 8158 387 3985 4045 8160
= 8090 6308
refl 8090
law 8163
subst 8162 387 3985 4045 8164
subst 8123 8157 8124 8161 8165
subst 8123 8124 8121 8156 8166
subst 8122 8090 8121 8167 8164
+ 8028 54
= 8169 0
+ 54 8031
= 8171 252
refl 8171
law 8173
subst 8172 8031 8028 8036 8174
+ 8028 0
+ 54 8032
= 8176 8177
spec 3977 3985 3978
spec 8178 54 8179
subst 8170 8171 8121 8175 8180
s 8028
= 0 8169
+ 8028 1
s 8184
= 8185 211
add0 8028
law 8187
refl 8185
law 8189
subst 8186 8184 8028 8188 8190
addS 8028 1
law 8192
subst 8170 8185 8182 8191 8193
refl 8169
law 8195
subst 8183 8169 8182 8194 8196
= 8069 211
refl 8069
law 8199
subst 8198 8006 8028 8059 8200
subst 8117 8182 8169 8197 8201
subst 8117 8169 8121 8181 8202
subst 8117 8121 8090 8168 8203
mp 8116 8120 8204
mp 8099 8115 8205
+ 7065 0
= 8207 7065
imp 8208 92
all 8209
imp 8210 92
= 8091 2599
imp 8212 92
all 8213
imp 8214 92
+ 2599 0
= 8216 8
imp 8217 92
all 8218
imp 8219 92
imp 8220 8103
imp 8215 8221
= 8091 20
imp 8223 92
all 8224
imp 8225 92
imp 126 8103
imp 8226 8227
all 8228
spec 143 8090 3321
spec 8229 2118 8230
spec 8222 2118 8231
= 1352 1143
imp 8233 92
all 8234
imp 8235 92
= 1352 387
imp 8237 92
all 8238
imp 8239 92
= 8091 876
imp 8241 92
all 8242
imp 8243 92
imp 3188 8244
imp 8240 8245
+ 2488 0
= 8247 876
imp 8248 92
all 8249
imp 8250 92
imp 126 8251
imp 8240 8252
all 8253
= 8247 166
imp 8255 92
all 8256
imp 8257 92
imp 126 8258
imp 3123 8259
all 8260
all 8261
spec 175 387 3321
spec 8262 387 8263
spec 8254 387 8264
spec 8246 761 8265
spec 110 387 3321
mp 8240 8266 8267
imp 2962 1501
all 8269
all 8270
= 8007 2966
imp 8272 92
all 8273
imp 8274 92
+ 2971 387
= 20 8276
imp 8277 92
all 8278
imp 8279 92
imp 8280 92
imp 8275 8281
imp 8282 92
imp 8283 92
imp 8271 8284
imp 8285 92
imp 8286 92
imp 1367 8287
imp 8288 92
imp 8289 92
all 8290
imp 8291 92
imp 8292 92
all 8293
imp 8294 92
= 252 1288
imp 8296 92
all 8297
imp 8298 92
= 252 1321
imp 8300 92
all 8301
imp 8302 92
imp 7964 92
imp 7716 8304
imp 8305 92
imp 8306 92
imp 1367 8307
imp 8308 92
imp 8309 92
all 8310
imp 8311 92
imp 8312 92
all 8313
imp 8314 92
imp 8315 3188
imp 8295 8316
imp 8303 8317
imp 394 8318
= 252 2716
imp 8320 92
all 8321
imp 8322 92
= 503 2966
imp 8324 92
all 8325
imp 8326 92
+ 2971 145
= 20 8328
imp 8329 92
all 8330
imp 8331 92
imp 8332 92
imp 8327 8333
imp 8334 92
imp 8335 92
imp 8271 8336
imp 8337 92
imp 8338 92
imp 1367 8339
imp 8340 92
imp 8341 92
all 8342
imp 8343 92
imp 8344 92
all 8345
imp 8346 92
= 525 7674
imp 8348 92
all 8349
imp 8350 92
+ 7679 130
= 20 8352
imp 8353 92
all 8354
imp 8355 92
imp 8356 92
imp 8351 8357
imp 8358 92
imp 8359 92
imp 7671 8360
imp 8361 92
imp 8362 92
imp 1367 8363
imp 8364 92
imp 8365 92
all 8366
imp 8367 92
imp 8368 92
all 8369
imp 8370 92
imp 8371 126
imp 8347 8372
imp 8323 8373
imp 394 8374
all 8375
imp 6541 126
imp 8347 8377
imp 307 8378
imp 394 8379
all 8380
all 8381
imp 3473 2904
imp 8383 92
imp 8384 92
imp 1367 8385
imp 8386 92
imp 8387 92
all 8388
imp 8389 92
imp 8390 92
all 8391
imp 8392 92
imp 8393 8377
imp 150 8394
imp 394 8395
all 8396
all 8397
all 8398
spec 2945 387 3321
spec 8399 54 8400
spec 8382 1143 8401
spec 8376 387 8402
spec 8319 761 8403
mp 394 8404 3737
= 1 1143
imp 8406 92
= 5 1288
imp 8408 92
all 8409
imp 8410 92
spec 3744 1143 3745
spec 115 1143 3321
mp 8411 8412 8413
= 1143 1
= 1288 3899
= 761 891
imp 8417 92
all 8418
imp 8419 92
= 1321 417
imp 8421 92
all 8422
imp 8423 92
= 2716 417
imp 8425 92
all 8426
imp 8427 92
= 1288 1
imp 8429 92
imp 7749 8430
imp 895 8431
imp 7746 8432
imp 8428 8433
= 3073 417
imp 8435 92
all 8436
imp 8437 92
= 1321 1
imp 8439 92
imp 7603 8440
imp 895 8441
imp 7699 8442
imp 8438 8443
all 8444
= 5176 417
imp 8446 92
all 8447
imp 8448 92
imp 7645 2102
imp 895 8450
imp 1531 8451
imp 8449 8452
all 8453
all 8454
spec 2957 1288 3321
spec 8455 1143 8456
spec 8445 761 8457
spec 8434 504 8458
mp 8424 8459 3321
mp 7797 8460 3321
mp 8420 8461 3321
mp 8416 8462 3321
subst 209 1 1143 3321 3773
mp 8415 8463 8464
intro 8465
mp 8407 8414 8466
mp 8299 8405 8467
spec 2991 387 3321
mp 8295 8468 8469
mp 7797 8470 3321
mp 8236 8268 8471
mp 8095 8232 8472
= 2118 2118
= 7065 0
imp 8475 8220
spec 128 2118 3321
spec 8476 2118 8477
refl 2118
law 8479
mp 8474 8478 8480
mp 8211 8473 8481
mp 8095 8206 8482
subst 8085 2118 502 8089 8483
mp 8074 8081 8484
mp 8011 8068 8485
mp 731 8005 8486
refl 145
law 8488
subst 4994 145 1 3321 8489
mp 8004 8487 8490
intro 8491
mp 5303 8003 8492
= 145 7828
* 145 211
* 7828 211
= 8495 8496
* 504 211
+ 1143 145
* 8499 211
= 8498 8500
= 504 8499
imp 8501 8502
* 761 211
= 8504 239
= 761 8
imp 8505 8506
all 8507
spec 247 145 3321
spec 8508 7828 8509
spec 8503 0 8510
* 8499 0
= 598 8512
* 504 761
= 8514 0
* 7828 504
= 3899 0
+ 8514 761
* 761 1143
+ 8519 1143
= 8520 0
+ 8514 2858
+ 8519 7799
= 8523 0
+ 1411 8514
* 8499 761
= 0 8526
= 8526 0
+ 130 761
* 8529 504
+ 145 1143
* 8531 761
= 8532 0
+ 1411 3899
+ 4512 3271
+ 4512 0
= 8535 8536
* 0 1143
= 7748 8538
spec 69 761 3321
spec 8539 504 8540
refl 8534
law 8542
subst 8537 3899 8514 8541 8543
* 8531 0
+ 477 7748
= 8545 8546
spec 6986 761 6987
spec 8547 504 8548
subst 8533 8534 8525 8544 8549
= 8526 7542
+ 0 1143
= 7488 8552
spec 18 761 3321
spec 8553 130 8554
refl 8516
law 8556
subst 8551 7828 8529 8555 8557
subst 8528 8530 8525 8550 8558
subst 8527 8516 8525 8559 8557
+ 8514 1411
+ 8519 0
+ 0 8519
= 8562 8563
spec 18 8514 3321
spec 8564 1411 8565
= 8523 8562
= 764 7542
spec 69 504 3321
spec 8568 130 8569
refl 8522
law 8571
subst 8567 2858 1411 8570 8572
subst 8524 8561 8525 8566 8573
subst 8524 8525 8516 8560 8574
= 8520 8562
= 0 7799
refl 2858
law 8578
subst 8577 2858 761 3321 8579
refl 8518
law 8581
subst 8576 761 2858 8580 8582
subst 8521 8522 8516 8575 8583
* 387 2716
= 8585 0
* 387 3271
* 387 3804
= 8588 0
* 7065 761
* 2599 1143
= 8591 0
* 1403 1143
= 8593 0
+ 54 504
* 8595 761
+ 54 761
* 8597 1143
= 8598 0
+ 761 8514
spec 8553 8514 8554
+ 7524 8514
* 54 1143
+ 8603 8519
= 8604 8563
spec 59 761 3321
refl 8602
law 8607
subst 8605 7524 761 8606 8608
* 8597 0
+ 58 764
= 8610 8611
spec 4014 504 4015
spec 8612 761 8613
subst 8599 8602 8600 8609 8614
subst 8599 8600 8518 8601 8615
= 8593 8538
= 1403 0
+ 504 54
spec 7500 54 7501
+ 761 54
= 0 8621
= 8621 0
+ 504 1
s 8624
+ 761 1
s 8626
= 8627 211
add0 504
law 8629
refl 8625
law 8631
subst 8628 8624 504 8630 8632
addS 504 1
law 8634
subst 8623 8625 505 8633 8635
refl 8619
law 8637
subst 8622 8619 505 8636 8638
subst 8618 8619 8595 8620 8639
refl 5708
law 8641
subst 8617 505 8595 8640 8642
subst 8594 8596 8518 8616 8643
= 8591 8538
= 0 1403
refl 505
law 8647
subst 8646 505 7065 3321 8648
refl 8590
law 8650
subst 8645 7065 505 8649 8651
subst 8592 5708 8518 8644 8652
+ 8519 8519
= 0 8591
+ 1143 1143
* 8656 761
+ 1288 1288
* 8658 1143
= 8659 0
+ 3271 3271
+ 3804 3804
= 8662 0
+ 8519 3271
* 1143 1288
+ 8665 3804
+ 8665 0
= 8666 8667
* 1288 0
* 0 1288
= 8669 8670
spec 69 1143 3321
spec 8671 761 8672
refl 8664
law 8674
subst 8668 3271 8519 8673 8675
+ 0 3804
= 8662 8677
refl 8661
law 8679
subst 8678 3271 8519 8673 8680
subst 8663 8664 8654 8676 8681
* 8658 0
+ 8669 8669
= 8683 8684
+ 1321 8
* 8686 0
* 1321 0
+ 8688 62
= 8687 8689
all 8690
spec 83 1143 3321
spec 8691 1143 8692
spec 8685 761 8693
subst 8660 8661 8654 8682 8694
= 2599 0
* 3985 1143
* 3985 1288
= 8698 0
+ 8603 8603
* 54 1288
+ 8701 8701
= 8702 0
+ 1143 8603
+ 1288 8701
= 8705 5808
spec 59 1143 3321
refl 8704
law 8708
subst 8706 8603 1143 8707 8709
+ 0 8701
= 8702 8711
refl 8700
law 8713
subst 8712 8603 1143 8707 8714
subst 8703 8704 8656 8710 8715
spec 4010 1143 4016
subst 8699 8700 8656 8716 8717
= 2599 8670
refl 7065
law 8720
subst 8719 387 3985 4045 8721
subst 8696 8697 8656 8718 8722
subst 8645 7065 8656 8723 8651
subst 8592 8657 8654 8695 8724
subst 8655 8590 8654 8725 8651
* 3985 8519
* 3985 8665
= 8728 0
* 54 8519
+ 8730 8730
* 54 8665
+ 8732 8732
= 8733 0
+ 8519 8730
+ 8665 8732
= 8736 8667
spec 59 8519 3321
refl 8735
law 8739
subst 8737 8730 8519 8738 8740
+ 0 8732
= 8733 8742
refl 8731
law 8744
subst 8743 8730 8519 8738 8745
subst 8734 8735 8654 8741 8746
spec 4010 8519 4016
subst 8729 8731 8654 8747 8748
* 3985 3271
* 3985 3804
= 8751 4008
refl 8750
law 8753
subst 8752 3271 8519 8673 8754
* 0 3804
= 8588 8756
refl 8587
law 8758
subst 8757 387 3985 4045 8759
subst 8589 8750 8727 8755 8760
subst 8589 8727 8654 8749 8761
subst 8589 8654 8590 8726 8762
subst 8589 8590 8518 8653 8763
= 8585 399
refl 2135
law 8766
subst 8765 1321 3271 3321 8767
subst 8586 8587 8518 8764 8768
= 0 8585
+ 145 2135
+ 145 3787
= 8771 8772
+ 0 8585
+ 0 3899
= 8774 8775
= 8585 3899
imp 8776 8777
* 387 3073
+ 0 8779
= 8780 16
= 8779 8
imp 8781 8782
all 8783
spec 49 2135 3321
spec 8784 3787 8785
spec 8778 145 8786
+ 504 8585
= 8788 0
+ 2135 145
+ 8585 504
= 8791 0
* 7065 145
* 2599 504
= 8794 0
* 505 145
* 1403 504
= 8797 0
* 145 504
+ 145 8799
+ 504 3899
= 0 8801
= 8801 3028
spec 8568 145 8569
refl 8772
law 8805
subst 8803 3787 8799 8804 8806
subst 8802 8772 8800 8807 8806
* 8595 145
* 8597 504
= 8810 0
+ 5414 3787
+ 7522 3899
= 8813 0
= 8813 8775
spec 59 145 3321
refl 8812
law 8817
subst 8815 5414 145 8816 8818
subst 8814 8772 8800 8807 8819
spec 8612 145 8613
subst 8811 8812 8800 8820 8821
* 0 504
= 8797 8823
refl 8796
law 8825
subst 8824 505 8595 8640 8826
subst 8798 8809 8800 8822 8827
subst 8798 8800 8772 8808 8828
= 8794 8823
refl 8793
law 8831
subst 8830 7065 505 8649 8832
subst 8795 8796 8772 8829 8833
= 8790 8793
s 7196
* 8836 8
s 8837
= 5846 8838
imp 8839 92
all 8840
imp 8841 92
* 0 8838
+ 8843 1143
= 20 8844
imp 8845 92
all 8846
imp 8847 92
imp 8848 92
imp 8842 8849
imp 8850 92
* 7709 5176
= 525 8852
imp 8853 92
all 8854
imp 8855 92
= 269 8852
imp 8857 92
all 8858
imp 8859 92
imp 8860 1886
imp 8861 92
imp 8862 1717
imp 8862 92
imp 8864 389
imp 8865 92
imp 8863 8866
imp 8867 92
imp 1711 8868
imp 1102 8869
imp 8856 8870
all 8871
all 8872
all 8873
imp 8874 92
imp 8851 8875
imp 8876 92
imp 8877 92
imp 1691 8878
imp 8879 92
imp 8880 92
all 8881
imp 8882 92
imp 8883 92
all 8884
imp 8885 92
imp 8886 92
imp 8835 8887
* 387 5176
s 8889
+ 8890 0
= 8891 8838
imp 8892 92
all 8893
imp 8894 92
+ 8843 8889
= 20 8896
imp 8897 92
all 8898
imp 8899 92
imp 8900 92
imp 8895 8901
imp 8902 92
imp 8860 1717
imp 8860 92
imp 8905 389
imp 8906 92
imp 8904 8907
imp 8908 92
imp 1711 8909
imp 1102 8910
imp 8856 8911
all 8912
all 8913
all 8914
imp 8915 92
imp 8903 8916
imp 8917 92
imp 8918 92
imp 1691 8919
imp 8920 92
imp 8921 92
all 8922
imp 8923 92
imp 8924 92
all 8925
imp 8926 92
+ 7719 0
= 8928 7674
imp 8929 92
all 8930
imp 8931 92
+ 7679 3073
= 20 8933
imp 8934 92
all 8935
imp 8936 92
imp 8937 92
imp 8932 8938
imp 8939 92
imp 8940 92
imp 7671 8941
imp 8942 92
imp 8943 92
imp 1367 8944
imp 8945 92
imp 8946 92
all 8947
imp 8948 92
imp 8949 92
all 8950
imp 8951 92
* 3073 2716
s 8953
* 8954 8
s 8955
= 525 8956
imp 8957 92
all 8958
imp 8959 92
* 0 8956
+ 8961 130
= 20 8962
imp 8963 92
all 8964
imp 8965 92
imp 8966 92
imp 8960 8967
imp 8968 92
* 7664 7709
= 525 8970
imp 8971 92
all 8972
imp 8973 92
= 269 8970
imp 8975 92
all 8976
imp 8977 92
imp 8978 1717
imp 8978 92
imp 8980 389
imp 8981 92
imp 8979 8982
imp 8983 92
imp 1711 8984
imp 1102 8985
imp 8974 8986
all 8987
all 8988
all 8989
imp 8990 92
imp 8969 8991
imp 8992 92
imp 8993 92
imp 1691 8994
imp 8995 92
imp 8996 92
all 8997
imp 8998 92
imp 8999 92
all 9000
imp 9001 92
= 7482 8794
= 5859 8956
imp 9004 92
all 9005
imp 9006 92
+ 8961 1288
= 20 9008
imp 9009 92
all 9010
imp 9011 92
imp 9012 92
imp 9007 9013
imp 9014 92
imp 8978 1886
imp 9016 92
imp 9017 1717
imp 9017 92
imp 9019 389
imp 9020 92
imp 9018 9021
imp 9022 92
imp 1711 9023
imp 1102 9024
imp 8974 9025
all 9026
all 9027
all 9028
imp 9029 92
imp 9015 9030
imp 9031 92
imp 9032 92
imp 1691 9033
imp 9034 92
imp 9035 92
all 9036
imp 9037 92
imp 9038 92
all 9039
imp 9040 92
imp 9041 92
imp 9003 9042
imp 9043 92
imp 9002 9044
imp 8952 9045
v n15
= 187 9047
imp 9048 92
all 9049
imp 9050 92
imp 9051 1501
all 9052
all 9053
s 7709
* 9055 8
s 9056
= 503 9057
imp 9058 92
all 9059
imp 9060 92
* 0 9057
+ 9062 145
= 20 9063
imp 9064 92
all 9065
imp 9066 92
imp 9067 92
imp 9061 9068
imp 9069 92
imp 9070 92
imp 9054 9071
imp 9072 92
imp 9073 92
imp 1367 9074
imp 9075 92
imp 9076 92
all 9077
imp 9078 92
imp 9079 92
all 9080
imp 9081 92
* 145 3073
s 9083
* 9084 8
s 9085
= 525 9086
imp 9087 92
all 9088
imp 9089 92
* 0 9086
+ 9091 130
= 20 9092
imp 9093 92
all 9094
imp 9095 92
imp 9096 92
imp 9090 9097
imp 9098 92
* 1143 7664
= 525 9100
imp 9101 92
all 9102
imp 9103 92
= 269 9100
imp 9105 92
all 9106
imp 9107 92
imp 9108 1717
imp 9108 92
imp 9110 389
imp 9111 92
imp 9109 9112
imp 9113 92
imp 1711 9114
imp 1102 9115
imp 9104 9116
all 9117
all 9118
all 9119
imp 9120 92
imp 9099 9121
imp 9122 92
imp 9123 92
imp 1691 9124
imp 9125 92
imp 9126 92
all 9127
imp 9128 92
imp 9129 92
all 9130
imp 9131 92
* 876 761
= 7499 9133
= 7770 9086
imp 9135 92
all 9136
imp 9137 92
+ 9091 1321
= 20 9139
imp 9140 92
all 9141
imp 9142 92
imp 9143 92
imp 9138 9144
imp 9145 92
imp 9108 1886
imp 9147 92
imp 9148 1717
imp 9148 92
imp 9150 389
imp 9151 92
imp 9149 9152
imp 9153 92
imp 1711 9154
imp 1102 9155
imp 9104 9156
all 9157
all 9158
all 9159
imp 9160 92
imp 9146 9161
imp 9162 92
imp 9163 92
imp 1691 9164
imp 9165 92
imp 9166 92
all 9167
imp 9168 92
imp 9169 92
all 9170
imp 9171 92
imp 9172 92
imp 9134 9173
imp 9174 92
imp 9132 9175
imp 9082 9176
all 9177
* 145 5176
s 9179
* 9180 8
s 9181
= 525 9182
imp 9183 92
all 9184
imp 9185 92
* 0 9182
+ 9187 130
= 20 9188
imp 9189 92
all 9190
imp 9191 92
imp 9192 92
imp 9186 9193
imp 9194 92
* 1143 9047
= 525 9196
imp 9197 92
all 9198
imp 9199 92
= 269 9196
imp 9201 92
all 9202
imp 9203 92
imp 9204 1717
imp 9204 92
imp 9206 389
imp 9207 92
imp 9205 9208
imp 9209 92
imp 1711 9210
imp 1102 9211
imp 9200 9212
all 9213
all 9214
all 9215
imp 9216 92
imp 9195 9217
imp 9218 92
imp 9219 92
imp 1691 9220
imp 9221 92
imp 9222 92
all 9223
imp 9224 92
imp 9225 92
all 9226
imp 9227 92
* 876 1143
= 8552 9229
= 7718 9182
imp 9231 92
all 9232
imp 9233 92
+ 9187 2716
= 20 9235
imp 9236 92
all 9237
imp 9238 92
imp 9239 92
imp 9234 9240
imp 9241 92
imp 9204 1886
imp 9243 92
imp 9244 1717
imp 9244 92
imp 9246 389
imp 9247 92
imp 9245 9248
imp 9249 92
imp 1711 9250
imp 1102 9251
imp 9200 9252
all 9253
all 9254
all 9255
imp 9256 92
imp 9242 9257
imp 9258 92
imp 9259 92
imp 1691 9260
imp 9261 92
imp 9262 92
all 9263
imp 9264 92
imp 9265 92
all 9266
imp 9267 92
imp 9268 92
imp 9230 9269
imp 9270 92
imp 9228 9271
imp 1531 9272
all 9273
all 9274
= 5846 5207
imp 9276 92
all 9277
imp 9278 92
+ 5212 1143
= 20 9280
imp 9281 92
all 9282
imp 9283 92
imp 9284 92
imp 9279 9285
imp 9286 92
imp 9287 5229
imp 9288 92
imp 9289 92
imp 1691 9290
imp 9291 92
imp 9292 92
all 9293
imp 9294 92
imp 9295 92
all 9296
imp 9297 92
= 1143 891
imp 9299 92
all 9300
imp 9301 92
= 1288 891
imp 9303 92
all 9304
imp 9305 92
* 145 7709
s 9307
* 9308 8
s 9309
= 525 9310
imp 9311 92
all 9312
imp 9313 92
* 0 9310
+ 9315 130
= 20 9316
imp 9317 92
all 9318
imp 9319 92
imp 9320 92
imp 9314 9321
imp 9322 92
v n16
* 1143 9324
= 525 9325
imp 9326 92
all 9327
imp 9328 92
= 269 9325
imp 9330 92
all 9331
imp 9332 92
imp 9333 1717
imp 9333 92
imp 9335 389
imp 9336 92
imp 9334 9337
imp 9338 92
imp 1711 9339
imp 1102 9340
imp 9329 9341
all 9342
all 9343
all 9344
imp 9345 92
imp 9323 9346
imp 9347 92
imp 9348 92
imp 1691 9349
imp 9350 92
imp 9351 92
all 9352
imp 9353 92
imp 9354 92
all 9355
imp 9356 92
= 2753 9310
imp 9358 92
all 9359
imp 9360 92
+ 9315 761
= 20 9362
imp 9363 92
all 9364
imp 9365 92
imp 9366 92
imp 9361 9367
imp 9368 92
imp 9333 1886
imp 9370 92
imp 9371 1717
imp 9371 92
imp 9373 389
imp 9374 92
imp 9372 9375
imp 9376 92
imp 1711 9377
imp 1102 9378
imp 9329 9379
all 9380
all 9381
all 9382
imp 9383 92
imp 9369 9384
imp 9385 92
imp 9386 92
imp 1691 9387
imp 9388 92
imp 9389 92
all 9390
imp 9391 92
imp 9392 92
all 9393
imp 9394 92
imp 9395 92
imp 2752 9396
imp 9397 92
imp 9357 9398
imp 1531 9399
all 9400
all 9401
all 9402
imp 7917 9403
imp 9306 9404
spec 2802 761 3321
spec 9405 145 9406
mp 9302 9407 3321
mp 9298 9408 3321
spec 9275 1288 9409
spec 9178 1143 9410
spec 9046 2135 9411
mp 7746 9412 3321
* 387 7709
s 9414
+ 9415 0
= 9416 3151
imp 9417 92
all 9418
imp 9419 92
+ 3156 9414
= 20 9421
imp 9422 92
all 9423
imp 9424 92
imp 9425 92
imp 9420 9426
imp 9427 92
imp 9428 3173
imp 9429 92
imp 9430 92
imp 1691 9431
imp 9432 92
imp 9433 92
all 9434
imp 9435 92
imp 9436 92
all 9437
imp 9438 92
subst 9439 1321 3271 3321 3321
mp 8927 9413 9440
mp 8835 3321 3321
intro 9442
intro 9443
mp 8888 9441 9444
intro 9445
dne 9446
subst 8792 8793 8772 8834 9447
+ 1321 1321
+ 145 9449
= 0 8791
+ 9449 145
+ 2716 2716
+ 9453 504
= 9454 0
+ 145 1321
+ 1321 9456
+ 2716 3028
+ 2716 0
+ 504 9459
= 9458 9460
+ 3073 11
+ 3073 0
+ 8 9463
= 9462 9464
all 9465
spec 37 1321 3321
spec 9466 145 9467
spec 9461 1321 9468
+ 1321 145
+ 1321 9470
+ 2716 504
+ 2716 9472
= 9473 9459
+ 0 2716
= 9459 9475
spec 18 1321 3321
spec 9476 145 9477
refl 9471
law 9479
subst 9474 9470 9456 9478 9480
+ 9453 0
+ 2716 9459
= 9482 9483
+ 3073 8
+ 9485 0
= 9486 9462
all 9487
spec 26 1321 3321
spec 9488 1321 9489
spec 9484 145 9490
subst 9455 9471 9457 9481 9491
subst 9455 9457 9450 9469 9492
= 8791 7482
* 3985 1321
* 3985 2716
= 9496 0
* 54 1321
+ 9498 9498
* 54 2716
+ 9500 9500
= 9501 0
+ 1321 9498
+ 2716 9500
= 9504 9459
spec 59 1321 3321
refl 9503
law 9507
subst 9505 9498 1321 9506 9508
+ 0 9500
= 9501 9510
refl 9499
law 9512
subst 9511 9498 1321 9506 9513
subst 9502 9503 9449 9509 9514
spec 4010 1321 4016
subst 9497 9499 9449 9515 9516
* 0 2716
= 8585 9518
subst 9519 387 3985 4045 8767
subst 8586 9495 9449 9517 9520
refl 8790
law 9522
subst 9494 2135 9449 9521 9523
subst 8792 9452 9450 9493 9524
subst 9451 8790 9450 9525 9523
= 8788 3028
refl 8771
law 9528
subst 9527 2135 9449 9521 9529
subst 8789 9450 8790 9526 9530
subst 8789 8790 8772 9448 9531
mp 8773 8787 9532
subst 8770 2135 3787 9533 8767
subst 8517 2135 8518 8769 9534
subst 8517 8518 8516 8584 9535
= 0 3899
refl 3787
law 9538
subst 9537 3787 8799 8804 9539
subst 8515 3787 8516 9536 9540
subst 8513 504 211 3321 9541
mp 8497 8511 9542
mp 8494 3321 9543
intro 9544
gen 9545
mp 8002 8493 9546
intro 9547
dne 9548
subst 3467 130 7817 9549 3469
subst 7829 130 3028 7999 9550
mp 7818 7827 9551
subst 4985 0 54 3321 9552
refl 164
law 9554
subst 7816 20 54 9553 9555
subst 7813 7814 145 7815 9556
= 0 2858
subst 9558 164 504 3321 9555
subst 7812 164 145 9557 9559
imp 1650 5193
imp 9561 92
imp 9562 92
imp 1691 9563
imp 9564 92
imp 9565 92
all 9566
imp 9567 92
imp 9568 92
all 9569
imp 9570 92
= 62 1288
imp 9572 92
all 9573
imp 9574 92
= 0 1143
imp 3125 9576
imp 9575 9577
all 9578
imp 9579 92
imp 8236 9580
imp 9581 92
imp 412 9582
imp 9571 9583
imp 5175 9584
imp 8236 9585
= 1143 9
imp 1831 7869
all 9588
all 9589
all 9590
imp 9591 92
imp 1277 9592
imp 9593 92
imp 9594 92
imp 1691 9595
imp 9596 92
imp 9597 92
all 9598
imp 9599 92
imp 9600 92
all 9601
imp 9602 92
imp 5908 92
imp 412 9604
imp 9603 9605
imp 9587 9606
imp 5905 9607
all 9608
spec 3145 504 3321
spec 9609 8 9610
spec 9586 0 9611
spec 6062 504 6063
= 1352 8006
imp 9614 92
all 9615
imp 9616 92
imp 8019 3188
imp 9617 9618
spec 5938 8006 5939
spec 9619 145 9620
spec 120 387 3321
mp 9617 9621 9622
mp 8011 9623 8485
mp 4993 9613 9624
* 504 54
+ 9626 0
= 9627 761
imp 9628 92
all 9629
imp 9630 92
= 3028 9626
imp 9632 92
all 9633
imp 9634 92
* 761 54
= 3060 9636
imp 9637 92
all 9638
imp 9639 92
+ 9636 0
= 9641 8
imp 9642 92
all 9643
imp 9644 92
imp 9645 6060
imp 9640 9646
= 7488 20
imp 9648 92
all 9649
imp 9650 92
= 7488 8
imp 9652 92
all 9653
imp 9654 92
imp 126 9655
imp 9651 9656
all 9657
spec 143 145 3321
spec 9658 7814 9659
spec 9647 504 9660
= 145 7814
spec 6074 7814 6075
= 0 9626
refl 7814
law 9665
subst 9664 7814 145 7815 9666
mp 9662 9663 9667
mp 9635 9661 9668
+ 2858 0
= 9670 761
imp 9671 92
all 9672
imp 9673 92
= 9627 2858
imp 9675 92
all 9676
imp 9677 92
= 9641 7799
imp 9679 92
all 9680
imp 9681 92
+ 7799 0
= 9683 8
imp 9684 92
all 9685
imp 9686 92
imp 9687 9645
imp 9682 9688
* 1143 54
+ 9690 0
= 9691 20
imp 9692 92
all 9693
imp 9694 92
= 9691 8
imp 9696 92
all 9697
imp 9698 92
imp 126 9699
imp 9695 9700
all 9701
spec 143 7814 3321
spec 9702 164 9703
spec 9689 504 9704
= 3060 761
imp 9706 92
all 9707
imp 9708 92
= 9641 762
imp 9710 92
all 9711
imp 9712 92
imp 256 9713
imp 9709 9714
= 7488 1143
imp 9716 92
all 9717
imp 9718 92
* 1143 20
+ 9720 0
* 1143 8
= 9721 9722
imp 9723 92
all 9724
imp 9725 92
imp 126 9726
imp 9719 9727
all 9728
= 5808 130
imp 9730 92
all 9731
imp 9732 92
* 1288 20
+ 9734 0
= 9735 166
imp 9736 92
all 9737
imp 9738 92
imp 126 9739
imp 9733 9740
all 9741
all 9742
spec 175 145 3321
spec 9743 145 9744
spec 9729 54 9745
spec 9715 20 9746
spec 110 145 3321
mp 5286 9747 9748
= 504 1
subst 895 504 1 3321 3321
mp 2680 3321 9751
intro 9752
= 598 1
mul0 145
law 9755
subst 9754 1 20 6017 9756
subst 7812 164 1 9757 9559
mp 9750 9753 9758
intro 9759
mp 301 9760 5958
intro 9761
mp 5950 5957 9762
mp 307 9749 9763
mp 9678 9705 9764
= 164 504
imp 7813 9687
spec 128 164 3321
spec 9767 504 9768
mp 9766 9769 3321
mp 9674 9765 9770
mp 9631 9669 9771
mp 3032 9625 9772
mp 5024 9612 9773
mp 5036 9774 3321
mp 5052 9775 3321
mp 412 9776 3321
subst 3194 504 145 9560 9777
mp 5000 3321 9778
mp 7798 3321 3321
= 1321 0
= 3271 7748
refl 3899
law 9783
subst 9782 504 145 9560 9784
subst 9781 3899 7799 9785 3321
mp 7800 9780 9786
intro 9787
mp 7803 9779 9788
intro 9789
mp 7806 7811 9790
intro 9791
mp 7809 7810 9792
intro 9793
mp 7761 7762 9794
intro 9795
mp 7707 7708 9796
intro 9797
intro 9798
= 2753 761
imp 9800 92
all 9801
imp 9802 92
spec 199 504 3321
s 7524
+ 9805 0
= 9806 761
imp 9807 92
all 9808
imp 9809 92
= 2753 9805
imp 9811 92
all 9812
imp 9813 92
s 8603
= 5846 9815
imp 9816 92
all 9817
imp 9818 92
+ 9815 0
= 9820 8
imp 9821 92
all 9822
imp 9823 92
= 5846 8
imp 9825 92
all 9826
imp 9827 92
imp 9824 9828
imp 9819 9829
= 5859 20
imp 9831 92
all 9832
imp 9833 92
imp 126 5863
imp 9834 9835
all 9836
s 7522
spec 143 505 3321
spec 9837 9838 9839
spec 9830 504 9840
= 505 9838
imp 8618 9828
spec 128 505 3321
spec 9843 9838 9844
= 0 9805
= 9805 0
= 9805 211
refl 9838
law 9849
subst 9848 7522 504 7530 9850
subst 9847 505 8619 8639 9851
subst 9847 8619 8595 8620 9852
subst 9846 9838 8595 9853 9850
subst 8618 8595 9838 9854 8640
mp 9842 9845 9855
mp 9814 9841 9856
+ 8514 0
= 9858 761
imp 9859 92
all 9860
imp 9861 92
= 9806 8514
imp 9863 92
all 9864
imp 9865 92
= 9820 8519
imp 9867 92
all 9868
imp 9869 92
= 8562 8
imp 9871 92
all 9872
imp 9873 92
imp 9874 9824
imp 9870 9875
s 8701
+ 9877 0
= 9878 20
imp 9879 92
all 9880
imp 9881 92
= 9878 8
imp 9883 92
all 9884
imp 9885 92
imp 126 9886
imp 9882 9887
all 9888
spec 143 9838 3321
spec 9889 8799 9890
spec 9876 504 9891
= 252 761
imp 9893 92
all 9894
imp 9895 92
= 252 1143
imp 9897 92
all 9898
imp 9899 92
= 9820 762
imp 9901 92
all 9902
imp 9903 92
imp 9655 9904
imp 9900 9905
imp 5024 9906
+ 5349 0
= 9908 9722
imp 9909 92
all 9910
imp 9911 92
imp 126 9912
imp 334 9913
imp 8236 9914
all 9915
= 9908 166
imp 9917 92
all 9918
imp 9919 92
imp 126 9920
imp 334 9921
imp 3123 9922
all 9923
all 9924
spec 2819 54 3321
spec 9925 145 9926
spec 9916 504 9927
spec 9907 504 9928
mp 4993 9929 9624
= 1 504
imp 9931 92
= 5 761
imp 9933 92
all 9934
imp 9935 92
spec 3744 504 3745
spec 115 504 3321
mp 9936 9937 9938
subst 209 1 504 3321 3773
mp 9750 9753 9940
intro 9941
mp 9932 9939 9942
mp 9896 9930 9943
spec 110 504 3321
mp 9709 9944 9945
mp 9866 9892 9946
= 8799 504
imp 8515 9874
spec 128 8799 3321
spec 9949 504 9950
= 8514 598
imp 9571 5031
imp 5175 9953
imp 8236 9954
imp 9603 9578
imp 9587 9956
imp 5905 9957
all 9958
spec 3132 504 3321
spec 9959 8 9960
spec 9955 0 9961
mp 5024 9962 9773
mp 5036 9963 3321
mp 5052 9964 3321
= 2383 504
= 346 761
imp 9967 92
spec 9968 145 3321
= 1411 0
= 598 8823
spec 69 145 3321
spec 9971 20 9972
subst 9558 164 2383 9973 9555
subst 9970 164 504 3321 9974
mp 9966 9969 9975
intro 9976
subst 5028 20 0 9552 9977
mp 2368 9965 9978
mp 3125 9979 3321
subst 4985 0 504 9980 9552
subst 344 20 504 9981 6016
refl 8799
law 9983
subst 9952 504 20 9982 9984
subst 8515 164 504 3321 9985
mp 9948 9951 9986
mp 9862 9947 9987
mp 9810 9857 9988
mp 9803 9804 9989
intro 9990
dne 9991
mp 412 9799 9992
mp 7663 3321 9993
intro 9994
gen 9995
mp 7623 7644 9996
intro 9997
dne 9998
mp 7621 3321 9999
intro 10000
gen 10001
mp 7584 7602 10002
intro 10003
dne 10004
mp 7581 3321 10005
intro 10006
gen 10007
mp 820 7562 10008
intro 10009
dne 10010
mp 6879 3321 10011
intro 10012
gen 10013
mp 4792 4813 10014
intro 10015
dne 10016
intro 10017
= 0 3147
subst 10019 2488 211 3321 4227
mp 3498 10018 10020
mp 6860 3321 10021
intro 10022
gen 10023
mp 6825 6841 10024
intro 10025
dne 10026
intro 10027
mp 1534 3321 3623
intro 10029
dne 10030
mp 1532 10028 10031
intro 10032
mp 895 3321 3321
intro 10034
intro 10035
mp 1534 3321 10036
intro 10037
dne 10038
mp 895 10033 10039
intro 10040
mp 1535 3321 3321
intro 10042
intro 10043
mp 1537 3321 10044
intro 10045
dne 10046
mp 1535 10041 10047
intro 10048
mp 1537 3321 3663
intro 10050
dne 10051
mp 1531 10049 10052
intro 10053
mp 1538 10054 3321
mp 6822 3321 10055
intro 10056
gen 10057
mp 1540 3321 10058
intro 10059
dne 10060
mp 6803 3321 10061
intro 10062
gen 10063
mp 1543 3321 10064
intro 10065
dne 10066
mp 6784 3321 10067
intro 10068
gen 10069
mp 1546 6765 10070
intro 10071
dne 10072
intro 10073
intro 10074
intro 10075
gen 10076
mp 3216 6763 10077
intro 10078
mp 3123 3321 3321
spec 199 0 3321
= 10 54
imp 10082 92
all 10083
imp 10084 92
imp 256 204
imp 2962 10086
= 525 20
imp 10088 92
all 10089
imp 10090 92
= 525 8
imp 10092 92
all 10093
imp 10094 92
imp 126 10095
imp 10091 10096
all 10097
spec 143 211 3321
spec 10098 54 10099
spec 10087 0 10100
= 145 264
= 73 504
imp 10103 92
all 10104
imp 10105 92
imp 3048 92
imp 2652 10107
imp 10108 92
imp 10109 92
imp 1691 10110
imp 10111 92
imp 10112 92
all 10113
imp 10114 92
imp 10115 92
all 10116
imp 10117 92
imp 10118 204
imp 10106 10119
imp 735 10120
imp 3106 10121
imp 10102 10122
= 504 502
= 73 761
imp 10125 92
all 10126
imp 10127 92
imp 3089 92
imp 5099 10129
imp 10130 92
imp 10131 92
imp 1691 10132
imp 10133 92
imp 10134 92
all 10135
imp 10136 92
imp 10137 92
all 10138
imp 10139 92
imp 10140 204
imp 10128 10141
imp 1281 10142
imp 3106 10143
imp 10124 10144
all 10145
= 73 1143
imp 10147 92
all 10148
imp 10149 92
imp 9571 204
imp 10150 10151
imp 1485 10152
imp 3106 10153
imp 5175 10154
all 10155
all 10156
spec 3118 130 3321
spec 10157 20 10158
spec 10146 0 10159
spec 10123 8 10160
mp 2993 10161 3321
= 54 0
imp 10163 92
imp 10164 3188
imp 256 10165
spec 228 54 3321
spec 10166 0 10167
spec 3696 130 3697
spec 3751 130 3756
mp 394 10170 3737
mp 4864 10171 3321
mp 1001 10169 10172
subst 3467 130 1 3321 3469
mp 7586 10173 10174
intro 10175
= 51 145
imp 10177 92
all 10178
imp 10179 92
spec 2450 130 3321
subst 1009 0 1 3321 3321
mp 10180 10181 10182
mp 2315 10176 10183
intro 10184
mp 209 10185 3774
intro 10186
mp 3695 3748 10187
mp 256 10168 10188
refl 54
law 10190
subst 412 54 0 3321 10191
mp 412 3321 10192
intro 10193
mp 10164 10189 10194
mp 3188 10162 10195
imp 344 92
spec 228 0 3321
spec 227 130 10198
spec 592 0 3321
spec 591 130 10200
mp 1126 10201 3321
mp 2640 10202 10176
mp 1005 10199 10203
mp 10197 10204 3321
mp 311 10196 10205
mp 1126 10206 3321
mp 1774 10207 3321
subst 204 8 54 3321 10208
mp 10085 10101 10209
mp 256 10210 10188
mp 198 10081 10211
intro 10212
dne 10213
intro 10214
intro 10215
gen 10216
mp 3136 10080 10217
intro 10218
intro 10219
intro 10220
intro 10221
intro 10222
gen 10223
gen 10224
gen 10225
mp 3146 10079 10226
intro 10227
all 10123
= 504 186
imp 1746 3085
all 10231
all 10232
all 10233
imp 10234 92
imp 1650 10235
imp 10236 92
imp 10237 92
imp 1691 10238
imp 10239 92
imp 10240 92
all 10241
imp 10242 92
imp 10243 92
all 10244
imp 10245 92
imp 10246 204
imp 10128 10247
imp 1281 10248
imp 3106 10249
imp 10230 10250
all 10251
all 10252
spec 3118 20 3321
spec 10253 8 10254
spec 10229 0 10255
spec 3115 0 10256
mp 3124 10257 3321
spec 3696 20 3697
spec 3751 20 3756
mp 394 10260 3737
mp 3123 10261 3321
mp 307 10259 10262
mp 5949 10263 6017
intro 10264
= 51 130
imp 10266 92
all 10267
imp 10268 92
spec 2450 20 3321
subst 1126 0 1 3321 3321
mp 10269 10270 10271
mp 301 10265 10272
intro 10273
mp 209 10274 3774
intro 10275
mp 3695 3748 10276
mp 256 10168 10277
mp 10164 10278 10194
mp 3188 10258 10279
imp 364 92
spec 227 20 10198
spec 591 20 10200
mp 1053 10283 3321
mp 2102 10284 10265
mp 928 10282 10285
mp 10281 10286 3321
mp 286 10280 10287
mp 1053 10288 3321
mp 1859 10289 3321
mp 198 10081 10290
intro 10291
dne 10292
intro 10293
intro 10294
intro 10295
intro 10296
intro 10297
gen 10298
gen 10299
gen 10300
mp 3133 10228 10301
intro 10302
mp 1001 7585 10172
= 2117 145
imp 10305 92
all 10306
imp 10307 92
= 10 3148
imp 10309 92
all 10310
imp 10311 92
* 0 3148
+ 10313 8
= 145 10314
imp 10315 92
all 10316
imp 10317 92
imp 10318 92
imp 10312 10319
imp 10320 92
imp 10321 92
all 10322
imp 1341 92
all 10324
imp 10325 92
= 761 963
imp 10327 92
all 10328
imp 10329 92
imp 10330 92
imp 952 10331
imp 10332 92
imp 10333 92
all 10334
imp 10335 92
all 10336
spec 980 20 3321
spec 10337 8 10338
spec 10326 54 10339
= 2753 504
imp 10341 92
all 10342
imp 10343 92
= 1352 3148
imp 10345 92
all 10346
imp 10347 92
+ 10313 54
= 145 10349
imp 10350 92
all 10351
imp 10352 92
imp 10353 92
imp 10348 10354
imp 10355 92
= 5846 761
imp 10357 92
all 10358
imp 10359 92
* 1801 504
s 10361
= 10 10362
imp 10363 92
all 10364
imp 10365 92
* 0 10362
+ 10367 8
= 761 10368
imp 10369 92
all 10370
imp 10371 92
imp 10372 92
imp 10366 10373
imp 10374 92
imp 10375 92
all 10376
imp 1152 92
all 10378
imp 10379 92
= 1288 963
imp 10381 92
all 10382
imp 10383 92
imp 10384 92
imp 952 10385
imp 10386 92
imp 10387 92
all 10388
imp 10389 92
all 10390
spec 980 145 3321
spec 10391 130 10392
spec 10380 761 10393
= 5859 1143
imp 10395 92
all 10396
imp 10397 92
= 11 1143
imp 10399 92
all 10400
imp 10401 92
= 7770 20
imp 10403 92
all 10404
imp 10405 92
= 7770 8
imp 10407 92
all 10408
imp 10409 92
imp 126 10410
imp 10406 10411
= 7718 20
imp 10413 92
all 10414
imp 10415 92
= 7718 8
imp 10417 92
all 10418
imp 10419 92
imp 126 10420
imp 10416 10421
all 10422
spec 143 3513 3321
spec 10423 0 10424
spec 10412 761 10425
+ 54 1288
+ 10427 0
= 10428 8
imp 10429 92
all 10430
imp 10431 92
= 5859 10427
imp 10433 92
all 10434
imp 10435 92
+ 54 1321
= 7770 10437
imp 10438 92
all 10439
imp 10440 92
+ 10437 0
= 10442 8
imp 10443 92
all 10444
imp 10445 92
imp 10446 10410
imp 10441 10447
+ 54 1143
spec 10423 10449 10424
spec 10448 0 10450
= 3513 10449
= 1801 0
imp 10453 10410
spec 128 3513 3321
spec 10454 10449 10455
+ 1143 54
+ 0 1288
= 5808 10458
spec 18 1143 3321
spec 10459 54 10460
+ 1288 54
= 0 10462
= 10462 0
+ 1143 1
s 10465
+ 1288 1
s 10467
= 10468 211
add0 1143
law 10470
refl 10466
law 10472
subst 10469 10465 1143 10471 10473
addS 1143 1
law 10475
subst 10464 10466 3513 10474 10476
refl 10457
law 10478
subst 10463 10457 3513 10477 10479
subst 10453 10457 10449 10461 10480
mp 10452 10456 10481
mp 10436 10451 10482
+ 20 502
+ 10484 0
= 10485 8
imp 10486 92
all 10487
imp 10488 92
= 10428 10484
imp 10490 92
all 10491
imp 10492 92
+ 130 505
= 10442 10494
imp 10495 92
all 10496
imp 10497 92
+ 10494 0
= 10499 8
imp 10500 92
all 10501
imp 10502 92
imp 10503 10446
imp 10498 10504
+ 54 2716
+ 10506 0
= 10507 20
imp 10508 92
all 10509
imp 10510 92
= 10507 8
imp 10512 92
all 10513
imp 10514 92
imp 126 10515
imp 10511 10516
all 10517
spec 143 10449 3321
spec 10518 5693 10519
spec 10505 0 10520
= 5808 502
imp 10522 92
all 10523
imp 10524 92
= 10442 153
imp 10526 92
all 10527
imp 10528 92
imp 5825 10529
imp 307 10530
= 3971 4190
imp 10532 92
all 10533
imp 10534 92
imp 126 10535
imp 1001 10536
all 10537
= 3971 153
imp 10539 92
all 10540
imp 10541 92
imp 126 10542
imp 307 10543
all 10544
all 10545
spec 162 54 3321
spec 10546 8 10547
spec 10538 1143 10548
spec 10531 264 10549
* 264 1288
s 10551
= 187 10552
imp 10553 92
all 10554
imp 10555 92
* 0 10552
+ 10557 20
= 1321 10558
imp 10559 92
all 10560
imp 10561 92
imp 10562 92
imp 10556 10563
imp 10564 92
* 1696 1288
s 10566
= 10 10567
imp 10568 92
all 10569
imp 10570 92
* 0 10567
+ 10572 8
= 1321 10573
imp 10574 92
all 10575
imp 10576 92
imp 10577 92
imp 10571 10578
imp 10579 92
imp 10580 7867
imp 10565 10581
imp 5224 10582
all 10583
all 10584
all 10585
= 1352 2583
imp 10587 92
all 10588
imp 10589 92
* 0 2583
+ 10591 54
= 761 10592
imp 10593 92
all 10594
imp 10595 92
imp 10596 92
imp 10590 10597
imp 10598 92
= 146 1321
imp 10600 92
all 10601
imp 10602 92
= 3028 2716
imp 10604 92
all 10605
imp 10606 92
= 1352 2966
imp 10608 92
all 10609
imp 10610 92
+ 2971 54
= 1143 10612
imp 10613 92
all 10614
imp 10615 92
imp 10616 92
imp 10611 10617
imp 10618 92
= 1143 1643
imp 10620 92
all 10621
imp 10622 92
imp 10623 92
imp 1642 10624
imp 10625 92
= 2716 1095
imp 10627 92
all 10628
imp 10629 92
imp 10630 92
imp 1093 10631
imp 10632 92
= 2716 1704
imp 10634 92
all 10635
imp 10636 92
imp 10637 92
imp 1702 10638
imp 10639 92
imp 10640 7934
imp 10633 10641
imp 7901 10642
all 10643
all 10644
all 10645
imp 10646 307
imp 10626 10647
imp 10619 10648
imp 10607 10649
imp 731 10650
= 3060 3073
imp 10652 92
all 10653
imp 10654 92
= 20 10612
imp 10656 92
all 10657
imp 10658 92
imp 10659 92
imp 10611 10660
imp 10661 92
= 269 9047
imp 10663 92
all 10664
imp 10665 92
imp 10666 1717
imp 10666 92
imp 10668 389
imp 10669 92
imp 10667 10670
imp 10671 92
imp 1711 10672
imp 1102 10673
imp 7968 10674
all 10675
all 10676
all 10677
imp 10678 1001
imp 2182 10679
imp 10662 10680
imp 10655 10681
imp 9896 10682
all 10683
= 7488 5176
imp 10685 92
all 10686
imp 10687 92
= 525 9047
imp 10689 92
all 10690
imp 10691 92
= 269 9324
imp 10693 92
all 10694
imp 10695 92
imp 10696 1717
imp 10696 92
imp 10698 389
imp 10699 92
imp 10697 10700
imp 10701 92
imp 1711 10702
imp 1102 10703
imp 10692 10704
all 10705
all 10706
all 10707
imp 10708 307
imp 5099 10709
imp 10662 10710
imp 10688 10711
imp 9900 10712
all 10713
all 10714
= 5808 7709
imp 10716 92
all 10717
imp 10718 92
= 525 9324
imp 10720 92
all 10721
imp 10722 92
v n17
= 269 10724
imp 10725 92
all 10726
imp 10727 92
imp 10728 1717
imp 10728 92
imp 10730 389
imp 10731 92
imp 10729 10732
imp 10733 92
imp 1711 10734
imp 1102 10735
imp 10723 10736
all 10737
all 10738
all 10739
imp 10740 150
imp 5148 10741
imp 8335 10742
imp 10719 10743
imp 8299 10744
all 10745
all 10746
all 10747
= 3028 7664
imp 10749 92
all 10750
imp 10751 92
= 525 10724
imp 10753 92
all 10754
imp 10755 92
v n18
= 269 10757
imp 10758 92
all 10759
imp 10760 92
imp 10761 1717
imp 10761 92
imp 10763 389
imp 10764 92
imp 10762 10765
imp 10766 92
imp 1711 10767
imp 1102 10768
imp 10756 10769
all 10770
all 10771
all 10772
imp 10773 150
imp 1650 10774
imp 8335 10775
imp 10752 10776
imp 731 10777
all 10778
all 10779
all 10780
all 10781
= 3028 9047
imp 10783 92
all 10784
imp 10785 92
= 525 10757
imp 10787 92
all 10788
imp 10789 92
v n19
= 269 10791
imp 10792 92
all 10793
imp 10794 92
imp 10795 1717
imp 10795 92
imp 10797 389
imp 10798 92
imp 10796 10799
imp 10800 92
imp 1711 10801
imp 1102 10802
imp 10790 10803
all 10804
all 10805
all 10806
imp 10807 150
imp 1650 10808
imp 2182 10809
imp 10786 10810
imp 3064 10811
all 10812
all 10813
all 10814
all 10815
all 10816
v n20
= 269 10818
imp 10819 92
all 10820
imp 10821 92
imp 10822 1717
imp 10822 92
imp 10824 389
imp 10825 92
imp 10823 10826
imp 10827 92
imp 1711 10828
imp 1102 10829
imp 3072 10830
all 10831
all 10832
all 10833
imp 10834 150
imp 1650 10835
imp 2182 10836
imp 3068 10837
imp 3064 10838
all 10839
all 10840
all 10841
all 10842
all 10843
all 10844
spec 3101 1321 3321
spec 10845 1288 10846
spec 10817 54 10847
spec 10782 130 10848
spec 10748 54 10849
spec 10715 8 10850
spec 10684 504 10851
spec 10651 145 10852
imp 5945 256
spec 250 54 3321
spec 10854 130 10855
subst 3188 1143 264 3321 3321
mp 5933 10856 10857
mp 1001 10853 10858
= 503 1321
imp 10860 92
all 10861
imp 10862 92
= 3028 505
imp 10864 92
all 10865
imp 10866 92
= 2117 8
imp 10868 92
all 10869
imp 10870 92
imp 10871 5622
imp 10867 10872
= 3060 20
imp 10874 92
all 10875
imp 10876 92
imp 126 6060
imp 10877 10878
all 10879
spec 143 130 3321
spec 10880 264 10881
spec 10873 1288 10882
spec 120 130 3321
mp 5608 10883 10884
= 11 2716
imp 10886 92
all 10887
imp 10888 92
= 5859 5205
imp 10890 92
all 10891
imp 10892 92
= 7770 9
imp 10894 92
all 10895
imp 10896 92
imp 10897 5825
spec 250 1143 3321
spec 10898 1288 10899
subst 10410 1321 1801 3321 3321
mp 10893 10900 10901
subst 10889 1143 264 3321 10902
mp 10863 10885 10903
mp 10603 10859 10904
mp 10599 10905 3321
mp 5673 10906 3321
mp 10586 10907 3321
mp 334 10550 10908
spec 5891 264 5892
mp 7857 10910 3321
mp 10525 10909 10911
mp 10493 10521 10912
= 10484 0
imp 10914 10503
spec 128 5693 3321
spec 10915 0 10916
= 513 2716
imp 10918 92
all 10919
imp 10920 92
imp 10921 5694
imp 10921 92
imp 10923 389
imp 10924 92
imp 10922 10925
= 2117 2716
imp 10927 92
all 10928
imp 10929 92
= 525 5709
imp 10931 92
all 10932
imp 10933 92
+ 5714 130
= 1143 10935
imp 10936 92
all 10937
imp 10938 92
imp 10939 92
imp 10934 10940
imp 10941 92
= 5738 3073
imp 10943 92
all 10944
imp 10945 92
= 0 10484
imp 10946 10947
imp 10946 92
imp 10949 364
imp 10950 92
imp 10948 10951
imp 10952 92
imp 5737 10953
imp 10942 10954
imp 10930 10955
= 2753 3073
imp 10957 92
all 10958
imp 10959 92
s 8593
= 187 10961
imp 10962 92
all 10963
imp 10964 92
* 0 10961
+ 10966 20
= 1288 10967
imp 10968 92
all 10969
imp 10970 92
imp 10971 92
imp 10965 10972
imp 10973 92
* 4565 1143
s 10975
= 10 10976
imp 10977 92
all 10978
imp 10979 92
* 0 10976
+ 10981 8
= 1288 10982
imp 10983 92
all 10984
imp 10985 92
imp 10986 92
imp 10980 10987
imp 10988 92
* 1403 0
= 10990 5176
imp 10991 92
all 10992
imp 10993 92
+ 8 505
= 0 10995
imp 10994 10996
imp 10994 92
imp 10998 389
imp 10999 92
imp 10997 11000
imp 11001 92
imp 10989 11002
imp 10974 11003
imp 10960 11004
all 11005
spec 10585 130 3321
spec 11006 8 11007
spec 10956 0 11008
mp 10863 11009 10903
mp 5673 11010 3321
* 9 761
s 11012
= 187 11013
imp 11014 92
all 11015
imp 11016 92
* 0 11013
+ 11018 20
= 1143 11019
imp 11020 92
all 11021
imp 11022 92
imp 11023 92
imp 11017 11024
imp 11025 92
subst 11026 1143 264 3321 3321
mp 5688 11011 11027
mp 10922 3321 3321
intro 11029
intro 11030
mp 10926 11028 11031
intro 11032
dne 11033
= 62 3073
imp 11035 92
all 11036
imp 11037 92
subst 11038 1143 264 3321 3321
mp 10921 11034 11039
subst 389 0 5693 11040 3768
mp 5981 10917 11041
mp 10489 10913 11042
mp 10432 10483 11043
mp 5863 10426 11044
* 5205 504
s 11046
= 5846 11047
imp 11048 92
all 11049
imp 11050 92
* 0 11047
+ 11052 1143
= 761 11053
imp 11054 92
all 11055
imp 11056 92
imp 11057 92
imp 11051 11058
imp 11059 92
= 5821 1321
imp 11061 92
all 11062
imp 11063 92
= 5808 1321
imp 11065 92
all 11066
imp 11067 92
= 5821 2716
imp 11069 92
all 11070
imp 11071 92
= 9459 2716
imp 11073 92
all 11074
imp 11075 92
= 187 5207
imp 11077 92
all 11078
imp 11079 92
+ 5212 20
= 1143 11081
imp 11082 92
all 11083
imp 11084 92
imp 11085 92
imp 11080 11086
imp 11087 92
= 5859 7772
imp 11089 92
all 11090
imp 11091 92
+ 7777 1288
= 1143 11093
imp 11094 92
all 11095
imp 11096 92
imp 11097 92
imp 11092 11098
imp 11099 92
= 28 1288
imp 11101 92
all 11102
imp 11103 92
imp 10646 11104
imp 11100 11105
imp 11088 11106
imp 11076 11107
imp 11072 11108
= 9459 3073
imp 11110 92
all 11111
imp 11112 92
= 9463 3073
imp 11114 92
all 11115
imp 11116 92
= 7770 7721
imp 11118 92
all 11119
imp 11120 92
+ 7726 1321
= 20 11122
imp 11123 92
all 11124
imp 11125 92
imp 11126 92
imp 11121 11127
imp 11128 92
= 131 1321
imp 11130 92
all 11131
imp 11132 92
imp 10678 11133
imp 11129 11134
imp 7897 11135
imp 11117 11136
imp 11113 11137
all 11138
= 9463 5176
imp 11140 92
all 11141
imp 11142 92
+ 5176 0
= 11144 5176
imp 11145 92
all 11146
imp 11147 92
= 503 7721
imp 11149 92
all 11150
imp 11151 92
+ 7726 145
= 20 11153
imp 11154 92
all 11155
imp 11156 92
imp 11157 92
imp 11152 11158
imp 11159 92
imp 10708 150
imp 8359 11161
imp 11160 11162
imp 11148 11163
imp 11143 11164
all 11165
all 11166
= 11144 7709
imp 11168 92
all 11169
imp 11170 92
+ 7709 0
= 11172 7709
imp 11173 92
all 11174
imp 11175 92
= 525 9057
imp 11177 92
all 11178
imp 11179 92
+ 9062 130
= 20 11181
imp 11182 92
all 11183
imp 11184 92
imp 11185 92
imp 11180 11186
imp 11187 92
imp 11188 10741
imp 7687 11189
imp 11176 11190
imp 11171 11191
all 11192
all 11193
all 11194
= 11172 504
imp 11196 92
all 11197
imp 11198 92
imp 9070 10775
imp 10752 11200
imp 11199 11201
all 11202
all 11203
all 11204
all 11205
spec 10817 1143 10847
spec 11206 1288 11207
spec 11195 0 11208
spec 11167 761 11209
spec 11139 504 11210
spec 11109 145 11211
mp 11068 11212 10902
spec 110 1288 3321
mp 11064 11213 11214
mp 10375 11215 3321
mp 11060 11216 3321
mp 10586 11217 3321
mp 10402 11045 11218
mp 10398 3321 11219
intro 11220
gen 11221
mp 10377 10394 11222
intro 11223
dne 11224
mp 10360 3321 11225
intro 11226
gen 11227
mp 5512 5542 11228
intro 11229
dne 11230
intro 11231
= 10 3367
imp 11233 92
all 11234
imp 11235 92
* 0 3367
+ 11237 8
= 504 11238
imp 11239 92
all 11240
imp 11241 92
imp 11242 92
imp 11236 11243
imp 11244 92
* 264 761
s 11246
= 187 11247
imp 11248 92
all 11249
imp 11250 92
* 0 11247
+ 11252 20
= 1143 11253
imp 11254 92
all 11255
imp 11256 92
imp 11257 92
imp 11251 11258
imp 11259 92
* 1696 761
s 11261
= 10 11262
imp 11263 92
all 11264
imp 11265 92
* 0 11262
+ 11267 8
= 1143 11268
imp 11269 92
all 11270
imp 11271 92
imp 11272 92
imp 11266 11273
imp 11274 92
imp 11275 3083
imp 11260 11276
imp 3072 11277
all 11278
all 11279
all 11280
= 252 5386
imp 11282 92
all 11283
imp 11284 92
+ 5391 1
= 145 11286
imp 11287 92
all 11288
imp 11289 92
imp 11290 92
imp 11285 11291
imp 11292 92
= 504 1684
imp 11294 92
all 11295
imp 11296 92
imp 11297 92
imp 1683 11298
imp 11299 92
= 187 2966
imp 11301 92
all 11302
imp 11303 92
+ 2971 20
= 504 11305
imp 11306 92
all 11307
imp 11308 92
imp 11309 92
imp 11304 11310
imp 11311 92
= 1288 1095
imp 11313 92
all 11314
imp 11315 92
imp 11316 92
imp 1093 11317
imp 11318 92
= 1288 1704
imp 11320 92
all 11321
imp 11322 92
imp 11323 92
imp 1702 11324
imp 11325 92
imp 11326 5186
imp 11319 11327
imp 5152 11328
all 11329
all 11330
all 11331
imp 11332 5274
imp 11312 11333
imp 11300 11334
imp 8299 11335
imp 5224 7869
all 11337
all 11338
all 11339
imp 11340 3013
imp 2979 11341
imp 1691 11342
imp 8303 11343
all 11344
imp 7901 7936
all 11346
all 11347
all 11348
imp 11349 3013
imp 2979 11350
imp 1691 11351
imp 8323 11352
all 11353
all 11354
imp 1831 10674
all 11356
all 11357
all 11358
imp 11359 3013
imp 2979 11360
imp 1691 11361
imp 1001 11362
all 11363
all 11364
all 11365
spec 3021 1143 3321
spec 11366 761 11367
spec 11355 0 11368
spec 11345 130 11369
spec 11336 20 11370
= 3060 1143
imp 11372 92
all 11373
imp 11374 92
imp 9655 256
imp 9900 11376
spec 3754 504 3755
spec 11377 761 11378
spec 3751 504 3756
spec 120 54 3321
mp 394 11380 11381
mp 5024 11382 3321
mp 9896 11379 11383
= 2753 3513
imp 11385 92
all 11386
imp 11387 92
= 5846 9
imp 11389 92
all 11390
imp 11391 92
imp 11392 9655
spec 250 504 3321
spec 11393 761 11394
subst 9828 1143 1403 3321 3321
mp 11388 11395 11396
mp 11375 11384 11397
mp 9900 11371 11398
mp 11293 11399 3321
mp 10321 11400 3321
mp 11281 11401 3321
subst 11245 0 54 11402 3321
mp 10356 11232 11403
mp 10344 3321 11404
intro 11405
gen 11406
mp 10323 10340 11407
intro 11408
dne 11409
mp 10308 3321 11410
intro 11411
gen 11412
mp 7584 10304 11413
intro 11414
dne 11415
intro 11416
mp 1762 3321 3321
intro 11418
intro 11419
mp 1865 3321 11420
intro 11421
dne 11422
mp 1762 11417 11423
intro 11424
mp 1650 3321 3321
intro 11426
intro 11427
mp 1865 3321 11428
intro 11429
dne 11430
mp 1650 11425 11431
intro 11432
mp 1866 3321 3321
intro 11434
intro 11435
mp 1868 3321 11436
intro 11437
dne 11438
mp 1866 11433 11439
intro 11440
mp 1868 3321 6114
intro 11442
dne 11443
mp 1691 11441 11444
intro 11445
mp 1869 11446 3321
mp 2807 3321 11447
intro 11448
gen 11449
mp 1871 3321 11450
intro 11451
dne 11452
mp 10091 3321 11453
intro 11454
gen 11455
mp 1874 3321 11456
intro 11457
dne 11458
intro 11459
intro 11460
intro 11461
intro 11462
intro 11463
gen 11464
gen 11465
gen 11466
gen 11467
mp 3119 10303 11468
intro 11469
= 2117 3515
imp 11471 92
all 11472
imp 11473 92
+ 3520 504
= 130 11475
imp 11476 92
all 11477
imp 11478 92
imp 11479 92
imp 11474 11480
imp 11481 92
= 130 2175
imp 11483 92
all 11484
imp 11485 92
imp 11486 92
imp 2173 11487
imp 11488 92
= 7488 761
imp 11490 92
all 11491
imp 11492 92
= 761 1095
imp 11494 92
all 11495
imp 11496 92
imp 11497 92
imp 1093 11498
imp 11499 92
= 761 1704
imp 11501 92
all 11502
imp 11503 92
imp 11504 92
imp 1702 11505
imp 11506 92
imp 11507 5186
imp 11500 11508
imp 2186 11509
all 11510
all 11511
all 11512
= 3028 145
imp 11514 92
all 11515
imp 11516 92
imp 11513 11517
imp 11493 11518
imp 11489 11519
imp 11482 11520
= 20 11475
imp 11522 92
all 11523
imp 11524 92
imp 11525 92
imp 11474 11526
imp 11527 92
= 5808 1143
imp 11529 92
all 11530
imp 11531 92
imp 3072 7869
all 11533
all 11534
all 11535
imp 11536 3064
imp 11532 11537
imp 11528 11538
imp 7845 11539
all 11540
= 5821 1288
imp 11542 92
all 11543
imp 11544 92
imp 5152 7936
all 11546
all 11547
all 11548
= 7488 130
imp 11550 92
all 11551
imp 11552 92
imp 11549 11553
imp 11545 11554
imp 5148 11555
imp 9287 11556
all 11557
all 11558
= 503 7772
imp 11560 92
all 11561
imp 11562 92
+ 7777 145
= 20 11564
imp 11565 92
all 11566
imp 11567 92
imp 11568 92
imp 11563 11569
imp 11570 92
= 9459 1321
imp 11572 92
all 11573
imp 11574 92
imp 5224 10674
all 11576
all 11577
all 11578
imp 11579 150
imp 11575 11580
imp 5220 11581
imp 11571 11582
all 11583
all 11584
all 11585
imp 7901 10704
all 11587
all 11588
all 11589
imp 11590 150
imp 10607 11591
imp 7897 11592
imp 1519 11593
all 11594
all 11595
all 11596
all 11597
imp 2186 10736
all 11599
all 11600
all 11601
imp 11602 150
imp 3032 11603
imp 2652 11604
imp 1519 11605
all 11606
all 11607
all 11608
all 11609
all 11610
spec 3058 1143 3321
spec 11611 145 11612
spec 11598 504 11613
spec 11586 130 11614
spec 11559 20 11615
spec 11541 8 11616
spec 11521 0 11617
mp 2182 11618 3321
mp 1650 11619 3321
mp 3064 11620 3321
= 503 3073
imp 11622 92
all 11623
imp 11624 92
= 525 5579
imp 11626 92
all 11627
imp 11628 92
+ 5584 130
= 761 11630
imp 11631 92
all 11632
imp 11633 92
imp 11634 92
imp 11629 11635
imp 11636 92
= 513 5176
imp 11638 92
all 11639
imp 11640 92
+ 20 264
= 0 11642
imp 11641 11643
imp 11641 92
imp 11645 364
imp 11646 92
imp 11644 11647
imp 11648 92
imp 5688 11649
imp 11637 11650
imp 11625 11651
= 2117 5176
imp 11653 92
all 11654
imp 11655 92
= 5738 7709
imp 11657 92
all 11658
imp 11659 92
imp 11660 5744
imp 11660 92
imp 11662 389
imp 11663 92
imp 11661 11664
imp 11665 92
imp 5737 11666
imp 5722 11667
imp 11656 11668
all 11669
imp 5784 7934
imp 5769 11671
imp 7901 11672
all 11673
all 11674
spec 11675 20 3321
spec 11670 8 11676
spec 11652 0 11677
= 5808 2716
imp 11679 92
all 11680
imp 11681 92
imp 5825 5612
imp 10863 11683
= 2117 20
imp 11685 92
all 11686
imp 11687 92
imp 126 10871
imp 11688 11689
all 11690
spec 143 186 3321
spec 11691 1143 11692
spec 11684 1321 11693
mp 1746 11694 3321
mp 11682 11695 3321
mp 3072 11678 11696
mp 1102 11697 3321
mp 1711 11698 3321
intro 11699
intro 11700
intro 11701
gen 11702
gen 11703
gen 11704
mp 10234 11621 11705
intro 11706
intro 11707
intro 11708
intro 11709
intro 11710
gen 11711
gen 11712
gen 11713
gen 11714
gen 11715
gen 11716
gen 11717
gen 11718
mp 3102 11470 11719
intro 11720
* 3513 20
s 11722
= 10 11723
imp 11724 92
all 11725
imp 11726 92
* 0 11723
+ 11728 8
= 130 11729
imp 11730 92
all 11731
imp 11732 92
imp 11733 92
imp 11727 11734
imp 11735 92
imp 11375 5622
imp 11736 11737
imp 9719 11738
imp 9651 6060
imp 970 11740
imp 11104 11741
all 11742
= 7488 186
imp 11744 92
all 11745
imp 11746 92
imp 11747 6060
imp 5332 11748
imp 2900 11749
all 11750
imp 11743 11751
all 11752
= 5 1143
imp 11754 92
all 11755
imp 11756 92
= 3060 1
imp 11758 92
all 11759
imp 11760 92
imp 11761 5622
imp 5362 11762
imp 11757 11763
all 11764
ind 11743
spec 6074 0 6075
= 2117 5349
imp 11768 92
all 11769
imp 11770 92
+ 5354 504
= 130 11772
imp 11773 92
all 11774
imp 11775 92
imp 11776 92
imp 11771 11777
imp 11778 92
= 2753 5386
imp 11780 92
all 11781
imp 11782 92
+ 5391 761
= 145 11784
imp 11785 92
all 11786
imp 11787 92
imp 11788 92
imp 11783 11789
imp 11790 92
imp 5411 6073
imp 11791 11792
spec 5443 145 5494
spec 11793 0 11794
* 9 130
s 11796
= 2753 11797
imp 11798 92
all 11799
imp 11800 92
* 0 11797
+ 11802 761
= 145 11803
imp 11804 92
all 11805
imp 11806 92
imp 11807 92
imp 11801 11808
imp 11809 92
subst 11810 504 1 3321 3321
mp 11779 11795 11811
mp 5362 11812 3321
mp 6467 11767 11813
intro 11814
imp 10402 7812
imp 9655 11816
spec 232 504 3321
spec 11817 1 11818
mp 11761 11819 3321
mp 9936 11820 9938
mp 9750 11815 11821
intro 11822
intro 11823
intro 11824
gen 11825
mp 11765 11766 11826
= 761 9
imp 11828 92
= 5808 20
imp 11830 92
all 11831
imp 11832 92
= 5808 8
imp 11834 92
all 11835
imp 11836 92
imp 126 11837
imp 11833 11838
= 5821 20
imp 11840 92
all 11841
imp 11842 92
imp 126 5825
imp 11843 11844
all 11845
spec 143 761 3321
spec 11846 0 11847
spec 11839 8 11848
= 146 2716
imp 11850 92
all 11851
imp 11852 92
= 5821 145
imp 11854 92
all 11855
imp 11856 92
imp 11857 11837
imp 5592 11858
imp 11853 11859
spec 11860 0 3321
spec 5614 1288 5627
mp 5604 11862 5629
mp 2186 11863 3321
mp 11133 11861 11864
mp 1223 11865 3321
= 5859 264
imp 11867 92
all 11868
imp 11869 92
spec 10898 20 10899
imp 5889 92
imp 5890 92
imp 11873 10410
imp 5825 11874
spec 228 1143 3321
spec 11875 186 11876
mp 5812 11877 3321
mp 11872 11878 3321
mp 11870 11871 11879
mp 9733 11866 11880
mp 9655 11849 11881
imp 3036 5641
imp 3038 122
imp 11884 92
imp 11883 11885
imp 11886 92
= 513 3073
imp 11888 92
all 11889
imp 11890 92
imp 11891 5694
imp 11891 92
imp 11893 389
imp 11894 92
imp 11892 11895
imp 11896 92
imp 11897 126
= 5738 5176
imp 11899 92
all 11900
imp 11901 92
imp 11902 5744
imp 11902 92
imp 11904 389
imp 11905 92
imp 11903 11906
imp 11907 92
imp 11908 126
all 11909
imp 7867 126
all 11911
all 11912
spec 3026 1321 3321
spec 11913 20 11914
spec 11910 0 11915
spec 11898 8 11916
= 503 2716
imp 11918 92
all 11919
imp 11920 92
imp 5688 11897
imp 5673 11922
imp 11921 11923
= 2117 3073
imp 11925 92
all 11926
imp 11927 92
imp 5737 11908
imp 5722 11929
imp 11928 11930
all 11931
imp 5784 7867
imp 5769 11933
imp 5224 11934
all 11935
all 11936
spec 11937 20 3321
spec 11932 0 11938
spec 11924 8 11939
mp 2186 11940 3321
mp 1223 11941 3321
mp 5657 11942 3321
mp 11887 11917 11943
mp 222 11882 11944
mp 9651 3321 11945
intro 11946
gen 11947
mp 5512 5542 11948
intro 11949
dne 11950
mp 6060 3321 11951
intro 11952
imp 7812 9655
spec 128 504 3321
spec 11954 0 11955
= 2753 1373
imp 11957 92
all 11958
imp 11959 92
+ 1378 761
= 145 11961
imp 11962 92
all 11963
imp 11964 92
imp 11965 92
imp 11960 11966
imp 11967 92
= 5846 1698
imp 11969 92
all 11970
imp 11971 92
+ 1703 1143
= 504 11973
imp 11974 92
all 11975
imp 11976 92
imp 11977 92
imp 11972 11978
imp 11979 92
imp 1711 7812
imp 11980 11981
= 187 5675
imp 11983 92
all 11984
imp 11985 92
+ 5680 20
= 761 11987
imp 11988 92
all 11989
imp 11990 92
imp 11991 92
imp 11986 11992
imp 11993 92
imp 5688 122
imp 11994 11995
all 11996
= 10 11247
imp 11998 92
all 11999
imp 12000 92
+ 11252 8
= 1143 12002
imp 12003 92
all 12004
imp 12005 92
imp 12006 92
imp 12001 12007
imp 12008 92
imp 12009 122
imp 11260 12010
all 12011
all 12012
= 1288 1216
imp 12014 92
all 12015
imp 12016 92
imp 12017 92
imp 1215 12018
imp 12019 92
imp 12020 122
imp 11319 12021
all 12022
all 12023
all 12024
spec 1229 130 3321
spec 12025 20 12026
spec 12013 9 12027
spec 11997 504 12028
spec 11982 0 12029
= 5846 1058
imp 12031 92
all 12032
imp 12033 92
* 0 1058
+ 12035 1143
= 504 12036
imp 12037 92
all 12038
imp 12039 92
imp 12040 92
imp 12034 12041
imp 12042 92
subst 12043 761 9 3321 3321
mp 11968 12030 12044
mp 5332 12045 3321
mp 6073 11956 12046
mp 6060 3321 12047
intro 12048
mp 11829 11953 12049
intro 12050
dne 12051
intro 12052
intro 12053
intro 12054
gen 12055
intro 12056
gen 12057
mp 11753 11827 12058
spec 11743 504 12059
spec 11739 20 12060
mp 9709 12061 9945
mp 2652 12062 3321
mp 3032 12063 3321
intro 12064
intro 12065
intro 12066
intro 12067
gen 12068
gen 12069
gen 12070
gen 12071
gen 12072
gen 12073
gen 12074
mp 3059 11721 12075
intro 12076
imp 546 139
spec 128 8 3321
spec 12078 0 12079
mp 1781 3321 3321
intro 12081
intro 12082
mp 1783 3321 12083
intro 12084
dne 12085
mp 1780 12086 3321
subst 389 0 8 12087 3768
mp 122 12080 12088
mp 126 3321 12089
intro 12090
mp 1779 3321 3321
intro 12092
intro 12093
mp 1783 3321 12094
intro 12095
dne 12096
mp 1778 12097 3321
subst 389 0 1716 12098 3768
= 1716 1716
= 28 11642
imp 12101 92
spec 12102 186 3321
refl 1716
law 12104
mp 12100 12103 12105
intro 12106
subst 139 1716 0 12099 12107
mp 126 3321 12108
intro 12109
mp 1780 12091 12110
intro 12111
dne 12112
intro 12113
gen 12114
gen 12115
gen 12116
gen 12117
mp 3027 12077 12118
intro 12119
= 58 504
imp 12121 92
all 12122
imp 12123 92
= 20 5985
imp 12124 12125
imp 12124 92
imp 12127 301
imp 12128 92
imp 12126 12129
s 2488
= 10 12131
imp 12132 92
all 12133
imp 12134 92
* 0 12131
+ 12136 8
= 130 12137
imp 12138 92
all 12139
imp 12140 92
imp 12141 92
imp 12135 12142
imp 12143 92
= 58 761
imp 12145 92
all 12146
imp 12147 92
= 0 5985
imp 12148 12149
imp 12148 92
imp 12151 209
imp 12152 92
imp 12150 12153
imp 12154 92
imp 12144 12155
imp 5385 12156
imp 731 12157
= 58 1143
imp 12159 92
all 12160
imp 12161 92
= 0 4056
imp 12162 12163
imp 12162 92
imp 12165 389
imp 12166 92
imp 12164 12167
imp 12168 92
imp 10321 12169
imp 5399 12170
imp 9896 12171
all 12172
spec 1846 1 3321
spec 12173 1 12174
spec 12158 20 12175
mp 1001 12176 3321
mp 1691 12177 3321
mp 2979 12178 3321
mp 12126 3321 3321
intro 12180
intro 12181
mp 12130 12179 12182
intro 12183
dne 12184
spec 100 145 3321
mp 12124 12185 12186
subst 4985 5985 54 5986 12187
intro 12188
intro 12189
intro 12190
intro 12191
gen 12192
gen 12193
gen 12194
gen 12195
gen 12196
mp 3022 12120 12197
intro 12198
+ 145 761
s 12200
+ 12201 0
= 12202 2169
imp 12203 92
all 12204
imp 12205 92
+ 2174 12200
= 20 12207
imp 12208 92
all 12209
imp 12210 92
imp 12211 92
imp 12206 12212
imp 12213 92
imp 12214 2191
imp 12215 92
imp 12216 92
imp 1691 12217
imp 12218 92
imp 12219 92
all 12220
imp 12221 92
imp 12222 92
all 12223
imp 12224 92
imp 3528 5104
imp 12226 92
imp 12227 92
imp 1691 12228
imp 12229 92
imp 12230 92
all 12231
imp 12232 92
imp 12233 92
all 12234
imp 12235 92
imp 5115 122
imp 12236 12237
imp 4499 5157
imp 12239 92
imp 12240 92
imp 1691 12241
imp 12242 92
imp 12243 92
all 12244
imp 12245 92
imp 12246 92
all 12247
imp 12248 92
imp 5168 122
imp 12249 12250
all 12251
imp 9571 122
imp 5204 12253
all 12254
all 12255
spec 1880 130 3321
spec 12256 130 12257
spec 12252 0 12258
spec 12238 656 12259
mp 3004 12260 3321
+ 504 1143
s 12262
+ 12263 0
= 12264 3151
imp 12265 92
all 12266
imp 12267 92
+ 3156 12262
= 20 12269
imp 12270 92
all 12271
imp 12272 92
imp 12273 92
imp 12268 12274
imp 12275 92
imp 3168 3044
all 12277
all 12278
all 12279
imp 12280 92
imp 12276 12281
imp 12282 92
imp 12283 92
imp 1691 12284
imp 12285 92
imp 12286 92
all 12287
imp 12288 92
imp 12289 92
all 12290
imp 12291 92
subst 3467 130 186 3321 3469
= 656 1716
imp 1778 12294
= 656 8
imp 1780 12296
imp 12297 92
imp 12295 12298
imp 12299 92
imp 3485 10107
imp 12301 92
imp 12302 92
imp 1691 12303
imp 12304 92
imp 12305 92
all 12306
imp 12307 92
imp 12308 92
all 12309
imp 12310 92
= 513 504
imp 12312 92
all 12313
imp 12314 92
imp 12315 11643
imp 12315 92
imp 12317 364
imp 12318 92
imp 12316 12319
imp 12320 92
= 525 5205
imp 12322 92
all 12323
imp 12324 92
imp 12325 3044
all 12326
all 12327
all 12328
imp 12329 92
imp 6515 12330
imp 12331 92
imp 12332 92
imp 1691 12333
imp 12334 92
imp 12335 92
all 12336
imp 12337 92
imp 12338 92
all 12339
imp 12340 92
imp 12321 12341
imp 12311 12342
imp 3528 10129
imp 12344 92
imp 12345 92
imp 1691 12346
imp 12347 92
imp 12348 92
all 12349
imp 12350 92
imp 12351 92
all 12352
imp 12353 92
= 5738 761
imp 12355 92
all 12356
imp 12357 92
imp 12358 5744
imp 12358 92
imp 12360 389
imp 12361 92
imp 12359 12362
imp 12363 92
* 4614 8
s 12365
= 525 12366
imp 12367 92
all 12368
imp 12369 92
* 0 12366
+ 12371 130
= 20 12372
imp 12373 92
all 12374
imp 12375 92
imp 12376 92
imp 12370 12377
imp 12378 92
= 525 7717
imp 12380 92
all 12381
imp 12382 92
imp 12383 3085
all 12384
all 12385
all 12386
imp 12387 92
imp 12379 12388
imp 12389 92
imp 12390 92
imp 1691 12391
imp 12392 92
imp 12393 92
all 12394
imp 12395 92
imp 12396 92
all 12397
imp 12398 92
imp 12364 12399
imp 12354 12400
all 12401
imp 1805 5188
all 12403
all 12404
all 12405
imp 12406 92
imp 1800 12407
imp 12408 92
imp 12409 92
imp 1691 12410
imp 12411 92
imp 12412 92
all 12413
imp 12414 92
imp 12415 92
all 12416
imp 12417 92
imp 2048 12418
imp 5204 12419
all 12420
all 12421
spec 1826 130 3321
spec 12422 20 12423
spec 12402 8 12424
spec 12343 656 12425
mp 1774 12426 3321
= 594 28
refl 656
law 12429
subst 12428 130 186 3321 12430
intro 12431
mp 12295 3321 12432
spec 95 130 3321
subst 1009 130 186 3321 12434
mp 1778 3321 12435
intro 12436
dne 12437
intro 12438
mp 12297 12433 12439
intro 12440
mp 12300 12427 12441
subst 12292 186 130 12293 12442
mp 12225 12261 12443
intro 12444
intro 12445
intro 12446
gen 12447
gen 12448
gen 12449
gen 12450
mp 3012 12199 12451
intro 12452
imp 2962 1565
all 12454
all 12455
imp 12456 2980
imp 12457 92
imp 12458 92
imp 1367 12459
imp 12460 92
imp 12461 92
all 12462
imp 12463 92
imp 12464 92
all 12465
imp 12466 92
s 4105
+ 12468 0
= 12469 2966
imp 12470 92
all 12471
imp 12472 92
+ 2971 4105
= 20 12474
imp 12475 92
all 12476
imp 12477 92
imp 12478 92
imp 12473 12479
imp 12480 92
imp 12481 92
imp 12456 12482
imp 12483 92
imp 12484 92
imp 1367 12485
imp 12486 92
imp 12487 92
all 12488
imp 12489 92
imp 12490 92
all 12491
imp 12492 92
imp 1592 12493
spec 1444 0 3321
spec 1443 1 12495
spec 12494 54 12496
spec 1480 0 3321
mp 1480 12497 12498
subst 12467 58 0 6208 12499
gen 12500
mp 2992 12453 12501
intro 12502
mp 897 3321 3321
intro 12504
intro 12505
mp 899 6141 12506
intro 12507
dne 12508
mp 895 12509 3321
= 72 67
subst 12511 8 54 6745 3782
subst 6925 58 0 6208 12512
subst 6467 62 0 12513 3321
subst 421 130 0 12514 3321
mp 421 12510 12515
intro 12516
intro 12517
intro 12518
intro 12519
intro 12520
gen 12521
gen 12522
gen 12523
gen 12524
mp 2958 12503 12525
intro 12526
imp 210 139
imp 448 12528
spec 592 8 3321
spec 12529 0 12530
* 8 2716
s 12532
+ 12533 0
= 12534 1373
imp 12535 92
all 12536
imp 12537 92
+ 1378 12532
= 145 12539
imp 12540 92
all 12541
imp 12542 92
imp 12543 92
imp 12538 12544
imp 12545 92
imp 970 12546
imp 3509 12547
all 12548
all 12549
imp 11528 92
imp 12550 12551
imp 12552 92
imp 12553 92
imp 1367 12554
imp 12555 92
imp 12556 92
all 12557
imp 12558 92
imp 12559 92
all 12560
imp 12561 92
imp 2900 12547
all 12563
all 12564
imp 12565 3707
imp 12566 92
imp 12567 92
imp 1367 12568
imp 12569 92
imp 12570 92
all 12571
imp 12572 92
imp 12573 92
all 12574
imp 12575 92
imp 12576 448
imp 12562 12577
imp 11517 12578
* 8 3073
s 12580
+ 12581 0
= 12582 1373
imp 12583 92
all 12584
imp 12585 92
+ 1378 12580
= 145 12587
imp 12588 92
all 12589
imp 12590 92
imp 12591 92
imp 12586 12592
imp 12593 92
imp 970 12594
imp 4481 12595
all 12596
all 12597
imp 12598 4500
imp 12599 92
imp 12600 92
imp 1367 12601
imp 12602 92
imp 12603 92
all 12604
imp 12605 92
imp 12606 92
all 12607
imp 12608 92
imp 3509 12595
all 12610
all 12611
imp 5099 92
imp 12612 12613
imp 12614 92
imp 12615 92
imp 1367 12616
imp 12617 92
imp 12618 92
all 12619
imp 12620 92
imp 12621 92
all 12622
imp 12623 92
imp 12624 471
imp 12609 12625
imp 3064 12626
all 12627
* 8 5176
s 12629
+ 12630 0
= 12631 1373
imp 12632 92
all 12633
imp 12634 92
+ 1378 12629
= 145 12636
imp 12637 92
all 12638
imp 12639 92
imp 12640 92
imp 12635 12641
imp 12642 92
imp 970 12643
imp 7276 12644
all 12645
all 12646
imp 12647 7292
imp 12648 92
imp 12649 92
imp 1367 12650
imp 12651 92
imp 12652 92
all 12653
imp 12654 92
imp 12655 92
all 12656
imp 12657 92
imp 1485 12644
all 12659
all 12660
imp 12661 1651
imp 12662 92
imp 12663 92
imp 1367 12664
imp 12665 92
imp 12666 92
all 12667
imp 12668 92
imp 12669 92
all 12670
imp 12671 92
imp 12672 471
imp 12658 12673
imp 11553 12674
all 12675
all 12676
* 8 7709
s 12678
+ 12679 0
= 12680 1373
imp 12681 92
all 12682
imp 12683 92
+ 1378 12678
= 145 12685
imp 12686 92
all 12687
imp 12688 92
imp 12689 92
imp 12684 12690
imp 12691 92
imp 970 12692
imp 2900 12693
all 12694
all 12695
imp 12696 2904
imp 12697 92
imp 12698 92
imp 1367 12699
imp 12700 92
imp 12701 92
all 12702
imp 12703 92
imp 12704 92
all 12705
imp 12706 92
imp 1485 12693
all 12708
all 12709
imp 12710 1651
imp 12711 92
imp 12712 92
imp 1367 12713
imp 12714 92
imp 12715 92
all 12716
imp 12717 92
imp 12718 92
all 12719
imp 12720 92
imp 12721 471
imp 12707 12722
imp 150 12723
all 12724
all 12725
all 12726
spec 2936 145 3321
spec 12727 130 12728
spec 12677 20 12729
spec 12628 8 12730
spec 12579 0 12731
mp 150 12732 3321
mp 2915 12733 3321
mp 2929 12734 3321
mp 471 12531 12735
imp 12576 256
imp 1281 12595
all 12738
all 12739
imp 12740 1391
imp 12741 92
imp 12742 92
imp 1367 12743
imp 12744 92
imp 12745 92
all 12746
imp 12747 92
imp 12748 92
all 12749
imp 12750 92
imp 12751 256
all 12752
spec 1678 145 3321
mp 731 12754 3321
spec 12753 20 12755
spec 12737 0 12756
mp 2929 12757 3321
mp 256 3749 12758
mp 3694 12759 3769
intro 12760
mp 210 12736 12761
intro 12762
intro 12763
intro 12764
intro 12765
gen 12766
gen 12767
gen 12768
gen 12769
gen 12770
mp 2946 12527 12771
intro 12772
imp 12751 92
all 12774
imp 1281 12644
all 12776
all 12777
imp 12778 1391
imp 12779 92
imp 12780 92
imp 1367 12781
imp 12782 92
imp 12783 92
all 12784
imp 12785 92
imp 12786 92
all 12787
imp 12788 92
imp 12789 92
all 12790
imp 12791 92
spec 2100 504 3321
spec 12792 0 12793
= 598 8
imp 12795 92
all 12796
imp 12797 92
imp 12612 12551
imp 12799 92
imp 12800 92
imp 1367 12801
imp 12802 92
imp 12803 92
all 12804
imp 12805 92
imp 12806 92
all 12807
imp 12808 92
* 761 130
s 12810
+ 12811 0
= 12812 3515
imp 12813 92
all 12814
imp 12815 92
+ 3520 12810
= 20 12817
imp 12818 92
all 12819
imp 12820 92
imp 12821 92
imp 12816 12822
imp 12823 92
imp 12824 92
imp 12612 12825
imp 12826 92
imp 12827 92
imp 1367 12828
imp 12829 92
imp 12830 92
all 12831
imp 12832 92
imp 12833 92
all 12834
imp 12835 92
imp 4481 12644
all 12837
all 12838
* 1143 145
s 12840
+ 12841 0
= 12842 4486
imp 12843 92
all 12844
imp 12845 92
+ 4491 12840
= 20 12847
imp 12848 92
all 12849
imp 12850 92
imp 12851 92
imp 12846 12852
imp 12853 92
imp 12854 92
imp 12839 12855
imp 12856 92
imp 12857 92
imp 1367 12858
imp 12859 92
imp 12860 92
all 12861
imp 12862 92
imp 12863 92
all 12864
imp 12865 92
imp 5148 92
imp 12839 12867
imp 12868 92
imp 12869 92
imp 1367 12870
imp 12871 92
imp 12872 92
all 12873
imp 12874 92
imp 12875 92
all 12876
imp 12877 92
= 475 0
imp 12878 12879
imp 12866 12880
imp 7276 12693
all 12882
all 12883
imp 12884 7292
imp 12885 92
imp 12886 92
imp 1367 12887
imp 12888 92
imp 12889 92
all 12890
imp 12891 92
imp 12892 92
all 12893
imp 12894 92
imp 5220 92
imp 12884 12896
imp 12897 92
imp 12898 92
imp 1367 12899
imp 12900 92
imp 12901 92
all 12902
imp 12903 92
imp 12904 92
all 12905
imp 12906 92
imp 12907 122
imp 12895 12908
all 12909
* 8 7664
s 12911
+ 12912 0
= 12913 1373
imp 12914 92
all 12915
imp 12916 92
+ 1378 12911
= 145 12918
imp 12919 92
all 12920
imp 12921 92
imp 12922 92
imp 12917 12923
imp 12924 92
imp 970 12925
imp 1485 12926
all 12927
all 12928
imp 12929 1520
imp 12930 92
imp 12931 92
imp 1367 12932
imp 12933 92
imp 12934 92
all 12935
imp 12936 92
imp 12937 92
all 12938
imp 12939 92
imp 12929 1651
imp 12941 92
imp 12942 92
imp 1367 12943
imp 12944 92
imp 12945 92
all 12946
imp 12947 92
imp 12948 92
all 12949
imp 12950 92
imp 12951 122
imp 12940 12952
all 12953
all 12954
spec 2697 761 3321
spec 12955 145 12956
spec 12910 346 12957
spec 12881 20 12958
imp 735 12644
all 12960
all 12961
= 12842 3151
imp 12963 92
all 12964
imp 12965 92
+ 3156 12840
= 20 12967
imp 12968 92
all 12969
imp 12970 92
imp 12971 92
imp 12966 12972
imp 12973 92
imp 12974 92
imp 12962 12975
imp 12976 92
imp 12977 92
imp 1367 12978
imp 12979 92
imp 12980 92
all 12981
imp 12982 92
imp 12983 92
all 12984
imp 12985 92
+ 3073 1143
= 187 12987
imp 12988 92
all 12989
imp 12990 92
imp 12991 12644
all 12992
all 12993
* 1143 130
s 12995
+ 12996 0
+ 1321 504
s 12998
* 12999 8
s 13000
= 12997 13001
imp 13002 92
all 13003
imp 13004 92
* 0 13001
+ 13006 12995
= 20 13007
imp 13008 92
all 13009
imp 13010 92
imp 13011 92
imp 13005 13012
imp 13013 92
imp 13014 92
imp 12994 13015
imp 13016 92
imp 13017 92
imp 1367 13018
imp 13019 92
imp 13020 92
all 13021
imp 13022 92
imp 13023 92
all 13024
imp 13025 92
imp 12672 13026
imp 1281 12693
all 13028
all 13029
imp 13030 1391
imp 13031 92
imp 13032 92
imp 1367 13033
imp 13034 92
imp 13035 92
all 13036
imp 13037 92
imp 13038 92
all 13039
imp 13040 92
+ 5176 761
= 187 13042
imp 13043 92
all 13044
imp 13045 92
imp 13046 12693
all 13047
all 13048
* 1288 130
s 13050
+ 13051 0
+ 2716 145
s 13053
* 13054 8
s 13055
= 13052 13056
imp 13057 92
all 13058
imp 13059 92
* 0 13056
+ 13061 13050
= 20 13062
imp 13063 92
all 13064
imp 13065 92
imp 13066 92
imp 13060 13067
imp 13068 92
imp 13069 92
imp 13049 13070
imp 13071 92
imp 13072 92
imp 1367 13073
imp 13074 92
imp 13075 92
all 13076
imp 13077 92
imp 13078 92
all 13079
imp 13080 92
imp 13041 13081
all 13082
imp 7845 92
imp 12598 13084
imp 13085 92
imp 13086 92
imp 1367 13087
imp 13088 92
imp 13089 92
all 13090
imp 13091 92
imp 13092 92
all 13093
imp 13094 92
imp 12647 12896
imp 13096 92
imp 13097 92
imp 1367 13098
imp 13099 92
imp 13100 92
all 13101
imp 13102 92
imp 13103 92
all 13104
imp 13105 92
imp 1281 12926
all 13107
all 13108
imp 13109 1391
imp 13110 92
imp 13111 92
imp 1367 13112
imp 13113 92
imp 13114 92
all 13115
imp 13116 92
imp 13117 92
all 13118
imp 13119 92
+ 7709 761
= 187 13121
imp 13122 92
all 13123
imp 13124 92
imp 13125 12926
all 13126
all 13127
+ 3073 145
s 13129
* 13130 8
s 13131
= 2860 13132
imp 13133 92
all 13134
imp 13135 92
* 0 13132
+ 13137 2858
= 20 13138
imp 13139 92
all 13140
imp 13141 92
imp 13142 92
imp 13136 13143
imp 13144 92
imp 13145 92
imp 13128 13146
imp 13147 92
imp 13148 92
imp 1367 13149
imp 13150 92
imp 13151 92
all 13152
imp 13153 92
imp 13154 92
all 13155
imp 13156 92
imp 13120 13157
all 13158
all 13159
imp 13106 13160
* 8 9047
s 13162
+ 13163 0
= 13164 1373
imp 13165 92
all 13166
imp 13167 92
+ 1378 13162
= 145 13169
imp 13170 92
all 13171
imp 13172 92
imp 13173 92
imp 13168 13174
imp 13175 92
imp 970 13176
imp 1281 13177
all 13178
all 13179
imp 13180 1391
imp 13181 92
imp 13182 92
imp 1367 13183
imp 13184 92
imp 13185 92
all 13186
imp 13187 92
imp 13188 92
all 13189
imp 13190 92
imp 2854 13177
all 13192
all 13193
imp 13194 2878
imp 13195 92
imp 13196 92
imp 1367 13197
imp 13198 92
imp 13199 92
all 13200
imp 13201 92
imp 13202 92
all 13203
imp 13204 92
imp 13191 13205
all 13206
all 13207
imp 13041 13208
all 13209
spec 2895 761 3321
spec 13210 504 13211
spec 13161 130 13212
mp 13095 13213 3321
spec 13083 8 13214
spec 13027 0 13215
mp 12751 13216 3321
subst 12986 1108 145 3321 13217
mp 12836 12959 13218
mp 12809 13219 3321
= 346 346
= 477 475
imp 13222 92
spec 13223 0 3321
refl 346
law 13225
mp 13221 13224 13226
intro 13227
subst 12798 346 20 13220 13228
mp 2285 3321 13229
intro 13230
gen 13231
mp 12775 12794 13232
intro 13233
dne 13234
mp 440 3321 13235
intro 13236
gen 13237
mp 149 3321 13238
intro 13239
dne 13240
intro 13241
intro 13242
intro 13243
gen 13244
gen 13245
gen 13246
gen 13247
gen 13248
mp 2937 12773 13249
intro 13250
imp 1407 2836
all 13252
all 13253
imp 13254 1608
imp 13255 92
imp 13256 92
imp 1367 13257
imp 13258 92
imp 13259 92
all 13260
imp 13261 92
imp 13262 92
all 13263
imp 13264 92
+ 1288 1403
= 187 13266
imp 13267 92
all 13268
imp 13269 92
imp 13270 2836
all 13271
all 13272
+ 761 502
s 13274
* 13275 8
s 13276
= 2860 13277
imp 13278 92
all 13279
imp 13280 92
* 0 13277
+ 13282 2858
= 20 13283
imp 13284 92
all 13285
imp 13286 92
imp 13287 92
imp 13281 13288
imp 13289 92
imp 13290 92
imp 13273 13291
imp 13292 92
imp 13293 92
imp 1367 13294
imp 13295 92
imp 13296 92
all 13297
imp 13298 92
imp 13299 92
all 13300
imp 13301 92
imp 13265 13302
all 13303
imp 2891 13304
all 13305
imp 1449 1635
all 13307
all 13308
imp 13309 1581
imp 13310 92
imp 13311 92
imp 1367 13312
imp 13313 92
imp 13314 92
all 13315
imp 13316 92
imp 13317 92
all 13318
imp 13319 92
= 187 10465
imp 13321 92
all 13322
imp 13323 92
imp 13324 1635
all 13325
all 13326
+ 3255 0
* 8625 8
s 13329
= 13328 13330
imp 13331 92
all 13332
imp 13333 92
* 0 13330
+ 13335 530
= 20 13336
imp 13337 92
all 13338
imp 13339 92
imp 13340 92
imp 13334 13341
imp 13342 92
imp 13343 92
imp 13327 13344
imp 13345 92
imp 13346 92
imp 1367 13347
imp 13348 92
imp 13349 92
all 13350
imp 13351 92
imp 13352 92
all 13353
imp 13354 92
imp 13320 13355
all 13356
ind 2891
= 187 10467
imp 13359 92
all 13360
imp 13361 92
imp 13362 2836
all 13363
all 13364
* 8627 8
s 13366
= 525 13367
imp 13368 92
all 13369
imp 13370 92
* 0 13367
+ 13372 130
= 20 13373
imp 13374 92
all 13375
imp 13376 92
imp 13377 92
imp 13371 13378
imp 13379 92
imp 13380 92
imp 13365 13381
imp 13382 92
imp 13383 92
imp 1367 13384
imp 13385 92
imp 13386 92
all 13387
imp 13388 92
imp 13389 92
all 13390
imp 13391 92
= 73 20
imp 1449 2836
all 13394
all 13395
imp 13396 1581
imp 13397 92
imp 13398 92
imp 1367 13399
imp 13400 92
imp 13401 92
all 13402
imp 13403 92
imp 13404 92
all 13405
imp 13406 92
imp 13407 412
spec 1594 130 3321
spec 13408 0 13409
mp 13320 13410 3321
subst 389 0 54 13411 3768
spec 56 8 3321
subst 13393 54 0 13412 13413
subst 3780 62 8 13414 3782
imp 735 2836
all 13416
all 13417
imp 13418 6732
imp 13419 92
imp 13420 92
imp 1367 13421
imp 13422 92
imp 13423 92
all 13424
imp 13425 92
imp 13426 92
all 13427
imp 13428 92
= 0 4843
refl 4065
law 13431
subst 13430 4065 20 4847 13432
subst 13429 20 4065 13433 3321
subst 13392 8 62 13415 13434
intro 13435
gen 13436
mp 13357 13358 13437
imp 1485 12547
all 13439
all 13440
imp 13441 1651
imp 13442 92
imp 13443 92
imp 1367 13444
imp 13445 92
imp 13446 92
all 13447
imp 13448 92
imp 13449 92
all 13450
imp 13451 92
= 8 8823
imp 13453 92
imp 13452 13454
imp 13455 92
imp 13456 92
all 13457
imp 6427 12547
all 13459
all 13460
imp 13461 6455
imp 13462 92
imp 13463 92
imp 1367 13464
imp 13465 92
imp 13466 92
all 13467
imp 13468 92
imp 13469 92
all 13470
imp 13471 92
imp 2900 12595
all 13473
all 13474
imp 13475 3707
imp 13476 92
imp 13477 92
imp 1367 13478
imp 13479 92
imp 13480 92
all 13481
imp 13482 92
imp 13483 92
all 13484
imp 13485 92
= 8 7542
imp 13487 92
imp 13486 13488
imp 13489 92
imp 13490 92
all 13491
imp 13492 92
imp 13472 13493
imp 1407 12595
all 13495
all 13496
imp 13497 1608
imp 13498 92
imp 13499 92
imp 1367 13500
imp 13501 92
imp 13502 92
all 13503
imp 13504 92
imp 13505 92
all 13506
imp 13507 92
= 8 8538
imp 13509 92
imp 12672 13510
imp 13511 92
imp 13512 92
all 13513
imp 13514 92
imp 13508 13515
all 13516
spec 1673 145 3321
spec 13517 8 13518
spec 13494 0 13519
mp 13265 13520 3321
+ 1321 3513
= 187 13522
imp 13523 92
all 13524
imp 13525 92
imp 13526 12547
all 13527
all 13528
s 7799
+ 13530 0
+ 1143 505
s 13532
* 13533 8
s 13534
= 13531 13535
imp 13536 92
all 13537
imp 13538 92
* 0 13535
+ 13540 7799
= 20 13541
imp 13542 92
all 13543
imp 13544 92
imp 13545 92
imp 13539 13546
imp 13547 92
imp 13548 92
imp 13529 13549
imp 13550 92
imp 13551 92
imp 1367 13552
imp 13553 92
imp 13554 92
all 13555
imp 13556 92
imp 13557 92
all 13558
imp 13559 92
+ 2716 1801
= 187 13561
imp 13562 92
all 13563
imp 13564 92
imp 13565 12595
all 13566
all 13567
s 13266
* 13569 8
s 13570
= 525 13571
imp 13572 92
all 13573
imp 13574 92
* 0 13571
+ 13576 130
= 20 13577
imp 13578 92
all 13579
imp 13580 92
imp 13581 92
imp 13575 13582
imp 13583 92
imp 13584 92
imp 13568 13585
imp 13586 92
imp 13587 92
imp 1367 13588
imp 13589 92
imp 13590 92
all 13591
imp 13592 92
imp 13593 92
all 13594
imp 13595 92
* 346 504
* 475 761
= 13598 0
* 130 8823
* 145 1550
= 13601 477
refl 8
law 13603
subst 364 8 8823 3321 13604
refl 13600
law 13606
subst 13602 8823 8 13605 13607
* 0 1411
= 0 13601
= 13601 0
* 1663 504
* 8 145
* 13613 0
* 8 477
= 13614 13615
spec 89 0 3321
spec 88 130 13617
spec 13616 504 13618
= 13598 7542
spec 6968 0 6969
refl 13597
law 13622
subst 13620 346 1663 13621 13623
= 0 13598
* 475 0
* 145 62
= 13626 13627
* 595 0
* 504 62
= 13629 13630
all 13631
spec 89 130 3321
spec 13632 0 13633
spec 13628 504 13634
subst 13625 13597 13600 13635 13623
subst 13611 13597 13612 13624 13636
subst 13611 13612 13609 13619 13637
subst 13610 13600 13609 13638 13607
subst 13599 13612 13609 13619 13624
subst 13599 13609 13600 13639 13640
subst 13599 13600 166 13608 13641
imp 735 12595
all 13643
all 13644
* 12840 1321
s 13646
+ 13647 0
= 13648 3151
imp 13649 92
all 13650
imp 13651 92
+ 3156 13646
= 20 13653
imp 13654 92
all 13655
imp 13656 92
imp 13657 92
imp 13652 13658
imp 13659 92
imp 13660 92
imp 13645 13661
imp 13662 92
imp 13663 92
imp 1367 13664
imp 13665 92
imp 13666 92
all 13667
imp 13668 92
imp 13669 92
all 13670
imp 13671 92
s 151
+ 145 186
= 2524 0
+ 54 594
+ 504 264
= 0 13677
= 13677 0
+ 145 3970
+ 504 4871
= 13681 0
+ 54 151
+ 54 2523
= 13684 252
= 3028 7482
spec 18 145 3321
spec 13686 20 13687
refl 13683
law 13689
subst 13685 151 594 13688 13690
+ 504 252
+ 54 3028
= 13692 13693
all 7486
spec 37 145 3321
spec 13695 54 13696
spec 13694 20 13697
subst 13682 13683 13676 13691 13698
= 13677 3028
refl 13674
law 13701
subst 13700 186 3970 4857 13702
subst 13679 13680 13676 13699 13703
subst 13678 13674 13676 13704 13702
+ 594 54
+ 130 504
+ 13707 54
= 13708 0
+ 54 145
+ 20 13710
+ 130 252
+ 54 131
= 13712 13713
spec 4286 54 4287
spec 13714 145 13715
+ 145 54
+ 20 13717
+ 130 8619
= 13719 131
spec 13686 54 13687
refl 13718
law 13722
subst 13720 13717 13710 13721 13723
+ 13707 0
+ 130 3028
= 13725 13726
+ 4190 0
= 13728 4283
all 13729
spec 26 20 3321
spec 13730 145 13731
spec 13727 54 13732
subst 13709 13718 13711 13724 13733
subst 13709 13711 13676 13716 13734
s 594
= 0 13708
+ 594 1
s 13738
+ 13707 1
s 13740
= 13741 211
add0 594
law 13743
refl 13739
law 13745
subst 13742 13738 594 13744 13746
addS 594 1
law 13748
subst 13709 13739 13736 13747 13749
refl 13706
law 13751
subst 13737 13706 13736 13750 13752
= 2524 211
refl 13673
law 13755
subst 13754 151 594 13688 13756
subst 13675 13736 13706 13753 13757
subst 13675 13706 13676 13735 13758
subst 13675 13676 13674 13705 13759
+ 1321 1143
= 187 13761
imp 13762 92
all 13763
imp 13764 92
imp 13765 12547
all 13766
all 13767
+ 1143 504
s 13769
* 13770 8
s 13771
= 12812 13772
imp 13773 92
all 13774
imp 13775 92
* 0 13772
+ 13777 12810
= 20 13778
imp 13779 92
all 13780
imp 13781 92
imp 13782 92
imp 13776 13783
imp 13784 92
imp 13785 92
imp 13768 13786
imp 13787 92
imp 13788 92
imp 1367 13789
imp 13790 92
imp 13791 92
all 13792
imp 13793 92
imp 13794 92
all 13795
imp 13796 92
+ 2716 1288
= 187 13798
imp 13799 92
all 13800
imp 13801 92
imp 13802 12595
all 13803
all 13804
s 2540
* 13806 8
s 13807
= 525 13808
imp 13809 92
all 13810
imp 13811 92
* 0 13808
+ 13813 130
= 20 13814
imp 13815 92
all 13816
imp 13817 92
imp 13818 92
imp 13812 13819
imp 13820 92
imp 13821 92
imp 13805 13822
imp 13823 92
imp 13824 92
imp 1367 13825
imp 13826 92
imp 13827 92
all 13828
imp 13829 92
imp 13830 92
all 13831
imp 13832 92
s 13798
= 187 13834
imp 13835 92
all 13836
imp 13837 92
imp 13838 12595
all 13839
all 13840
* 130 1321
s 13842
+ 13843 0
s 13806
* 13845 8
s 13846
= 13844 13847
imp 13848 92
all 13849
imp 13850 92
* 0 13847
+ 13852 13842
= 20 13853
imp 13854 92
all 13855
imp 13856 92
imp 13857 92
imp 13851 13858
imp 13859 92
imp 13860 92
imp 13841 13861
imp 13862 92
imp 13863 92
imp 1367 13864
imp 13865 92
imp 13866 92
all 13867
imp 13868 92
imp 13869 92
all 13870
imp 13871 92
imp 13833 13872
imp 1407 12644
all 13874
all 13875
* 130 2716
s 13877
+ 13878 0
= 13879 1416
imp 13880 92
all 13881
imp 13882 92
+ 1421 13877
= 20 13884
imp 13885 92
all 13886
imp 13887 92
imp 13888 92
imp 13883 13889
imp 13890 92
imp 13891 92
imp 13876 13892
imp 13893 92
imp 13894 92
imp 1367 13895
imp 13896 92
imp 13897 92
all 13898
imp 13899 92
imp 13900 92
all 13901
imp 13902 92
imp 12789 13903
all 13904
spec 1444 504 3321
spec 13905 151 13906
spec 13873 346 13907
= 12997 13808
imp 13909 92
all 13910
imp 13911 92
+ 13813 12995
= 20 13913
imp 13914 92
all 13915
imp 13916 92
imp 13917 92
imp 13912 13918
imp 13919 92
imp 13920 92
imp 13805 13921
imp 13922 92
imp 13923 92
imp 1367 13924
imp 13925 92
imp 13926 92
all 13927
imp 13928 92
imp 13929 92
all 13930
imp 13931 92
imp 13486 13932
spec 13933 0 3321
mp 13452 13934 3321
mp 13797 13908 13935
subst 13672 13673 13674 13760 13936
subst 13596 13597 166 13642 13937
intro 13938
mp 13453 3321 3321
intro 13940
intro 13941
mp 13455 3321 13942
intro 13943
dne 13944
mp 13453 13939 13945
intro 13946
mp 13452 3321 3321
intro 13948
intro 13949
mp 13455 3321 13950
intro 13951
dne 13952
mp 13452 13947 13953
intro 13954
mp 13456 13955 3321
mp 13560 3321 13956
intro 13957
gen 13958
mp 13458 13521 13959
intro 13960
dne 13961
intro 13962
gen 13963
intro 13964
gen 13965
mp 13306 13438 13966
intro 13967
gen 13968
gen 13969
gen 13970
mp 2896 13251 13971
intro 13972
* 502 20
+ 13974 0
= 13975 166
imp 13976 92
all 13977
imp 13978 92
= 2809 13974
imp 13980 92
all 13981
imp 13982 92
* 505 130
= 2860 13984
imp 13985 92
all 13986
imp 13987 92
+ 13984 0
= 13989 8
imp 13990 92
all 13991
imp 13992 92
= 2860 8
imp 13994 92
all 13995
imp 13996 92
imp 13993 13997
imp 13988 13998
= 13531 20
imp 14000 92
all 14001
imp 14002 92
= 13531 8
imp 14004 92
all 14005
imp 14006 92
imp 126 14007
imp 14003 14008
all 14009
s 166
spec 143 14011 3321
spec 14010 3150 14012
spec 13999 73 14013
+ 164 54
+ 14015 0
= 14016 13974
imp 14017 92
all 14018
imp 14019 92
= 2809 14015
imp 14021 92
all 14022
imp 14023 92
+ 2858 54
= 2860 14025
imp 14026 92
all 14027
imp 14028 92
+ 14025 0
= 14030 8
imp 14031 92
all 14032
imp 14033 92
imp 14034 13997
imp 14029 14035
+ 166 54
spec 14010 14037 14012
spec 14036 3150 14038
= 14011 14037
= 2808 0
imp 14041 13997
spec 128 14011 3321
spec 14042 14037 14043
* 8 130
+ 54 14045
= 0 14015
= 14015 0
+ 14045 54
+ 2383 0
+ 0 2383
= 14050 14051
spec 18 14045 3321
spec 14052 54 14053
= 14015 6182
spec 6968 8 6969
refl 14037
law 14057
subst 14055 166 14045 14056 14058
subst 14048 14049 14046 14054 14059
subst 14047 14037 14046 14060 14058
s 14045
+ 2383 54
= 0 14063
= 14063 0
+ 14045 1
s 14066
+ 2383 1
s 14068
= 14069 211
add0 14045
law 14071
refl 14067
law 14073
subst 14070 14066 14045 14072 14074
addS 14045 1
law 14076
subst 14065 14067 14062 14075 14077
refl 14049
law 14079
subst 14064 14049 14062 14078 14080
= 2808 211
refl 14011
law 14083
subst 14082 166 14045 14056 14084
subst 14041 14062 14049 14081 14085
subst 14041 14049 14046 14054 14086
subst 14041 14046 14037 14061 14087
mp 14040 14044 14088
mp 14024 14039 14089
+ 164 20
+ 14091 0
= 14092 13974
imp 14093 92
all 14094
imp 14095 92
= 14016 14091
imp 14097 92
all 14098
imp 14099 92
+ 2858 130
= 14030 14101
imp 14102 92
all 14103
imp 14104 92
+ 14101 0
= 14106 8
imp 14107 92
all 14108
imp 14109 92
imp 14110 14034
imp 14105 14111
+ 7799 54
+ 14113 0
= 14114 20
imp 14115 92
all 14116
imp 14117 92
= 14114 8
imp 14119 92
all 14120
imp 14121 92
imp 126 14122
imp 14118 14123
all 14124
+ 166 8
spec 143 14037 3321
spec 14125 14126 14127
spec 14112 3150 14128
= 165 164
imp 14130 92
all 14131
imp 14132 92
= 9670 2858
imp 14134 92
all 14135
imp 14136 92
+ 2858 8
= 14030 14138
imp 14139 92
all 14140
imp 14141 92
imp 256 14142
imp 14137 14143
= 9683 7799
imp 14145 92
all 14146
imp 14147 92
+ 7799 20
+ 14149 0
+ 7799 8
= 14150 14151
imp 14152 92
all 14153
imp 14154 92
imp 126 14155
imp 14148 14156
all 14157
* 1143 504
+ 14159 0
= 14160 130
imp 14161 92
all 14162
imp 14163 92
+ 14159 20
+ 14165 0
= 14166 153
imp 14167 92
all 14168
imp 14169 92
imp 126 14170
imp 14164 14171
all 14172
all 14173
spec 162 166 3321
spec 14174 166 14175
spec 14158 54 14176
spec 14144 8 14177
spec 110 166 3321
mp 14133 14178 14179
mp 334 14180 3321
mp 14100 14129 14181
= 14126 3150
= 14091 0
imp 14184 14110
spec 128 14126 3321
spec 14185 3150 14186
+ 8 14045
= 0 13974
= 13974 0
* 4871 8
* 13710 20
= 14192 0
+ 1353 166
+ 4205 164
= 14195 0
+ 8 166
+ 20 164
= 14198 28
refl 14197
law 14200
subst 14199 166 14045 14056 14201
+ 0 164
= 14195 14203
spec 59 8 3321
refl 14194
law 14206
subst 14204 1353 8 14205 14207
subst 14196 14197 14188 14202 14208
* 13710 0
+ 58 477
= 14210 14211
spec 4014 130 4015
spec 14212 8 14213
subst 14193 14194 14188 14209 14214
= 13974 4199
= 502 0
= 146 4987
spec 18 130 3321
spec 14218 54 14219
= 0 13717
= 13717 0
+ 145 1
s 14223
= 14224 211
add0 130
law 14226
refl 4844
law 14228
subst 14225 4843 130 14227 14229
addS 130 1
law 14231
subst 14222 4844 264 14230 14232
refl 4840
law 14234
subst 14221 4840 264 14233 14235
subst 14217 4840 4871 14220 14236
refl 3150
law 14238
subst 14216 264 4871 14237 14239
subst 14190 14191 14188 14215 14240
subst 14189 3150 14188 14241 14239
+ 14045 8
spec 14052 8 14053
= 14091 45
refl 14126
law 14246
subst 14245 166 14045 14056 14247
subst 14184 14243 14188 14244 14248
subst 14184 14188 3150 14242 14249
mp 14183 14187 14250
mp 14096 14182 14251
mp 14020 14090 14252
mp 13983 14014 14253
= 13989 475
imp 14255 92
all 14256
imp 14257 92
imp 139 14258
imp 10308 14259
* 1403 20
+ 14261 0
= 14262 595
imp 14263 92
all 14264
imp 14265 92
imp 126 14266
imp 10344 14267
all 14268
= 5846 130
imp 14270 92
all 14271
imp 14272 92
+ 11722 0
= 14274 166
imp 14275 92
all 14276
imp 14277 92
imp 126 14278
imp 14273 14279
all 14280
all 14281
spec 175 264 3321
spec 14282 20 14283
spec 14269 8 14284
spec 14260 0 14285
mp 2807 14286 3321
mp 126 14287 3321
mp 13979 14254 14288
intro 14289
intro 14290
intro 14291
gen 14292
gen 14293
gen 14294
gen 14295
mp 2820 13973 14296
intro 14297
= 503 1787
imp 14299 92
all 14300
imp 14301 92
+ 1792 145
= 20 14303
imp 14304 92
all 14305
imp 14306 92
imp 14307 92
imp 14302 14308
imp 14309 92
imp 14310 92
imp 6430 14311
imp 14312 92
imp 14313 92
imp 1367 14314
imp 14315 92
imp 14316 92
all 14317
imp 14318 92
imp 14319 92
all 14320
imp 14321 92
imp 14322 2795
all 14323
all 14324
imp 2798 14325
all 14326
= 2117 4515
imp 14328 92
all 14329
imp 14330 92
+ 4520 504
= 20 14332
imp 14333 92
all 14334
imp 14335 92
imp 14336 92
imp 14331 14337
imp 14338 92
imp 14339 4593
imp 14340 92
imp 14341 92
imp 1691 14342
imp 14343 92
imp 14344 92
all 14345
imp 14346 92
imp 14347 92
all 14348
imp 14349 92
imp 14350 92
imp 7305 14351
imp 14352 92
imp 4561 14353
imp 6705 14354
all 14355
all 14356
ind 2798
= 656 0
= 4169 0
* 6647 20
* 6647 130
* 399 130
= 14362 14363
mp 6705 6719 3321
subst 364 8 54 14365 13604
refl 14361
law 14367
subst 14364 54 8 14366 14368
= 0 14362
= 14362 0
= 14362 1663
subst 14372 6647 3985 6676 14368
subst 14371 4202 4167 4224 14373
subst 14370 14361 4167 14374 14368
subst 4201 4167 14361 14375 4229
subst 4201 14361 7304 14369 14376
subst 10019 2488 4167 4229 4227
subst 14360 2488 7304 14377 14378
= 656 2750
spec 12238 20 12259
= 503 3151
imp 14382 92
all 14383
imp 14384 92
+ 3156 145
= 20 14386
imp 14387 92
all 14388
imp 14389 92
imp 14390 92
imp 14385 14391
imp 14392 92
imp 14393 3173
imp 14394 92
imp 14395 92
imp 1691 14396
imp 14397 92
imp 14398 92
all 14399
imp 14400 92
imp 14401 92
all 14402
imp 14403 92
= 2383 0
= 2383 6967
refl 14045
law 14407
subst 14406 8 54 14365 14408
subst 14405 4207 130 6998 14409
subst 14404 14045 130 14410 3321
mp 3004 14381 14411
mp 5076 14412 3321
refl 45
law 14414
subst 14380 0 20 14413 14415
subst 14359 4167 7304 14379 14416
mp 7305 3321 14417
= 2753 3151
imp 14419 92
all 14420
imp 14421 92
+ 3156 761
= 20 14423
imp 14424 92
all 14425
imp 14426 92
imp 14427 92
imp 14422 14428
imp 14429 92
imp 3168 1896
all 14431
all 14432
all 14433
imp 14434 92
imp 14430 14435
imp 14436 92
imp 14437 92
imp 1691 14438
imp 14439 92
imp 14440 92
all 14441
imp 14442 92
imp 14443 92
all 14444
imp 14445 92
= 0 2383
subst 14447 14045 130 14410 14408
= 504 891
imp 14449 92
all 14450
imp 14451 92
imp 3036 1886
imp 14453 92
imp 14454 1717
imp 14454 92
imp 14456 389
imp 14457 92
imp 14455 14458
imp 14459 92
imp 1711 14460
imp 1102 14461
imp 3072 14462
all 14463
all 14464
all 14465
imp 14466 92
imp 5099 14467
imp 14468 92
imp 14469 92
imp 1691 14470
imp 14471 92
imp 14472 92
all 14473
imp 14474 92
imp 14475 92
all 14476
imp 14477 92
imp 5115 14478
imp 14452 14479
spec 2095 130 3321
spec 14480 20 14481
mp 2020 14482 3321
mp 5076 14483 3321
subst 14446 130 14045 14448 14484
mp 14350 14418 14485
intro 14486
intro 14487
intro 14488
gen 14489
gen 14490
mp 14357 14358 14491
imp 3718 92
all 14493
spec 6301 20 6302
* 2488 145
= 4986 14496
* 504 1288
s 14498
* 14499 8
s 14500
= 5846 14501
imp 14502 92
all 14503
imp 14504 92
* 0 14501
+ 14506 1143
= 20 14507
imp 14508 92
all 14509
imp 14510 92
imp 14511 92
imp 14505 14512
imp 14513 92
* 1288 3073
= 525 14515
imp 14516 92
all 14517
imp 14518 92
= 269 14515
imp 14520 92
all 14521
imp 14522 92
imp 14523 1886
imp 14524 92
imp 14525 1717
imp 14525 92
imp 14527 389
imp 14528 92
imp 14526 14529
imp 14530 92
imp 1711 14531
imp 1102 14532
imp 14519 14533
all 14534
all 14535
all 14536
imp 14537 92
imp 14514 14538
imp 14539 92
imp 14540 92
imp 1691 14541
imp 14542 92
imp 14543 92
all 14544
imp 14545 92
imp 14546 92
all 14547
imp 14548 92
imp 14549 92
imp 14497 14550
imp 14551 92
imp 7384 92
all 14553
* 1288 7709
= 269 14555
imp 14556 92
all 14557
imp 14558 92
imp 14559 1717
imp 14559 92
imp 14561 389
imp 14562 92
imp 14560 14563
imp 14564 92
imp 1711 14565
imp 1102 14566
imp 1831 14567
all 14568
all 14569
all 14570
imp 14571 92
imp 1277 14572
imp 14573 92
imp 14574 92
imp 1691 14575
imp 14576 92
imp 14577 92
all 14578
imp 14579 92
imp 14580 92
all 14581
imp 14582 92
imp 14583 92
all 14584
imp 14585 92
spec 1863 8823 3321
spec 14586 8823 14587
+ 20 504
* 3147 504
= 14589 14590
* 761 1321
s 14592
* 14593 8
s 14594
= 5859 14595
imp 14596 92
all 14597
imp 14598 92
* 0 14595
+ 14600 1288
= 20 14601
imp 14602 92
all 14603
imp 14604 92
imp 14605 92
imp 14599 14606
imp 14607 92
* 1321 5176
= 525 14609
imp 14610 92
all 14611
imp 14612 92
= 269 14609
imp 14614 92
all 14615
imp 14616 92
imp 14617 1886
imp 14618 92
imp 14619 1717
imp 14619 92
imp 14621 389
imp 14622 92
imp 14620 14623
imp 14624 92
imp 1711 14625
imp 1102 14626
imp 14613 14627
all 14628
all 14629
all 14630
imp 14631 92
imp 14608 14632
imp 14633 92
imp 14634 92
imp 1691 14635
imp 14636 92
imp 14637 92
all 14638
imp 14639 92
imp 14640 92
all 14641
imp 14642 92
imp 14643 92
imp 14591 14644
imp 14645 92
* 876 504
= 7482 14647
= 5859 7338
imp 14649 92
all 14650
imp 14651 92
+ 7343 1288
= 20 14653
imp 14654 92
all 14655
imp 14656 92
imp 14657 92
imp 14652 14658
imp 14659 92
imp 14660 7411
imp 14661 92
imp 14662 92
imp 1691 14663
imp 14664 92
imp 14665 92
all 14666
imp 14667 92
imp 14668 92
all 14669
imp 14670 92
imp 14671 92
imp 14648 14672
imp 14673 92
= 8529 0
+ 399 504
+ 14676 504
+ 876 761
+ 14678 761
= 14679 0
* 387 7482
* 387 5241
= 14682 0
* 387 14647
* 2488 761
* 387 14685
= 14686 0
* 387 1486
* 14688 504
* 20 387
* 387 14690
* 14691 761
* 399 761
= 14692 14693
= 187 5205
imp 14695 92
all 14696
imp 14697 92
imp 14698 1501
all 14699
all 14700
* 145 387
s 14702
+ 14703 0
= 14704 12366
imp 14705 92
all 14706
imp 14707 92
+ 12371 14702
= 20 14709
imp 14710 92
all 14711
imp 14712 92
imp 14713 92
imp 14708 14714
imp 14715 92
imp 14716 92
imp 14701 14717
imp 14718 92
imp 14719 92
imp 1367 14720
imp 14721 92
imp 14722 92
all 14723
imp 14724 92
imp 14725 92
all 14726
imp 14727 92
= 2753 12366
imp 14729 92
all 14730
imp 14731 92
+ 12371 761
= 20 14733
imp 14734 92
all 14735
imp 14736 92
imp 14737 92
imp 14732 14738
imp 14739 92
imp 14740 92
imp 14701 14741
imp 14742 92
imp 14743 92
imp 1367 14744
imp 14745 92
imp 14746 92
all 14747
imp 14748 92
imp 14749 92
all 14750
imp 14751 92
= 187 7717
imp 14753 92
all 14754
imp 14755 92
imp 14756 1501
all 14757
all 14758
s 1801
* 14760 8
s 14761
= 5846 14762
imp 14763 92
all 14764
imp 14765 92
* 0 14762
+ 14767 1143
= 20 14768
imp 14769 92
all 14770
imp 14771 92
imp 14772 92
imp 14766 14773
imp 14774 92
imp 14775 92
imp 14759 14776
imp 14777 92
imp 14778 92
imp 1367 14779
imp 14780 92
imp 14781 92
all 14782
imp 14783 92
imp 14784 92
all 14785
imp 14786 92
= 525 14762
imp 14788 92
all 14789
imp 14790 92
+ 14767 130
= 20 14792
imp 14793 92
all 14794
imp 14795 92
imp 14796 92
imp 14791 14797
imp 14798 92
imp 14799 92
imp 14759 14800
imp 14801 92
imp 14802 92
imp 1367 14803
imp 14804 92
imp 14805 92
all 14806
imp 14807 92
imp 14808 92
all 14809
imp 14810 92
imp 14811 6467
imp 14787 14812
= 187 7719
imp 14814 92
all 14815
imp 14816 92
imp 14817 1501
all 14818
all 14819
s 5205
* 14821 8
s 14822
= 503 14823
imp 14824 92
all 14825
imp 14826 92
* 0 14823
+ 14828 145
= 20 14829
imp 14830 92
all 14831
imp 14832 92
imp 14833 92
imp 14827 14834
imp 14835 92
imp 14836 92
imp 14820 14837
imp 14838 92
imp 14839 92
imp 1367 14840
imp 14841 92
imp 14842 92
all 14843
imp 14844 92
imp 14845 92
all 14846
imp 14847 92
= 525 14823
imp 14849 92
all 14850
imp 14851 92
+ 14828 130
= 20 14853
imp 14854 92
all 14855
imp 14856 92
imp 14857 92
imp 14852 14858
imp 14859 92
imp 14860 92
imp 14820 14861
imp 14862 92
imp 14863 92
imp 1367 14864
imp 14865 92
imp 14866 92
all 14867
imp 14868 92
imp 14869 92
all 14870
imp 14871 92
imp 14872 122
imp 14848 14873
all 14874
spec 6545 502 6546
spec 14875 130 14876
spec 14813 1486 14877
mp 14752 14878 3321
imp 4484 12867
imp 14880 92
imp 14881 92
imp 1367 14882
imp 14883 92
imp 14884 92
all 14885
imp 14886 92
imp 14887 92
all 14888
imp 14889 92
= 6375 14762
imp 14891 92
all 14892
imp 14893 92
+ 14767 6373
= 20 14895
imp 14896 92
all 14897
imp 14898 92
imp 14899 92
imp 14894 14900
imp 14901 92
imp 14902 92
imp 14759 14903
imp 14904 92
imp 14905 92
imp 1367 14906
imp 14907 92
imp 14908 92
all 14909
imp 14910 92
imp 14911 92
all 14912
imp 14913 92
imp 14890 14914
spec 6605 145 6606
spec 14915 8 14916
mp 3540 14917 3321
mp 14728 14879 14918
subst 3467 130 1486 14919 3469
refl 14689
law 14921
subst 14694 1486 130 14920 14922
+ 1450 1450
+ 1450 14924
+ 1450 14925
= 0 14692
= 14692 0
+ 8 6171
+ 8 14929
* 14930 504
+ 20 4167
+ 20 14932
* 14933 761
= 14934 0
* 14929 504
+ 1450 14936
* 20 761
* 14932 761
+ 14938 14939
+ 14938 0
= 14940 14941
= 14939 0
* 6171 504
+ 1450 14944
* 4167 761
+ 14938 14946
= 14947 14941
* 4167 0
+ 73 73
= 14949 14950
* 153 0
+ 346 62
= 14952 14953
all 14954
spec 83 8 3321
spec 14955 8 14956
spec 14951 504 14957
refl 14945
law 14959
subst 14948 14944 14924 14958 14960
* 14932 0
+ 73 14949
= 14962 14963
spec 14955 6171 14956
spec 14964 504 14965
subst 14943 14945 14925 14961 14966
refl 14937
law 14968
subst 14942 14936 14925 14967 14969
* 14933 0
+ 73 14962
= 14971 14972
spec 14955 14929 14956
spec 14973 504 14974
subst 14935 14937 14926 14970 14975
= 14692 7542
= 14691 0
* 3985 6171
* 3985 4167
= 14980 0
+ 6171 6171
+ 4167 0
+ 20 28
= 14983 14984
+ 130 11
= 177 14986
all 14987
spec 26 8 3321
spec 14988 8 14989
spec 14985 6171 14990
* 54 6171
+ 14992 14992
* 54 4167
+ 14994 14994
= 14995 0
+ 6171 14992
+ 4167 14994
= 14998 14983
= 14994 0
= 4206 0
= 4210 28
refl 6206
law 15003
subst 15002 1353 8 14205 15004
+ 0 4205
= 4206 15006
refl 6203
law 15008
subst 15007 1353 8 14205 15009
subst 15001 6206 6171 15005 15010
* 54 28
+ 4205 58
= 15012 15013
spec 8140 8 8141
spec 15014 8 15015
subst 15000 6203 6171 15011 15016
refl 14997
law 15018
subst 14999 14992 6171 15017 15019
+ 0 14994
= 14995 15021
refl 14993
law 15023
subst 15022 14992 6171 15017 15024
subst 14996 14997 14982 15020 15025
spec 4010 6171 4016
subst 14981 14993 14982 15026 15027
subst 14981 14982 14930 14991 15028
* 3985 1486
* 3985 14690
= 15031 4008
= 14690 0
* 20 3985
= 15034 0
+ 4311 4311
= 15036 0
+ 20 4311
= 15038 28
refl 6334
law 15040
subst 15039 6330 8 13413 15041
+ 0 4311
= 15036 15043
refl 6331
law 15045
subst 15044 6330 8 13413 15046
subst 15037 6334 6171 15042 15047
* 20 252
+ 4311 73
= 15049 15050
* 130 11
+ 166 346
= 15052 15053
all 15054
spec 77 8 3321
spec 15055 54 15056
spec 15051 54 15057
subst 15035 6331 6171 15048 15058
= 14690 73
refl 1486
law 15061
subst 15060 387 3985 4045 15062
subst 15033 6327 6171 15059 15063
refl 15030
law 15065
subst 15032 1486 6171 15064 15066
* 0 14690
= 14691 15068
refl 14688
law 15070
subst 15069 387 3985 4045 15071
subst 14978 15030 14979 15067 15072
subst 14978 14979 14930 15029 15073
subst 14977 14688 14930 15074 14922
subst 14928 14931 14926 14976 15075
subst 14927 14689 14926 15076 14922
* 3985 14924
+ 14938 14938
* 3985 15079
= 15080 0
+ 14924 14924
+ 15079 0
+ 14938 14941
= 15083 15084
* 130 1143
+ 15086 8
+ 15087 0
+ 15086 11
= 15088 15089
all 15090
spec 26 1450 3321
spec 15091 1450 15092
spec 15085 14924 15093
* 54 14924
+ 15095 15095
* 54 15079
+ 15097 15097
= 15098 0
+ 14924 15095
+ 15079 15097
= 15101 15083
= 15097 0
* 54 1450
+ 15104 15104
* 54 14938
+ 15106 15106
= 15107 0
+ 1450 15104
+ 14938 15106
= 15110 14941
spec 59 1450 3321
refl 15109
law 15113
subst 15111 15104 1450 15112 15114
+ 0 15106
= 15107 15116
refl 15105
law 15118
subst 15117 15104 1450 15112 15119
subst 15108 15109 14924 15115 15120
* 54 14941
+ 15106 58
= 15122 15123
spec 8140 1450 8141
spec 15124 1450 15125
subst 15103 15105 14924 15121 15126
refl 15100
law 15128
subst 15102 15095 14924 15127 15129
+ 0 15097
= 15098 15131
refl 15096
law 15133
subst 15132 15095 14924 15127 15134
subst 15099 15100 15082 15130 15135
spec 4010 14924 4016
subst 15081 15096 15082 15136 15137
subst 15081 15082 14926 15094 15138
* 3985 14647
* 3985 14685
= 15141 4008
= 14685 0
= 14685 7542
= 4202 0
spec 4010 8 4016
subst 15145 6203 6171 15011 15146
= 2488 4199
subst 15148 387 3985 4045 6747
subst 6646 6201 6171 15147 15149
refl 14647
law 15151
subst 15144 876 6171 15150 15152
subst 15143 14944 14924 14958 15153
refl 15140
law 15155
subst 15142 14647 14924 15154 15156
* 0 14685
= 14686 15158
refl 14684
law 15160
subst 15159 387 3985 4045 15161
subst 14687 15140 15078 15157 15162
subst 14687 15078 14926 15139 15163
subst 14687 14926 14689 15077 15164
subst 14687 14689 14590 14923 15165
= 14682 399
refl 14681
law 15168
subst 15167 7482 14647 3321 15169
subst 14683 14684 14590 15166 15170
+ 0 7476
= 0 14682
* 3985 7482
* 3985 5241
= 15175 0
+ 7482 7482
+ 5241 5241
= 15178 0
+ 0 7483
+ 761 5241
+ 8 15181
= 15182 11
refl 15180
law 15184
subst 15183 7483 7476 7494 15185
+ 5241 0
= 15187 7485
spec 25 504 6194
spec 15188 7482 15189
subst 15179 15180 15172 15186 15190
* 54 7482
+ 15192 15192
* 54 5241
+ 15194 15194
= 15195 0
+ 7482 15192
+ 5241 15194
= 15198 15187
= 15194 0
+ 58 7522
+ 1353 7524
= 15202 0
+ 0 7522
+ 8 7524
= 15205 11
refl 15204
law 15207
subst 15206 7522 504 7530 15208
= 15202 7534
refl 15201
law 15211
subst 15210 58 0 6208 15212
subst 15203 15204 7482 15209 15213
spec 8140 0 8141
spec 8139 504 15215
subst 15200 15201 7482 15214 15216
refl 15197
law 15218
subst 15199 15192 7482 15217 15219
+ 0 15194
= 15195 15221
refl 15193
law 15223
subst 15222 15192 7482 15217 15224
subst 15196 15197 15177 15220 15225
spec 4010 7482 4016
subst 15176 15193 15177 15226 15227
subst 15176 15177 15172 15191 15228
* 0 5241
= 14682 15230
subst 15231 387 3985 4045 15169
subst 14683 15174 15172 15229 15232
subst 15173 14681 15172 15233 15169
+ 0 7482
+ 15235 504
+ 8 5241
+ 15237 761
= 15238 0
+ 7482 504
+ 0 15240
+ 5241 761
+ 8 15242
= 15243 11
spec 15188 504 15189
refl 15241
law 15246
subst 15244 15240 7476 15245 15247
+ 15237 0
+ 8 15187
= 15249 15250
spec 25 7482 6194
spec 15251 504 15252
subst 15239 15241 15172 15248 15253
= 14679 7499
= 14678 0
+ 417 504
spec 6193 504 6195
= 14678 7499
refl 14676
law 15260
subst 15259 399 417 6224 15261
subst 15256 15257 15235 15258 15262
refl 14677
law 15264
subst 15255 14676 15235 15263 15265
subst 14680 15236 15172 15254 15266
subst 14680 15172 14681 15234 15267
subst 14680 14681 14590 15171 15268
= 8529 7499
* 387 7335
s 15271
* 15272 8
s 15273
= 2117 15274
imp 15275 92
all 15276
imp 15277 92
* 0 15274
+ 15279 504
= 20 15280
imp 15281 92
all 15282
imp 15283 92
imp 15284 92
imp 15278 15285
imp 15286 92
* 387 7352
= 525 15288
imp 15289 92
all 15290
imp 15291 92
= 269 15288
imp 15293 92
all 15294
imp 15295 92
imp 15296 1717
imp 15296 92
imp 15298 389
imp 15299 92
imp 15297 15300
imp 15301 92
imp 1711 15302
imp 1102 15303
imp 15292 15304
all 15305
all 15306
all 15307
imp 15308 92
imp 15287 15309
imp 15310 92
imp 15311 92
imp 1691 15312
imp 15313 92
imp 15314 92
all 15315
imp 15316 92
imp 15317 92
all 15318
imp 15319 92
= 1550 1
imp 15321 92
* 20 1143
= 15323 1
imp 15324 92
* 504 2716
* 387 15326
s 15327
* 15328 8
s 15329
= 2753 15330
imp 15331 92
all 15332
imp 15333 92
* 0 15330
+ 15335 761
= 20 15336
imp 15337 92
all 15338
imp 15339 92
imp 15340 92
imp 15334 15341
imp 15342 92
* 387 14555
= 525 15344
imp 15345 92
all 15346
imp 15347 92
= 269 15344
imp 15349 92
all 15350
imp 15351 92
imp 15352 1717
imp 15352 92
imp 15354 389
imp 15355 92
imp 15353 15356
imp 15357 92
imp 1711 15358
imp 1102 15359
imp 15348 15360
all 15361
all 15362
all 15363
imp 15364 92
imp 15343 15365
imp 15366 92
imp 15367 92
imp 1691 15368
imp 15369 92
imp 15370 92
all 15371
imp 15372 92
imp 15373 92
all 15374
imp 15375 92
s 15326
* 15377 8
s 15378
= 503 15379
imp 15380 92
all 15381
imp 15382 92
* 0 15379
+ 15384 145
= 20 15385
imp 15386 92
all 15387
imp 15388 92
imp 15389 92
imp 15383 15390
imp 15391 92
= 525 14555
imp 15393 92
all 15394
imp 15395 92
imp 15396 14567
all 15397
all 15398
all 15399
imp 15400 92
imp 15392 15401
imp 15402 92
imp 15403 92
imp 1691 15404
imp 15405 92
imp 15406 92
all 15407
imp 15408 92
imp 15409 92
all 15410
imp 15411 92
= 525 15379
imp 15413 92
all 15414
imp 15415 92
+ 15384 130
= 20 15417
imp 15418 92
all 15419
imp 15420 92
imp 15421 92
imp 15416 15422
imp 15423 92
imp 14559 1886
imp 15425 92
imp 15426 1717
imp 15426 92
imp 15428 389
imp 15429 92
imp 15427 15430
imp 15431 92
imp 1711 15432
imp 1102 15433
imp 15396 15434
all 15435
all 15436
all 15437
imp 15438 92
imp 15424 15439
imp 15440 92
imp 15441 92
imp 1691 15442
imp 15443 92
imp 15444 92
all 15445
imp 15446 92
imp 15447 92
all 15448
imp 15449 92
= 130 2241
imp 15450 15451
imp 15412 15452
imp 15376 15453
imp 15325 15454
* 130 1288
= 15456 1
imp 15457 92
* 761 3073
* 387 15459
s 15460
* 15461 8
s 15462
= 5846 15463
imp 15464 92
all 15465
imp 15466 92
* 0 15463
+ 15468 1143
= 20 15469
imp 15470 92
all 15471
imp 15472 92
imp 15473 92
imp 15467 15474
imp 15475 92
* 1321 7664
* 387 15477
= 525 15478
imp 15479 92
all 15480
imp 15481 92
= 269 15478
imp 15483 92
all 15484
imp 15485 92
imp 15486 1717
imp 15486 92
imp 15488 389
imp 15489 92
imp 15487 15490
imp 15491 92
imp 1711 15492
imp 1102 15493
imp 15482 15494
all 15495
all 15496
all 15497
imp 15498 92
imp 15476 15499
imp 15500 92
imp 15501 92
imp 1691 15502
imp 15503 92
imp 15504 92
all 15505
imp 15506 92
imp 15507 92
all 15508
imp 15509 92
s 15459
* 15511 8
s 15512
= 503 15513
imp 15514 92
all 15515
imp 15516 92
* 0 15513
+ 15518 145
= 20 15519
imp 15520 92
all 15521
imp 15522 92
imp 15523 92
imp 15517 15524
imp 15525 92
= 525 15477
imp 15527 92
all 15528
imp 15529 92
= 269 15477
imp 15531 92
all 15532
imp 15533 92
imp 15534 1717
imp 15534 92
imp 15536 389
imp 15537 92
imp 15535 15538
imp 15539 92
imp 1711 15540
imp 1102 15541
imp 15530 15542
all 15543
all 15544
all 15545
imp 15546 92
imp 15526 15547
imp 15548 92
imp 15549 92
imp 1691 15550
imp 15551 92
imp 15552 92
all 15553
imp 15554 92
imp 15555 92
all 15556
imp 15557 92
= 525 15513
imp 15559 92
all 15560
imp 15561 92
+ 15518 130
= 20 15563
imp 15564 92
all 15565
imp 15566 92
imp 15567 92
imp 15562 15568
imp 15569 92
imp 15534 1886
imp 15571 92
imp 15572 1717
imp 15572 92
imp 15574 389
imp 15575 92
imp 15573 15576
imp 15577 92
imp 1711 15578
imp 1102 15579
imp 15530 15580
all 15581
all 15582
all 15583
imp 15584 92
imp 15570 15585
imp 15586 92
imp 15587 92
imp 1691 15588
imp 15589 92
imp 15590 92
all 15591
imp 15592 92
imp 15593 92
all 15594
imp 15595 92
= 145 2241
imp 15596 15597
imp 15558 15598
imp 15510 15599
imp 15458 15600
all 15601
= 7335 1
imp 15603 92
s 15288
* 15605 8
s 15606
= 2117 15607
imp 15608 92
all 15609
imp 15610 92
* 0 15607
+ 15612 504
= 20 15613
imp 15614 92
all 15615
imp 15616 92
imp 15617 92
imp 15611 15618
imp 15619 92
* 2716 9047
* 387 15621
= 525 15622
imp 15623 92
all 15624
imp 15625 92
= 269 15622
imp 15627 92
all 15628
imp 15629 92
imp 15630 1717
imp 15630 92
imp 15632 389
imp 15633 92
imp 15631 15634
imp 15635 92
imp 1711 15636
imp 1102 15637
imp 15626 15638
all 15639
all 15640
all 15641
imp 15642 92
imp 15620 15643
imp 15644 92
imp 15645 92
imp 1691 15646
imp 15647 92
imp 15648 92
all 15649
imp 15650 92
imp 15651 92
all 15652
imp 15653 92
s 7352
* 15655 8
s 15656
= 503 15657
imp 15658 92
all 15659
imp 15660 92
* 0 15657
+ 15662 145
= 20 15663
imp 15664 92
all 15665
imp 15666 92
imp 15667 92
imp 15661 15668
imp 15669 92
= 525 15621
imp 15671 92
all 15672
imp 15673 92
= 269 15621
imp 15675 92
all 15676
imp 15677 92
imp 15678 1717
imp 15678 92
imp 15680 389
imp 15681 92
imp 15679 15682
imp 15683 92
imp 1711 15684
imp 1102 15685
imp 15674 15686
all 15687
all 15688
all 15689
imp 15690 92
imp 15670 15691
imp 15692 92
imp 15693 92
imp 1691 15694
imp 15695 92
imp 15696 92
all 15697
imp 15698 92
imp 15699 92
all 15700
imp 15701 92
= 525 15657
imp 15703 92
all 15704
imp 15705 92
+ 15662 130
= 20 15707
imp 15708 92
all 15709
imp 15710 92
imp 15711 92
imp 15706 15712
imp 15713 92
imp 15678 1886
imp 15715 92
imp 15716 1717
imp 15716 92
imp 15718 389
imp 15719 92
imp 15717 15720
imp 15721 92
imp 1711 15722
imp 1102 15723
imp 15674 15724
all 15725
all 15726
all 15727
imp 15728 92
imp 15714 15729
imp 15730 92
imp 15731 92
imp 1691 15732
imp 15733 92
imp 15734 92
all 15735
imp 15736 92
imp 15737 92
all 15738
imp 15739 92
imp 15740 2242
imp 15702 15741
imp 15654 15742
imp 15604 15743
all 15744
all 15745
spec 2675 1550 3321
spec 15746 20 15747
spec 15602 0 15748
spec 15455 504 15749
= 1 1550
= 252 15323
imp 15752 92
all 15753
imp 15754 92
spec 3696 1550 3697
spec 3704 761 3705
imp 14890 256
spec 3735 145 3738
spec 15758 8 15759
mp 3540 15760 3321
mp 334 15757 15761
= 1 761
imp 15763 92
spec 3744 761 3745
spec 115 761 3321
mp 11757 15765 15766
= 761 1
subst 895 761 1 3321 3321
mp 2680 3321 15769
intro 15770
subst 209 1 761 3321 3773
mp 15768 15771 15772
intro 15773
mp 15764 15767 15774
mp 9900 15762 15775
mp 15755 15756 15776
= 0 15323
refl 1550
law 15779
subst 15778 1550 1 3321 15780
mp 15751 15777 15781
intro 15782
mp 15322 15750 15783
imp 14430 3173
imp 15785 92
imp 15786 92
imp 1691 15787
imp 15788 92
imp 15789 92
all 15790
imp 15791 92
imp 15792 92
all 15793
imp 15794 92
* 130 761
* 387 1550
= 2699 0
* 1486 761
* 14690 1143
= 15800 0
+ 1550 1550
* 387 15323
= 0 15803
= 15803 0
* 3985 1550
* 3985 15323
= 15807 0
* 54 1550
+ 15809 15809
* 54 15323
+ 15811 15811
= 15812 0
+ 1550 15809
+ 15323 15811
+ 15323 0
= 15815 15816
spec 59 1550 3321
refl 15814
law 15819
subst 15817 15809 1550 15818 15820
+ 0 15811
= 15812 15822
refl 15810
law 15824
subst 15823 15809 1550 15818 15825
subst 15813 15814 15802 15821 15826
spec 4010 1550 4016
subst 15808 15810 15802 15827 15828
* 0 15323
= 15803 15830
refl 15797
law 15832
subst 15831 387 3985 4045 15833
subst 15805 15806 15802 15829 15834
subst 15804 15797 15802 15835 15833
* 6171 761
spec 14951 761 14957
= 15800 8538
refl 15799
law 15840
subst 15839 1486 6171 15064 15841
subst 15801 15837 15802 15838 15842
subst 15801 15802 15797 15836 15843
= 2699 8538
refl 15796
law 15846
subst 15845 130 1486 14919 15847
subst 15798 15799 15797 15844 15848
subst 15795 15796 15797 15849 3321
mp 15320 15784 15850
mp 7384 15851 3321
mp 14671 15852 3321
refl 14589
law 15854
subst 15270 20 14676 15853 15855
subst 14675 14677 14590 15269 15856
mp 14591 3321 15857
= 525 15330
imp 15859 92
all 15860
imp 15861 92
+ 15335 130
= 20 15863
imp 15864 92
all 15865
imp 15866 92
imp 15867 92
imp 15862 15868
imp 15869 92
imp 15352 1886
imp 15871 92
imp 15872 1717
imp 15872 92
imp 15874 389
imp 15875 92
imp 15873 15876
imp 15877 92
imp 1711 15878
imp 1102 15879
imp 15348 15880
all 15881
all 15882
all 15883
imp 15884 92
imp 15870 15885
imp 15886 92
imp 15887 92
imp 1691 15888
imp 15889 92
imp 15890 92
all 15891
imp 15892 92
imp 15893 92
all 15894
imp 15895 92
imp 15896 92
all 15897
imp 15486 1886
imp 15899 92
imp 15900 1717
imp 15900 92
imp 15902 389
imp 15903 92
imp 15901 15904
imp 15905 92
imp 1711 15906
imp 1102 15907
imp 1831 15908
all 15909
all 15910
all 15911
imp 15912 92
imp 1277 15913
imp 15914 92
imp 15915 92
imp 1691 15916
imp 15917 92
imp 15918 92
all 15919
imp 15920 92
imp 15921 92
all 15922
imp 15923 92
imp 15924 92
all 15925
imp 15926 92
spec 1999 15797 3321
spec 15927 15797 15928
s 2717
* 15930 8
s 15931
= 7770 15932
imp 15933 92
all 15934
imp 15935 92
* 0 15932
+ 15937 1321
= 20 15938
imp 15939 92
all 15940
imp 15941 92
imp 15942 92
imp 15936 15943
imp 15944 92
* 2716 7709
= 525 15946
imp 15947 92
all 15948
imp 15949 92
= 269 15946
imp 15951 92
all 15952
imp 15953 92
imp 15954 1886
imp 15955 92
imp 15956 1717
imp 15956 92
imp 15958 389
imp 15959 92
imp 15957 15960
imp 15961 92
imp 1711 15962
imp 1102 15963
imp 15950 15964
all 15965
all 15966
all 15967
imp 15968 92
imp 15945 15969
imp 15970 92
imp 15971 92
imp 1691 15972
imp 15973 92
imp 15974 92
all 15975
imp 15976 92
imp 15977 92
all 15978
imp 15979 92
= 7718 3151
imp 15981 92
all 15982
imp 15983 92
+ 3156 2716
= 20 15985
imp 15986 92
all 15987
imp 15988 92
imp 15989 92
imp 15984 15990
imp 15991 92
imp 15992 14435
imp 15993 92
imp 15994 92
imp 1691 15995
imp 15996 92
imp 15997 92
all 15998
imp 15999 92
imp 16000 92
all 16001
imp 16002 92
= 0 14498
= 14498 0
* 6373 1288
= 16006 0
+ 15323 15323
* 387 15456
= 0 16009
= 16009 0
* 3985 15456
= 16012 0
* 54 15456
+ 16014 16014
= 16015 0
+ 15456 16014
+ 15456 0
= 16017 16018
spec 59 15323 3321
refl 15815
law 16021
subst 16019 15811 15323 16020 16022
+ 0 16014
= 16015 16024
refl 15812
law 16026
subst 16025 15811 15323 16020 16027
subst 16016 15815 16008 16023 16028
spec 4010 15323 4016
subst 16013 15812 16008 16029 16030
* 0 15456
= 16009 16032
refl 15803
law 16034
subst 16033 387 3985 4045 16035
subst 16011 15807 16008 16031 16036
subst 16010 15803 16008 16037 16035
* 4167 1143
spec 4189 1143 4196
= 16006 8670
= 6373 0
* 130 3985
= 16043 0
+ 4313 4313
= 16045 0
+ 130 4313
= 16047 131
refl 15038
law 16049
subst 16048 4311 20 4323 16050
+ 0 4313
= 16045 16052
refl 15036
law 16054
subst 16053 4311 20 4323 16055
subst 16046 15038 4167 16051 16056
spec 4330 54 4336
subst 16044 15036 4167 16057 16058
= 6373 346
refl 14690
law 16061
subst 16060 387 3985 4045 16062
subst 16042 15034 4167 16059 16063
refl 15800
law 16065
subst 16041 14690 4167 16064 16066
subst 16007 16039 16008 16040 16067
subst 16007 16008 15803 16038 16068
= 14498 8670
* 504 387
s 16071
+ 16072 0
= 16073 14762
imp 16074 92
all 16075
imp 16076 92
+ 14767 16071
= 20 16078
imp 16079 92
all 16080
imp 16081 92
imp 16082 92
imp 16077 16083
imp 16084 92
imp 16085 92
imp 14759 16086
imp 16087 92
imp 16088 92
imp 1367 16089
imp 16090 92
imp 16091 92
all 16092
imp 16093 92
imp 16094 92
all 16095
imp 16096 92
= 5859 14823
imp 16098 92
all 16099
imp 16100 92
+ 14828 1288
= 20 16102
imp 16103 92
all 16104
imp 16105 92
imp 16106 92
imp 16101 16107
imp 16108 92
imp 16109 92
imp 14820 16110
imp 16111 92
imp 16112 92
imp 1367 16113
imp 16114 92
imp 16115 92
all 16116
imp 16117 92
imp 16118 92
all 16119
imp 16120 92
imp 14872 6073
imp 16121 16122
= 187 7672
imp 16124 92
all 16125
imp 16126 92
imp 16127 1501
all 16128
all 16129
s 7717
* 16131 8
s 16132
= 503 16133
imp 16134 92
all 16135
imp 16136 92
* 0 16133
+ 16138 145
= 20 16139
imp 16140 92
all 16141
imp 16142 92
imp 16143 92
imp 16137 16144
imp 16145 92
imp 16146 92
imp 16130 16147
imp 16148 92
imp 16149 92
imp 1367 16150
imp 16151 92
imp 16152 92
all 16153
imp 16154 92
imp 16155 92
all 16156
imp 16157 92
= 525 16133
imp 16159 92
all 16160
imp 16161 92
+ 16138 130
= 20 16163
imp 16164 92
all 16165
imp 16166 92
imp 16167 92
imp 16162 16168
imp 16169 92
imp 16170 92
imp 16130 16171
imp 16172 92
imp 16173 92
imp 1367 16174
imp 16175 92
imp 16176 92
all 16177
imp 16178 92
imp 16179 92
all 16180
imp 16181 92
imp 16182 122
imp 16158 16183
all 16184
spec 6545 505 6546
spec 16185 145 16186
spec 16123 14690 16187
mp 14787 16188 3321
= 2117 4486
imp 16190 92
all 16191
imp 16192 92
+ 4491 504
= 20 16194
imp 16195 92
all 16196
imp 16197 92
imp 16198 92
imp 16193 16199
imp 16200 92
imp 16201 92
imp 4484 16202
imp 16203 92
imp 16204 92
imp 1367 16205
imp 16206 92
imp 16207 92
all 16208
imp 16209 92
imp 16210 92
all 16211
imp 16212 92
imp 7279 12896
imp 16214 92
imp 16215 92
imp 1367 16216
imp 16217 92
imp 16218 92
all 16219
imp 16220 92
imp 16221 92
all 16222
imp 16223 92
= 6375 14823
imp 16225 92
all 16226
imp 16227 92
+ 14828 6373
= 20 16229
imp 16230 92
all 16231
imp 16232 92
imp 16233 92
imp 16228 16234
imp 16235 92
imp 16236 92
imp 14820 16237
imp 16238 92
imp 16239 92
imp 1367 16240
imp 16241 92
imp 16242 92
all 16243
imp 16244 92
imp 16245 92
all 16246
imp 16247 92
imp 16224 16248
spec 6605 504 6606
spec 16249 20 16250
mp 16213 16251 3321
mp 16097 16189 16252
refl 2699
law 16254
subst 16070 145 14690 16253 16255
subst 16005 15800 15803 16069 16256
subst 16004 2699 15803 16257 16255
= 525 15463
imp 16259 92
all 16260
imp 16261 92
+ 15468 130
= 20 16263
imp 16264 92
all 16265
imp 16266 92
imp 16267 92
imp 16262 16268
imp 16269 92
imp 15482 15908
all 16271
all 16272
all 16273
imp 16274 92
imp 16270 16275
imp 16276 92
imp 16277 92
imp 1691 16278
imp 16279 92
imp 16280 92
all 16281
imp 16282 92
imp 16283 92
all 16284
imp 16285 92
= 7770 15379
imp 16287 92
all 16288
imp 16289 92
+ 15384 1321
= 20 16291
imp 16292 92
all 16293
imp 16294 92
imp 16295 92
imp 16290 16296
imp 16297 92
imp 16298 15439
imp 16299 92
imp 16300 92
imp 1691 16301
imp 16302 92
imp 16303 92
all 16304
imp 16305 92
imp 16306 92
all 16307
imp 16308 92
= 7718 15513
imp 16310 92
all 16311
imp 16312 92
+ 15518 2716
= 20 16314
imp 16315 92
all 16316
imp 16317 92
imp 16318 92
imp 16313 16319
imp 16320 92
imp 16321 15585
imp 16322 92
imp 16323 92
imp 1691 16324
imp 16325 92
imp 16326 92
all 16327
imp 16328 92
imp 16329 92
all 16330
imp 16331 92
imp 16286 9576
imp 16332 16333
imp 15458 16334
imp 15670 15729
imp 16336 92
imp 16337 92
imp 1691 16338
imp 16339 92
imp 16340 92
all 16341
imp 16342 92
imp 16343 92
all 16344
imp 16345 92
= 525 15607
imp 16347 92
all 16348
imp 16349 92
+ 15612 130
= 20 16351
imp 16352 92
all 16353
imp 16354 92
imp 16355 92
imp 16350 16356
imp 16357 92
imp 15630 1886
imp 16359 92
imp 16360 1717
imp 16360 92
imp 16362 389
imp 16363 92
imp 16361 16364
imp 16365 92
imp 1711 16366
imp 1102 16367
imp 15626 16368
all 16369
all 16370
all 16371
imp 16372 92
imp 16358 16373
imp 16374 92
imp 16375 92
imp 1691 16376
imp 16377 92
imp 16378 92
all 16379
imp 16380 92
imp 16381 92
all 16382
imp 16383 92
imp 16384 389
imp 16346 16385
imp 15604 16386
all 16387
spec 2638 15323 3321
spec 16388 761 16389
spec 16335 0 16390
= 1 15323
= 252 15456
imp 16393 92
all 16394
imp 16395 92
spec 3696 15323 3697
= 252 475
imp 16398 92
all 16399
imp 16400 92
imp 256 16401
imp 1001 16402
spec 915 20 3321
spec 16403 1143 16404
imp 16224 256
spec 3735 504 3738
spec 16406 20 16407
mp 16213 16408 3321
mp 307 16405 16409
subst 895 1143 1 3321 3321
mp 2680 3321 16411
intro 16412
mp 8415 16413 8464
intro 16414
mp 8407 8414 16415
mp 8299 16410 16416
mp 16396 16397 16417
= 0 15456
refl 15323
law 16420
subst 16419 15323 1 3321 16421
mp 16392 16418 16422
intro 16423
mp 15325 16391 16424
mp 16309 16425 3321
mp 15896 16426 3321
subst 16286 0 761 16427 3321
subst 16003 15803 2699 16258 16428
mp 15980 3321 16429
intro 16430
gen 16431
mp 15898 15929 16432
intro 16433
dne 16434
mp 14643 15858 16435
intro 16436
intro 16437
mp 14671 3321 3321
intro 16439
intro 16440
mp 14673 3321 16441
intro 16442
dne 16443
mp 14671 16438 16444
intro 16445
mp 14648 3321 3321
intro 16447
intro 16448
mp 14673 3321 16449
intro 16450
dne 16451
mp 14648 16446 16452
intro 16453
imp 15424 15401
imp 16455 92
imp 16456 92
imp 1691 16457
imp 16458 92
imp 16459 92
all 16460
imp 16461 92
imp 16462 92
all 16463
imp 16464 92
= 7499 14685
imp 16309 92
imp 16466 16467
imp 16468 92
imp 16465 16469
imp 16213 16470
= 7718 9086
imp 16472 92
all 16473
imp 16474 92
+ 9091 2716
= 20 16476
imp 16477 92
all 16478
imp 16479 92
imp 16480 92
imp 16475 16481
imp 16482 92
imp 16483 9161
imp 16484 92
imp 16485 92
imp 1691 16486
imp 16487 92
imp 16488 92
all 16489
imp 16490 92
imp 16491 92
all 16492
imp 16493 92
imp 16494 92
imp 9230 16495
imp 16496 92
imp 9132 16497
imp 7303 16498
all 16499
spec 16500 8 3321
spec 16471 0 16501
mp 3540 16502 3321
mp 7384 16503 3321
mp 14674 16454 16504
mp 14646 3321 16505
intro 16506
gen 16507
mp 14554 14588 16508
intro 16509
dne 16510
mp 14552 3321 16511
intro 16512
gen 16513
mp 14494 14495 16514
intro 16515
dne 16516
intro 16517
intro 16518
gen 16519
gen 16520
intro 16521
gen 16522
mp 14327 14492 16523
intro 16524
intro 16525
gen 16526
gen 16527
mp 2803 14298 16528
intro 16529
imp 6427 1635
all 16531
all 16532
imp 16533 14311
imp 16534 92
imp 16535 92
imp 1367 16536
imp 16537 92
imp 16538 92
all 16539
imp 16540 92
imp 16541 92
all 16542
imp 16543 92
imp 16533 6455
imp 16545 92
imp 16546 92
imp 1367 16547
imp 16548 92
imp 16549 92
all 16550
imp 16551 92
imp 16552 92
all 16553
imp 16554 92
imp 16555 122
imp 16544 16556
all 16557
all 16558
imp 2696 16559
all 16560
imp 1449 1387
all 16562
all 16563
imp 16564 6694
imp 16565 92
imp 16566 92
imp 1367 16567
imp 16568 92
imp 16569 92
all 16570
imp 16571 92
imp 16572 92
all 16573
imp 16574 92
imp 16564 1581
imp 16576 92
imp 16577 92
imp 1367 16578
imp 16579 92
imp 16580 92
all 16581
imp 16582 92
imp 16583 92
all 16584
imp 16585 92
imp 16586 122
imp 16575 16587
all 16588
all 16589
ind 2696
imp 13320 412
spec 1594 20 3321
spec 16592 0 16593
mp 16586 16594 3321
subst 389 0 54 16595 3768
spec 16592 8 16593
mp 16575 16597 3321
subst 546 54 0 16596 16598
intro 16599
intro 16600
gen 16601
gen 16602
mp 16590 16591 16603
imp 2903 3707
imp 16605 92
imp 16606 92
imp 1367 16607
imp 16608 92
imp 16609 92
all 16610
imp 16611 92
imp 16612 92
all 16613
imp 16614 92
= 20 6967
imp 16616 92
imp 16615 16617
imp 16618 92
imp 16619 92
all 16620
imp 6473 2836
all 16622
all 16623
imp 16624 6516
imp 16625 92
imp 16626 92
imp 1367 16627
imp 16628 92
imp 16629 92
all 16630
imp 16631 92
imp 16632 92
all 16633
imp 16634 92
imp 12550 12613
imp 16636 92
imp 16637 92
imp 1367 16638
imp 16639 92
imp 16640 92
all 16641
imp 16642 92
imp 16643 92
all 16644
imp 16645 92
imp 16646 13454
imp 16647 92
imp 16648 92
all 16649
imp 16650 92
imp 16635 16651
imp 1407 12547
all 16653
all 16654
imp 16655 1608
imp 16656 92
imp 16657 92
imp 1367 16658
imp 16659 92
imp 16660 92
all 16661
imp 16662 92
imp 16663 92
all 16664
imp 16665 92
imp 1485 12595
all 16667
all 16668
imp 16669 1651
imp 16670 92
imp 16671 92
imp 1367 16672
imp 16673 92
imp 16674 92
all 16675
imp 16676 92
imp 16677 92
all 16678
imp 16679 92
imp 16680 13488
imp 16681 92
imp 16682 92
all 16683
imp 16684 92
imp 16666 16685
all 16686
spec 1673 130 3321
spec 16687 20 16688
spec 16652 8 16689
mp 16544 16690 3321
= 20 8823
imp 16692 92
imp 16646 16693
imp 16694 92
imp 16695 92
all 16696
imp 16624 6492
imp 16698 92
imp 16699 92
imp 1367 16700
imp 16701 92
imp 16702 92
all 16703
imp 16704 92
imp 16705 92
all 16706
imp 16707 92
imp 14698 12547
all 16709
all 16710
imp 12379 92
imp 16711 16712
imp 16713 92
imp 16714 92
imp 1367 16715
imp 16716 92
imp 16717 92
all 16718
imp 16719 92
imp 16720 92
all 16721
imp 16722 92
imp 12598 12867
imp 16724 92
imp 16725 92
imp 1367 16726
imp 16727 92
imp 16728 92
all 16729
imp 16730 92
imp 16731 92
all 16732
imp 16733 92
imp 16734 13488
imp 16735 92
imp 16736 92
all 16737
imp 16738 92
imp 16723 16739
spec 13517 130 13518
spec 16740 8 16741
mp 16708 16742 3321
= 130 20
= 14938 0
mp 16692 3321 3321
intro 16746
intro 16747
mp 16694 3321 16748
intro 16749
dne 16750
subst 344 20 8823 16751 6016
= 14938 7542
imp 12550 3529
imp 16754 92
imp 16755 92
imp 1367 16756
imp 16757 92
imp 16758 92
all 16759
imp 16760 92
imp 16761 92
all 16762
imp 16763 92
imp 12598 16202
imp 16765 92
imp 16766 92
imp 1367 16767
imp 16768 92
imp 16769 92
all 16770
imp 16771 92
imp 16772 92
all 16773
imp 16774 92
imp 16734 546
imp 16775 16776
imp 13106 122
imp 12658 16778
all 16779
spec 16780 8 3321
spec 16777 0 16781
= 130 1450
imp 16783 92
imp 16764 16784
mp 16764 3321 3321
intro 16786
intro 16787
mp 16785 3321 16788
intro 16789
dne 16790
mp 16764 16782 16791
mp 16646 3321 3321
intro 16793
intro 16794
mp 16694 3321 16795
intro 16796
dne 16797
mp 16646 16792 16798
refl 1450
law 16800
subst 16753 8 0 16799 16801
subst 16745 8823 20 16752 16802
mp 16783 3321 3321
intro 16804
intro 16805
mp 16785 3321 16806
intro 16807
dne 16808
subst 6467 1450 20 16803 16809
mp 16744 3321 16810
intro 16811
gen 16812
mp 16697 16743 16813
intro 16814
dne 16815
mp 40 3321 16816
intro 16817
gen 16818
mp 16621 16691 16819
intro 16820
dne 16821
intro 16822
intro 16823
gen 16824
gen 16825
intro 16826
gen 16827
mp 16561 16604 16828
gen 16829
mp 2698 16530 16830
intro 16831
= 1 417
imp 16833 92
all 16834
imp 16835 92
imp 16836 92
imp 16837 2680
imp 2680 16837
imp 16839 92
imp 16838 16840
spec 900 1 3321
mp 16839 3321 3321
intro 16843
intro 16844
mp 16841 16842 16845
intro 16846
dne 16847
mp 2680 16848 3321
+ 1 1
= 1 16850
spec 16834 1 3321
= 0 16850
add0 1
law 16854
refl 16850
law 16856
subst 16853 16850 1 16855 16857
mp 16851 16852 16858
intro 16859
mp 16836 16849 16860
intro 16861
mp 2681 16832 16862
intro 16863
s 7065
* 16865 8
s 16866
= 525 16867
imp 16868 92
all 16869
imp 16870 92
* 0 16867
+ 16872 130
= 20 16873
imp 16874 92
all 16875
imp 16876 92
imp 16877 92
imp 16871 16878
imp 16879 92
= 525 8585
imp 16881 92
all 16882
imp 16883 92
= 269 8585
imp 16885 92
all 16886
imp 16887 92
imp 16888 1886
imp 16889 92
imp 16890 1717
imp 16890 92
imp 16892 389
imp 16893 92
imp 16891 16894
imp 16895 92
imp 1711 16896
imp 1102 16897
imp 16884 16898
all 16899
all 16900
all 16901
imp 16902 92
imp 16880 16903
imp 16904 92
imp 16905 92
imp 1691 16906
imp 16907 92
imp 16908 92
all 16909
imp 16910 92
imp 16911 92
all 16912
imp 16913 92
imp 16914 92
all 16915
= 269 8779
imp 16917 92
all 16918
imp 16919 92
imp 16920 1886
imp 16921 92
imp 16922 1717
imp 16922 92
imp 16924 389
imp 16925 92
imp 16923 16926
imp 16927 92
imp 1711 16928
imp 1102 16929
imp 1831 16930
all 16931
all 16932
all 16933
imp 16934 92
imp 1277 16935
imp 16936 92
imp 16937 92
imp 1691 16938
imp 16939 92
imp 16940 92
all 16941
imp 16942 92
imp 16943 92
all 16944
imp 16945 92
imp 16946 92
all 16947
imp 16948 92
spec 1999 3147 3321
spec 16949 3147 16950
+ 2488 8
= 130 16952
+ 3147 8
+ 3147 0
= 16954 16955
imp 3528 14467
imp 16957 92
imp 16958 92
imp 1691 16959
imp 16960 92
imp 16961 92
all 16962
imp 16963 92
imp 16964 92
all 16965
imp 16966 92
imp 9750 92
imp 3077 1886
imp 16969 92
imp 16970 1717
imp 16970 92
imp 16972 389
imp 16973 92
imp 16971 16974
imp 16975 92
imp 1711 16976
imp 1102 16977
imp 5152 16978
all 16979
all 16980
all 16981
imp 16982 92
imp 16201 16983
imp 16984 92
imp 16985 92
imp 1691 16986
imp 16987 92
imp 16988 92
all 16989
imp 16990 92
imp 16991 92
all 16992
imp 16993 92
* 7131 8
s 16995
= 525 16996
imp 16997 92
all 16998
imp 16999 92
* 0 16996
+ 17001 130
= 20 17002
imp 17003 92
all 17004
imp 17005 92
imp 17006 92
imp 17000 17007
imp 17008 92
= 525 8779
imp 17010 92
all 17011
imp 17012 92
imp 17013 16930
all 17014
all 17015
all 17016
imp 17017 92
imp 17009 17018
imp 17019 92
imp 17020 92
imp 1691 17021
imp 17022 92
imp 17023 92
all 17024
imp 17025 92
imp 17026 92
all 17027
imp 17028 92
imp 17029 364
imp 16994 17030
imp 16968 17031
imp 15768 92
imp 5180 1886
imp 17034 92
imp 17035 1717
imp 17035 92
imp 17037 389
imp 17038 92
imp 17036 17039
imp 17040 92
imp 1711 17041
imp 1102 17042
imp 5224 17043
all 17044
all 17045
all 17046
imp 17047 92
imp 7291 17048
imp 17049 92
imp 17050 92
imp 1691 17051
imp 17052 92
imp 17053 92
all 17054
imp 17055 92
imp 17056 92
all 17057
imp 17058 92
* 7441 8
s 17060
= 525 17061
imp 17062 92
all 17063
imp 17064 92
* 0 17061
+ 17066 130
= 20 17067
imp 17068 92
all 17069
imp 17070 92
imp 17071 92
imp 17065 17072
imp 17073 92
= 525 8889
imp 17075 92
all 17076
imp 17077 92
= 269 8889
imp 17079 92
all 17080
imp 17081 92
imp 17082 1886
imp 17083 92
imp 17084 1717
imp 17084 92
imp 17086 389
imp 17087 92
imp 17085 17088
imp 17089 92
imp 1711 17090
imp 1102 17091
imp 17078 17092
all 17093
all 17094
all 17095
imp 17096 92
imp 17074 17097
imp 17098 92
imp 17099 92
imp 1691 17100
imp 17101 92
imp 17102 92
all 17103
imp 17104 92
imp 17105 92
all 17106
imp 17107 92
imp 17108 389
imp 17059 17109
imp 17033 17110
all 17111
spec 2638 145 3321
spec 17112 8 17113
spec 17032 0 17114
mp 5303 17115 3321
mp 16967 17116 3321
mp 16914 17117 3321
refl 8247
law 17119
subst 16956 0 8 17118 17120
imp 11528 5104
imp 17122 92
imp 17123 92
imp 1691 17124
imp 17125 92
imp 17126 92
all 17127
imp 17128 92
imp 17129 92
all 17130
imp 17131 92
= 2753 16867
imp 17133 92
all 17134
imp 17135 92
+ 16872 761
= 20 17137
imp 17138 92
all 17139
imp 17140 92
imp 17141 92
imp 17136 17142
imp 17143 92
imp 16888 1717
imp 16888 92
imp 17146 389
imp 17147 92
imp 17145 17148
imp 17149 92
imp 1711 17150
imp 1102 17151
imp 16884 17152
all 17153
all 17154
all 17155
imp 17156 92
imp 17144 17157
imp 17158 92
imp 17159 92
imp 1691 17160
imp 17161 92
imp 17162 92
all 17163
imp 17164 92
imp 17165 92
all 17166
imp 17167 92
= 5846 16996
imp 17169 92
all 17170
imp 17171 92
+ 17001 1143
= 20 17173
imp 17174 92
all 17175
imp 17176 92
imp 17177 92
imp 17172 17178
imp 17179 92
imp 16920 1717
imp 16920 92
imp 17182 389
imp 17183 92
imp 17181 17184
imp 17185 92
imp 1711 17186
imp 1102 17187
imp 17013 17188
all 17189
all 17190
all 17191
imp 17192 92
imp 17180 17193
imp 17194 92
imp 17195 92
imp 1691 17196
imp 17197 92
imp 17198 92
all 17199
imp 17200 92
imp 17201 92
all 17202
imp 17203 92
= 145 16955
imp 17029 17205
imp 7856 17206
imp 17204 17207
= 5859 17061
imp 17209 92
all 17210
imp 17211 92
+ 17066 1288
= 20 17213
imp 17214 92
all 17215
imp 17216 92
imp 17217 92
imp 17212 17218
imp 17219 92
imp 17082 1717
imp 17082 92
imp 17222 389
imp 17223 92
imp 17221 17224
imp 17225 92
imp 1711 17226
imp 1102 17227
imp 17078 17228
all 17229
all 17230
all 17231
imp 17232 92
imp 17220 17233
imp 17234 92
imp 17235 92
imp 1691 17236
imp 17237 92
imp 17238 92
all 17239
imp 17240 92
imp 17241 92
all 17242
imp 17243 92
imp 7291 5229
imp 17245 92
imp 17246 92
imp 1691 17247
imp 17248 92
imp 17249 92
all 17250
imp 17251 92
imp 17252 92
all 17253
imp 17254 92
= 504 2241
imp 17108 17256
imp 17255 17257
imp 17244 17258
all 17259
s 8585
* 17261 8
s 17262
= 2117 17263
imp 17264 92
all 17265
imp 17266 92
* 0 17263
+ 17268 504
= 20 17269
imp 17270 92
all 17271
imp 17272 92
imp 17273 92
imp 17267 17274
imp 17275 92
= 525 9414
imp 17277 92
all 17278
imp 17279 92
= 269 9414
imp 17281 92
all 17282
imp 17283 92
imp 17284 1717
imp 17284 92
imp 17286 389
imp 17287 92
imp 17285 17288
imp 17289 92
imp 1711 17290
imp 1102 17291
imp 17280 17292
all 17293
all 17294
all 17295
imp 17296 92
imp 17276 17297
imp 17298 92
imp 17299 92
imp 1691 17300
imp 17301 92
imp 17302 92
all 17303
imp 17304 92
imp 17305 92
all 17306
imp 17307 92
imp 11571 7906
imp 17309 92
imp 17310 92
imp 1691 17311
imp 17312 92
imp 17313 92
all 17314
imp 17315 92
imp 17316 92
all 17317
imp 17318 92
= 525 17263
imp 17320 92
all 17321
imp 17322 92
+ 17268 130
= 20 17324
imp 17325 92
all 17326
imp 17327 92
imp 17328 92
imp 17323 17329
imp 17330 92
imp 17284 1886
imp 17332 92
imp 17333 1717
imp 17333 92
imp 17335 389
imp 17336 92
imp 17334 17337
imp 17338 92
imp 1711 17339
imp 1102 17340
imp 17280 17341
all 17342
all 17343
all 17344
imp 17345 92
imp 17331 17346
imp 17347 92
imp 17348 92
imp 1691 17349
imp 17350 92
imp 17351 92
all 17352
imp 17353 92
imp 17354 92
all 17355
imp 17356 92
imp 17357 2242
imp 17319 17358
imp 17308 17359
all 17360
all 17361
spec 2248 145 3321
spec 17362 130 17363
spec 17260 20 17364
spec 17208 0 17365
mp 17168 17366 3321
mp 17132 17367 3321
mp 16914 17368 3321
subst 6467 8247 16952 17121 17369
mp 16953 3321 17370
intro 17371
gen 17372
mp 16916 16951 17373
intro 17374
dne 17375
intro 17376
intro 17377
intro 17378
intro 17379
gen 17380
gen 17381
gen 17382
gen 17383
mp 2676 16864 17384
intro 17385
= 503 2585
imp 17387 92
all 17388
imp 17389 92
+ 2590 145
= 20 17391
imp 17392 92
all 17393
imp 17394 92
imp 17395 92
imp 17390 17396
imp 17397 92
imp 2603 1979
all 17399
all 17400
all 17401
imp 17402 92
imp 17398 17403
imp 17404 92
imp 17405 92
imp 1691 17406
imp 17407 92
imp 17408 92
all 17409
imp 17410 92
imp 17411 92
all 17412
imp 17413 92
= 503 2121
imp 17415 92
all 17416
imp 17417 92
+ 2126 145
= 20 17419
imp 17420 92
all 17421
imp 17422 92
imp 17423 92
imp 17418 17424
imp 17425 92
imp 17426 2229
imp 17427 92
imp 17428 92
imp 1691 17429
imp 17430 92
imp 17431 92
all 17432
imp 17433 92
imp 17434 92
all 17435
imp 17436 92
imp 2139 1923
all 17438
all 17439
all 17440
imp 17441 92
imp 2214 17442
imp 17443 92
imp 17444 92
imp 1691 17445
imp 17446 92
imp 17447 92
all 17448
imp 17449 92
imp 17450 92
all 17451
imp 17452 92
imp 17453 122
imp 17437 17454
= 503 16867
imp 17456 92
all 17457
imp 17458 92
+ 16872 145
= 20 17460
imp 17461 92
all 17462
imp 17463 92
imp 17464 92
imp 17459 17465
imp 17466 92
imp 17467 16903
imp 17468 92
imp 17469 92
imp 1691 17470
imp 17471 92
imp 17472 92
all 17473
imp 17474 92
imp 17475 92
all 17476
imp 17477 92
imp 16884 14462
all 17479
all 17480
all 17481
imp 17482 92
imp 16880 17483
imp 17484 92
imp 17485 92
imp 1691 17486
imp 17487 92
imp 17488 92
all 17489
imp 17490 92
imp 17491 92
all 17492
imp 17493 92
imp 17494 122
imp 17478 17495
all 17496
imp 1746 16930
all 17498
all 17499
all 17500
imp 17501 92
imp 1519 17502
imp 17503 92
imp 17504 92
imp 1691 17505
imp 17506 92
imp 17507 92
all 17508
imp 17509 92
imp 17510 92
all 17511
imp 17512 92
imp 1746 16978
all 17514
all 17515
all 17516
imp 17517 92
imp 1650 17518
imp 17519 92
imp 17520 92
imp 1691 17521
imp 17522 92
imp 17523 92
all 17524
imp 17525 92
imp 17526 92
all 17527
imp 17528 92
imp 17529 122
imp 17513 17530
all 17531
all 17532
spec 2520 20 3321
spec 17533 2488 17534
spec 17497 0 17535
spec 17455 8 17536
mp 2633 17537 3321
imp 3168 1923
all 17539
all 17540
all 17541
imp 17542 92
imp 6731 17543
imp 17544 92
imp 17545 92
imp 1691 17546
imp 17547 92
imp 17548 92
all 17549
imp 17550 92
imp 17551 92
all 17552
imp 17553 92
s 7828
* 17555 8
s 17556
= 2117 17557
imp 17558 92
all 17559
imp 17560 92
* 0 17557
+ 17562 504
= 20 17563
imp 17564 92
all 17565
imp 17566 92
imp 17567 92
imp 17561 17568
imp 17569 92
+ 1321 761
= 525 17571
imp 17572 92
all 17573
imp 17574 92
imp 17575 1923
all 17576
all 17577
all 17578
imp 17579 92
imp 17570 17580
imp 17581 92
imp 17582 92
imp 1691 17583
imp 17584 92
imp 17585 92
all 17586
imp 17587 92
imp 17588 92
all 17589
imp 17590 92
+ 1143 130
s 17592
* 17593 8
s 17594
= 503 17595
imp 17596 92
all 17597
imp 17598 92
* 0 17595
+ 17600 145
= 20 17601
imp 17602 92
all 17603
imp 17604 92
imp 17605 92
imp 17599 17606
imp 17607 92
+ 2716 761
= 525 17609
imp 17610 92
all 17611
imp 17612 92
imp 17613 14462
all 17614
all 17615
all 17616
imp 17617 92
imp 17608 17618
imp 17619 92
imp 17620 92
imp 1691 17621
imp 17622 92
imp 17623 92
all 17624
imp 17625 92
imp 17626 92
all 17627
imp 17628 92
all 17629
imp 2668 17630
imp 2640 17631
spec 2564 20 3321
spec 17632 8 17633
mp 2102 17634 3321
mp 2581 17635 3321
spec 17591 20 17636
subst 17554 4167 2488 14378 17637
mp 17414 17538 17638
intro 17639
intro 17640
intro 17641
gen 17642
gen 17643
gen 17644
mp 2639 17386 17645
intro 17646
s 13677
* 17648 8
s 17649
= 503 17650
imp 17651 92
all 17652
imp 17653 92
* 0 17650
+ 17655 145
= 20 17656
imp 17657 92
all 17658
imp 17659 92
imp 17660 92
imp 17654 17661
imp 17662 92
= 525 13266
imp 17664 92
all 17665
imp 17666 92
imp 17667 1979
all 17668
all 17669
all 17670
imp 17671 92
imp 17663 17672
imp 17673 92
imp 17674 92
imp 1691 17675
imp 17676 92
imp 17677 92
all 17678
imp 17679 92
imp 17680 92
all 17681
imp 17682 92
imp 2560 17683
all 17684
* 14224 8
s 17686
= 525 17687
imp 17688 92
all 17689
imp 17690 92
* 0 17687
+ 17692 130
= 20 17693
imp 17694 92
all 17695
imp 17696 92
imp 17697 92
imp 17691 17698
imp 17699 92
= 525 10465
imp 17701 92
all 17702
imp 17703 92
imp 17704 2076
all 17705
all 17706
all 17707
imp 17708 92
imp 17700 17709
imp 17710 92
imp 17711 92
imp 1691 17712
imp 17713 92
imp 17714 92
all 17715
imp 17716 92
imp 17717 92
all 17718
imp 17719 92
ind 2560
imp 3168 1979
all 17722
all 17723
all 17724
imp 17725 92
imp 14393 17726
imp 17727 92
imp 17728 92
imp 1691 17729
imp 17730 92
imp 17731 92
all 17732
imp 17733 92
imp 17734 92
all 17735
imp 17736 92
= 0 4065
spec 3 8 3321
refl 4063
law 17740
subst 17738 4063 8 17739 17741
subst 17737 8 4063 17742 3321
mp 17720 17721 17743
s 28
+ 20 211
s 153
= 17747 0
+ 54 45
+ 130 9
= 0 17750
= 17750 0
+ 20 252
+ 130 3246
= 17754 0
+ 54 153
= 17756 252
spec 4308 0 4309
refl 3972
law 17759
subst 17757 28 45 17758 17760
spec 13714 0 13715
subst 17755 3972 17749 17761 17762
= 17750 131
= 4056 0
s 2
= 4064 211
add0 0
law 17768
refl 17766
law 17770
subst 17767 2 0 17769 17771
addS 0 1
law 17773
subst 17765 17766 211 17772 17774
refl 6182
law 17776
subst 12163 6182 211 17775 17777
subst 6642 6182 252 6187 17778
refl 17746
law 17780
subst 17764 211 252 17779 17781
subst 17752 17753 17749 17763 17782
subst 17751 17746 17749 17783 17781
+ 45 54
+ 656 54
= 17786 0
+ 0 3970
spec 4903 20 4905
+ 0 4060
+ 8 4840
= 17791 11
refl 17790
law 17793
subst 17792 4060 3970 4839 17794
+ 656 0
+ 8 131
= 17796 17797
spec 25 20 6194
spec 17798 54 17799
subst 17787 17790 17788 17795 17800
subst 17787 17788 17749 17789 17801
s 45
= 0 17786
+ 45 1
s 17805
+ 656 1
s 17807
= 17808 211
add0 45
law 17810
refl 17806
law 17812
subst 17809 17805 45 17811 17813
addS 45 1
law 17815
subst 17787 17806 17803 17814 17816
refl 17785
law 17818
subst 17804 17785 17803 17817 17819
= 17747 211
refl 17745
law 17822
subst 17821 28 45 17758 17823
subst 17748 17803 17785 17820 17824
subst 17748 17785 17749 17802 17825
subst 17748 17749 17746 17784 17826
* 17747 0
= 17828 130
imp 17829 92
all 17830
imp 17831 92
= 17747 891
imp 17833 92
all 17834
imp 17835 92
imp 17836 92
imp 17832 17837
imp 17838 92
+ 8 17745
= 8 17840
imp 17839 17841
imp 17839 92
= 8 8
imp 17843 17844
imp 17845 92
imp 17842 17846
imp 17847 92
= 2117 2864
imp 17849 92
all 17850
imp 17851 92
+ 2869 504
= 20 17853
imp 17854 92
all 17855
imp 17856 92
imp 17857 92
imp 17852 17858
imp 17859 92
= 525 13761
imp 17861 92
all 17862
imp 17863 92
imp 17864 1923
all 17865
all 17866
all 17867
imp 17868 92
imp 17860 17869
imp 17870 92
imp 17871 92
imp 1691 17872
imp 17873 92
imp 17874 92
all 17875
imp 17876 92
imp 17877 92
all 17878
imp 17879 92
* 13673 0
= 17881 145
imp 17882 92
all 17883
imp 17884 92
= 13673 891
imp 17886 92
all 17887
imp 17888 92
imp 17889 92
imp 17885 17890
imp 17891 92
+ 20 17747
= 0 17893
imp 17892 17894
imp 17892 92
imp 17896 364
imp 17897 92
imp 17895 17898
imp 17899 92
s 2862
* 17901 8
s 17902
= 525 17903
imp 17904 92
all 17905
imp 17906 92
* 0 17903
+ 17908 130
= 20 17909
imp 17910 92
all 17911
imp 17912 92
imp 17913 92
imp 17907 17914
imp 17915 92
s 13761
= 525 17917
imp 17918 92
all 17919
imp 17920 92
imp 17921 1923
all 17922
all 17923
all 17924
imp 17925 92
imp 17916 17926
imp 17927 92
imp 17928 92
imp 1691 17929
imp 17930 92
imp 17931 92
all 17932
imp 17933 92
imp 17934 92
all 17935
imp 17936 92
imp 17900 17937
imp 17880 17938
= 503 13772
imp 17940 92
all 17941
imp 17942 92
+ 13777 145
= 20 17944
imp 17945 92
all 17946
imp 17947 92
imp 17948 92
imp 17943 17949
imp 17950 92
= 525 13798
imp 17952 92
all 17953
imp 17954 92
imp 17955 14462
all 17956
all 17957
all 17958
imp 17959 92
imp 17951 17960
imp 17961 92
imp 17962 92
imp 1691 17963
imp 17964 92
imp 17965 92
all 17966
imp 17967 92
imp 17968 92
all 17969
imp 17970 92
* 2524 0
= 17972 504
imp 17973 92
all 17974
imp 17975 92
= 2524 891
imp 17977 92
all 17978
imp 17979 92
imp 17980 92
imp 17976 17981
imp 17982 92
+ 8 13673
= 0 17984
imp 17983 17985
imp 17983 92
imp 17987 389
imp 17988 92
imp 17986 17989
imp 17990 92
s 13770
* 17992 8
s 17993
= 525 17994
imp 17995 92
all 17996
imp 17997 92
* 0 17994
+ 17999 130
= 20 18000
imp 18001 92
all 18002
imp 18003 92
imp 18004 92
imp 17998 18005
imp 18006 92
= 525 13834
imp 18008 92
all 18009
imp 18010 92
imp 18011 14462
all 18012
all 18013
all 18014
imp 18015 92
imp 18007 18016
imp 18017 92
imp 18018 92
imp 1691 18019
imp 18020 92
imp 18021 92
all 18022
imp 18023 92
imp 18024 92
all 18025
imp 18026 92
imp 17991 18027
imp 17971 18028
all 18029
imp 1519 17518
imp 18031 92
imp 18032 92
imp 1691 18033
imp 18034 92
imp 18035 92
all 18036
imp 18037 92
imp 18038 92
all 18039
imp 18040 92
imp 1805 16978
all 18042
all 18043
all 18044
imp 18045 92
imp 1800 18046
imp 18047 92
imp 18048 92
imp 1691 18049
imp 18050 92
imp 18051 92
all 18052
imp 18053 92
imp 18054 92
all 18055
imp 18056 92
imp 1894 18057
imp 18041 18058
all 18059
all 18060
spec 1968 20 3321
spec 18061 28 18062
spec 18030 8 18063
spec 17939 8 18064
mp 2560 18065 3321
+ 17747 0
= 18067 153
imp 18068 92
all 18069
imp 18070 92
spec 199 28 3321
= 131 153
imp 18073 92
all 18074
imp 18075 92
= 18067 130
imp 18077 92
all 18078
imp 18079 92
+ 13673 0
= 18081 145
imp 18082 92
all 18083
imp 18084 92
= 18081 8
imp 18086 92
all 18087
imp 18088 92
imp 1234 18089
imp 18085 18090
+ 2524 0
= 18092 20
imp 18093 92
all 18094
imp 18095 92
= 18092 8
imp 18097 92
all 18098
imp 18099 92
imp 126 18100
imp 18096 18101
all 18102
spec 143 17745 3321
spec 18103 20 18104
spec 18091 28 18105
= 17881 8
imp 18107 92
all 18108
imp 18109 92
imp 210 18089
imp 18110 18111
spec 592 17745 3321
spec 18112 20 18113
mp 17832 3321 3321
intro 18115
intro 18116
mp 17838 3321 18117
intro 18118
dne 18119
mp 17832 18114 18120
mp 2102 18121 3321
mp 18080 18106 18122
= 28 28
spec 18074 0 3321
refl 28
law 18126
mp 18124 18125 18127
intro 18128
mp 18076 18123 18129
mp 18071 18072 18130
intro 18131
mp 17839 18132 3321
intro 18133
dne 18134
intro 18135
mp 17842 3321 18136
intro 13604
mp 17845 18137 18138
intro 18139
mp 17848 18066 18140
subst 17554 17745 17746 17827 18141
intro 18142
gen 18143
mp 17685 17744 18144
intro 18145
intro 18146
gen 18147
gen 18148
mp 2565 17647 18149
intro 18150
imp 3072 16978
all 18152
all 18153
all 18154
imp 18155 92
imp 11528 18156
imp 18157 92
imp 18158 92
imp 1691 18159
imp 18160 92
imp 18161 92
all 18162
imp 18163 92
imp 18164 92
all 18165
= 145 130
= 504 145
* 3513 130
s 18169
= 2753 18170
imp 18171 92
all 18172
imp 18173 92
* 0 18170
+ 18175 761
= 145 18176
imp 18177 92
all 18178
imp 18179 92
imp 18180 92
imp 18174 18181
imp 18182 92
= 5808 1288
imp 18184 92
all 18185
imp 18186 92
* 1801 145
s 18188
= 5846 18189
imp 18190 92
all 18191
imp 18192 92
* 0 18189
+ 18194 1143
= 504 18195
imp 18196 92
all 18197
imp 18198 92
imp 18199 92
imp 18193 18200
imp 18201 92
* 1801 20
s 18203
= 10 18204
imp 18205 92
all 18206
imp 18207 92
* 0 18204
+ 18209 8
= 130 18210
imp 18211 92
all 18212
imp 18213 92
imp 18214 92
imp 18208 18215
imp 18216 92
imp 18217 7812
imp 18202 18218
imp 18187 18219
= 187 11047
imp 18221 92
all 18222
imp 18223 92
+ 11052 20
= 761 18225
imp 18226 92
all 18227
imp 18228 92
imp 18229 92
imp 18224 18230
imp 18231 92
* 5205 130
s 18233
= 10 18234
imp 18235 92
all 18236
imp 18237 92
* 0 18234
+ 18239 8
= 145 18240
imp 18241 92
all 18242
imp 18243 92
imp 18244 92
imp 18238 18245
imp 18246 92
imp 18247 122
imp 18232 18248
imp 11064 18249
all 18250
= 131 2716
imp 18252 92
all 18253
imp 18254 92
imp 11260 1224
imp 18255 18256
all 18257
all 18258
= 187 11262
imp 18260 92
all 18261
imp 18262 92
+ 11267 20
= 1143 18264
imp 18265 92
all 18266
imp 18267 92
imp 18268 92
imp 18263 18269
imp 18270 92
imp 1711 122
imp 18271 18272
imp 3072 18273
all 18274
all 18275
imp 18259 18276
all 18277
= 5 1321
imp 18279 92
all 18280
imp 18281 92
= 187 9838
imp 18283 92
all 18284
imp 18285 92
* 0 9838
+ 18287 20
= 761 18288
imp 18289 92
all 18290
imp 18291 92
imp 18292 92
imp 18286 18293
imp 18294 92
imp 18295 5412
imp 18282 18296
all 18297
all 18298
ind 18259
= 10 9838
imp 18301 92
all 18302
imp 18303 92
+ 18287 8
= 761 18305
imp 18306 92
all 18307
imp 18308 92
imp 18309 92
imp 18304 18310
imp 18311 92
imp 18312 122
imp 18295 18313
all 18314
spec 12013 1 12027
spec 18315 0 18316
spec 5442 1 18317
mp 5411 18318 3321
mp 11293 18319 3321
subst 389 0 1 18320 3768
= 252 9838
imp 18322 92
all 18323
imp 18324 92
+ 18287 1
= 761 18326
imp 18327 92
all 18328
imp 18329 92
imp 18330 92
imp 18325 18331
imp 18332 92
= 525 9805
imp 18334 92
all 18335
imp 18336 92
* 0 9805
+ 18338 130
= 1143 18339
imp 18340 92
all 18341
imp 18342 92
imp 18343 92
imp 18337 18344
imp 18345 92
= 10 9805
imp 18347 92
all 18348
imp 18349 92
+ 18338 8
= 1143 18351
imp 18352 92
all 18353
imp 18354 92
imp 18355 92
imp 18350 18356
imp 18357 92
imp 18358 546
imp 18346 18359
= 187 9815
imp 18361 92
all 18362
imp 18363 92
* 0 9815
+ 18365 20
= 1288 18366
imp 18367 92
all 18368
imp 18369 92
imp 18370 92
imp 18364 18371
imp 18372 92
= 10 9815
imp 18374 92
all 18375
imp 18376 92
+ 18365 8
= 1288 18378
imp 18379 92
all 18380
imp 18381 92
imp 18382 92
imp 18377 18383
imp 18384 92
imp 18385 122
imp 18373 18386
all 18387
= 10 10552
imp 18389 92
all 18390
imp 18391 92
+ 10557 8
= 1321 18393
imp 18394 92
all 18395
imp 18396 92
imp 18397 92
imp 18392 18398
imp 18399 92
imp 18400 122
imp 10565 18401
all 18402
all 18403
= 2716 1216
imp 18405 92
all 18406
imp 18407 92
imp 18408 92
imp 1215 18409
imp 18410 92
imp 18411 122
imp 10633 18412
all 18413
all 18414
all 18415
spec 1229 504 3321
spec 18416 145 18417
spec 18404 1 18418
spec 18388 8 18419
spec 18360 1 18420
mp 18295 18421 3321
mp 18333 18422 3321
subst 546 1 0 18321 18423
intro 18424
intro 18425
intro 18426
gen 18427
gen 18428
mp 18299 18300 18429
* 502 1143
s 18431
= 10 18432
imp 18433 92
all 18434
imp 18435 92
* 0 18432
+ 18437 8
= 1288 18438
imp 18439 92
all 18440
imp 18441 92
imp 18442 92
imp 18436 18443
imp 18444 92
imp 18445 92
all 18446
imp 1330 92
all 18448
imp 18449 92
= 2716 963
imp 18451 92
all 18452
imp 18453 92
imp 18454 92
imp 952 18455
imp 18456 92
imp 18457 92
all 18458
imp 18459 92
all 18460
spec 980 761 3321
spec 18461 504 18462
spec 18450 20 18463
= 10 5709
imp 18465 92
all 18466
imp 18467 92
+ 5714 8
= 1143 18469
imp 18470 92
all 18471
imp 18472 92
imp 18473 92
imp 18468 18474
imp 18475 92
imp 18476 92
all 18477
imp 1297 92
all 18479
imp 18480 92
= 1321 963
imp 18482 92
all 18483
imp 18484 92
imp 18485 92
imp 952 18486
imp 18487 92
imp 18488 92
all 18489
imp 18490 92
all 18491
spec 980 504 3321
spec 18492 145 18493
spec 18481 130 18494
= 5738 9414
imp 18496 92
all 18497
imp 18498 92
= 505 891
imp 18500 92
all 18501
imp 18502 92
imp 18503 92
imp 18499 18504
imp 18505 92
imp 18506 92
imp 11660 18504
imp 18508 92
imp 18509 92
= 20 4611
imp 18509 18511
imp 18510 546
imp 18513 92
imp 18512 18514
= 525 5724
imp 18516 92
all 18517
imp 18518 92
+ 5729 130
= 1143 18520
imp 18521 92
all 18522
imp 18523 92
imp 18524 92
imp 18519 18525
imp 18526 92
= 2753 7709
imp 18528 92
all 18529
imp 18530 92
= 10990 7664
imp 18532 92
all 18533
imp 18534 92
= 1403 891
imp 18536 92
all 18537
imp 18538 92
imp 18539 92
imp 18535 18540
imp 18541 92
imp 18542 10996
imp 18542 92
imp 18544 389
imp 18545 92
imp 18543 18546
imp 18547 92
imp 10989 18548
imp 10974 18549
imp 18531 18550
= 5846 7664
imp 18552 92
all 18553
imp 18554 92
* 3513 1288
s 18556
= 187 18557
imp 18558 92
all 18559
imp 18560 92
* 0 18557
+ 18562 20
= 1321 18563
imp 18564 92
all 18565
imp 18566 92
imp 18567 92
imp 18561 18568
imp 18569 92
* 4614 1288
s 18571
= 10 18572
imp 18573 92
all 18574
imp 18575 92
* 0 18572
+ 18577 8
= 1321 18578
imp 18579 92
all 18580
imp 18581 92
imp 18582 92
imp 18576 18583
imp 18584 92
* 3513 0
= 18586 9047
imp 18587 92
all 18588
imp 18589 92
= 3513 891
imp 18591 92
all 18592
imp 18593 92
imp 18594 92
imp 18590 18595
imp 18596 92
+ 8 1403
= 0 18598
imp 18597 18599
imp 18597 92
imp 18601 389
imp 18602 92
imp 18600 18603
imp 18604 92
imp 18585 18605
imp 18570 18606
imp 18555 18607
all 18608
* 264 1321
s 18610
= 187 18611
imp 18612 92
all 18613
imp 18614 92
* 0 18611
+ 18616 20
= 2716 18617
imp 18618 92
all 18619
imp 18620 92
imp 18621 92
imp 18615 18622
imp 18623 92
* 1696 1321
s 18625
= 10 18626
imp 18627 92
all 18628
imp 18629 92
* 0 18626
+ 18631 8
= 2716 18632
imp 18633 92
all 18634
imp 18635 92
imp 18636 92
imp 18630 18637
imp 18638 92
imp 10696 1886
imp 18640 92
imp 18641 1717
imp 18641 92
imp 18643 389
imp 18644 92
imp 18642 18645
imp 18646 92
imp 18639 18647
imp 18624 18648
imp 10692 18649
all 18650
all 18651
spec 18652 145 3321
spec 18609 0 18653
spec 18551 20 18654
mp 11656 18655 3321
mp 18476 18656 3321
mp 18527 18657 3321
mp 18513 3321 3321
intro 18659
intro 18660
mp 18515 18658 18661
intro 18662
dne 18663
imp 18499 11660
imp 11660 18499
imp 18666 92
imp 18665 18667
* 387 7664
= 62 18669
imp 18670 92
all 18671
imp 18672 92
= 62 7664
imp 18674 92
all 18675
imp 18676 92
imp 18673 18677
imp 18677 18673
imp 18679 92
imp 18678 18680
imp 18681 92
imp 895 18682
spec 2499 5176 3321
spec 18683 502 18684
mp 18503 3321 3321
intro 18686
intro 18687
mp 18508 3321 18688
intro 18689
dne 18690
mp 18503 18685 18691
mp 18666 3321 3321
intro 18693
intro 18694
mp 18668 18692 18695
intro 18696
dne 18697
mp 11660 3321 3321
intro 18699
intro 18700
mp 18508 3321 18701
intro 18702
dne 18703
mp 11660 18698 18704
mp 18499 3321 18705
mp 18503 18706 18691
intro 18707
mp 18506 3321 18708
intro 18709
mp 18510 18664 18710
subst 344 20 0 18711 6016
* 505 1288
s 18713
= 187 18714
imp 18715 92
all 18716
imp 18717 92
* 0 18714
+ 18719 20
= 1321 18720
imp 18721 92
all 18722
imp 18723 92
imp 18724 92
imp 18718 18725
imp 18726 92
= 3028 5176
imp 18728 92
all 18729
imp 18730 92
= 3060 7709
imp 18732 92
all 18733
imp 18734 92
* 1403 1321
s 18736
= 525 18737
imp 18738 92
all 18739
imp 18740 92
* 0 18737
+ 18742 130
= 2716 18743
imp 18744 92
all 18745
imp 18746 92
imp 18747 92
imp 18741 18748
imp 18749 92
= 10 10961
imp 18751 92
all 18752
imp 18753 92
+ 10966 8
= 1288 18755
imp 18756 92
all 18757
imp 18758 92
imp 18759 92
imp 18754 18760
imp 18761 92
imp 18762 546
imp 18750 18763
imp 18735 18764
= 7488 7664
imp 18766 92
all 18767
imp 18768 92
* 3513 2716
s 18770
= 187 18771
imp 18772 92
all 18773
imp 18774 92
* 0 18771
+ 18776 20
= 3073 18777
imp 18778 92
all 18779
imp 18780 92
imp 18781 92
imp 18775 18782
imp 18783 92
= 10 18557
imp 18785 92
all 18786
imp 18787 92
+ 18562 8
= 1321 18789
imp 18790 92
all 18791
imp 18792 92
imp 18793 92
imp 18788 18794
imp 18795 92
imp 18796 122
imp 18784 18797
imp 18769 18798
all 18799
spec 18800 8 3321
spec 18765 0 18801
= 3060 1403
imp 18803 92
all 18804
imp 18805 92
= 2753 8
imp 18807 92
all 18808
imp 18809 92
imp 18810 6060
imp 18806 18811
spec 9658 502 9659
spec 18812 3073 18813
spec 120 145 3321
mp 10867 18814 18815
mp 11656 18816 3321
mp 18731 18802 18817
mp 18727 18818 3321
mp 18476 18819 3321
subst 546 0 20 18712 18820
= 130 5743
imp 18506 18822
imp 18507 545
imp 18824 92
imp 18823 18825
* 1785 1288
s 18827
= 503 18828
imp 18829 92
all 18830
imp 18831 92
* 0 18828
+ 18833 145
= 1321 18834
imp 18835 92
all 18836
imp 18837 92
imp 18838 92
imp 18832 18839
imp 18840 92
* 4565 1321
s 18842
= 10 18843
imp 18844 92
all 18845
imp 18846 92
* 0 18843
+ 18848 8
= 2716 18849
imp 18850 92
all 18851
imp 18852 92
imp 18853 92
imp 18847 18854
imp 18855 92
= 10990 18669
imp 18857 92
all 18858
imp 18859 92
imp 18860 18540
imp 18861 92
+ 20 505
= 0 18863
imp 18862 18864
imp 18862 92
imp 18866 364
imp 18867 92
imp 18865 18868
imp 18869 92
imp 18856 18870
imp 18750 18871
imp 18531 18872
* 4614 2716
s 18874
= 10 18875
imp 18876 92
all 18877
imp 18878 92
* 0 18875
+ 18880 8
= 3073 18881
imp 18882 92
all 18883
imp 18884 92
imp 18885 92
imp 18879 18886
imp 18887 92
* 387 9047
= 18586 18889
imp 18890 92
all 18891
imp 18892 92
imp 18893 18595
imp 18894 92
imp 18895 18599
imp 18895 92
imp 18897 389
imp 18898 92
imp 18896 18899
imp 18900 92
imp 18888 18901
imp 18784 18902
imp 18555 18903
all 18904
* 264 3073
s 18906
= 187 18907
imp 18908 92
all 18909
imp 18910 92
* 0 18907
+ 18912 20
= 5176 18913
imp 18914 92
all 18915
imp 18916 92
imp 18917 92
imp 18911 18918
imp 18919 92
* 1696 3073
s 18921
= 10 18922
imp 18923 92
all 18924
imp 18925 92
* 0 18922
+ 18927 8
= 5176 18928
imp 18929 92
all 18930
imp 18931 92
imp 18932 92
imp 18926 18933
imp 18934 92
* 387 9324
= 269 18936
imp 18937 92
all 18938
imp 18939 92
imp 18940 1886
imp 18941 92
imp 18942 1717
imp 18942 92
imp 18944 389
imp 18945 92
imp 18943 18946
imp 18947 92
imp 18935 18948
imp 18920 18949
imp 10692 18950
all 18951
all 18952
spec 18953 145 3321
spec 18905 8 18954
spec 18873 130 18955
mp 11656 18956 3321
mp 18727 18957 3321
mp 18841 18958 3321
mp 18824 3321 3321
intro 18960
intro 18961
mp 18826 18959 18962
intro 18963
dne 18964
mp 18507 18965 3321
subst 6467 8 20 18821 18966
mp 16744 3321 18967
intro 18968
= 18863 0
mp 18512 3321 3321
intro 18971
intro 18972
mp 18515 18658 18973
intro 18974
dne 18975
mp 18505 3321 18688
intro 18977
dne 18978
mp 18503 18685 18979
mp 18665 3321 3321
intro 18981
intro 18982
mp 18668 18980 18983
intro 18984
dne 18985
mp 18499 3321 3321
intro 18987
intro 18988
mp 18505 3321 18989
intro 18990
dne 18991
mp 18499 18986 18992
mp 11660 3321 18993
mp 18503 18994 18979
intro 18995
mp 18509 18976 18996
subst 344 20 4611 18997 6016
+ 0 505
= 18863 18999
refl 5743
law 19001
subst 19000 8 0 18820 19002
subst 18970 4611 20 18998 19003
mp 18823 3321 3321
intro 19005
intro 19006
mp 18826 18959 19007
intro 19008
dne 19009
mp 18506 19010 3321
subst 6467 5743 20 19004 19011
mp 16744 3321 19012
intro 19013
mp 18507 18969 19014
intro 19015
dne 19016
mp 16744 3321 19017
intro 19018
gen 19019
mp 18478 18495 19020
intro 19021
dne 19022
mp 40 3321 19023
intro 19024
gen 19025
mp 18447 18464 19026
intro 19027
dne 19028
intro 19029
intro 19030
intro 19031
gen 19032
gen 19033
intro 19034
gen 19035
mp 18278 18430 19036
spec 18259 761 19037
spec 18251 504 19038
spec 18220 145 19039
spec 110 761 3321
mp 9719 19040 19041
mp 18183 19042 3321
mp 11528 19043 3321
intro 19044
mp 18155 3321 3321
intro 19046
intro 19047
mp 18157 3321 19048
intro 19049
dne 19050
mp 18155 19045 19051
intro 19052
mp 11528 3321 3321
intro 19054
intro 19055
mp 18157 3321 19056
intro 19057
dne 19058
mp 11528 19053 19059
intro 19060
mp 18158 3321 3321
intro 19062
intro 19063
mp 18160 3321 19064
intro 19065
dne 19066
mp 18158 19061 19067
intro 19068
mp 18160 3321 6114
intro 19070
dne 19071
mp 1691 19069 19072
intro 19073
mp 18161 19074 3321
mp 18168 3321 19075
intro 19076
gen 19077
mp 18163 3321 19078
intro 19079
dne 19080
mp 18167 3321 19081
intro 19082
gen 19083
mp 18166 3321 19084
intro 19085
dne 19086
intro 19087
mp 2504 3321 3321
intro 19089
intro 19090
mp 2506 3321 19091
intro 19092
dne 19093
mp 2504 19088 19094
intro 19095
mp 1519 3321 3321
intro 19097
intro 19098
mp 2506 3321 19099
intro 19100
dne 19101
mp 1519 19096 19102
intro 19103
mp 2507 3321 3321
intro 19105
intro 19106
mp 2509 3321 19107
intro 19108
dne 19109
mp 2507 19104 19110
intro 19111
mp 2509 3321 6114
intro 19113
dne 19114
mp 1691 19112 19115
intro 19116
mp 2510 19117 3321
mp 16744 3321 19118
intro 19119
gen 19120
mp 2512 3321 19121
intro 19122
dne 19123
mp 40 3321 19124
intro 19125
gen 19126
mp 2515 3321 19127
intro 19128
dne 19129
intro 19130
intro 19131
gen 19132
gen 19133
gen 19134
gen 19135
mp 2521 18151 19136
intro 19137
= 62 14690
imp 19139 92
all 19140
imp 19141 92
imp 19142 932
imp 932 19142
imp 19144 92
imp 19143 19145
= 62 6373
imp 19147 92
all 19148
imp 19149 92
imp 19150 1053
imp 1053 19150
imp 19152 92
imp 19151 19153
imp 19154 92
imp 2481 19155
= 62 164
imp 19157 92
all 19158
imp 19159 92
imp 19160 1126
imp 1126 19160
imp 19162 92
imp 19161 19163
imp 19164 92
imp 2429 19165
all 19166
spec 2441 8 3321
spec 19167 387 19168
spec 19156 0 19169
spec 2486 0 3321
mp 2483 3321 3321
intro 19172
intro 19173
mp 2485 19171 19174
intro 19175
dne 19176
mp 895 19177 3321
mp 2481 19170 19178
mp 19143 3321 3321
intro 19180
intro 19181
mp 19146 19179 19182
intro 19183
dne 19184
= 0 14690
subst 19186 1486 6171 15064 15062
subst 6646 6171 1486 19187 15150
subst 471 876 1486 19188 3321
mp 19142 19185 19189
intro 19190
mp 2493 3321 19191
= 0 2488
subst 19193 876 6171 15150 6747
subst 15033 6171 876 19194 15064
= 73 166
imp 19196 92
all 19197
imp 19198 92
imp 821 19199
spec 923 0 3321
spec 922 8 19201
spec 19200 387 19202
mp 932 19203 3321
subst 471 1486 876 19195 19204
intro 19205
mp 2494 19192 19206
intro 19207
intro 19208
gen 19209
gen 19210
mp 2500 19138 19211
intro 19212
spec 2477 0 3321
mp 2473 3321 3321
intro 19215
intro 19216
mp 2476 19214 19217
intro 19218
dne 19219
spec 2444 0 3321
spec 2443 387 19221
mp 2481 19222 3321
mp 2472 19220 19223
intro 19224
mp 2482 3321 19225
imp 2472 2481
spec 2444 387 3321
spec 19227 0 19228
mp 2474 3321 3321
intro 19230
intro 19231
mp 2476 19214 19232
intro 19233
dne 19234
mp 895 19235 3321
mp 2472 19229 19236
intro 19237
mp 2483 19226 19238
intro 19239
gen 19240
mp 2487 19213 19241
intro 19242
= 54 387
imp 3188 10164
spec 207 54 3321
spec 19245 387 19246
+ 387 1
= 19248 387
spec 8238 1 3321
= 19248 0
= 19248 2
refl 19248
law 19253
subst 19252 387 3985 4045 19254
subst 19251 8040 3985 8044 19255
subst 19251 3985 387 6652 19256
mp 19249 19250 19257
intro 19258
mp 8240 19247 19259
= 399 387
imp 19261 92
all 19262
imp 19263 92
spec 2471 387 3321
spec 95 387 3321
mp 19264 19265 19266
spec 430 0 3321
mp 426 3321 3321
intro 19269
intro 19270
mp 429 19268 19271
intro 19272
dne 19273
mp 421 19274 3321
mp 425 19267 19275
subst 6649 387 54 19276 6651
mp 19244 19260 19277
intro 19278
mp 867 6147 19279
intro 19280
mp 2473 3321 19281
imp 2470 2427
all 19283
+ 6308 54
+ 1486 54
= 19286 0
subst 364 8 891 3321 13604
= 19286 6182
refl 19285
law 19290
subst 19289 6308 417 6357 19291
subst 19287 6177 6174 6198 19292
subst 19287 6174 891 6229 19293
subst 19287 891 8 19288 19294
+ 14690 54
= 62 19296
imp 19297 92
all 19298
imp 19299 92
imp 19300 2479
all 19301
+ 6373 54
= 62 19303
imp 19304 92
all 19305
imp 19306 92
imp 19307 2404
all 19308
imp 19307 412
imp 932 19310
all 19311
imp 19309 19312
spec 2444 19285 3321
spec 19313 387 19314
spec 2465 0 3321
spec 2464 387 19316
mp 19302 19315 19317
subst 2472 19285 8 19295 19318
mp 19284 3321 19319
intro 19320
gen 19321
mp 894 3321 19322
intro 19323
dne 19324
intro 19325
mp 2474 19282 19326
intro 19327
gen 19328
mp 2478 19243 19329
intro 19330
spec 2456 0 3321
= 73 530
imp 19333 92
all 19334
imp 19335 92
+ 530 8
= 73 19337
imp 19338 92
all 19339
imp 19340 92
imp 19341 471
imp 19336 19342
spec 452 0 3321
spec 451 72 19344
spec 19343 54 19345
= 0 312
refl 72
law 19348
subst 19347 72 3962 4024 19349
spec 19200 20 19202
mp 932 19351 3321
subst 471 3962 72 19350 19352
mp 2433 19346 19353
mp 2462 19354 3321
mp 2414 19332 19355
intro 19356
intro 19357
gen 19358
gen 19359
gen 19360
mp 2466 19331 19361
intro 19362
spec 2454 0 3321
spec 2453 54 19364
mp 2414 19365 3321
spec 100 0 3321
mp 100 19366 19367
intro 19368
gen 19369
mp 2457 19363 19370
intro 19371
imp 928 546
imp 139 19373
spec 232 8 3321
spec 19374 0 19375
mp 471 12531 3321
mp 210 19377 3321
mp 126 19376 19378
spec 591 8 10200
mp 932 19380 3321
mp 2522 19381 3321
mp 222 19379 19382
mp 122 3321 19383
intro 19384
subst 364 8 1 3321 13604
subst 122 1 8 19386 3321
intro 19387
= 51 20
imp 19389 92
all 19390
imp 19391 92
spec 2450 8 3321
subst 1053 0 1 3321 3321
mp 19392 19393 19394
mp 302 19388 19395
subst 389 0 8 19396 3768
mp 122 3321 19397
intro 19398
mp 210 19385 19399
intro 19400
dne 19401
mp 122 3321 19402
intro 19403
subst 546 1 0 3769 3321
intro 19405
spec 2450 0 3321
subst 932 8 1 3321 3321
mp 2449 19407 19408
mp 209 19406 19409
mp 122 3321 19410
intro 19411
mp 2522 19404 19412
intro 19413
dne 19414
intro 19415
intro 19416
gen 19417
gen 19418
mp 2455 19372 19419
intro 19420
spec 52 0 3321
= 0 708
refl 51
law 19424
subst 19423 51 8 3321 19425
subst 546 51 1 19422 19426
mp 302 3321 19427
intro 19428
gen 19429
mp 2448 3321 19430
intro 19431
dne 19432
intro 19433
gen 19434
mp 2451 19421 19435
intro 19436
imp 1126 2427
spec 19438 0 3321
mp 1053 19439 3321
mp 932 19440 3321
intro 19441
intro 19442
gen 19443
intro 19444
gen 19445
gen 19446
mp 2445 19437 19447
intro 19448
= 62 166
imp 19450 92
all 19451
imp 19452 92
imp 1053 2414
imp 932 19454
all 19455
imp 19456 92
imp 2410 19457
imp 19458 92
imp 19459 92
imp 100 19460
imp 19461 92
= 58 130
imp 19463 92
all 19464
imp 19465 92
imp 1126 2414
imp 1053 19467
all 19468
imp 19469 92
imp 19466 19470
imp 19471 92
imp 19472 92
imp 2410 19473
imp 19474 92
= 62 530
imp 19476 92
all 19477
imp 19478 92
= 62 7814
imp 19480 92
all 19481
imp 19482 92
imp 19479 19483
imp 19160 19484
imp 19475 19485
= 58 145
imp 19487 92
all 19488
imp 19489 92
imp 1009 2414
imp 1126 19491
all 19492
imp 19493 92
imp 19490 19494
imp 19495 92
imp 19496 92
imp 19466 19497
imp 19498 92
= 62 4311
imp 19500 92
all 19501
imp 19502 92
imp 2387 19503
imp 2392 19504
imp 19499 19505
all 19506
imp 2368 1126
imp 1009 19508
all 19509
imp 19510 92
imp 2360 19511
imp 19512 92
imp 19513 92
imp 2364 19514
imp 19515 92
imp 2382 2392
imp 2387 19517
imp 19516 19518
all 19519
all 19520
spec 2399 0 3321
spec 2398 8 19522
spec 19521 54 19523
spec 19507 20 19524
spec 19486 0 19525
spec 2425 0 3321
spec 2424 8 19527
mp 2429 19528 3321
mp 19462 19526 19529
= 4199 73
spec 19451 20 3321
= 0 166
spec 4022 0 4023
refl 73
law 19535
subst 19533 73 4199 19534 19536
mp 19531 19532 19537
intro 19538
mp 19453 19530 19539
mp 2433 19540 3321
subst 471 4311 20 4323 19541
intro 19542
mp 2434 3321 19543
= 73 475
imp 19545 92
all 19546
imp 19547 92
imp 3110 19548
spec 922 20 19201
spec 19549 8 19550
mp 1053 19551 3321
intro 19552
mp 2435 19544 19553
intro 19554
intro 19555
gen 19556
gen 19557
gen 19558
mp 2442 19449 19559
intro 19560
spec 100 8 3321
mp 2410 3321 19562
mp 100 3321 19367
spec 2402 0 3321
spec 2401 54 19565
mp 412 19566 19441
intro 19567
intro 19568
gen 19569
mp 2417 19564 19570
intro 19571
mp 2420 19563 19572
intro 19573
intro 19574
gen 19575
gen 19576
mp 2426 19561 19577
intro 19578
spec 95 8 3321
subst 448 8 0 3321 19580
intro 19581
gen 19582
gen 19583
mp 2403 19579 19584
intro 19585
= 62 15796
imp 19587 92
all 19588
imp 19589 92
= 62 1411
imp 19591 92
all 19592
imp 19593 92
= 62 2699
imp 19595 92
all 19596
imp 19597 92
= 62 4512
imp 19599 92
all 19600
imp 19601 92
imp 19602 932
imp 19598 19603
all 19604
imp 19605 92
imp 19594 19606
imp 19607 92
imp 19608 92
imp 19590 19609
imp 19610 92
imp 19611 92
all 19612
= 62 14498
imp 19614 92
all 19615
imp 19616 92
imp 19617 2260
all 19618
imp 19619 92
imp 932 19620
imp 19621 92
imp 19622 92
imp 19598 19623
imp 19624 92
imp 19625 92
all 19626
imp 19627 92
spec 2355 13613 3321
spec 19628 14045 19629
= 73 4105
imp 19631 92
all 19632
imp 19633 92
= 346 1411
imp 19635 92
all 19636
imp 19637 92
= 346 15796
imp 19639 92
all 19640
imp 19641 92
mp 19608 3321 3321
intro 19643
intro 19644
mp 19610 3321 19645
intro 19646
dne 19647
mp 19605 3321 3321
intro 19649
intro 19650
mp 19607 19648 19651
intro 19652
dne 19653
spec 19604 20 19654
= 2378 2378
spec 19640 504 3321
refl 2378
law 19658
mp 19656 19657 19659
intro 19660
mp 19642 19655 19661
= 2383 2383
spec 19636 145 3321
refl 2383
law 19665
mp 19663 19664 19666
intro 19667
mp 19638 19662 19668
= 346 8799
imp 19670 92
all 19671
imp 19672 92
= 73 8799
imp 19674 92
all 19675
imp 19676 92
imp 448 6909
imp 2285 19678
= 598 20
imp 19680 92
all 19681
imp 19682 92
imp 471 12798
imp 19683 19684
all 19685
spec 2007 20 3321
spec 19686 8 19687
spec 19679 4105 19688
= 346 4512
imp 19690 92
all 19691
imp 19692 92
= 346 2699
imp 19694 92
all 19695
imp 19696 92
* 504 1143
= 62 19698
imp 19699 92
all 19700
imp 19701 92
imp 19702 1053
imp 19617 19703
= 73 4512
imp 19705 92
all 19706
imp 19707 92
all 19704
imp 19709 92
imp 19708 19710
= 73 2699
imp 19712 92
all 19713
imp 19714 92
imp 19711 92
imp 19716 92
imp 19715 19717
mp 19716 3321 3321
intro 19719
intro 19720
mp 19718 3321 19721
intro 19722
dne 19723
mp 19709 3321 3321
intro 19725
intro 19726
mp 19711 19724 19727
intro 19728
dne 19729
spec 19704 20 19730
mp 19697 19731 3321
mp 19693 19732 3321
mp 440 19689 19733
= 62 8514
imp 19735 92
all 19736
imp 19737 92
* 504 20
* 19739 0
= 19740 595
imp 19741 92
all 19742
imp 19743 92
imp 471 19744
* 761 20
* 19746 0
= 19747 762
imp 19748 92
all 19749
imp 19750 92
imp 471 19751
all 19752
spec 2115 130 3321
spec 19753 0 19754
spec 19745 145 19755
imp 5028 2368
imp 9575 19757
= 598 761
imp 19759 92
all 19760
imp 19761 92
all 19758
imp 19763 92
imp 19762 19764
= 598 1143
imp 19766 92
all 19767
imp 19768 92
imp 19765 92
imp 19770 92
imp 19769 19771
mp 19770 3321 3321
intro 19773
intro 19774
mp 19772 3321 19775
intro 19776
dne 19777
mp 19763 3321 3321
intro 19779
intro 19780
mp 19765 19778 19781
intro 19782
dne 19783
spec 19758 0 19784
= 13626 2699
imp 19786 92
all 19787
imp 19788 92
imp 19744 471
imp 5303 19790
imp 19751 471
imp 16968 19792
all 19793
spec 2111 130 3321
spec 19794 0 19795
spec 19791 761 19796
mp 2640 19797 3321
= 0 475
subst 19799 346 8 3321 13226
mp 19715 3321 3321
intro 19801
intro 19802
mp 19718 3321 19803
intro 19804
dne 19805
subst 19617 8 346 19800 19806
mp 19789 19798 19807
mp 5028 19785 19808
= 13626 4512
imp 19810 92
all 19811
imp 19812 92
spec 19791 504 19796
mp 2640 19814 3321
mp 19708 3321 3321
intro 19816
intro 19817
mp 19711 19724 19818
intro 19819
dne 19820
subst 19702 8 346 19800 19821
mp 19813 19815 19822
mp 2368 19809 19823
mp 1009 19756 19824
subst 19738 346 8 3321 19825
mp 19677 19734 19826
mp 19673 3321 19827
intro 19828
gen 19829
mp 447 19669 19830
intro 19831
dne 19832
mp 19634 3321 19833
intro 19834
gen 19835
mp 19613 19630 19836
intro 19837
dne 19838
mp 2392 3321 19839
intro 19840
= 0 2388
= 1663 1
spec 52 20 3321
subst 19843 1 8 19386 19844
subst 19842 3962 1 19845 6919
spec 105 0 3321
subst 471 1 3962 19846 19847
mp 2392 3321 19848
intro 19849
mp 2522 19841 19850
intro 19851
dne 19852
intro 19853
intro 19854
intro 19855
gen 19856
gen 19857
gen 19858
gen 19859
gen 19860
mp 2400 19586 19861
intro 19862
= 28 20
imp 19864 92
all 19865
imp 19866 92
= 131 130
imp 19868 92
all 19869
imp 19870 92
imp 1009 2260
all 19872
imp 19873 92
imp 932 19874
imp 19875 92
imp 19876 92
imp 1126 19877
imp 19878 92
imp 19879 92
all 19880
imp 19881 92
imp 19871 19882
= 28 145
imp 19884 92
all 19885
imp 19886 92
imp 19887 2350
all 19888
spec 2353 8 3321
spec 19889 8 19890
spec 19883 0 19891
spec 110 8 3321
mp 19867 19892 19893
gen 19894
gen 19895
mp 2356 19863 19896
intro 19897
= 28 264
imp 19899 92
all 19900
imp 19901 92
imp 19902 2350
all 19903
all 19904
imp 2353 19905
all 19906
= 28 1
imp 19908 92
all 19909
imp 19910 92
imp 19911 2350
all 19912
all 19913
ind 2353
imp 1053 2250
all 19916
imp 19917 92
imp 95 19918
imp 19919 92
imp 19920 92
imp 932 19921
imp 19922 92
spec 2348 0 3321
imp 13393 92
all 19925
imp 19926 92
imp 1053 1053
imp 932 19928
all 19929
imp 19930 92
imp 19927 19931
imp 19932 92
imp 19933 92
imp 471 19934
imp 19935 92
spec 435 8 3321
mp 19911 19937 3321
subst 364 8 1 19938 13604
spec 2258 0 3321
subst 19936 1 8 19939 19940
mp 19923 19924 19941
intro 19942
intro 19943
gen 19944
gen 19945
mp 19914 19915 19946
imp 301 389
= 347 20
imp 19949 92
all 19950
imp 19951 92
imp 19952 92
imp 286 19953
imp 19954 92
imp 307 19955
imp 19956 92
imp 19948 19957
imp 19958 92
imp 19959 92
all 19960
spec 385 0 3321
spec 384 8 19962
imp 2341 92
all 19964
imp 19965 92
imp 2308 92
all 19967
= 28 504
imp 19969 92
all 19970
imp 19971 92
imp 19972 2350
imp 5313 2350
all 19974
spec 19975 0 3321
spec 19973 20 19976
= 10 502
imp 19978 92
all 19979
imp 19980 92
spec 249 130 6639
= 131 502
imp 19983 92
all 19984
imp 19985 92
imp 1234 204
imp 2321 19987
spec 10098 20 10099
spec 19988 264 19989
mp 19956 3321 3321
intro 19991
intro 19992
mp 19958 3321 19993
intro 19994
dne 19995
mp 307 19996 5961
mp 286 3321 3321
intro 19998
intro 19999
mp 19954 19997 20000
intro 20001
dne 20002
mp 286 19990 20003
mp 19986 20004 3321
mp 19981 19982 20005
mp 1005 19977 20006
imp 2368 2292
all 20008
imp 20009 92
imp 1126 20010
imp 20011 92
imp 20012 92
imp 1009 20013
imp 20014 92
imp 20015 92
all 20016
imp 20017 92
spec 20016 0 3321
= 20 130
imp 725 20020
+ 598 130
= 20022 145
imp 20023 92
all 20024
imp 20025 92
imp 20026 92
imp 529 20027
imp 20028 92
imp 731 20029
imp 20030 92
imp 20021 20031
imp 20032 92
imp 2368 932
imp 1126 20034
all 20035
imp 20036 92
imp 1009 20037
imp 20038 92
imp 20039 92
imp 1053 20040
imp 20041 92
imp 20042 20015
imp 20033 20043
= 8 145
imp 9750 20045
+ 764 20
= 20047 504
imp 20048 92
all 20049
imp 20050 92
imp 20051 92
imp 1281 20052
imp 20053 92
imp 9896 20054
imp 20055 92
imp 20046 20056
imp 20057 92
imp 5028 932
imp 1053 20059
all 20060
imp 20061 92
imp 2368 20062
imp 20063 92
imp 20064 92
imp 932 20065
imp 20066 92
imp 5028 20034
all 20068
imp 20069 92
imp 1009 20070
imp 20071 92
imp 20072 92
imp 2368 20073
imp 20074 92
imp 20067 20075
imp 20058 20076
all 20077
imp 15768 2316
+ 7748 20
= 20080 130
imp 20081 92
all 20082
imp 20083 92
imp 20084 92
imp 1485 20085
imp 20086 92
imp 9900 20087
imp 20088 92
imp 20079 20089
imp 20090 92
imp 9575 932
imp 1053 20092
all 20093
imp 20094 92
imp 5028 20095
imp 20096 92
imp 20097 92
imp 932 20098
imp 20099 92
imp 9575 2269
all 20101
imp 20102 92
imp 1053 20103
imp 20104 92
imp 20105 92
imp 5028 20106
imp 20107 92
imp 20100 20108
imp 20091 20109
all 20110
all 20111
spec 2346 130 3321
spec 20112 20 20113
spec 20078 8 20114
spec 20044 0 20115
mp 2333 20116 3321
mp 2308 20117 3321
mp 2341 20019 20118
intro 20119
mp 20018 3321 20120
intro 20121
gen 20122
mp 19968 20007 20123
intro 20124
dne 20125
mp 19966 3321 20126
intro 20127
gen 20128
mp 19961 19963 20129
intro 20130
dne 20131
mp 2350 3321 20132
intro 20133
subst 19936 1 8 19386 19940
mp 19923 19924 20135
intro 20136
mp 2350 3321 20137
intro 20138
mp 2522 20134 20139
intro 20140
dne 20141
intro 20142
gen 20143
gen 20144
intro 20145
gen 20146
mp 19907 19947 20147
mp 2354 19898 20148
intro 20149
imp 1009 20034
all 20151
imp 20152 92
imp 1009 20153
imp 20154 92
imp 20155 92
imp 1126 20156
imp 20157 92
imp 20158 20015
imp 2368 2260
all 20160
imp 20161 92
imp 932 20162
imp 20163 92
imp 20164 92
imp 1009 20165
imp 20166 92
imp 1053 20034
all 20168
imp 20169 92
imp 1009 20170
imp 20171 92
imp 20172 92
imp 932 20173
imp 20174 92
imp 20167 20175
all 20176
spec 2280 20 3321
spec 20177 130 20178
spec 20159 0 20179
+ 145 598
= 676 20181
imp 20182 92
all 20183
imp 20184 92
imp 20185 92
all 20186
imp 20187 92
+ 145 762
+ 504 764
= 20189 20190
imp 20191 92
all 20192
imp 20193 92
imp 20194 92
all 20195
imp 20196 92
imp 20042 20158
imp 20197 20198
+ 504 9722
+ 130 7748
= 20200 20201
imp 20202 92
all 20203
imp 20204 92
imp 20205 92
all 20206
imp 20207 92
imp 1009 20059
all 20209
imp 20210 92
imp 2368 20211
imp 20212 92
imp 20213 92
imp 1126 20214
imp 20215 92
imp 20216 20067
imp 20208 20217
all 20218
* 1288 8
+ 145 20220
+ 130 8669
= 20221 20222
imp 20223 92
all 20224
imp 20225 92
imp 20226 92
all 20227
imp 20228 92
imp 1126 20092
all 20230
imp 20231 92
imp 5028 20232
imp 20233 92
imp 20234 92
imp 1053 20235
imp 20236 92
imp 20237 20100
imp 20229 20238
all 20239
all 20240
spec 2313 130 3321
spec 20241 8 20242
spec 20219 20 20243
spec 20199 0 20244
imp 725 344
= 749 145
imp 20247 92
all 20248
imp 20249 92
imp 20250 92
imp 539 20251
imp 20252 92
imp 731 20253
imp 20254 92
imp 20246 20255
imp 20256 92
+ 20 762
= 20258 20190
imp 20259 92
all 20260
imp 20261 92
imp 20262 92
all 20263
imp 20264 92
imp 20257 20265
imp 302 3467
= 370 504
imp 20268 92
all 20269
imp 20270 92
imp 20271 92
imp 369 20272
imp 20273 92
imp 334 20274
imp 20275 92
imp 20267 20276
imp 20277 92
+ 761 346
= 459 20279
imp 20280 92
all 20281
imp 20282 92
imp 20283 92
all 20284
imp 20285 92
imp 20278 20286
all 20287
spec 581 20 3321
spec 20288 130 20289
spec 20266 8 20290
mp 2333 20291 3321
mp 20188 20245 20292
mp 2308 20293 3321
mp 2300 20180 20294
intro 20295
intro 20296
gen 20297
gen 20298
gen 20299
gen 20300
mp 2347 20150 20301
intro 20302
+ 130 72
+ 1 73
= 20304 20305
imp 20306 92
all 20307
imp 20308 92
imp 20309 92
all 20310
imp 20311 92
spec 473 0 3321
spec 472 8 20313
= 831 20305
imp 20315 92
all 20316
imp 20317 92
imp 20318 92
all 20319
imp 20320 92
+ 145 73
= 20304 20322
imp 20323 92
all 20324
imp 20325 92
imp 20326 92
all 20327
imp 20328 92
+ 145 166
+ 504 346
= 20330 20331
imp 20332 92
all 20333
imp 20334 92
imp 20335 92
all 20336
imp 20337 92
+ 504 166
= 20339 698
imp 20340 92
all 20341
imp 20342 92
imp 20343 92
all 20344
imp 20345 92
= 20330 698
imp 20347 92
all 20348
imp 20349 92
imp 20350 92
all 20351
imp 20352 92
imp 20346 20353
imp 20338 20354
+ 504 475
= 20356 487
imp 20357 92
all 20358
imp 20359 92
imp 20360 92
all 20361
imp 20362 92
= 20356 478
imp 20364 92
all 20365
imp 20366 92
imp 20367 92
all 20368
imp 20369 92
imp 485 20370
imp 20363 20371
all 20372
spec 696 0 3321
spec 695 8 20374
spec 20373 20 20375
spec 20355 1 20376
= 459 20331
imp 20378 92
all 20379
imp 20380 92
imp 20381 92
all 20382
imp 20383 92
imp 20346 20384
spec 497 0 3321
spec 496 20 20386
spec 20385 8 20387
+ 20 764
= 763 20389
imp 20390 92
all 20391
imp 20392 92
imp 20393 92
all 20394
imp 20395 92
imp 20396 20346
imp 10106 20397
all 9968
imp 20399 92
+ 130 9722
+ 20 7748
= 20401 20402
imp 20403 92
all 20404
imp 20405 92
imp 20406 92
all 20407
imp 20408 92
imp 20409 485
imp 20400 20410
all 20411
spec 2290 0 3321
spec 2289 130 20413
spec 20412 20 20414
spec 20398 8 20415
mp 2297 3321 3321
intro 20417
intro 20418
mp 2299 3321 20419
intro 20420
dne 20421
mp 1126 3321 3321
intro 20423
intro 20424
mp 2296 20422 20425
intro 20426
dne 20427
mp 1126 20416 20428
mp 615 20429 3321
mp 839 20388 20430
mp 20329 20377 20431
spec 627 0 3321
spec 626 20 20433
mp 1053 3321 3321
intro 20435
intro 20436
mp 2299 3321 20437
intro 20438
dne 20439
mp 1053 20434 20440
mp 20321 20432 20441
mp 20312 20314 20442
mp 932 3321 20443
mp 1126 3321 20428
imp 2368 1053
imp 1009 20446
all 20447
imp 20448 92
imp 10106 20449
imp 20450 92
imp 20451 92
imp 3110 20452
mp 20451 3321 3321
intro 20454
intro 20455
mp 20453 3321 20456
intro 20457
dne 20458
mp 20448 3321 3321
intro 20460
intro 20461
mp 20450 20459 20462
intro 20463
dne 20464
spec 20447 0 20465
+ 504 72
= 20467 20305
imp 20468 92
all 20469
imp 20470 92
imp 20471 92
all 20472
imp 20473 92
spec 472 130 20313
= 20467 20322
imp 20476 92
all 20477
imp 20478 92
imp 20479 92
all 20480
imp 20481 92
+ 761 166
= 20483 20331
imp 20484 92
all 20485
imp 20486 92
imp 20487 92
all 20488
imp 20489 92
= 20483 698
imp 20491 92
all 20492
imp 20493 92
imp 20494 92
all 20495
imp 20496 92
imp 20346 20497
imp 20490 20498
+ 1143 475
= 20500 487
imp 20501 92
all 20502
imp 20503 92
imp 20504 92
all 20505
imp 20506 92
= 20500 478
imp 20508 92
all 20509
imp 20510 92
imp 20511 92
all 20512
imp 20513 92
imp 485 20514
imp 20507 20515
all 20516
spec 695 130 20374
spec 20517 20 20518
spec 20499 1 20519
+ 504 73
= 831 20521
imp 20522 92
all 20523
imp 20524 92
imp 20525 92
all 20526
imp 20527 92
spec 20385 130 20387
= 20200 20402
imp 20530 92
all 20531
imp 20532 92
imp 20533 92
all 20534
imp 20535 92
imp 20536 20346
imp 10128 20537
= 346 1143
imp 20539 92
all 20540
imp 20541 92
+ 130 20220
+ 20 8669
= 20543 20544
imp 20545 92
all 20546
imp 20547 92
imp 20548 92
all 20549
imp 20550 92
imp 20551 485
imp 20542 20552
all 20553
spec 2289 145 20413
spec 20554 20 20555
spec 20538 130 20556
mp 1009 20557 3321
+ 761 9722
= 20559 20402
imp 20560 92
all 20561
imp 20562 92
imp 20563 92
all 20564
imp 20565 92
+ 20 9722
+ 761 7748
= 20567 20568
imp 20569 92
all 20570
imp 20571 92
imp 20572 92
all 20573
imp 20574 92
imp 20566 20575
+ 20 20220
= 20577 20222
imp 20578 92
all 20579
imp 20580 92
imp 20581 92
all 20582
imp 20583 92
imp 20551 20584
all 20585
spec 497 145 3321
spec 20586 130 20587
spec 20576 20 20588
mp 772 20589 3321
mp 20197 20558 20590
mp 20528 20529 20591
mp 20482 20520 20592
mp 1053 20434 3321
mp 20321 20593 20594
mp 20474 20475 20595
mp 1126 20466 20596
mp 1009 20597 3321
intro 20598
intro 20599
gen 20600
mp 2302 20445 20601
intro 20602
mp 2305 20444 20603
intro 20604
intro 20605
intro 20606
gen 20607
gen 20608
gen 20609
gen 20610
mp 2314 20303 20611
intro 20612
+ 130 764
= 20189 20614
imp 20615 92
all 20616
imp 20617 92
imp 20618 92
all 20619
imp 20620 92
+ 145 7748
= 20200 20622
imp 20623 92
all 20624
imp 20625 92
imp 20626 92
all 20627
imp 20628 92
+ 761 20220
+ 504 8669
= 20630 20631
imp 20632 92
all 20633
imp 20634 92
imp 20635 92
all 20636
imp 20637 92
* 1143 312
+ 504 20639
= 20640 20622
imp 20641 92
all 20642
imp 20643 92
spec 20636 72 3321
* 761 72
+ 145 20646
* 761 73
+ 130 20648
= 20647 20649
spec 20642 73 3321
= 20640 0
* 19746 8
+ 145 20653
* 12995 20
+ 504 20655
= 20656 0
+ 504 19746
= 20658 0
= 20189 0
+ 130 19747
* 12995 8
+ 145 20662
= 20663 0
* 0 14938
+ 20665 130
* 1143 166
+ 145 20667
= 0 20668
= 20668 0
+ 130 20665
spec 14218 20665 14219
= 20668 146
= 20667 0
* 761 4199
* 1143 14045
= 20676 0
* 0 19746
* 8 12995
= 20679 62
spec 8539 20 8540
refl 20678
law 20682
subst 20680 19746 14938 20681 20683
* 7542 20
* 1368 0
* 8 7748
= 20686 20687
spec 88 761 13617
spec 20688 20 20689
* 764 20
* 9722 130
= 20692 1663
spec 8539 0 8540
refl 20691
law 20695
subst 20693 764 7542 20694 20696
= 0 20692
* 9722 0
* 1143 62
= 20699 20700
* 20220 0
* 1288 62
= 20702 20703
all 20704
spec 89 761 3321
spec 20705 0 20706
spec 20701 20 20707
subst 20698 20691 20675 20708 20696
subst 20677 20691 20685 20697 20709
subst 20677 20685 20678 20690 20710
subst 20677 20678 20665 20684 20711
= 20667 7748
refl 20648
law 20714
subst 20713 73 4199 19534 20715
subst 20674 20675 20665 20712 20716
refl 20649
law 20718
subst 20673 20648 20665 20717 20719
subst 20670 20671 20666 20672 20720
subst 20669 20649 20666 20721 20719
= 20663 146
= 20662 0
* 14938 0
* 15086 8
= 20726 0
* 20 7542
* 130 1368
= 20729 0
* 4199 761
* 14045 0
* 8 346
= 20732 20733
spec 88 20 13617
spec 20734 761 20735
* 73 761
* 166 1143
= 20738 8538
refl 20737
law 20740
subst 20739 73 4199 19534 20741
= 0 20738
* 166 0
* 130 62
= 20744 20745
all 13628
spec 89 20 3321
spec 20747 0 20748
spec 20746 761 20749
subst 20743 20737 20728 20750 20741
subst 20730 20737 20731 20742 20751
subst 20730 20731 20665 20736 20752
* 20 764
* 130 9722
= 20755 346
refl 20754
law 20757
subst 20756 764 7542 20694 20758
* 15086 0
* 130 7748
= 20760 20761
spec 20747 761 20748
spec 20762 0 20763
subst 20727 20754 20728 20759 20764
subst 20727 20728 20665 20753 20765
= 20662 67
refl 19747
law 20768
subst 20767 19746 14938 20681 20769
subst 20724 20725 20665 20766 20770
refl 20661
law 20772
subst 20723 19747 20665 20771 20773
subst 20664 20671 20666 20672 20774
subst 20664 20666 20649 20722 20775
+ 145 67
= 20189 20777
= 0 12995
refl 19746
law 20780
subst 20779 19746 504 3321 20781
refl 608
law 20783
subst 20778 504 19746 20782 20784
subst 20660 20661 20649 20776 20785
subst 20659 608 20649 20786 3321
+ 504 4199
= 20656 20788
refl 20654
law 20790
subst 20789 19746 504 3321 20791
subst 20657 607 20649 20787 20792
* 8 14938
+ 20794 145
= 0 20656
+ 145 20794
spec 13686 20794 13687
= 20656 3028
= 20655 0
* 14938 8
* 15086 20
= 20802 0
* 20 1550
* 130 15323
= 20805 0
* 3962 761
* 2388 0
* 20 346
= 20808 20809
all 20746
spec 89 8 3321
spec 20811 20 20812
spec 20810 761 20813
* 72 761
* 312 1143
= 20816 8538
refl 20815
law 20818
subst 20817 72 3962 4024 20819
= 0 20816
* 130 73
= 2103 20822
spec 20747 8 20748
spec 20823 761 20824
subst 20821 20815 20804 20825 20819
subst 20806 20815 20807 20820 20826
subst 20806 20807 20794 20814 20827
* 20 762
* 130 9720
= 20830 346
spec 8539 8 8540
refl 20829
law 20833
subst 20831 762 1550 20832 20834
spec 20762 8 20763
subst 20803 20829 20804 20835 20836
subst 20803 20804 20794 20828 20837
= 20655 4199
refl 20653
law 20840
subst 20839 19746 14938 20681 20841
subst 20800 20801 20794 20838 20842
subst 20799 20653 20794 20843 20791
subst 20657 20797 20795 20798 20844
subst 20796 20654 20795 20845 20791
= 20640 3028
= 20639 0
* 761 3962
* 1143 2388
= 20850 0
* 8 19746
* 20 12995
= 20853 73
refl 20852
law 20855
subst 20854 19746 14938 20681 20856
* 1550 20
* 15323 0
* 20 7748
= 20859 20860
spec 20811 761 20812
spec 20861 20 20862
* 762 20
* 9720 130
= 20865 1663
refl 20864
law 20867
subst 20866 762 1550 20832 20868
= 0 20865
* 9720 0
* 1143 73
= 20871 20872
spec 20705 8 20706
spec 20873 20 20874
subst 20870 20864 20849 20875 20868
subst 20851 20864 20858 20869 20876
subst 20851 20858 20852 20863 20877
subst 20851 20852 20794 20857 20878
= 20639 7748
refl 20646
law 20881
subst 20880 72 3962 4024 20882
subst 20848 20849 20794 20879 20883
refl 20647
law 20885
subst 20847 20646 20794 20884 20886
subst 20652 20797 20795 20798 20887
subst 20652 20795 20654 20846 20888
subst 20652 20654 20649 20793 20889
mp 20650 20651 20890
intro 20891
mp 20644 20645 20892
intro 20893
mp 20638 3321 20894
intro 20895
gen 20896
mp 611 3321 20897
intro 20898
dne 20899
mp 20629 3321 20900
intro 20901
gen 20902
mp 614 3321 20903
intro 20904
dne 20905
mp 20621 3321 20906
intro 20907
gen 20908
mp 2284 3321 20909
intro 20910
dne 20911
intro 20912
intro 20913
gen 20914
gen 20915
gen 20916
gen 20917
mp 2291 20613 20918
intro 20919
mp 2265 3321 3321
intro 20921
intro 20922
mp 2267 3321 20923
intro 20924
dne 20925
mp 932 3321 3321
intro 20927
intro 20928
mp 2264 20926 20929
intro 20930
dne 20931
mp 932 3321 20932
mp 2267 3321 20437
intro 20934
dne 20935
mp 1053 3321 20936
imp 1126 1053
imp 1009 20938
all 20939
imp 20940 92
imp 821 20941
imp 20942 92
imp 20943 92
imp 3110 20944
mp 20943 3321 3321
intro 20946
intro 20947
mp 20945 3321 20948
intro 20949
dne 20950
mp 20940 3321 3321
intro 20952
intro 20953
mp 20942 20951 20954
intro 20955
dne 20956
spec 20939 0 20957
mp 1126 20958 3321
mp 1053 20959 3321
intro 20960
intro 20961
gen 20962
mp 2271 20937 20963
intro 20964
mp 2274 20933 20965
intro 20966
intro 20967
gen 20968
gen 20969
gen 20970
mp 2281 20920 20971
intro 20972
mp 105 3321 19847
spec 95 0 3321
mp 95 3321 20975
intro 3321
intro 20977
gen 20978
mp 2252 20976 20979
intro 20980
mp 2255 20974 20981
intro 20982
gen 20983
mp 2259 20973 20984
intro 20985
+ 3147 20
= 145 20987
+ 3366 130
= 504 20989
+ 2582 145
= 761 20991
= 5846 17263
imp 20993 92
all 20994
imp 20995 92
+ 17268 1143
= 20 20997
imp 20998 92
all 20999
imp 21000 92
imp 21001 92
imp 20996 21002
imp 21003 92
imp 21004 17346
imp 21005 92
imp 21006 92
imp 1691 21007
imp 21008 92
imp 21009 92
all 21010
imp 21011 92
imp 21012 92
all 21013
+ 2118 504
= 1143 21015
+ 7065 761
= 1288 21017
* 7717 130
s 21019
= 5859 21020
imp 21021 92
all 21022
imp 21023 92
* 0 21020
+ 21025 1288
= 145 21026
imp 21027 92
all 21028
imp 21029 92
imp 21030 92
imp 21024 21031
imp 21032 92
* 17261 504
s 21034
= 7770 21035
imp 21036 92
all 21037
imp 21038 92
* 0 21035
+ 21040 1321
= 761 21041
imp 21042 92
all 21043
imp 21044 92
imp 21045 92
imp 21039 21046
imp 21047 92
s 8779
* 21049 761
s 21050
= 7718 21051
imp 21052 92
all 21053
imp 21054 92
* 0 21051
+ 21056 2716
= 1143 21057
imp 21058 92
all 21059
imp 21060 92
imp 21061 92
imp 21055 21062
imp 21063 92
* 7719 145
s 21065
= 7770 21066
imp 21067 92
all 21068
imp 21069 92
* 0 21066
+ 21071 1321
= 504 21072
imp 21073 92
all 21074
imp 21075 92
imp 21076 92
imp 21070 21077
imp 21078 92
* 21049 20
s 21080
= 10 21081
imp 21082 92
all 21083
imp 21084 92
* 0 21081
+ 21086 8
= 130 21087
imp 21088 92
all 21089
imp 21090 92
imp 21091 92
imp 21085 21092
imp 21093 92
= 1321 8216
imp 21094 21095
imp 21079 21096
imp 21064 21097
imp 11117 21098
* 8890 1143
s 21100
= 8928 21101
imp 21102 92
all 21103
imp 21104 92
* 0 21101
+ 21106 3073
= 1288 21107
imp 21108 92
all 21109
imp 21110 92
imp 21111 92
imp 21105 21112
imp 21113 92
* 7672 504
s 21115
= 187 21116
imp 21117 92
all 21118
imp 21119 92
* 0 21116
+ 21121 20
= 761 21122
imp 21123 92
all 21124
imp 21125 92
imp 21126 92
imp 21120 21127
imp 21128 92
* 8890 130
s 21130
= 10 21131
imp 21132 92
all 21133
imp 21134 92
* 0 21131
+ 21136 8
= 145 21137
imp 21138 92
all 21139
imp 21140 92
imp 21141 92
imp 21135 21142
imp 21143 92
= 2716 2241
imp 21144 21145
imp 21129 21146
imp 21114 21147
imp 11148 21148
all 21149
* 9415 1288
s 21151
= 525 21152
imp 21153 92
all 21154
imp 21155 92
* 0 21152
+ 21157 130
= 1321 21158
imp 21159 92
all 21160
imp 21161 92
imp 21162 92
imp 21156 21163
imp 21164 92
* 9055 761
s 21166
= 187 21167
imp 21168 92
all 21169
imp 21170 92
* 0 21167
+ 21172 20
= 1143 21173
imp 21174 92
all 21175
imp 21176 92
imp 21177 92
imp 21171 21178
imp 21179 92
* 9415 145
s 21181
= 10 21182
imp 21183 92
all 21184
imp 21185 92
* 0 21182
+ 21187 8
= 504 21188
imp 21189 92
all 21190
imp 21191 92
imp 21192 92
imp 21186 21193
imp 21194 92
imp 21195 2242
imp 21180 21196
imp 21165 21197
imp 11176 21198
all 21199
all 21200
= 146 7664
imp 21202 92
all 21203
imp 21204 92
* 3367 1321
s 21206
= 525 21207
imp 21208 92
all 21209
imp 21210 92
* 0 21207
+ 21212 130
= 2716 21213
imp 21214 92
all 21215
imp 21216 92
imp 21217 92
imp 21211 21218
imp 21219 92
= 187 18432
imp 21221 92
all 21222
imp 21223 92
+ 18437 20
= 1288 21225
imp 21226 92
all 21227
imp 21228 92
imp 21229 92
imp 21224 21230
imp 21231 92
* 3367 504
s 21233
= 10 21234
imp 21235 92
all 21236
imp 21237 92
* 0 21234
+ 21239 8
= 761 21240
imp 21241 92
all 21242
imp 21243 92
imp 21244 92
imp 21238 21245
imp 21246 92
imp 21247 2242
imp 21232 21248
imp 21220 21249
imp 21205 21250
all 21251
all 21252
all 21253
= 503 7664
imp 21255 92
all 21256
imp 21257 92
* 387 502
s 21259
* 21260 1321
s 21261
= 525 21262
imp 21263 92
all 21264
imp 21265 92
* 0 21262
+ 21267 130
= 2716 21268
imp 21269 92
all 21270
imp 21271 92
imp 21272 92
imp 21266 21273
imp 21274 92
* 1414 1143
s 21276
= 187 21277
imp 21278 92
all 21279
imp 21280 92
* 0 21277
+ 21282 20
= 1288 21283
imp 21284 92
all 21285
imp 21286 92
imp 21287 92
imp 21281 21288
imp 21289 92
* 21260 504
s 21291
= 10 21292
imp 21293 92
all 21294
imp 21295 92
* 0 21292
+ 21297 8
= 761 21298
imp 21299 92
all 21300
imp 21301 92
imp 21302 92
imp 21296 21303
imp 21304 92
imp 21305 2242
imp 21290 21306
imp 21275 21307
imp 21258 21308
all 21309
all 21310
all 21311
imp 21254 21312
all 21313
= 5 7709
imp 21315 92
all 21316
imp 21317 92
* 387 1
s 21319
* 21320 1288
s 21321
= 525 21322
imp 21323 92
all 21324
imp 21325 92
* 0 21322
+ 21327 130
= 1321 21328
imp 21329 92
all 21330
imp 21331 92
imp 21332 92
imp 21326 21333
imp 21334 92
= 187 9805
imp 21336 92
all 21337
imp 21338 92
+ 18338 20
= 1143 21340
imp 21341 92
all 21342
imp 21343 92
imp 21344 92
imp 21339 21345
imp 21346 92
* 21320 145
s 21348
= 10 21349
imp 21350 92
all 21351
imp 21352 92
* 0 21349
+ 21354 8
= 504 21355
imp 21356 92
all 21357
imp 21358 92
imp 21359 92
imp 21353 21360
imp 21361 92
imp 21362 2242
imp 21347 21363
imp 21335 21364
imp 21318 21365
all 21366
all 21367
all 21368
ind 21254
+ 21319 1
= 21371 0
+ 876 1
+ 2488 1
= 21374 8247
= 252 5415
imp 21376 92
all 21377
imp 21378 92
+ 5420 1
= 504 21380
imp 21381 92
all 21382
imp 21383 92
imp 21384 92
imp 21379 21385
imp 21386 92
imp 18358 122
imp 21347 21388
all 21389
= 10 5756
imp 21391 92
all 21392
imp 21393 92
+ 5761 8
= 1288 21395
imp 21396 92
all 21397
imp 21398 92
imp 21399 92
imp 21394 21400
imp 21401 92
imp 21402 122
imp 5769 21403
all 21404
all 21405
= 1321 1095
imp 21407 92
all 21408
imp 21409 92
imp 21410 92
imp 1093 21411
imp 21412 92
= 1321 1216
imp 21414 92
all 21415
imp 21416 92
imp 21417 92
imp 1215 21418
imp 21419 92
imp 21420 122
imp 21413 21421
all 21422
all 21423
all 21424
spec 1229 145 3321
spec 21425 130 21426
spec 21406 1 21427
spec 21390 0 21428
spec 18314 1 21429
* 9 504
s 21431
= 187 21432
imp 21433 92
all 21434
imp 21435 92
* 0 21432
+ 21437 20
= 761 21438
imp 21439 92
all 21440
imp 21441 92
imp 21442 92
imp 21436 21443
imp 21444 92
= 21319 0
* 3985 1
mul0 3985
law 21448
* 0 1
= 21319 21450
refl 21319
law 21452
subst 21451 387 3985 4045 21453
subst 21446 21447 1 21449 21454
subst 21445 21319 1 21455 3321
mp 5440 21430 21456
mp 21387 21457 3321
subst 389 0 1 21458 3768
refl 21373
law 21460
subst 21375 1 0 21459 21461
+ 399 1
= 21371 21463
= 252 9805
imp 21465 92
all 21466
imp 21467 92
+ 18338 1
= 1143 21469
imp 21470 92
all 21471
imp 21472 92
imp 21473 92
imp 21468 21474
imp 21475 92
= 525 9815
imp 21477 92
all 21478
imp 21479 92
+ 18365 130
= 1288 21481
imp 21482 92
all 21483
imp 21484 92
imp 21485 92
imp 21480 21486
imp 21487 92
imp 18385 546
imp 21488 21489
= 187 9877
imp 21491 92
all 21492
imp 21493 92
* 0 9877
+ 21495 20
= 1321 21496
imp 21497 92
all 21498
imp 21499 92
imp 21500 92
imp 21494 21501
imp 21502 92
= 10 9877
imp 21504 92
all 21505
imp 21506 92
+ 21495 8
= 1321 21508
imp 21509 92
all 21510
imp 21511 92
imp 21512 92
imp 21507 21513
imp 21514 92
imp 21515 122
imp 21503 21516
all 21517
= 10 18611
imp 21519 92
all 21520
imp 21521 92
+ 18616 8
= 2716 21523
imp 21524 92
all 21525
imp 21526 92
imp 21527 92
imp 21522 21528
imp 21529 92
imp 21530 122
imp 18624 21531
all 21532
all 21533
= 3073 1095
imp 21535 92
all 21536
imp 21537 92
imp 21538 92
imp 1093 21539
imp 21540 92
= 3073 1216
imp 21542 92
all 21543
imp 21544 92
imp 21545 92
imp 1215 21546
imp 21547 92
imp 21548 122
imp 21541 21549
all 21550
all 21551
all 21552
spec 1229 761 3321
spec 21553 504 21554
spec 21534 1 21555
spec 21518 8 21556
spec 21490 1 21557
mp 21347 21558 3321
mp 21476 21559 3321
subst 364 8 1 21560 13604
refl 21371
law 21562
subst 21464 1 8 21561 21563
subst 21372 21373 2241 21462 21564
= 0 21371
= 21371 2
subst 21567 21319 1 21455 21563
subst 21372 16850 1 16855 21568
subst 21566 21371 1 21569 21563
subst 3694 21371 2241 21565 21570
= 252 9877
imp 21572 92
all 21573
imp 21574 92
+ 21495 1
= 1321 21576
imp 21577 92
all 21578
imp 21579 92
imp 21580 92
imp 21575 21581
imp 21582 92
= 525 9877
imp 21584 92
all 21585
imp 21586 92
+ 21495 130
= 1321 21588
imp 21589 92
all 21590
imp 21591 92
imp 21592 92
imp 21587 21593
imp 21594 92
s 9498
= 503 21596
imp 21597 92
all 21598
imp 21599 92
* 0 21596
+ 21601 145
= 2716 21602
imp 21603 92
all 21604
imp 21605 92
imp 21606 92
imp 21600 21607
imp 21608 92
= 10 21596
imp 21610 92
all 21611
imp 21612 92
+ 21601 8
= 2716 21614
imp 21615 92
all 21616
imp 21617 92
imp 21618 92
imp 21613 21619
imp 21620 92
imp 21621 4985
imp 21609 21622
s 9500
= 187 21624
imp 21625 92
all 21626
imp 21627 92
* 0 21624
+ 21629 20
= 3073 21630
imp 21631 92
all 21632
imp 21633 92
imp 21634 92
imp 21628 21635
imp 21636 92
= 10 21624
imp 21638 92
all 21639
imp 21640 92
+ 21629 8
= 3073 21642
imp 21643 92
all 21644
imp 21645 92
imp 21646 92
imp 21641 21647
imp 21648 92
imp 21649 122
imp 21637 21650
all 21651
= 10 18907
imp 21653 92
all 21654
imp 21655 92
+ 18912 8
= 5176 21657
imp 21658 92
all 21659
imp 21660 92
imp 21661 92
imp 21656 21662
imp 21663 92
imp 21664 122
imp 18920 21665
all 21666
all 21667
= 7709 1095
imp 21669 92
all 21670
imp 21671 92
imp 21672 92
imp 1093 21673
imp 21674 92
= 7709 1216
imp 21676 92
all 21677
imp 21678 92
imp 21679 92
imp 1215 21680
imp 21681 92
imp 21682 122
imp 21675 21683
all 21684
all 21685
all 21686
spec 1229 1288 3321
spec 21687 1143 21688
spec 21668 1 21689
spec 21652 20 21690
spec 21623 1 21691
* 9 1321
s 21693
= 503 21694
imp 21695 92
all 21696
imp 21697 92
* 0 21694
+ 21699 145
= 2716 21700
imp 21701 92
all 21702
imp 21703 92
imp 21704 92
imp 21698 21705
imp 21706 92
subst 21707 21319 1 21455 3321
mp 21595 21692 21708
mp 21583 21709 3321
subst 4985 1 2241 21571 21710
intro 21711
intro 21712
intro 21713
intro 21714
gen 21715
gen 21716
gen 21717
mp 21369 21370 21718
s 3367
s 21720
* 21721 1321
s 21722
= 525 21723
imp 21724 92
all 21725
imp 21726 92
* 0 21723
+ 21728 130
= 2716 21729
imp 21730 92
all 21731
imp 21732 92
imp 21733 92
imp 21727 21734
imp 21735 92
* 21721 504
s 21737
= 10 21738
imp 21739 92
all 21740
imp 21741 92
* 0 21738
+ 21743 8
= 761 21744
imp 21745 92
all 21746
imp 21747 92
imp 21748 92
imp 21742 21749
imp 21750 92
* 2583 2716
s 21752
= 10 21753
imp 21754 92
all 21755
imp 21756 92
* 0 21753
+ 21758 8
= 3073 21759
imp 21760 92
all 21761
imp 21762 92
imp 21763 92
imp 21757 21764
imp 21765 92
imp 21766 92
all 21767
* 186 3073
s 21769
= 10 21770
imp 21771 92
all 21772
imp 21773 92
* 0 21770
+ 21775 8
= 5176 21776
imp 21777 92
all 21778
imp 21779 92
imp 21780 92
imp 21774 21781
imp 21782 92
imp 21783 92
all 21784
imp 21785 92
= 7709 963
imp 21787 92
all 21788
imp 21789 92
imp 21790 92
imp 952 21791
imp 21792 92
imp 21793 92
all 21794
imp 21795 92
all 21796
spec 980 1321 3321
spec 21797 1288 21798
spec 21786 3147 21799
= 10 18737
imp 21801 92
all 21802
imp 21803 92
+ 18742 8
= 2716 21805
imp 21806 92
all 21807
imp 21808 92
imp 21809 92
imp 21804 21810
imp 21811 92
imp 21812 92
all 21813
* 186 2716
s 21815
= 10 21816
imp 21817 92
all 21818
imp 21819 92
* 0 21816
+ 21821 8
= 3073 21822
imp 21823 92
all 21824
imp 21825 92
imp 21826 92
imp 21820 21827
imp 21828 92
imp 21829 92
all 21830
imp 21831 92
= 5176 963
imp 21833 92
all 21834
imp 21835 92
imp 21836 92
imp 952 21837
imp 21838 92
imp 21839 92
all 21840
imp 21841 92
all 21842
spec 980 1288 3321
spec 21843 1143 21844
spec 21832 145 21845
* 16865 1288
s 21847
= 10 21848
imp 21849 92
all 21850
imp 21851 92
* 0 21848
+ 21853 8
= 1321 21854
imp 21855 92
all 21856
imp 21857 92
imp 21858 92
imp 21852 21859
imp 21860 92
imp 21861 92
all 21862
* 186 1321
s 21864
= 10 21865
imp 21866 92
all 21867
imp 21868 92
* 0 21865
+ 21870 8
= 2716 21871
imp 21872 92
all 21873
imp 21874 92
imp 21875 92
imp 21869 21876
imp 21877 92
imp 21878 92
all 21879
imp 21880 92
= 3073 963
imp 21882 92
all 21883
imp 21884 92
imp 21885 92
imp 952 21886
imp 21887 92
imp 21888 92
all 21889
imp 21890 92
all 21891
spec 980 1143 3321
spec 21892 761 21893
spec 21881 2582 21894
s 7131
* 21896 7709
s 21897
= 10 21898
imp 21899 92
all 21900
imp 21901 92
* 0 21898
+ 21903 8
= 7664 21904
imp 21905 92
all 21906
imp 21907 92
imp 21908 92
imp 21902 21909
imp 21910 92
imp 21911 92
all 21912
* 186 7664
s 21914
= 10 21915
imp 21916 92
all 21917
imp 21918 92
* 0 21915
+ 21920 8
= 9047 21921
imp 21922 92
all 21923
imp 21924 92
imp 21925 92
imp 21919 21926
imp 21927 92
imp 21928 92
all 21929
imp 21930 92
= 9324 963
imp 21932 92
all 21933
imp 21934 92
imp 21935 92
imp 952 21936
imp 21937 92
imp 21938 92
all 21939
imp 21940 92
all 21941
spec 980 5176 3321
spec 21942 3073 21943
spec 21931 2119 21944
s 7441
* 21946 2716
s 21947
= 10 21948
imp 21949 92
all 21950
imp 21951 92
* 0 21948
+ 21953 8
= 3073 21954
imp 21955 92
all 21956
imp 21957 92
imp 21958 92
imp 21952 21959
imp 21960 92
imp 21961 92
all 21962
spec 21786 16865 21799
= 8 16955
* 5205 0
= 21966 10791
imp 21967 92
all 21968
imp 21969 92
imp 21970 92
+ 3366 8
= 21972 0
+ 2118 0
+ 7065 8
= 21975 8207
* 21946 0
* 387 10791
= 21977 21978
imp 21979 92
all 21980
imp 21981 92
= 21946 891
imp 21983 92
all 21984
imp 21985 92
imp 21986 92
imp 21982 21987
imp 21988 92
imp 21989 92
+ 0 21896
= 504 21991
imp 21989 21992
imp 21990 6073
imp 21994 92
imp 21993 21995
s 21946
* 21997 2716
s 21998
= 2753 21999
imp 22000 92
all 22001
imp 22002 92
* 0 21999
+ 22004 761
= 3073 22005
imp 22006 92
all 22007
imp 22008 92
imp 22009 92
imp 22003 22010
imp 22011 92
+ 21946 0
= 22013 21978
imp 22014 92
all 22015
imp 22016 92
s 17261
+ 22018 0
* 387 10818
= 22019 22020
imp 22021 92
all 22022
imp 22023 92
* 22018 3073
s 22025
= 187 22026
imp 22027 92
all 22028
imp 22029 92
* 0 22026
+ 22031 20
= 5176 22032
imp 22033 92
all 22034
imp 22035 92
imp 22036 92
imp 22030 22037
imp 22038 92
s 22018
* 22040 3073
s 22041
= 10 22042
imp 22043 92
all 22044
imp 22045 92
* 0 22042
+ 22047 8
= 5176 22048
imp 22049 92
all 22050
imp 22051 92
imp 22052 92
imp 22046 22053
imp 22054 92
* 22018 0
= 22056 22020
imp 22057 92
all 22058
imp 22059 92
= 22018 891
imp 22061 92
all 22062
imp 22063 92
imp 22064 92
imp 22060 22065
imp 22066 92
+ 8 21946
= 0 22068
imp 22067 22069
imp 22067 92
imp 22071 389
imp 22072 92
imp 22070 22073
imp 22074 92
imp 22055 22075
imp 22039 22076
imp 22024 22077
s 21049
+ 22079 0
v n21
* 387 22081
= 22080 22082
imp 22083 92
all 22084
imp 22085 92
* 22079 5176
s 22087
= 187 22088
imp 22089 92
all 22090
imp 22091 92
* 0 22088
+ 22093 20
= 7709 22094
imp 22095 92
all 22096
imp 22097 92
imp 22098 92
imp 22092 22099
imp 22100 92
s 22079
* 22102 5176
s 22103
= 10 22104
imp 22105 92
all 22106
imp 22107 92
* 0 22104
+ 22109 8
= 7709 22110
imp 22111 92
all 22112
imp 22113 92
imp 22114 92
imp 22108 22115
imp 22116 92
* 22079 0
= 22118 22082
imp 22119 92
all 22120
imp 22121 92
= 22079 891
imp 22123 92
all 22124
imp 22125 92
imp 22126 92
imp 22122 22127
imp 22128 92
+ 8 22018
= 0 22130
imp 22129 22131
imp 22129 92
imp 22133 389
imp 22134 92
imp 22132 22135
imp 22136 92
imp 22117 22137
imp 22101 22138
imp 22086 22139
all 22140
v n22
* 387 22142
= 525 22143
imp 22144 92
all 22145
imp 22146 92
* 264 7709
s 22148
= 187 22149
imp 22150 92
all 22151
imp 22152 92
* 0 22149
+ 22154 20
= 7664 22155
imp 22156 92
all 22157
imp 22158 92
imp 22159 92
imp 22153 22160
imp 22161 92
* 1696 7709
s 22163
= 10 22164
imp 22165 92
all 22166
imp 22167 92
* 0 22164
+ 22169 8
= 7664 22170
imp 22171 92
all 22172
imp 22173 92
imp 22174 92
imp 22168 22175
imp 22176 92
= 269 22143
imp 22178 92
all 22179
imp 22180 92
imp 22181 1886
imp 22182 92
imp 22183 1717
imp 22183 92
imp 22185 389
imp 22186 92
imp 22184 22187
imp 22188 92
imp 22177 22189
imp 22162 22190
imp 22147 22191
all 22192
all 22193
spec 22194 7131 3321
spec 22141 0 22195
spec 22078 504 22196
* 387 5205
+ 22198 0
= 22199 21978
imp 22200 92
all 22201
imp 22202 92
= 22013 22198
imp 22204 92
all 22205
imp 22206 92
* 387 7717
= 22019 22208
imp 22209 92
all 22210
imp 22211 92
+ 22208 0
= 22213 8
imp 22214 92
all 22215
imp 22216 92
= 22019 8
imp 22218 92
all 22219
imp 22220 92
imp 22217 22221
imp 22212 22222
* 387 10757
= 22080 20
imp 22225 92
all 22226
imp 22227 92
= 22080 8
imp 22229 92
all 22230
imp 22231 92
imp 126 22232
imp 22228 22233
all 22234
* 387 1801
spec 143 21896 3321
spec 22235 22236 22237
spec 22223 22224 22238
= 21896 22236
= 21946 0
imp 22241 22221
spec 128 21896 3321
spec 22242 22236 22243
+ 54 8658
+ 54 22245
= 0 22198
= 22198 0
* 3985 10427
* 3985 10437
= 22250 0
+ 10427 10427
+ 10437 10437
= 22253 0
+ 1288 10427
+ 54 22255
+ 1321 10437
+ 54 22257
= 22258 252
+ 1321 252
+ 54 5821
= 22260 22261
+ 2716 11
+ 8 9459
= 22263 22264
all 22265
spec 37 1288 3321
spec 22266 54 22267
spec 22262 1288 22268
refl 22256
law 22270
subst 22259 22255 22245 22269 22271
= 10442 22261
spec 3977 1288 3978
spec 22273 10427 22274
subst 22254 22256 22246 22272 22275
* 54 10427
+ 22277 22277
* 54 10437
+ 22279 22279
= 22280 0
+ 10427 22277
+ 10437 22279
= 22283 10442
= 22279 0
+ 6655 8701
+ 6655 9498
= 22287 0
+ 54 8701
+ 54 9498
= 22290 252
spec 59 1288 3321
refl 22289
law 22293
subst 22291 8701 1288 22292 22294
+ 0 9498
= 22287 22296
refl 22286
law 22298
subst 22297 6655 54 6660 22299
subst 22288 22289 10427 22295 22300
spec 8136 1288 8142
subst 22285 22286 10427 22301 22302
refl 22282
law 22304
subst 22284 22277 10427 22303 22305
+ 0 22279
= 22280 22307
refl 22278
law 22309
subst 22308 22277 10427 22303 22310
subst 22281 22282 22252 22306 22311
spec 4010 10427 4016
subst 22251 22278 22252 22312 22313
subst 22251 22252 22246 22276 22314
* 3985 1801
* 3985 5205
= 22317 4008
= 5205 0
+ 0 1321
= 5821 22320
spec 18 1288 3321
spec 22321 54 22322
+ 1321 54
= 0 22324
= 22324 0
+ 1321 1
s 22327
= 22328 211
add0 1288
law 22330
refl 10468
law 22332
subst 22329 10467 1288 22331 22333
addS 1288 1
law 22335
subst 22326 10468 1801 22334 22336
refl 10462
law 22338
subst 22325 10462 1801 22337 22339
subst 22319 10462 10427 22323 22340
refl 22316
law 22342
subst 22318 1801 10427 22341 22343
* 0 5205
= 22198 22345
refl 22236
law 22347
subst 22346 387 3985 4045 22348
subst 22248 22316 22249 22344 22349
subst 22248 22249 22246 22315 22350
subst 22247 22236 22246 22351 22348
+ 22245 54
+ 54 9449
+ 22354 54
= 22355 0
+ 8658 54
+ 54 22357
+ 9449 54
+ 54 22359
= 22360 252
= 22359 0
+ 1288 10462
+ 1321 22324
= 22364 5821
refl 22363
law 22366
subst 22365 10462 10427 22323 22367
+ 9449 0
+ 1321 5821
= 22369 22370
+ 2716 8
+ 22372 0
= 22373 22263
all 22374
spec 26 1288 3321
spec 22375 1288 22376
spec 22371 54 22377
subst 22362 22363 22255 22368 22378
subst 22362 22255 22245 22269 22379
refl 22358
law 22381
subst 22361 22357 22245 22380 22382
+ 22354 0
+ 54 22369
= 22384 22385
spec 3977 8658 3978
spec 22386 54 22387
subst 22356 22358 22246 22383 22388
s 22245
= 0 22355
+ 22245 1
s 22392
+ 22354 1
s 22394
= 22395 211
add0 22245
law 22397
refl 22393
law 22399
subst 22396 22392 22245 22398 22400
addS 22245 1
law 22402
subst 22356 22393 22390 22401 22403
refl 22353
law 22405
subst 22391 22353 22390 22404 22406
= 21946 211
= 7441 0
s 8658
= 0 22359
+ 8658 1
s 22412
+ 9449 1
s 22414
= 22415 211
add0 8658
law 22417
refl 22413
law 22419
subst 22416 22412 8658 22418 22420
addS 8658 1
law 22422
subst 22362 22413 22410 22421 22423
refl 22357
law 22425
subst 22411 22357 22410 22424 22426
= 7441 211
= 2135 0
= 9495 0
= 9499 0
= 9503 5821
refl 8705
law 22433
subst 22432 8701 1288 22292 22434
= 9499 22296
refl 8702
law 22437
subst 22436 8701 1288 22292 22438
subst 22431 8705 8658 22435 22439
spec 4010 1288 4016
subst 22430 8702 8658 22440 22441
* 0 1321
= 2135 22443
refl 2599
law 22445
subst 22444 387 3985 4045 22446
subst 22429 8698 8658 22442 22447
refl 7131
law 22449
subst 22428 2599 8658 22448 22450
subst 22409 22410 22357 22427 22451
subst 22409 22357 22245 22380 22452
refl 21896
law 22454
subst 22408 7131 22245 22453 22455
subst 22241 22390 22353 22407 22456
subst 22241 22353 22246 22389 22457
subst 22241 22246 22236 22352 22458
mp 22240 22244 22459
mp 22207 22239 22460
+ 21978 0
= 22462 21978
imp 22463 92
all 22464
imp 22465 92
= 22213 22020
imp 22467 92
all 22468
imp 22469 92
+ 22020 0
= 22471 8
imp 22472 92
all 22473
imp 22474 92
imp 22475 22217
imp 22470 22476
* 387 7719
+ 22478 0
= 22479 20
imp 22480 92
all 22481
imp 22482 92
= 22479 8
imp 22484 92
all 22485
imp 22486 92
imp 126 22487
imp 22483 22488
all 22489
spec 143 22236 3321
spec 22490 22224 22491
spec 22477 22224 22492
= 7770 10791
imp 22494 92
all 22495
imp 22496 92
= 22213 876
imp 22498 92
all 22499
imp 22500 92
imp 10420 22501
imp 8240 22502
spec 8254 1801 8264
spec 22503 10757 22504
mp 8240 22505 8267
mp 22497 22506 3321
mp 22203 22493 22507
= 22224 22224
= 21978 0
imp 22510 22475
spec 128 22224 3321
spec 22511 22224 22512
refl 22224
law 22514
mp 22509 22513 22515
mp 22466 22508 22516
mp 22203 22461 22517
mp 22017 22197 22518
mp 21961 22519 3321
mp 22012 22520 3321
mp 21994 3321 3321
intro 22522
intro 22523
mp 21996 22521 22524
intro 22525
dne 22526
= 21946 417
imp 22528 92
all 22529
imp 22530 92
imp 22531 92
imp 22532 21986
imp 21986 22532
imp 22534 92
imp 22533 22535
spec 900 21896 3321
mp 22534 3321 3321
intro 22538
intro 22539
mp 22536 22537 22540
intro 22541
dne 22542
mp 21986 22543 3321
+ 1801 1801
= 21896 22545
spec 22529 1801 3321
+ 5205 5205
= 0 22548
= 22548 0
+ 10427 1801
+ 10437 5205
= 22552 10442
refl 22551
law 22554
subst 22553 1801 10427 22341 22555
+ 0 5205
= 22548 22557
refl 22545
law 22559
subst 22558 1801 10427 22341 22560
subst 22550 22551 22252 22556 22561
subst 22550 22252 22246 22276 22562
subst 22549 22545 22246 22563 22560
subst 22241 22246 22545 22564 22458
mp 22546 22547 22565
intro 22566
mp 22531 22544 22567
intro 22568
mp 21986 3321 3321
intro 22570
intro 22571
mp 21988 3321 22572
intro 22573
dne 22574
mp 21986 22569 22575
intro 22576
mp 21990 22527 22577
refl 504
law 22579
subst 5029 504 0 22578 22580
refl 21974
law 22582
subst 21976 0 504 22581 22583
= 21972 400
+ 130 1801
= 761 22586
imp 21970 22587
= 761 130
imp 21971 22589
imp 22590 92
imp 22588 22591
* 14821 5176
s 22593
= 5846 22594
imp 22595 92
all 22596
imp 22597 92
* 0 22594
+ 22599 1143
= 7709 22600
imp 22601 92
all 22602
imp 22603 92
imp 22604 92
imp 22598 22605
imp 22606 92
* 5205 5176
s 22608
= 503 22609
imp 22610 92
all 22611
imp 22612 92
* 0 22609
+ 22614 145
= 7709 22615
imp 22616 92
all 22617
imp 22618 92
imp 22619 92
imp 22613 22620
imp 22621 92
= 7718 10818
imp 22623 92
all 22624
imp 22625 92
* 7717 7709
s 22627
= 2117 22628
imp 22629 92
all 22630
imp 22631 92
* 0 22628
+ 22633 504
= 7664 22634
imp 22635 92
all 22636
imp 22637 92
imp 22638 92
imp 22632 22639
imp 22640 92
* 16131 7709
s 22642
= 10 22643
imp 22644 92
all 22645
imp 22646 92
* 0 22643
+ 22648 8
= 7664 22649
imp 22650 92
all 22651
imp 22652 92
imp 22653 92
imp 22647 22654
imp 22655 92
* 7717 0
= 22657 10818
imp 22658 92
all 22659
imp 22660 92
+ 145 5205
= 0 22662
imp 22661 22663
imp 22661 92
imp 22665 3467
imp 22666 92
imp 22664 22667
imp 22668 92
imp 22656 22669
imp 22641 22670
imp 22626 22671
= 8928 22081
imp 22673 92
all 22674
imp 22675 92
* 7719 7664
s 22677
= 187 22678
imp 22679 92
all 22680
imp 22681 92
* 0 22678
+ 22683 20
= 9047 22684
imp 22685 92
all 22686
imp 22687 92
imp 22688 92
imp 22682 22689
imp 22690 92
s 7719
* 22692 7664
s 22693
= 10 22694
imp 22695 92
all 22696
imp 22697 92
* 0 22694
+ 22699 8
= 9047 22700
imp 22701 92
all 22702
imp 22703 92
imp 22704 92
imp 22698 22705
imp 22706 92
* 7719 0
= 22708 22081
imp 22709 92
all 22710
imp 22711 92
+ 8 7717
= 0 22713
imp 22712 22714
imp 22712 92
imp 22716 389
imp 22717 92
imp 22715 22718
imp 22719 92
imp 22707 22720
imp 22691 22721
imp 22676 22722
all 22723
= 525 22142
imp 22725 92
all 22726
imp 22727 92
* 264 9047
s 22729
= 187 22730
imp 22731 92
all 22732
imp 22733 92
* 0 22730
+ 22735 20
= 9324 22736
imp 22737 92
all 22738
imp 22739 92
imp 22740 92
imp 22734 22741
imp 22742 92
* 1696 9047
s 22744
= 10 22745
imp 22746 92
all 22747
imp 22748 92
* 0 22745
+ 22750 8
= 9324 22751
imp 22752 92
all 22753
imp 22754 92
imp 22755 92
imp 22749 22756
imp 22757 92
= 269 22142
imp 22759 92
all 22760
imp 22761 92
imp 22762 1717
imp 22762 92
imp 22764 389
imp 22765 92
imp 22763 22766
imp 22767 92
imp 22758 22768
imp 22743 22769
imp 22728 22770
all 22771
all 22772
spec 22773 1288 3321
spec 22724 130 22774
spec 22672 761 22775
mp 22497 22776 3321
mp 22622 22777 3321
mp 22607 22778 3321
mp 22590 3321 3321
intro 22780
intro 22781
mp 22592 22779 22782
intro 22783
dne 22784
mp 21971 22785 3321
refl 761
law 22787
subst 9576 761 130 22786 22788
refl 16955
law 22790
subst 22585 130 761 22789 22791
subst 21973 21974 21015 22584 22792
subst 546 16955 21015 22793 3321
imp 21982 92
+ 8 21896
= 1143 22796
imp 21982 22797
= 1143 8
imp 22795 22799
imp 22800 92
imp 22798 22801
* 21997 7664
s 22803
= 5859 22804
imp 22805 92
all 22806
imp 22807 92
* 0 22804
+ 22809 1288
= 9047 22810
imp 22811 92
all 22812
imp 22813 92
imp 22814 92
imp 22808 22815
imp 22816 92
* 21946 7664
s 22818
= 187 22819
imp 22820 92
all 22821
imp 22822 92
* 0 22819
+ 22824 20
= 9047 22825
imp 22826 92
all 22827
imp 22828 92
imp 22829 92
imp 22823 22830
imp 22831 92
* 22018 9047
s 22833
= 525 22834
imp 22835 92
all 22836
imp 22837 92
* 0 22834
+ 22839 130
= 9324 22840
imp 22841 92
all 22842
imp 22843 92
imp 22844 92
imp 22838 22845
imp 22846 92
* 22040 9047
s 22848
= 10 22849
imp 22850 92
all 22851
imp 22852 92
* 0 22849
+ 22854 8
= 9324 22855
imp 22856 92
all 22857
imp 22858 92
imp 22859 92
imp 22853 22860
imp 22861 92
+ 20 21946
= 0 22863
imp 22060 22864
imp 22060 92
imp 22866 364
imp 22867 92
imp 22865 22868
imp 22869 92
imp 22862 22870
imp 22847 22871
imp 22024 22872
* 22079 9324
s 22874
= 187 22875
imp 22876 92
all 22877
imp 22878 92
* 0 22875
+ 22880 20
= 10724 22881
imp 22882 92
all 22883
imp 22884 92
imp 22885 92
imp 22879 22886
imp 22887 92
* 22102 9324
s 22889
= 10 22890
imp 22891 92
all 22892
imp 22893 92
* 0 22890
+ 22895 8
= 10724 22896
imp 22897 92
all 22898
imp 22899 92
imp 22900 92
imp 22894 22901
imp 22902 92
imp 22122 22131
imp 22122 92
imp 22905 389
imp 22906 92
imp 22904 22907
imp 22908 92
imp 22903 22909
imp 22888 22910
imp 22086 22911
all 22912
* 264 10724
s 22914
= 187 22915
imp 22916 92
all 22917
imp 22918 92
* 0 22915
+ 22920 20
= 10757 22921
imp 22922 92
all 22923
imp 22924 92
imp 22925 92
imp 22919 22926
imp 22927 92
* 1696 10724
s 22929
= 10 22930
imp 22931 92
all 22932
imp 22933 92
* 0 22930
+ 22935 8
= 10757 22936
imp 22937 92
all 22938
imp 22939 92
imp 22940 92
imp 22934 22941
imp 22942 92
imp 22181 1717
imp 22181 92
imp 22945 389
imp 22946 92
imp 22944 22947
imp 22948 92
imp 22943 22949
imp 22928 22950
imp 22147 22951
all 22952
all 22953
spec 22954 7131 3321
spec 22913 8 22955
spec 22873 1143 22956
mp 22017 22957 22518
mp 22832 22958 3321
mp 22817 22959 3321
mp 22800 3321 3321
intro 22961
intro 22962
mp 22802 22960 22963
intro 22964
dne 22965
* 22198 0
= 22967 21978
imp 22968 92
all 22969
imp 22970 92
imp 388 92
* 22208 0
= 22973 876
imp 22974 92
all 22975
imp 22976 92
= 22657 8
imp 22978 92
all 22979
imp 22980 92
imp 22977 22981
imp 22972 22982
* 2488 0
= 22984 876
imp 22985 92
all 22986
imp 22987 92
imp 22988 471
imp 22972 22989
all 22990
spec 2111 387 3321
spec 22991 1801 22992
spec 22983 10757 22993
= 1 387
spec 3696 387 3697
mp 394 22996 3737
subst 6649 387 1 3321 6651
mp 22995 22997 22998
intro 22999
mp 22972 22994 23000
= 62 22020
imp 23002 92
all 23003
imp 23004 92
subst 23005 21896 22236 22459 3321
mp 22971 23001 23006
mp 21970 3321 23007
intro 23008
mp 22795 22966 23009
subst 5890 8 21015 22794 23010
mp 21016 3321 23011
intro 23012
= 22863 0
+ 16955 21896
+ 21972 21946
= 23016 0
* 387 22586
+ 23018 0
* 387 22662
+ 23020 8
= 23021 0
= 23021 400
mp 22588 3321 3321
intro 23024
intro 23025
mp 22592 22779 23026
intro 23027
dne 23028
mp 21970 23029 3321
subst 9576 761 22586 23030 22788
refl 23019
law 23032
subst 23023 22586 761 23031 23033
subst 23022 21974 21015 22584 23034
+ 130 8658
+ 130 23036
+ 0 23037
+ 54 23038
+ 54 23039
= 0 23021
+ 54 23037
+ 54 23042
+ 23043 0
+ 145 9450
+ 54 23045
+ 54 23046
+ 23047 8
= 23048 0
+ 23042 0
+ 54 23050
+ 23046 8
+ 54 23052
= 23053 252
= 23052 0
+ 23037 0
+ 54 23056
+ 23045 8
+ 54 23058
= 23059 252
= 23058 0
+ 0 23036
+ 130 23062
+ 504 11
+ 8 3028
= 23064 23065
all 23066
spec 37 130 3321
spec 23067 0 23068
spec 4285 23036 23069
+ 23036 0
+ 130 23071
+ 9450 8
+ 145 23073
= 23074 146
= 23073 0
+ 0 8658
+ 130 23077
spec 4285 8658 23069
+ 8658 0
+ 130 23080
+ 9449 8
+ 145 23082
= 23083 146
= 23082 0
+ 1288 10458
+ 1321 11
+ 8 5821
= 23087 23088
spec 22266 0 22267
spec 23089 1288 23090
+ 1288 5808
+ 1321 8686
= 23093 5821
spec 22321 0 22322
refl 23092
law 23096
subst 23094 5808 10458 23095 23097
spec 22371 0 22377
subst 23085 23092 23086 23098 23099
subst 23085 23086 23077 23091 23100
refl 23081
law 23102
subst 23084 23080 23077 23101 23103
+ 9450 0
+ 145 22369
= 23105 23106
+ 1108 0
= 23108 23064
all 23109
spec 26 130 3321
spec 23110 8658 23111
spec 23107 0 23112
subst 23076 23081 23078 23104 23113
subst 23076 23078 23062 23079 23114
refl 23072
law 23116
subst 23075 23071 23062 23115 23117
+ 23045 0
+ 145 23105
= 23119 23120
spec 23110 23036 23111
spec 23121 0 23122
subst 23061 23072 23063 23118 23123
subst 23061 23063 23038 23070 23124
refl 23057
law 23126
subst 23060 23056 23038 23125 23127
+ 23046 0
+ 54 23119
= 23129 23130
spec 3977 23037 3978
spec 23131 0 23132
subst 23055 23057 23039 23128 23133
refl 23051
law 23135
subst 23054 23050 23039 23134 23136
+ 23047 0
+ 54 23129
= 23138 23139
spec 3977 23042 3978
spec 23140 0 23141
subst 23049 23051 23040 23137 23142
= 23021 16
= 23020 0
+ 130 1288
+ 54 23146
* 3985 23147
+ 54 9456
* 3985 23149
= 23150 0
+ 23147 23147
+ 23149 23149
= 23153 0
+ 23146 23147
+ 54 23155
+ 9456 23149
+ 54 23157
= 23158 252
= 23157 0
+ 54 23036
+ 130 23161
+ 145 252
+ 54 146
= 23163 23164
spec 23067 54 23068
spec 23165 23036 23166
+ 1288 23147
+ 130 23168
+ 1321 23149
+ 145 23170
= 23171 146
= 23170 0
+ 1288 23146
+ 54 23174
+ 54 9457
= 23176 252
+ 1321 146
+ 145 5821
= 23178 23179
spec 22266 130 22267
spec 23180 1288 23181
refl 23175
law 23183
subst 23177 23174 23036 23182 23184
spec 22262 23146 22268
subst 23173 23175 23161 23185 23186
refl 23169
law 23188
subst 23172 23168 23161 23187 23189
+ 9456 0
= 23191 23179
spec 23110 1288 23111
spec 23192 23147 23193
subst 23160 23169 23162 23190 23194
subst 23160 23162 23042 23167 23195
refl 23156
law 23197
subst 23159 23155 23042 23196 23198
+ 23149 0
+ 54 23191
= 23200 23201
spec 3977 23146 3978
spec 23202 23147 23203
subst 23154 23156 23043 23199 23204
* 54 23147
+ 23206 23206
* 54 23149
+ 23208 23208
= 23209 0
+ 23147 23206
+ 23149 23208
= 23212 23200
= 23208 0
* 54 23146
+ 6655 23215
* 54 9456
+ 6655 23217
= 23218 0
+ 54 23215
+ 54 23217
= 23221 252
= 23217 0
+ 4207 8701
+ 5414 9498
= 23225 0
+ 130 8701
+ 145 9498
= 23228 146
refl 23227
law 23230
subst 23229 8701 1288 22292 23231
= 23225 22296
refl 23224
law 23234
subst 23233 4207 130 6998 23235
subst 23226 23227 23146 23232 23236
* 54 146
+ 5414 58
= 23238 23239
spec 8140 130 8141
spec 23240 1288 23241
subst 23223 23224 23146 23237 23242
refl 23220
law 23244
subst 23222 23215 23146 23243 23245
+ 0 23217
= 23218 23247
refl 23216
law 23249
subst 23248 6655 54 6660 23250
subst 23219 23220 23147 23246 23251
spec 8136 23146 8142
subst 23214 23216 23147 23252 23253
refl 23211
law 23255
subst 23213 23206 23147 23254 23256
+ 0 23208
= 23209 23258
refl 23207
law 23260
subst 23259 23206 23147 23254 23261
subst 23210 23211 23152 23257 23262
spec 4010 23147 4016
subst 23151 23207 23152 23263 23264
subst 23151 23152 23043 23205 23265
* 3985 22586
* 3985 22662
= 23268 4008
= 22662 0
+ 130 10427
spec 23165 1288 23166
= 22662 146
refl 22586
law 23274
subst 23273 1801 10427 22341 23275
subst 23270 23271 23147 23272 23276
refl 23267
law 23278
subst 23269 22586 23147 23277 23279
* 0 22662
= 23020 23281
refl 23018
law 23283
subst 23282 387 3985 4045 23284
subst 23145 23267 23148 23280 23285
subst 23145 23148 23043 23266 23286
subst 23144 23018 23043 23287 23033
subst 23022 23044 23040 23143 23288
subst 23041 23019 23040 23289 23033
+ 0 4169
+ 23291 22246
+ 8 6960
+ 54 22354
+ 23293 23294
= 23295 0
+ 0 23043
+ 8 23047
= 23298 0
+ 0 23042
+ 54 23300
+ 8 23046
+ 54 23302
= 23303 252
spec 4903 23037 4905
refl 23301
law 23306
subst 23304 23300 23039 23305 23307
spec 4903 23042 4905
subst 23299 23301 23040 23308 23309
+ 4169 22246
+ 0 23311
+ 6960 23294
+ 8 23313
= 23314 11
= 23313 0
+ 54 23161
+ 130 23317
+ 54 9450
+ 54 23319
+ 145 23320
= 23321 0
+ 54 23162
+ 145 23319
+ 54 23324
= 23325 252
refl 23323
law 23327
subst 23326 23162 23042 23167 23328
spec 23165 23161 23166
subst 23322 23323 23043 23329 23330
+ 130 22246
+ 130 23332
+ 145 23294
+ 145 23334
= 23335 146
= 23334 0
+ 130 22245
+ 54 23338
+ 145 22354
+ 54 23340
= 23341 252
spec 23165 8658 23166
refl 23339
law 23344
subst 23342 23338 23161 23343 23345
spec 23165 22245 23166
subst 23337 23339 23317 23346 23347
refl 23333
law 23349
subst 23336 23332 23317 23348 23350
+ 6960 0
+ 145 146
= 23352 23353
spec 23110 130 23111
spec 23354 22246 23355
subst 23316 23333 23318 23351 23356
subst 23316 23318 23043 23331 23357
refl 23312
law 23359
subst 23315 23311 23043 23358 23360
+ 23293 0
+ 8 23352
= 23362 23363
spec 25 4169 6194
spec 23364 22246 23365
subst 23296 23312 23297 23361 23366
subst 23296 23297 23040 23310 23367
+ 23291 21896
+ 23293 21946
= 23370 23362
refl 23369
law 23372
subst 23371 21896 22246 22458 23373
+ 0 21946
= 23016 23375
+ 4169 0
+ 6960 8
= 23378 0
+ 130 2750
spec 4285 130 23069
+ 130 131
+ 145 4190
= 23383 146
spec 14218 0 14219
refl 23382
law 23386
subst 23384 131 2750 23385 23387
spec 23354 0 23355
subst 23379 23382 23380 23388 23389
subst 23379 23380 23291 23381 23390
= 21972 16
subst 23392 3147 4169 7014 22791
subst 21973 23377 23291 23391 23393
refl 23015
law 23395
subst 23376 16955 23291 23394 23396
subst 23017 23369 23292 23374 23397
subst 23017 23292 23040 23368 23398
subst 23017 23040 23019 23290 23399
subst 23017 23019 21015 23035 23400
= 22863 23375
refl 22796
law 23403
subst 23402 8 16955 3321 23404
subst 23014 23015 21015 23401 23405
mp 22798 3321 3321
intro 23407
intro 23408
mp 22802 22960 23409
intro 23410
dne 23411
= 0 21946
subst 23413 21896 22246 22458 22455
subst 22248 22246 21896 23414 22351
imp 22981 22977
imp 471 22988
all 23417
spec 2115 387 3321
spec 23418 1801 23419
spec 23416 10757 23420
mp 21970 23421 3321
subst 23005 22236 21896 23415 23422
mp 21982 23412 23423
subst 5890 22796 21015 23406 23424
mp 21016 3321 23425
intro 23426
mp 21971 23013 23427
intro 23428
dne 23429
intro 23430
* 7441 0
= 23432 21978
imp 23433 92
all 23434
imp 23435 92
imp 23436 92
+ 3366 0
= 20989 23438
= 7441 891
imp 23440 92
all 23441
imp 23442 92
imp 23443 92
imp 23436 23444
imp 23445 92
imp 23446 92
+ 20 7131
= 0 23448
imp 23446 23449
imp 23447 364
imp 23451 92
imp 23450 23452
* 7441 2716
s 23454
= 525 23455
imp 23456 92
all 23457
imp 23458 92
* 0 23455
+ 23460 130
= 3073 23461
imp 23462 92
all 23463
imp 23464 92
imp 23465 92
imp 23459 23466
imp 23467 92
= 7442 21978
imp 23469 92
all 23470
imp 23471 92
+ 17261 0
= 23473 22020
imp 23474 92
all 23475
imp 23476 92
* 17261 3073
s 23478
= 503 23479
imp 23480 92
all 23481
imp 23482 92
* 0 23479
+ 23484 145
= 5176 23485
imp 23486 92
all 23487
imp 23488 92
imp 23489 92
imp 23483 23490
imp 23491 92
= 10 22026
imp 23493 92
all 23494
imp 23495 92
+ 22031 8
= 5176 23497
imp 23498 92
all 23499
imp 23500 92
imp 23501 92
imp 23496 23502
imp 23503 92
* 17261 0
= 23505 22020
imp 23506 92
all 23507
imp 23508 92
= 17261 891
imp 23510 92
all 23511
imp 23512 92
imp 23513 92
imp 23509 23514
imp 23515 92
+ 130 7441
= 0 23517
imp 23516 23518
imp 23516 92
imp 23520 344
imp 23521 92
imp 23519 23522
imp 23523 92
imp 23504 23524
imp 23492 23525
imp 23477 23526
+ 21049 0
= 23528 22082
imp 23529 92
all 23530
imp 23531 92
* 21049 5176
s 23533
= 187 23534
imp 23535 92
all 23536
imp 23537 92
* 0 23534
+ 23539 20
= 7709 23540
imp 23541 92
all 23542
imp 23543 92
imp 23544 92
imp 23538 23545
imp 23546 92
= 10 22088
imp 23548 92
all 23549
imp 23550 92
+ 22093 8
= 7709 23552
imp 23553 92
all 23554
imp 23555 92
imp 23556 92
imp 23551 23557
imp 23558 92
* 21049 0
= 23560 22082
imp 23561 92
all 23562
imp 23563 92
= 21049 891
imp 23565 92
all 23566
imp 23567 92
imp 23568 92
imp 23564 23569
imp 23570 92
+ 8 17261
= 0 23572
imp 23571 23573
imp 23571 92
imp 23575 389
imp 23576 92
imp 23574 23577
imp 23578 92
imp 23559 23579
imp 23547 23580
imp 23532 23581
all 23582
spec 22194 2599 3321
spec 23583 20 23584
spec 23527 0 23585
= 7442 21946
imp 23587 92
all 23588
imp 23589 92
= 23473 22018
imp 23591 92
all 23592
imp 23593 92
= 23473 8
imp 23595 92
all 23596
imp 23597 92
imp 22221 23598
imp 23594 23599
= 23528 20
imp 23601 92
all 23602
imp 23603 92
= 23528 8
imp 23605 92
all 23606
imp 23607 92
imp 126 23608
imp 23604 23609
all 23610
spec 143 7131 3321
spec 23611 21896 23612
spec 23600 22224 23613
spec 120 7131 3321
mp 23590 23614 23615
mp 22017 23616 22518
mp 23472 23586 23617
mp 23468 23618 3321
mp 21961 23619 3321
mp 23451 3321 3321
intro 23621
intro 23622
mp 23453 23620 23623
intro 23624
dne 23625
mp 23436 3321 3321
intro 23627
intro 23628
mp 23445 3321 23629
intro 23630
dne 23631
mp 23436 3321 23632
intro 23633
mp 23447 23626 23634
subst 389 0 20 23635 3768
refl 20987
law 23637
subst 23439 20 0 23636 23638
* 7441 7664
s 23640
= 2117 23641
imp 23642 92
all 23643
imp 23644 92
* 0 23641
+ 23646 504
= 9047 23647
imp 23648 92
all 23649
imp 23650 92
imp 23651 92
imp 23645 23652
imp 23653 92
= 5821 10791
imp 23655 92
all 23656
imp 23657 92
= 9459 10818
imp 23659 92
all 23660
imp 23661 92
* 17261 9047
s 23663
= 2753 23664
imp 23665 92
all 23666
imp 23667 92
* 0 23664
+ 23669 761
= 9324 23670
imp 23671 92
all 23672
imp 23673 92
imp 23674 92
imp 23668 23675
imp 23676 92
= 10 23479
imp 23678 92
all 23679
imp 23680 92
+ 23484 8
= 5176 23682
imp 23683 92
all 23684
imp 23685 92
imp 23686 92
imp 23681 23687
imp 23688 92
= 504 23438
imp 23689 23690
imp 22641 23691
imp 23677 23692
imp 23662 23693
= 9463 22081
imp 23695 92
all 23696
imp 23697 92
* 21049 9324
s 23699
= 5846 23700
imp 23701 92
all 23702
imp 23703 92
* 0 23700
+ 23705 1143
= 10724 23706
imp 23707 92
all 23708
imp 23709 92
imp 23710 92
imp 23704 23711
imp 23712 92
= 10 23534
imp 23714 92
all 23715
imp 23716 92
+ 23539 8
= 7709 23718
imp 23719 92
all 23720
imp 23721 92
imp 23722 92
imp 23717 23723
imp 23724 92
= 761 2241
imp 23725 23726
imp 22691 23727
imp 23713 23728
imp 23698 23729
all 23730
= 11144 22142
imp 23732 92
all 23733
imp 23734 92
* 8890 10724
s 23736
= 525 23737
imp 23738 92
all 23739
imp 23740 92
* 0 23737
+ 23742 130
= 10757 23743
imp 23744 92
all 23745
imp 23746 92
imp 23747 92
imp 23741 23748
imp 23749 92
* 7672 9047
s 23751
= 187 23752
imp 23753 92
all 23754
imp 23755 92
* 0 23752
+ 23757 20
= 9324 23758
imp 23759 92
all 23760
imp 23761 92
imp 23762 92
imp 23756 23763
imp 23764 92
* 8890 7709
s 23766
= 10 23767
imp 23768 92
all 23769
imp 23770 92
* 0 23767
+ 23772 8
= 7664 23773
imp 23774 92
all 23775
imp 23776 92
imp 23777 92
imp 23771 23778
imp 23779 92
imp 23780 2242
imp 23765 23781
imp 23750 23782
imp 23735 23783
all 23784
all 23785
spec 23786 145 3321
spec 23731 130 23787
spec 23694 20 23788
= 5821 5205
imp 23790 92
all 23791
imp 23792 92
= 9459 7717
imp 23794 92
all 23795
imp 23796 92
= 9459 8
imp 23798 92
all 23799
imp 23800 92
imp 10420 23801
imp 23797 23802
= 9463 20
imp 23804 92
all 23805
imp 23806 92
= 9463 8
imp 23808 92
all 23809
imp 23810 92
imp 126 23811
imp 23807 23812
all 23813
spec 143 1288 3321
spec 23814 1801 23815
spec 23803 10757 23816
spec 120 1288 3321
mp 23793 23817 23818
mp 22497 23819 3321
mp 23658 23789 23820
mp 23654 23821 3321
mp 22622 23822 3321
mp 23468 23823 3321
subst 6073 20987 16955 23639 23824
+ 145 7131
= 8 23826
imp 23436 23827
imp 23437 20045
imp 23829 92
imp 23828 23830
= 10 22834
imp 23832 92
all 23833
imp 23834 92
+ 22839 8
= 9324 23836
imp 23837 92
all 23838
imp 23839 92
imp 23840 92
imp 23835 23841
imp 23842 92
+ 504 7441
= 0 23844
imp 23509 23845
imp 23509 92
imp 23847 4994
imp 23848 92
imp 23846 23849
imp 23850 92
imp 23843 23851
imp 23677 23852
imp 23477 23853
= 187 23700
imp 23855 92
all 23856
imp 23857 92
+ 23705 20
= 10724 23859
imp 23860 92
all 23861
imp 23862 92
imp 23863 92
imp 23858 23864
imp 23865 92
= 10 22875
imp 23867 92
all 23868
imp 23869 92
+ 22880 8
= 10724 23871
imp 23872 92
all 23873
imp 23874 92
imp 23875 92
imp 23870 23876
imp 23877 92
imp 23564 23573
imp 23564 92
imp 23880 389
imp 23881 92
imp 23879 23882
imp 23883 92
imp 23878 23884
imp 23866 23885
imp 23532 23886
all 23887
spec 22954 2599 3321
spec 23888 145 23889
spec 23854 8 23890
mp 23472 23891 23617
mp 23654 23892 3321
mp 22832 23893 3321
mp 23829 3321 3321
intro 23895
intro 23896
mp 23831 23894 23897
intro 23898
dne 23899
mp 23437 23900 3321
subst 546 145 16955 23825 23901
mp 21965 3321 23902
intro 23903
= 23844 0
+ 20987 7131
+ 20989 7441
= 23907 0
+ 3147 23448
+ 3366 23517
= 23910 23438
mp 23450 3321 3321
intro 23912
intro 23913
mp 23453 23620 23914
intro 23915
dne 23916
+ 2599 54
= 7131 23918
spec 23441 1288 3321
+ 2135 54
= 0 23921
= 23921 0
= 23921 6182
refl 23918
law 23925
subst 23924 2599 8658 22448 23926
subst 23923 22357 22245 22380 23927
subst 23922 23918 22245 23928 23926
subst 22409 22245 23918 23929 22453
mp 23919 23920 23930
intro 23931
mp 23443 23627 23932
intro 23933
mp 23446 23917 23934
subst 389 0 23448 23935 3768
refl 23909
law 23937
subst 23911 23448 0 23936 23938
+ 20 23037
+ 54 23940
= 0 23910
= 23910 0
+ 20 8658
+ 54 23944
+ 4169 23945
+ 130 9449
+ 54 23947
+ 6960 23948
= 23949 0
+ 20 23036
+ 54 23951
+ 130 23952
+ 130 9450
+ 54 23954
+ 145 23955
= 23956 0
+ 130 23951
+ 54 23958
+ 145 23954
+ 54 23960
= 23961 252
+ 145 131
+ 130 146
= 23963 23964
spec 23067 20 23068
spec 23965 23036 23966
refl 23959
law 23968
subst 23962 23958 23940 23967 23969
spec 23165 23951 23166
subst 23957 23959 23941 23970 23971
+ 130 23945
+ 130 23973
+ 145 23948
+ 145 23975
= 23976 146
= 23975 0
+ 130 23944
+ 54 23979
+ 145 23947
+ 54 23981
= 23982 252
spec 23965 8658 23966
refl 23980
law 23985
subst 23983 23979 23951 23984 23986
spec 23165 23944 23166
subst 23978 23980 23952 23987 23988
refl 23974
law 23990
subst 23977 23973 23952 23989 23991
spec 23354 23945 23355
subst 23950 23974 23953 23992 23993
subst 23950 23953 23941 23972 23994
+ 4169 23448
+ 6960 23517
= 23997 23352
= 23517 0
+ 20 22245
spec 13714 8658 13715
= 23517 131
refl 23448
law 24003
subst 24002 7131 22245 22453 24004
subst 23999 24000 23945 24001 24005
refl 23996
law 24007
subst 23998 23448 23945 24006 24008
+ 0 23517
= 23910 24010
subst 24011 3147 4169 7014 23938
subst 23943 23996 23946 24009 24012
subst 23943 23946 23941 23995 24013
subst 23942 23909 23941 24014 23938
+ 20 4169
+ 24016 22245
+ 130 6960
+ 24018 22354
= 24019 0
+ 20 23042
spec 13714 23037 13715
+ 4169 22245
+ 20 24023
+ 6960 22354
+ 130 24025
= 24026 131
= 24025 0
+ 130 23338
+ 145 23340
= 24030 146
refl 24029
law 24032
subst 24031 23338 23161 23343 24033
spec 23354 22245 23355
subst 24028 24029 23162 24034 24035
subst 24028 23162 23042 23167 24036
refl 24024
law 24038
subst 24027 24023 23042 24037 24039
+ 24018 0
+ 130 23352
= 24041 24042
spec 13730 4169 13731
spec 24043 22245 24044
subst 24020 24024 24021 24040 24045
subst 24020 24021 23941 24022 24046
+ 24016 7131
+ 24018 7441
= 24049 24041
refl 24048
law 24051
subst 24050 7131 22245 22453 24052
+ 0 7441
= 23907 24054
= 20989 0
+ 4169 20
+ 6960 130
= 24058 0
+ 130 597
spec 23965 130 23966
+ 130 629
+ 145 130
+ 145 24063
= 24064 146
spec 14218 20 14219
refl 24062
law 24067
subst 24065 629 597 24066 24068
spec 23354 20 23355
subst 24059 24062 24060 24069 24070
subst 24059 24060 24016 24061 24071
= 20989 2750
subst 24073 3147 4169 7014 23638
subst 24056 24057 24016 24072 24074
refl 23906
law 24076
subst 24055 20987 24016 24075 24077
subst 23908 24048 24017 24053 24078
subst 23908 24017 23941 24047 24079
subst 23908 23941 23909 24015 24080
subst 23908 23909 16955 23939 24081
= 23844 24054
refl 23826
law 24084
subst 24083 145 20987 23824 24085
subst 23905 23906 16955 24082 24086
mp 23828 3321 3321
intro 24088
intro 24089
mp 23831 23894 24090
intro 24091
dne 24092
mp 23436 24093 3321
subst 546 23826 16955 24087 24094
mp 21965 3321 24095
intro 24096
mp 23437 23904 24097
intro 24098
dne 24099
mp 21965 23431 24100
mp 21016 3321 24101
intro 24102
gen 24103
mp 21963 21964 24104
intro 24105
dne 24106
mp 20992 3321 24107
intro 24108
gen 24109
mp 21913 21945 24110
intro 24111
dne 24112
mp 20990 3321 24113
intro 24114
gen 24115
mp 21863 21895 24116
intro 24117
dne 24118
mp 20988 3321 24119
intro 24120
gen 24121
mp 21814 21846 24122
intro 24123
dne 24124
mp 16953 3321 24125
intro 24126
gen 24127
mp 21768 21800 24128
intro 24129
dne 24130
intro 24131
* 387 264
s 3148
= 21259 0
+ 54 4169
+ 54 24136
= 0 21720
= 21720 0
+ 24136 54
+ 54 6960
+ 24141 54
= 24142 0
+ 4169 54
+ 54 24144
+ 6960 54
+ 54 24146
= 24147 252
= 24146 0
+ 130 4871
spec 23165 130 23166
+ 130 4840
+ 145 13717
= 24153 146
refl 24152
law 24155
subst 24154 4840 4871 14220 24156
spec 23354 54 23355
subst 24149 24152 24150 24157 24158
subst 24149 24150 24136 24151 24159
refl 24145
law 24161
subst 24148 24144 24136 24160 24162
+ 24141 0
+ 54 23352
= 24164 24165
spec 3977 4169 3978
spec 24166 54 24167
subst 24143 24145 24137 24163 24168
s 24136
= 0 24142
+ 24136 1
s 24172
+ 24141 1
s 24174
= 24175 211
add0 24136
law 24177
refl 24173
law 24179
subst 24176 24172 24136 24178 24180
addS 24136 1
law 24182
subst 24143 24173 24170 24181 24183
refl 24140
law 24185
subst 24171 24140 24170 24184 24186
= 21720 211
= 3367 0
s 4169
= 0 24146
+ 4169 1
s 24192
+ 6960 1
s 24194
= 24195 211
add0 4169
law 24197
refl 24193
law 24199
subst 24196 24192 4169 24198 24200
addS 4169 1
law 24202
subst 24149 24193 24190 24201 24203
refl 24144
law 24205
subst 24191 24144 24190 24204 24206
= 3367 211
refl 3148
law 24209
subst 24208 3147 4169 7014 24210
subst 24189 24190 24144 24207 24211
subst 24189 24144 24136 24160 24212
refl 24134
law 24214
subst 24188 3148 24136 24213 24215
subst 24139 24170 24140 24187 24216
subst 24139 24140 24137 24169 24217
subst 24138 24134 24137 24218 24215
* 3985 4871
* 3985 13710
= 24221 0
+ 4871 4871
+ 13710 13710
= 24224 0
+ 54 24150
+ 145 13710
+ 54 24227
= 24228 252
refl 24226
law 24230
subst 24229 24150 24136 24151 24231
+ 13710 0
= 24233 23164
spec 3977 130 3978
spec 24234 4871 24235
subst 24225 24226 24137 24232 24236
* 54 4871
+ 24238 24238
* 54 13710
+ 24240 24240
= 24241 0
+ 4871 24238
+ 13710 24240
= 24244 24233
= 24240 0
+ 6655 4207
+ 6655 5414
= 24248 0
+ 54 4207
+ 54 5414
= 24251 252
refl 24250
law 24253
subst 24252 4207 130 6998 24254
= 24248 7002
refl 24247
law 24257
subst 24256 6655 54 6660 24258
subst 24249 24250 4871 24255 24259
spec 8136 130 8142
subst 24246 24247 4871 24260 24261
refl 24243
law 24263
subst 24245 24238 4871 24262 24264
+ 0 24240
= 24241 24266
refl 24239
law 24268
subst 24267 24238 4871 24262 24269
subst 24242 24243 24223 24265 24270
spec 4010 4871 4016
subst 24222 24239 24223 24271 24272
subst 24222 24223 24137 24237 24273
* 3985 264
* 3985 502
= 24276 4008
refl 24275
law 24278
subst 24277 264 4871 14237 24279
* 0 502
= 21259 24281
refl 24133
law 24283
subst 24282 387 3985 4045 24284
subst 24135 24275 24220 24280 24285
subst 24135 24220 24137 24274 24286
subst 24135 24137 24134 24219 24287
subst 11026 24133 24134 24288 3321
mp 21751 24132 24289
intro 24290
* 9 2716
s 24292
= 503 24293
imp 24294 92
all 24295
imp 24296 92
* 0 24293
+ 24298 145
= 3073 24299
imp 24300 92
all 24301
imp 24302 92
imp 24303 92
imp 24297 24304
imp 24305 92
subst 24306 24133 24134 24288 3321
mp 21736 24291 24307
intro 24308
intro 24309
intro 24310
intro 24311
gen 24312
gen 24313
gen 24314
intro 24315
gen 24316
mp 21314 21719 24317
spec 21254 1321 24318
spec 21201 1288 24319
spec 21150 1143 24320
spec 21099 761 24321
spec 110 1321 3321
mp 11076 24322 24323
mp 21048 24324 3321
mp 21033 24325 3321
mp 21004 24326 3321
intro 24327
mp 17345 3321 3321
intro 24329
intro 24330
mp 21005 3321 24331
intro 24332
dne 24333
mp 17345 24328 24334
intro 24335
mp 21004 3321 3321
intro 24337
intro 24338
mp 21005 3321 24339
intro 24340
dne 24341
mp 21004 24336 24342
intro 24343
mp 21006 3321 3321
intro 24345
intro 24346
mp 21008 3321 24347
intro 24348
dne 24349
mp 21006 24344 24350
intro 24351
mp 21008 3321 6114
intro 24353
dne 24354
mp 1691 24352 24355
intro 24356
mp 21009 24357 3321
mp 21018 3321 24358
intro 24359
gen 24360
mp 21011 3321 24361
intro 24362
dne 24363
mp 21016 3321 24364
intro 24365
gen 24366
mp 21014 3321 24367
intro 24368
dne 24369
intro 24370
mp 5156 3321 3321
intro 24372
intro 24373
mp 7846 3321 24374
intro 24375
dne 24376
mp 5156 24371 24377
intro 24378
mp 7845 3321 3321
intro 24380
intro 24381
mp 7846 3321 24382
intro 24383
dne 24384
mp 7845 24379 24385
intro 24386
mp 7847 3321 3321
intro 24388
intro 24389
mp 7849 3321 24390
intro 24391
dne 24392
mp 7847 24387 24393
intro 24394
mp 7849 3321 6114
intro 24396
dne 24397
mp 1691 24395 24398
intro 24399
mp 7850 24400 3321
mp 20992 3321 24401
intro 24402
gen 24403
mp 7852 3321 24404
intro 24405
dne 24406
mp 20990 3321 24407
intro 24408
gen 24409
mp 7855 3321 24410
intro 24411
dne 24412
intro 24413
mp 2155 3321 3321
intro 24415
intro 24416
mp 2157 3321 24417
intro 24418
dne 24419
mp 2155 24414 24420
intro 24421
mp 2134 3321 3321
intro 24423
intro 24424
mp 2157 3321 24425
intro 24426
dne 24427
mp 2134 24422 24428
intro 24429
mp 2158 3321 3321
intro 24431
intro 24432
mp 2160 3321 24433
intro 24434
dne 24435
mp 2158 24430 24436
intro 24437
mp 2160 3321 6114
intro 24439
dne 24440
mp 1691 24438 24441
intro 24442
mp 2161 24443 3321
mp 20988 3321 24444
intro 24445
gen 24446
mp 2163 3321 24447
intro 24448
dne 24449
mp 16953 3321 24450
intro 24451
gen 24452
mp 2166 3321 24453
intro 24454
dne 24455
intro 24456
intro 24457
intro 24458
gen 24459
gen 24460
gen 24461
gen 24462
mp 2249 20986 24463
intro 24464
* 530 0
= 24466 164
imp 24467 92
all 24468
imp 24469 92
spec 24468 0 3321
* 530 8
= 24472 0
* 145 166
= 24474 477
refl 20822
law 24476
subst 24475 73 8 3321 24477
* 0 2388
= 0 24474
= 24474 0
* 130 4199
* 145 14045
= 24483 0
* 8 530
= 24485 62
refl 4028
law 24487
subst 24486 312 2388 6970 24488
* 1663 20
spec 13616 20 13618
* 346 20
* 475 130
= 24493 1663
refl 24492
law 24495
subst 24494 346 1663 13621 24496
= 0 24493
spec 13628 20 13634
subst 24498 24492 24482 24499 24496
subst 24484 24492 24490 24497 24500
subst 24484 24490 4028 24491 24501
subst 24484 4028 24479 24489 24502
subst 24475 73 4199 19534 24477
subst 24481 24482 24479 24503 24504
subst 24480 20822 24479 24505 24477
* 4105 8
= 24507 0
* 20 1663
* 130 13613
= 24510 0
* 4199 130
spec 20734 130 20735
* 73 130
* 166 145
= 24515 6967
refl 24514
law 24517
subst 24516 73 4199 19534 24518
= 0 24515
spec 20746 130 20749
subst 24520 24514 24509 24521 24518
subst 24511 24514 24512 24519 24522
subst 24511 24512 24479 24513 24523
* 130 475
= 24525 346
refl 20809
law 24527
subst 24526 346 1663 13621 24528
* 4105 0
* 130 477
= 24530 24531
spec 20747 130 20748
spec 24532 0 24533
subst 24508 20809 24509 24529 24534
subst 24508 24509 24479 24524 24535
= 24472 67
refl 2103
law 24538
subst 24537 312 2388 6970 24539
subst 24473 20808 24479 24536 24540
subst 24473 24479 20822 24506 24541
subst 24473 20822 166 24478 24542
mp 2104 24471 24543
intro 24544
mp 24470 3321 24545
intro 24546
gen 24547
mp 470 3321 24548
intro 24549
dne 24550
intro 24551
gen 24552
gen 24553
gen 24554
mp 2116 24465 24555
intro 24556
spec 438 0 3321
spec 216 130 3321
mp 2640 24559 3321
= 166 20
* 166 211
= 24562 238
* 164 211
* 130 211
= 24564 24565
= 164 130
imp 24566 24567
* 2858 211
= 24569 239
= 2858 8
imp 24570 24571
all 24572
spec 247 166 3321
spec 24573 20 24574
spec 24568 0 24575
* 164 0
= 24577 346
* 164 504
= 24579 0
* 3787 20
= 24581 0
subst 24582 164 2383 9973 3321
* 8 4105
= 0 24581
* 8799 20
= 24586 0
* 145 2378
= 24588 0
* 14045 145
* 2383 0
* 20 477
= 24591 24592
spec 20811 130 20812
spec 24593 145 24594
= 24579 8823
refl 24515
law 24597
subst 24596 166 14045 14056 24598
= 0 24579
* 145 73
= 24577 24601
spec 13632 8 13633
spec 24602 145 24603
subst 24600 24515 24510 24604 24598
subst 24589 24515 24590 24599 24605
subst 24589 24590 24584 24595 24606
* 145 19739
= 24608 477
spec 9971 8 9972
refl 24525
law 24611
subst 24609 475 13613 24610 24612
* 8799 0
* 145 598
= 24614 24615
spec 13632 145 13633
spec 24616 8 24617
subst 24587 24525 24510 24613 24618
subst 24587 24510 24584 24607 24619
= 24581 4199
spec 9971 130 9972
refl 24472
law 24623
subst 24621 530 4105 24622 24624
subst 24582 24507 24584 24620 24625
subst 24585 24472 24584 24626 24624
subst 24580 24590 24584 24595 24599
subst 24580 24584 24472 24627 24628
subst 24580 24472 2383 24583 24629
subst 24578 145 211 3321 24630
mp 24563 24576 24631
mp 24561 3321 24632
intro 24633
gen 24634
mp 7584 24560 24635
intro 24636
dne 24637
mp 468 24558 24638
intro 24639
mp 440 3321 24640
intro 24641
gen 24642
mp 2106 3321 24643
intro 24644
dne 24645
intro 24646
intro 24647
gen 24648
gen 24649
gen 24650
mp 2112 24557 24651
intro 24652
imp 1619 92
all 24654
imp 24655 92
imp 2099 24656
all 24657
imp 1592 92
all 24659
imp 24660 92
ind 2099
spec 24659 54 3321
mp 1480 24663 12498
intro 24664
mp 24661 24662 24665
imp 16555 92
all 24667
imp 24668 92
spec 24667 4199 3321
s 15796
+ 24671 0
= 24672 1787
imp 24673 92
all 24674
imp 24675 92
+ 1792 15796
= 20 24677
imp 24678 92
all 24679
imp 24680 92
imp 24681 92
imp 24676 24682
imp 24683 92
imp 24684 92
imp 16533 24685
imp 24686 92
imp 24687 92
imp 1367 24688
imp 24689 92
imp 24690 92
all 24691
imp 24692 92
imp 24693 92
all 24694
imp 24695 92
imp 1662 24696
s 15086
+ 24698 0
= 24699 1416
imp 24700 92
all 24701
imp 24702 92
+ 1421 15086
= 20 24704
imp 24705 92
all 24706
imp 24707 92
imp 24708 92
imp 24703 24709
imp 24710 92
imp 24711 92
imp 13254 24712
imp 24713 92
imp 24714 92
imp 1367 24715
imp 24716 92
imp 24717 92
all 24718
imp 24719 92
imp 24720 92
all 24721
imp 24722 92
imp 2850 24723
all 24724
spec 1444 20 3321
spec 24725 8 24726
spec 24697 0 24727
mp 1402 24728 3321
mp 1441 24670 24729
intro 24730
mp 24669 3321 24731
intro 24732
gen 24733
mp 2098 3321 24734
intro 24735
dne 24736
intro 24737
gen 24738
mp 24658 24666 24739
gen 24740
mp 2101 24653 24741
intro 24742
imp 1650 2570
imp 24744 92
imp 24745 92
imp 1691 24746
imp 24747 92
imp 24748 92
all 24749
imp 24750 92
imp 24751 92
all 24752
imp 24753 92
imp 24754 92
all 24755
imp 1831 1923
all 24757
all 24758
all 24759
imp 24760 92
imp 1277 24761
imp 24762 92
imp 24763 92
imp 1691 24764
imp 24765 92
imp 24766 92
all 24767
imp 24768 92
imp 24769 92
all 24770
imp 24771 92
imp 24772 92
all 24773
imp 24774 92
spec 1999 8 3321
spec 24775 8 24776
imp 1519 3419
imp 24778 92
imp 24779 92
imp 1691 24780
imp 24781 92
imp 24782 92
all 24783
imp 24784 92
imp 24785 92
all 24786
imp 24787 92
imp 2668 546
imp 5076 24789
imp 2020 24790
imp 14478 122
imp 12236 24792
imp 14452 24793
all 24794
imp 1519 10235
imp 24796 92
imp 24797 92
imp 1691 24798
imp 24799 92
imp 24800 92
all 24801
imp 24802 92
imp 24803 92
all 24804
imp 24805 92
imp 24806 17530
imp 8420 24807
all 24808
all 24809
spec 2037 20 3321
spec 24810 20 24811
spec 24795 8 24812
spec 24791 0 24813
mp 4672 24814 3321
mp 24788 24815 3321
mp 24754 24816 3321
subst 364 8 0 24817 13604
subst 2668 0 8 24818 3321
mp 2581 3321 24819
intro 24820
gen 24821
mp 24756 24777 24822
intro 24823
dne 24824
intro 24825
intro 24826
gen 24827
gen 24828
mp 2096 24743 24829
intro 24830
mp 11660 3321 18704
intro 24832
mp 18510 18664 24833
subst 344 20 0 24834 6016
subst 546 0 20 24835 18820
imp 11660 18822
imp 11662 545
imp 24838 92
imp 24837 24839
imp 18535 18864
imp 18535 92
imp 24842 364
imp 24843 92
imp 24841 24844
imp 24845 92
imp 18856 24846
imp 18750 24847
imp 18531 24848
imp 18590 18599
imp 18590 92
imp 24851 389
imp 24852 92
imp 24850 24853
imp 24854 92
imp 18888 24855
imp 18784 24856
imp 18555 24857
all 24858
imp 18935 10702
imp 18920 24860
imp 10692 24861
all 24862
all 24863
spec 24864 145 3321
spec 24859 8 24865
spec 24849 130 24866
mp 11656 24867 3321
mp 18727 24868 3321
mp 18841 24869 3321
mp 24838 3321 3321
intro 24871
intro 24872
mp 24840 24870 24873
intro 24874
dne 24875
mp 11662 24876 3321
subst 6467 8 20 24836 24877
mp 16744 3321 24878
intro 24879
= 7709 891
imp 24881 92
all 24882
imp 24883 92
= 10990 8
imp 24885 92
all 24886
imp 24887 92
imp 24888 18539
imp 895 24889
spec 2015 502 3321
spec 24890 5176 24891
mp 24884 24892 3321
mp 11660 24893 3321
mp 18503 18699 24894
intro 24895
mp 18509 18976 24896
subst 344 20 4611 24897 6016
subst 18970 4611 20 24898 19003
mp 24837 3321 3321
intro 24900
intro 24901
mp 24840 24870 24902
intro 24903
dne 24904
mp 11660 24905 3321
subst 6467 5743 20 24899 24906
mp 16744 3321 24907
intro 24908
mp 11662 24880 24909
intro 24910
dne 24911
mp 16744 3321 24912
intro 24913
gen 24914
mp 18478 18495 24915
intro 24916
dne 24917
mp 40 3321 24918
intro 24919
gen 24920
mp 18447 18464 24921
intro 24922
dne 24923
intro 24924
intro 24925
intro 24926
gen 24927
gen 24928
intro 24929
gen 24930
mp 18278 18430 24931
spec 18259 761 24932
spec 18251 504 24933
spec 18220 145 24934
mp 9719 24935 19041
mp 18183 24936 3321
mp 11528 24937 3321
intro 24938
mp 18155 24939 19051
intro 24940
mp 11528 24941 19059
intro 24942
mp 18158 24943 19067
intro 24944
mp 1691 24945 19072
intro 24946
mp 18161 24947 3321
mp 18168 3321 24948
intro 24949
gen 24950
mp 18163 3321 24951
intro 24952
dne 24953
mp 18167 3321 24954
intro 24955
gen 24956
mp 18166 3321 24957
intro 24958
dne 24959
intro 24960
mp 1764 3321 11420
intro 24962
dne 24963
mp 1762 24961 24964
intro 24965
mp 1764 3321 19099
intro 24967
dne 24968
mp 1519 24966 24969
intro 24970
mp 1765 3321 3321
intro 24972
intro 24973
mp 1767 3321 24974
intro 24975
dne 24976
mp 1765 24971 24977
intro 24978
mp 1767 3321 6114
intro 24980
dne 24981
mp 1691 24979 24982
intro 24983
mp 1768 24984 3321
mp 16744 3321 24985
intro 24986
gen 24987
mp 1770 3321 24988
intro 24989
dne 24990
mp 40 3321 24991
intro 24992
gen 24993
mp 1773 3321 24994
intro 24995
dne 24996
intro 24997
intro 24998
intro 24999
gen 25000
gen 25001
gen 25002
gen 25003
mp 2038 24831 25004
intro 25005
imp 3365 92
imp 25007 2012
imp 2012 25007
imp 25009 92
imp 25008 25010
spec 900 8 3321
mp 25008 3321 3321
intro 25013
intro 25014
mp 25011 25012 25015
intro 25016
dne 25017
spec 2002 0 3321
mp 895 25019 3321
= 399 20
imp 25021 92
all 25022
imp 25023 92
= 399 130
imp 25025 92
all 25026
imp 25027 92
imp 448 425
imp 25028 25029
imp 471 425
imp 25024 25031
all 25032
spec 2007 387 3321
spec 25033 8 25034
spec 25030 0 25035
imp 3365 25024
imp 25024 3365
imp 25038 92
imp 25037 25039
spec 430 8 3321
mp 25037 3321 3321
intro 25042
intro 25043
mp 25040 25041 25044
intro 25045
dne 25046
mp 3365 25047 3321
mp 25024 25036 25048
mp 471 25049 3321
mp 425 25020 25050
intro 25051
mp 25007 25018 25052
intro 25053
intro 25054
gen 25055
gen 25056
mp 2016 25006 25057
intro 25058
= 598 130
imp 25060 92
all 25061
imp 25062 92
= 13627 20
spec 25061 62 3321
* 504 72
= 25066 0
* 19739 8
= 25068 0
= 25068 67
refl 13626
law 25071
subst 25070 475 130 3321 25072
subst 25069 346 20 3321 25073
= 0 25068
* 504 73
= 19740 25076
* 762 0
* 761 62
= 25078 25079
all 25080
spec 89 145 3321
spec 25081 8 25082
spec 25077 0 25083
subst 25075 13626 13627 25084 25072
subst 25067 13626 20 25074 25085
mp 25064 25065 25086
intro 25087
mp 25063 3321 25088
intro 25089
gen 25090
mp 439 3321 25091
intro 25092
dne 25093
mp 6901 3321 25094
intro 25095
gen 25096
mp 439 3321 25097
intro 25098
dne 25099
intro 25100
intro 25101
gen 25102
gen 25103
gen 25104
mp 2008 25059 25105
intro 25106
mp 427 3321 3321
intro 25108
intro 25109
mp 429 19268 25110
intro 25111
dne 25112
mp 425 25113 3321
mp 421 12510 25114
intro 25115
intro 25116
gen 25117
mp 2003 25107 25118
intro 25119
= 525 3513
imp 25121 92
all 25122
imp 25123 92
imp 25124 1979
all 25125
all 25126
all 25127
imp 25128 92
imp 1607 25129
imp 25130 92
imp 25131 92
imp 1691 25132
imp 25133 92
imp 25134 92
all 25135
imp 25136 92
imp 25137 92
all 25138
imp 25139 92
imp 25140 92
all 25141
imp 25142 92
imp 1998 25143
all 25144
imp 1695 2076
all 25146
all 25147
all 25148
imp 25149 92
imp 1580 25150
imp 25151 92
imp 25152 92
imp 1691 25153
imp 25154 92
imp 25155 92
all 25156
imp 25157 92
imp 25158 92
all 25159
imp 25160 92
imp 25161 92
all 25162
imp 25163 92
ind 1998
spec 25162 1 3321
spec 1912 0 3321
mp 1912 25166 25167
intro 25168
mp 25164 25165 25169
imp 1963 92
all 25171
imp 25172 92
imp 1947 92
all 25174
* 186 0
= 25176 130
imp 25177 92
all 25178
imp 25179 92
imp 6155 92
imp 25180 25181
imp 25182 92
imp 25183 92
imp 25175 92
= 0 3949
imp 25183 25186
= 0 0
imp 25184 25188
imp 25189 92
imp 25187 25190
imp 25191 92
spec 25174 0 3321
mp 25183 3321 3321
intro 25194
dne 25195
intro 25196
mp 25187 3321 25197
intro 3768
mp 25189 25198 25199
intro 25200
mp 25192 25193 25201
intro 25202
mp 25185 3321 25203
intro 25204
= 3949 3949
imp 25183 25206
= 3949 0
imp 25184 25208
imp 25209 92
imp 25207 25210
imp 25211 92
spec 25174 3949 3321
intro 4909
mp 25207 3321 25214
mp 25209 25215 25197
intro 25216
mp 25212 25213 25217
intro 25218
mp 25185 3321 25219
intro 25220
mp 25184 25205 25221
intro 25222
dne 25223
imp 12325 14462
all 25225
all 25226
all 25227
imp 25228 92
imp 6515 25229
imp 25230 92
imp 25231 92
imp 1691 25232
imp 25233 92
imp 25234 92
all 25235
imp 25236 92
imp 25237 92
all 25238
imp 25239 92
imp 25240 92
all 25241
imp 25242 92
spec 25241 0 3321
imp 2186 14462
all 25245
all 25246
all 25247
imp 25248 92
imp 3485 25249
imp 25250 92
imp 25251 92
imp 1691 25252
imp 25253 92
imp 25254 92
all 25255
imp 25256 92
imp 25257 92
all 25258
imp 25259 92
= 502 891
imp 25261 92
all 25262
imp 25263 92
imp 25264 92
imp 12315 25265
imp 25266 92
imp 25267 11643
imp 25267 92
imp 25269 364
imp 25270 92
imp 25268 25271
imp 25272 92
imp 25273 25240
imp 25260 25274
imp 3528 18156
imp 25276 92
imp 25277 92
imp 1691 25278
imp 25279 92
imp 25280 92
all 25281
imp 25282 92
imp 25283 92
all 25284
imp 25285 92
imp 12358 18504
imp 25287 92
imp 25288 5744
imp 25288 92
imp 25290 389
imp 25291 92
imp 25289 25292
imp 25293 92
imp 12383 16978
all 25295
all 25296
all 25297
imp 25298 92
imp 12379 25299
imp 25300 92
imp 25301 92
imp 1691 25302
imp 25303 92
imp 25304 92
all 25305
imp 25306 92
imp 25307 92
all 25308
imp 25309 92
imp 25294 25310
imp 25286 25311
all 25312
imp 1746 17043
all 25314
all 25315
all 25316
imp 25317 92
imp 1519 25318
imp 25319 92
imp 25320 92
imp 1691 25321
imp 25322 92
imp 25323 92
all 25324
imp 25325 92
imp 25326 92
all 25327
imp 25328 92
imp 1805 17043
all 25330
all 25331
all 25332
imp 25333 92
imp 1800 25334
imp 25335 92
imp 25336 92
imp 1691 25337
imp 25338 92
imp 25339 92
all 25340
imp 25341 92
imp 25342 92
all 25343
imp 25344 92
imp 2074 25345
imp 25329 25346
all 25347
all 25348
spec 1968 130 3321
spec 25349 20 25350
spec 25313 8 25351
spec 25275 0 25352
mp 1939 25353 3321
mp 1947 25354 3321
mp 1963 25244 25355
intro 25356
mp 25243 3321 25357
intro 25358
gen 25359
mp 25175 25224 25360
intro 25361
dne 25362
mp 25173 3321 25363
intro 25364
gen 25365
mp 1997 3321 25366
intro 25367
dne 25368
intro 25369
gen 25370
mp 25145 25170 25371
gen 25372
mp 2000 25120 25373
intro 25374
imp 6491 25229
imp 25376 92
imp 25377 92
imp 1691 25378
imp 25379 92
imp 25380 92
all 25381
imp 25382 92
imp 25383 92
all 25384
imp 25385 92
= 2117 12366
imp 25387 92
all 25388
imp 25389 92
+ 12371 504
= 20 25391
imp 25392 92
all 25393
imp 25394 92
imp 25395 92
imp 25390 25396
imp 25397 92
imp 25398 25299
imp 25399 92
imp 25400 92
imp 1691 25401
imp 25402 92
imp 25403 92
all 25404
imp 25405 92
imp 25406 92
all 25407
imp 25408 92
imp 5525 970
imp 14698 25410
all 25411
all 25412
imp 25413 92
imp 25398 25414
imp 25415 92
imp 25416 92
all 25417
imp 25418 92
imp 25419 92
all 25420
imp 1152 970
imp 14756 25422
all 25423
all 25424
imp 25425 92
imp 14799 25426
imp 25427 92
imp 25428 92
all 25429
imp 25430 92
imp 25431 92
all 25432
imp 25433 92
= 1321 1290
imp 25435 92
all 25436
imp 25437 92
imp 25438 92
imp 1287 25439
imp 25440 92
imp 25441 970
imp 1281 25442
all 25443
all 25444
imp 25445 92
imp 1277 25446
imp 25447 92
imp 25448 92
all 25449
imp 25450 92
imp 25451 92
all 25452
imp 25453 92
all 25454
all 25455
spec 1313 8 3321
spec 25456 0 25457
spec 1311 502 25458
spec 25434 20 25459
= 2753 14762
imp 25461 92
all 25462
imp 25463 92
+ 14767 761
= 20 25465
imp 25466 92
all 25467
imp 25468 92
imp 25469 92
imp 25464 25470
imp 25471 92
= 525 7719
imp 25473 92
all 25474
imp 25475 92
imp 25476 17043
all 25477
all 25478
all 25479
imp 25480 92
imp 25472 25481
imp 25482 92
imp 25483 92
imp 1691 25484
imp 25485 92
imp 25486 92
all 25487
imp 25488 92
imp 25489 92
all 25490
imp 25491 92
= 5846 14823
imp 25493 92
all 25494
imp 25495 92
+ 14828 1143
= 20 25497
imp 25498 92
all 25499
imp 25500 92
imp 25501 92
imp 25496 25502
imp 25503 92
= 525 7672
imp 25505 92
all 25506
imp 25507 92
imp 7861 1886
imp 25509 92
imp 25510 1717
imp 25510 92
imp 25512 389
imp 25513 92
imp 25511 25514
imp 25515 92
imp 1711 25516
imp 1102 25517
imp 25508 25518
all 25519
all 25520
all 25521
imp 25522 92
imp 25504 25523
imp 25524 92
imp 25525 92
imp 1691 25526
imp 25527 92
imp 25528 92
all 25529
imp 25530 92
imp 25531 92
all 25532
imp 25533 92
= 130 1684
imp 25535 92
all 25536
imp 25537 92
imp 25538 92
imp 1683 25539
imp 25540 92
= 130 25465
imp 25542 92
all 25543
imp 25544 92
imp 25545 92
imp 25464 25546
imp 25547 92
imp 11507 17041
imp 11500 25549
imp 25476 25550
all 25551
all 25552
all 25553
imp 25554 92
imp 25548 25555
imp 25556 92
imp 25557 92
imp 25541 25558
imp 25559 92
imp 25560 92
all 25561
imp 25562 92
spec 25532 8 3321
spec 25561 0 3321
= 252 3513
imp 25566 92
all 25567
imp 25568 92
= 252 1801
imp 25570 92
all 25571
imp 25572 92
imp 5440 5362
imp 25573 25574
spec 25412 1 3321
spec 25575 1 25576
spec 262 761 3321
mp 25569 25577 25578
mp 11293 25579 3321
mp 1691 3321 25580
mp 25398 3321 3321
= 20 1321
imp 25583 92
= 525 18432
imp 25585 92
all 25586
imp 25587 92
+ 18437 130
= 1288 25589
imp 25590 92
all 25591
imp 25592 92
imp 25593 92
imp 25588 25594
imp 25595 92
= 10 21277
imp 25597 92
all 25598
imp 25599 92
+ 21282 8
= 1288 25601
imp 25602 92
all 25603
imp 25604 92
imp 25605 92
imp 25600 25606
imp 25607 92
imp 11641 25265
imp 25609 92
imp 25610 11643
imp 25610 92
imp 25612 364
imp 25613 92
imp 25611 25614
imp 25615 92
imp 25608 25616
imp 25596 25617
imp 11625 25618
= 10 18828
imp 25620 92
all 25621
imp 25622 92
+ 18833 8
= 1321 25624
imp 25625 92
all 25626
imp 25627 92
imp 25628 92
imp 25623 25629
imp 25630 92
imp 18509 5744
imp 18510 389
imp 25633 92
imp 25632 25634
imp 25635 92
imp 25631 25636
imp 18727 25637
imp 11656 25638
all 25639
imp 7928 1886
imp 25641 92
imp 25642 1717
imp 25642 92
imp 25644 389
imp 25645 92
imp 25643 25646
imp 25647 92
imp 18639 25648
imp 18624 25649
imp 7901 25650
all 25651
all 25652
spec 25653 20 3321
spec 25640 8 25654
spec 25619 0 25655
mp 3072 25656 3321
imp 16127 1331
all 25658
all 25659
= 187 9055
imp 25661 92
all 25662
imp 25663 92
imp 21878 1297
imp 25664 25665
all 25666
all 25667
= 503 7719
imp 25669 92
all 25670
imp 25671 92
imp 5592 18445
imp 25672 25673
imp 25668 25674
s 7664
= 187 25676
imp 25677 92
all 25678
imp 25679 92
imp 21829 1330
imp 25680 25681
all 25682
all 25683
imp 1152 1330
imp 16127 25685
imp 25684 25686
all 25687
imp 21783 21878
imp 735 25689
all 25690
all 25691
imp 1297 21878
imp 669 25693
imp 25692 25694
all 25695
all 25696
* 186 5176
s 25698
= 10 25699
imp 25700 92
all 25701
imp 25702 92
* 0 25699
+ 25704 8
= 7709 25705
imp 25706 92
all 25707
imp 25708 92
imp 25709 92
imp 25703 25710
imp 25711 92
= 3073 1145
imp 25713 92
all 25714
imp 25715 92
imp 25716 92
imp 1142 25717
imp 25718 92
imp 25712 25719
imp 735 25720
all 25721
all 25722
= 1321 1242
imp 25724 92
all 25725
imp 25726 92
imp 25727 92
imp 1240 25728
imp 25729 92
imp 25730 21829
imp 669 25731
imp 25723 25732
all 25733
all 25734
all 25735
* 186 7709
s 25737
= 10 25738
imp 25739 92
all 25740
imp 25741 92
* 0 25738
+ 25743 8
= 7664 25744
imp 25745 92
all 25746
imp 25747 92
imp 25748 92
imp 25742 25749
imp 25750 92
imp 25751 1152
imp 735 25752
all 25753
all 25754
imp 1341 21783
imp 669 25756
imp 25755 25757
all 25758
all 25759
all 25760
all 25761
= 9047 1323
imp 25763 92
all 25764
imp 25765 92
imp 25766 92
imp 1320 25767
imp 25768 92
imp 25769 1152
imp 735 25770
all 25771
all 25772
= 7709 1145
imp 25774 92
all 25775
imp 25776 92
imp 25777 92
imp 1142 25778
imp 25779 92
imp 1341 25780
imp 669 25781
imp 25773 25782
all 25783
all 25784
all 25785
all 25786
all 25787
spec 1350 761 3321
spec 25788 504 25789
spec 25762 145 25790
spec 25736 130 25791
spec 25697 5205 25792
spec 25688 20 25793
spec 25675 8 25794
mp 25660 25795 3321
imp 23811 5612
imp 11625 25797
spec 11691 1321 11692
spec 25798 5205 25799
mp 3072 25800 3321
spec 120 1321 3321
mp 23797 25801 25802
mp 12383 25796 25803
mp 1102 25804 3321
mp 11260 25657 25805
= 5802 7717
imp 25807 92
all 25808
imp 25809 92
= 4368 7719
imp 25811 92
all 25812
imp 25813 92
imp 5688 25608
imp 25814 25815
imp 25668 25816
spec 25688 186 25793
spec 25817 0 25818
mp 25660 25819 3321
spec 5872 1321 5873
mp 3072 25821 3321
mp 25810 25820 25822
mp 1711 25823 3321
mp 11275 25806 25824
intro 25825
imp 4985 92
imp 25827 5612
imp 1234 25828
spec 228 20 3321
spec 25829 1321 25830
= 503 9
imp 25832 92
all 25833
imp 25834 92
imp 25835 1234
spec 250 20 3321
spec 25836 1321 25837
mp 12383 25838 3321
mp 18255 25831 25839
mp 25584 25840 3321
mp 3072 25826 25841
mp 16976 3321 25842
intro 25843
* 7717 145
s 25845
= 187 25846
imp 25847 92
all 25848
imp 25849 92
* 0 25846
+ 25851 20
= 504 25852
imp 25853 92
all 25854
imp 25855 92
imp 25856 92
imp 25850 25857
imp 25858 92
= 61 5176
imp 25860 92
all 25861
imp 25862 92
imp 6168 92
all 25864
imp 25865 92
imp 25866 92
imp 25863 25867
imp 25868 92
= 8 17746
imp 25869 25870
imp 25869 92
imp 25872 2316
imp 25873 92
imp 25871 25874
imp 25875 92
subst 344 20 1321 3321 6016
= 22708 5176
imp 25878 92
all 25879
imp 25880 92
= 7719 891
imp 25882 92
all 25883
imp 25884 92
imp 25885 92
imp 25881 25886
imp 25887 92
+ 20 7717
= 0 25889
imp 25888 25890
imp 25888 92
imp 25892 364
imp 25893 92
imp 25891 25894
imp 25895 92
* 16131 145
s 25897
= 10 25898
imp 25899 92
all 25900
imp 25901 92
* 0 25898
+ 25903 8
= 504 25904
imp 25905 92
all 25906
imp 25907 92
imp 25908 92
imp 25902 25909
imp 25910 92
= 5859 25898
imp 25912 92
all 25913
imp 25914 92
+ 25903 1288
= 504 25916
imp 25917 92
all 25918
imp 25919 92
imp 25920 92
imp 25915 25921
imp 25922 92
* 22692 504
s 25924
= 7770 25925
imp 25926 92
all 25927
imp 25928 92
* 0 25925
+ 25930 1321
= 761 25931
imp 25932 92
all 25933
imp 25934 92
imp 25935 92
imp 25929 25936
imp 25937 92
= 10 25925
imp 25939 92
all 25940
imp 25941 92
+ 25930 8
= 761 25943
imp 25944 92
all 25945
imp 25946 92
imp 25947 92
imp 25942 25948
imp 25949 92
imp 25950 5890
imp 25938 25951
s 7672
* 25953 761
s 25954
= 187 25955
imp 25956 92
all 25957
imp 25958 92
* 0 25955
+ 25960 20
= 1143 25961
imp 25962 92
all 25963
imp 25964 92
imp 25965 92
imp 25959 25966
imp 25967 92
= 10 25955
imp 25969 92
all 25970
imp 25971 92
+ 25960 8
= 1143 25973
imp 25974 92
all 25975
imp 25976 92
imp 25977 92
imp 25972 25978
imp 25979 92
imp 25980 122
imp 25968 25981
all 25982
spec 21406 5205 21427
spec 25983 1143 25984
spec 25952 0 25985
mp 25923 25986 3321
s 9
* 25988 504
s 25989
= 187 25990
imp 25991 92
all 25992
imp 25993 92
* 0 25990
+ 25995 20
= 761 25996
imp 25997 92
all 25998
imp 25999 92
imp 26000 92
imp 25994 26001
imp 26002 92
subst 26003 20 1321 3321 3321
mp 25911 25987 26004
+ 0 7717
= 1288 26006
imp 25888 26007
imp 25892 5890
imp 26009 92
imp 26008 26010
imp 26011 92
= 7770 25846
imp 26013 92
all 26014
imp 26015 92
+ 25851 1321
= 504 26017
imp 26018 92
all 26019
imp 26020 92
imp 26021 92
imp 26016 26022
imp 26023 92
* 7719 504
s 26025
= 7718 26026
imp 26027 92
all 26028
imp 26029 92
* 0 26026
+ 26031 2716
= 761 26032
imp 26033 92
all 26034
imp 26035 92
imp 26036 92
imp 26030 26037
imp 26038 92
= 10 26026
imp 26040 92
all 26041
imp 26042 92
+ 26031 8
= 761 26044
imp 26045 92
all 26046
imp 26047 92
imp 26048 92
imp 26043 26049
imp 26050 92
imp 26051 9781
imp 26039 26052
* 7672 761
s 26054
= 187 26055
imp 26056 92
all 26057
imp 26058 92
* 0 26055
+ 26060 20
= 1143 26061
imp 26062 92
all 26063
imp 26064 92
imp 26065 92
imp 26059 26066
imp 26067 92
= 10 26055
imp 26069 92
all 26070
imp 26071 92
+ 26060 8
= 1143 26073
imp 26074 92
all 26075
imp 26076 92
imp 26077 92
imp 26072 26078
imp 26079 92
imp 26080 122
imp 26068 26081
all 26082
spec 21406 1321 21427
spec 26083 1288 26084
spec 26053 8 26085
* 7717 761
s 26087
= 7770 26088
imp 26089 92
all 26090
imp 26091 92
* 0 26088
+ 26093 1321
= 1143 26094
imp 26095 92
all 26096
imp 26097 92
imp 26098 92
imp 26092 26099
imp 26100 92
= 7718 7717
imp 26102 92
all 26103
imp 26104 92
= 8928 7719
imp 26106 92
all 26107
imp 26108 92
* 7719 1143
s 26110
= 10 26111
imp 26112 92
all 26113
imp 26114 92
* 0 26111
+ 26116 8
= 1288 26117
imp 26118 92
all 26119
imp 26120 92
imp 26121 92
imp 26115 26122
imp 26123 92
imp 26124 26051
imp 26109 26125
spec 25659 1321 3321
spec 26126 1288 26127
spec 110 5205 3321
mp 26105 26128 26129
mp 26101 26130 3321
mp 26024 26086 26131
mp 25859 26132 3321
subst 26012 1288 8 26133 3321
subst 25896 1143 0 26005 26134
subst 25876 1321 20 25877 26135
intro 26136
= 525 21432
imp 26138 92
all 26139
imp 26140 92
+ 21437 130
= 761 26142
imp 26143 92
all 26144
imp 26145 92
imp 26146 92
imp 26141 26147
imp 26148 92
subst 26149 20 1321 3321 3321
mp 25859 26137 26150
mp 16976 3321 26151
intro 26152
mp 25584 25844 26153
intro 26154
dne 26155
intro 26156
intro 26157
intro 26158
gen 26159
gen 26160
gen 26161
mp 25298 25582 26162
intro 26163
mp 25400 25581 26164
intro 26165
mp 25403 25565 26166
intro 26167
mp 25563 25564 26168
intro 26169
intro 26170
mp 25413 3321 3321
intro 26172
intro 26173
mp 25415 3321 26174
intro 26175
dne 26176
mp 25413 26171 26177
intro 26178
intro 25582
intro 26180
mp 25415 3321 26181
intro 26182
dne 26183
mp 25398 26179 26184
intro 26185
mp 25416 26186 3321
mp 25534 3321 26187
intro 26188
gen 26189
mp 25418 3321 26190
intro 26191
dne 26192
mp 25492 3321 26193
intro 26194
gen 26195
mp 25421 25460 26196
intro 26197
dne 26198
intro 26199
mp 1927 3321 3321
intro 26201
intro 26202
mp 1929 3321 26203
intro 26204
dne 26205
mp 1927 26200 26206
intro 26207
mp 1929 3321 19099
intro 26209
dne 26210
mp 1519 26208 26211
intro 26212
mp 1930 3321 3321
intro 26214
intro 26215
mp 1932 3321 26216
intro 26217
dne 26218
mp 1930 26213 26219
intro 26220
mp 1932 3321 6114
intro 26222
dne 26223
mp 1691 26221 26224
intro 26225
mp 1933 26226 3321
mp 25409 3321 26227
intro 26228
gen 26229
mp 1935 3321 26230
intro 26231
dne 26232
mp 25386 3321 26233
intro 26234
gen 26235
mp 1938 3321 26236
intro 26237
dne 26238
intro 26239
intro 26240
gen 26241
gen 26242
gen 26243
gen 26244
mp 1969 25375 26245
intro 26246
= 1 1684
imp 26248 92
all 26249
imp 26250 92
imp 26251 92
imp 1683 26252
imp 26253 92
= 1 1095
imp 26255 92
all 26256
imp 26257 92
imp 26258 92
imp 1093 26259
imp 26260 92
= 1 1704
imp 26262 92
all 26263
imp 26264 92
imp 26265 92
imp 1702 26266
imp 26267 92
= 269 504
imp 26269 92
all 26270
imp 26271 92
imp 26272 1886
imp 26273 92
imp 26274 1717
imp 26274 92
imp 26276 389
imp 26277 92
imp 26275 26278
imp 26279 92
imp 26268 26280
imp 26261 26281
imp 1695 26282
all 26283
all 26284
all 26285
imp 26286 92
imp 26254 26287
imp 26288 92
imp 26289 92
imp 26254 26290
imp 26291 92
imp 26292 92
all 26293
imp 26294 92
spec 1910 1 3321
* 54 1
s 26297
= 252 26298
imp 26299 92
all 26300
imp 26301 92
* 0 26298
+ 26303 1
= 1 26304
imp 26305 92
all 26306
imp 26307 92
imp 26308 92
imp 26302 26309
imp 26310 92
* 264 1
s 26312
= 187 26313
imp 26314 92
all 26315
imp 26316 92
* 0 26313
+ 26318 20
= 1 26319
imp 26320 92
all 26321
imp 26322 92
imp 26323 92
imp 26317 26324
imp 26325 92
* 1696 1
s 26327
= 10 26328
imp 26329 92
all 26330
imp 26331 92
* 0 26328
+ 26333 8
= 1 26334
imp 26335 92
all 26336
imp 26337 92
imp 26338 92
imp 26332 26339
imp 26340 92
imp 26341 1947
imp 26326 26342
imp 1695 26343
all 26344
all 26345
all 26346
imp 26347 92
imp 26311 26348
imp 26349 92
imp 26350 92
imp 26311 26351
imp 26352 92
spec 26293 1 3321
= 4032 26298
spec 26300 1 3321
= 4032 0
= 0 26298
= 26298 211
mul0 54
law 26360
refl 26298
law 26362
subst 26359 26297 1 26361 26363
subst 26358 26298 54 26364 26363
subst 26357 54 26298 26365 4036
mp 26355 26356 26366
intro 26367
mp 26302 3321 26368
* 1 26298
+ 26370 1
= 1 26371
spec 26306 1 3321
= 0 26371
= 26371 0
= 26371 2
= 26370 0
* 1 54
spec 52 54 3321
= 26370 51
refl 26370
law 26381
subst 26380 26298 54 26364 26382
subst 26377 26378 1 26379 26383
refl 26371
law 26385
subst 26376 26370 1 26384 26386
subst 26375 16850 1 16855 26387
subst 26374 26371 1 26388 26386
mp 26372 26373 26389
intro 26390
mp 26308 26369 26391
intro 26392
mp 26311 3321 26393
= 525 130
imp 26395 92
all 26396
imp 26397 92
spec 199 20 3321
= 503 1
imp 26400 92
all 26401
imp 26402 92
imp 115 5612
imp 26403 26404
spec 11691 1 11692
spec 26405 20 26406
mp 1695 26407 3321
mp 5954 26408 5956
mp 26398 26399 26409
intro 26410
dne 26411
intro 26412
intro 26413
intro 26414
gen 26415
gen 26416
gen 26417
mp 26347 26394 26418
intro 26419
mp 26350 26394 26420
intro 26421
mp 26353 26354 26422
intro 26423
mp 26295 26296 26424
intro 26425
gen 26426
mp 1913 26247 26427
intro 26428
imp 11528 10129
imp 26430 92
imp 26431 92
imp 1691 26432
imp 26433 92
imp 26434 92
all 26435
imp 26436 92
imp 26437 92
all 26438
imp 11660 18511
imp 11662 546
imp 26441 92
imp 26440 26442
imp 18535 10996
imp 24842 389
imp 26445 92
imp 26444 26446
imp 26447 92
imp 10989 26448
imp 10974 26449
imp 18531 26450
imp 18585 24855
imp 18570 26452
imp 18555 26453
all 26454
imp 18639 10702
imp 18624 26456
imp 10692 26457
all 26458
all 26459
spec 26460 145 3321
spec 26455 0 26461
spec 26451 20 26462
mp 11656 26463 3321
mp 18476 26464 3321
mp 18527 26465 3321
mp 26441 3321 3321
intro 26467
intro 26468
mp 26443 26466 26469
intro 26470
dne 26471
mp 11662 26472 3321
subst 344 20 0 26473 6016
subst 546 0 20 26474 18820
subst 6467 8 20 26475 24877
mp 16744 3321 26476
intro 26477
mp 26440 3321 3321
intro 26479
intro 26480
mp 26443 26466 26481
intro 26482
dne 26483
mp 11660 26484 3321
subst 344 20 4611 26485 6016
subst 18970 4611 20 26486 19003
subst 6467 5743 20 26487 24906
mp 16744 3321 26488
intro 26489
mp 11662 26478 26490
intro 26491
dne 26492
mp 16744 3321 26493
intro 26494
gen 26495
mp 18478 18495 26496
intro 26497
dne 26498
mp 40 3321 26499
intro 26500
gen 26501
mp 18447 18464 26502
intro 26503
dne 26504
intro 26505
intro 26506
intro 26507
gen 26508
gen 26509
intro 26510
gen 26511
mp 18278 18430 26512
spec 18259 761 26513
spec 18251 504 26514
spec 18220 145 26515
mp 9719 26516 19041
mp 18183 26517 3321
mp 11528 26518 3321
intro 26519
mp 3089 3321 3321
intro 26521
intro 26522
mp 26430 3321 26523
intro 26524
dne 26525
mp 3089 26520 26526
intro 26527
mp 26430 3321 19056
intro 26529
dne 26530
mp 11528 26528 26531
intro 26532
mp 26431 3321 3321
intro 26534
intro 26535
mp 26433 3321 26536
intro 26537
dne 26538
mp 26431 26533 26539
intro 26540
mp 26433 3321 6114
intro 26542
dne 26543
mp 1691 26541 26544
intro 26545
mp 26434 26546 3321
mp 18168 3321 26547
intro 26548
gen 26549
mp 26436 3321 26550
intro 26551
dne 26552
mp 18167 3321 26553
intro 26554
gen 26555
mp 26439 3321 26556
intro 26557
dne 26558
intro 26559
mp 1762 26560 24964
intro 26561
mp 1519 26562 24969
intro 26563
mp 1765 26564 24977
intro 26565
mp 1691 26566 24982
intro 26567
mp 1768 26568 3321
mp 16744 3321 26569
intro 26570
gen 26571
mp 1770 3321 26572
intro 26573
dne 26574
mp 40 3321 26575
intro 26576
gen 26577
mp 1773 3321 26578
intro 26579
dne 26580
intro 26581
intro 26582
gen 26583
gen 26584
gen 26585
gen 26586
mp 1881 26429 26587
intro 26588
imp 25124 1843
all 26590
all 26591
all 26592
imp 26593 92
imp 1607 26594
imp 26595 92
imp 26596 92
imp 1691 26597
imp 26598 92
imp 26599 92
all 26600
imp 26601 92
imp 26602 92
all 26603
imp 26604 92
imp 26605 92
all 26606
imp 26607 92
imp 1862 26608
all 26609
imp 1695 2050
all 26611
all 26612
all 26613
imp 26614 92
imp 1580 26615
imp 26616 92
imp 26617 92
imp 1691 26618
imp 26619 92
imp 26620 92
all 26621
imp 26622 92
imp 26623 92
all 26624
imp 26625 92
imp 26626 92
all 26627
imp 26628 92
ind 1862
spec 26627 1 3321
spec 1741 0 3321
mp 1741 26631 26632
intro 26633
mp 26629 26630 26634
imp 1821 92
all 26636
imp 26637 92
imp 1784 92
all 26639
imp 25180 92
imp 26640 92
imp 25180 25186
imp 26641 25188
imp 26644 92
imp 26643 26645
imp 26646 92
spec 26639 0 3321
mp 25180 3321 3321
intro 26649
dne 26650
intro 26651
mp 26643 3321 26652
mp 26644 26653 25199
intro 26654
mp 26647 26648 26655
intro 26656
mp 26642 3321 26657
intro 26658
imp 25180 25206
imp 26641 25208
imp 26661 92
imp 26660 26662
imp 26663 92
spec 26639 3949 3321
mp 26660 3321 25214
mp 26661 26666 26652
intro 26667
mp 26664 26665 26668
intro 26669
mp 26642 3321 26670
intro 26671
mp 26641 26659 26672
intro 26673
dne 26674
imp 12341 92
all 26676
imp 26677 92
spec 26676 0 3321
spec 12343 0 12425
mp 1774 26680 3321
mp 1784 26681 3321
mp 1821 26679 26682
intro 26683
mp 26678 3321 26684
intro 26685
gen 26686
mp 26640 26675 26687
intro 26688
dne 26689
mp 26638 3321 26690
intro 26691
gen 26692
mp 1861 3321 26693
intro 26694
dne 26695
intro 26696
gen 26697
mp 26610 26635 26698
gen 26699
mp 1864 26589 26700
intro 26701
imp 6491 12330
imp 26703 92
imp 26704 92
imp 1691 26705
imp 26706 92
imp 26707 92
all 26708
imp 26709 92
imp 26710 92
all 26711
imp 26712 92
imp 25398 12388
imp 26714 92
imp 26715 92
imp 1691 26716
imp 26717 92
imp 26718 92
all 26719
imp 26720 92
imp 26721 92
all 26722
imp 26723 92
imp 25476 5188
all 26725
all 26726
all 26727
imp 26728 92
imp 25472 26729
imp 26730 92
imp 26731 92
imp 1691 26732
imp 26733 92
imp 26734 92
all 26735
imp 26736 92
imp 26737 92
all 26738
imp 26739 92
imp 25508 7869
all 26741
all 26742
all 26743
imp 26744 92
imp 25504 26745
imp 26746 92
imp 26747 92
imp 1691 26748
imp 26749 92
imp 26750 92
all 26751
imp 26752 92
imp 26753 92
all 26754
imp 26755 92
imp 25476 11509
all 26757
all 26758
all 26759
imp 26760 92
imp 25548 26761
imp 26762 92
imp 26763 92
imp 25541 26764
imp 26765 92
imp 26766 92
all 26767
imp 26768 92
spec 26754 8 3321
spec 26767 0 3321
imp 25608 11649
imp 25596 26772
imp 11625 26773
imp 25631 11666
imp 18727 26775
imp 11656 26776
all 26777
imp 18639 7934
imp 18624 26779
imp 7901 26780
all 26781
all 26782
spec 26783 20 3321
spec 26778 8 26784
spec 26774 0 26785
mp 3072 26786 3321
mp 11260 26787 25805
mp 11275 26788 25824
intro 26789
mp 3072 26790 25841
mp 3083 3321 26791
intro 26792
imp 25863 25870
imp 25863 92
imp 26795 2316
imp 26796 92
imp 26794 26797
imp 26798 92
imp 25881 25890
imp 25881 92
imp 26801 364
imp 26802 92
imp 26800 26803
imp 26804 92
imp 25881 26007
imp 26801 5890
imp 26807 92
imp 26806 26808
imp 26809 92
subst 26810 1288 8 26133 3321
subst 26805 1143 0 26005 26811
subst 26799 1321 20 25877 26812
intro 26813
mp 25859 26814 26150
mp 3083 3321 26815
intro 26816
mp 25584 26793 26817
intro 26818
dne 26819
intro 26820
intro 26821
intro 26822
gen 26823
gen 26824
gen 26825
mp 12387 25582 26826
intro 26827
mp 26715 25581 26828
intro 26829
mp 26718 26771 26830
intro 26831
mp 26769 26770 26832
intro 26833
intro 26834
mp 25413 26835 26177
intro 26836
mp 25398 26837 26184
intro 26838
mp 25416 26839 3321
mp 26756 3321 26840
intro 26841
gen 26842
mp 25418 3321 26843
intro 26844
dne 26845
mp 26740 3321 26846
intro 26847
gen 26848
mp 25421 25460 26849
intro 26850
dne 26851
intro 26852
mp 1762 26853 24964
intro 26854
mp 1519 26855 24969
intro 26856
mp 1765 26857 24977
intro 26858
mp 1691 26859 24982
intro 26860
mp 1768 26861 3321
mp 26724 3321 26862
intro 26863
gen 26864
mp 1770 3321 26865
intro 26866
dne 26867
mp 26713 3321 26868
intro 26869
gen 26870
mp 1773 3321 26871
intro 26872
dne 26873
intro 26874
intro 26875
gen 26876
gen 26877
gen 26878
gen 26879
mp 1827 26702 26880
intro 26881
imp 26272 1717
imp 26272 92
imp 26884 389
imp 26885 92
imp 26883 26886
imp 26887 92
imp 26268 26888
imp 26261 26889
imp 1695 26890
all 26891
all 26892
all 26893
imp 26894 92
imp 26254 26895
imp 26896 92
imp 26897 92
imp 26254 26898
imp 26899 92
imp 26900 92
all 26901
imp 26902 92
spec 1739 1 3321
imp 26341 1784
imp 26326 26905
imp 1695 26906
all 26907
all 26908
all 26909
imp 26910 92
imp 26311 26911
imp 26912 92
imp 26913 92
imp 26311 26914
imp 26915 92
spec 26901 1 3321
mp 26910 26394 26418
intro 26918
mp 26913 26394 26919
intro 26920
mp 26916 26917 26921
intro 26922
mp 26903 26904 26923
intro 26924
gen 26925
mp 1742 26882 26926
intro 26927
imp 1619 256
all 26929
imp 1676 26930
all 26931
imp 1592 256
all 26933
ind 1676
imp 16586 412
spec 1594 8 3321
spec 26936 0 26937
mp 1592 26938 3321
subst 389 0 54 26939 3768
spec 110 54 3321
subst 256 54 0 26940 26941
intro 26942
gen 26943
mp 26934 26935 26944
= 8 6967
imp 26946 92
imp 16615 26947
imp 26948 92
imp 26949 92
all 26950
imp 26951 92
imp 16555 26952
imp 13458 92
imp 13265 26954
all 26955
spec 1673 20 3321
spec 26956 8 26957
spec 26953 0 26958
mp 1619 26959 3321
mp 1664 3321 3321
intro 26961
intro 26962
mp 1666 3321 26963
intro 26964
dne 26965
subst 364 8 1663 26966 13604
spec 915 0 3321
spec 914 130 26968
imp 16615 256
spec 26970 0 3321
mp 1662 3321 3321
intro 26972
intro 26973
mp 1666 3321 26974
intro 26975
dne 26976
mp 1662 26971 26977
mp 256 26969 26978
mp 1001 26979 3321
subst 256 1663 8 26967 26980
mp 334 3321 26981
intro 26982
gen 26983
mp 1669 26960 26984
intro 26985
dne 26986
intro 26987
gen 26988
intro 26989
gen 26990
mp 26932 26945 26991
intro 26992
gen 26993
mp 1679 26928 26994
intro 26995
imp 16621 92
= 130 8823
imp 26998 92
imp 16646 26999
imp 27000 92
imp 27001 92
all 27002
imp 27003 92
imp 5301 92
all 27005
= 504 963
imp 27007 92
all 27008
imp 27009 92
imp 27010 92
imp 952 27011
imp 27012 92
imp 27013 92
all 27014
imp 27015 92
all 27016
spec 980 8 3321
spec 27017 0 27018
spec 978 130 27019
= 145 7542
imp 27021 92
imp 16734 27022
imp 27023 92
imp 27024 92
all 27025
imp 27026 92
spec 27025 0 3321
= 145 1360
imp 27029 92
all 27030
imp 27031 92
imp 27032 92
imp 1358 27033
imp 27034 92
= 761 2828
imp 27036 92
all 27037
imp 27038 92
imp 27039 92
imp 2827 27040
imp 27041 92
imp 10333 27042
imp 2900 27043
all 27044
all 27045
= 187 2169
imp 27047 92
all 27048
imp 27049 92
+ 2174 20
= 145 27051
imp 27052 92
all 27053
imp 27054 92
imp 27055 92
imp 27050 27056
imp 27057 92
imp 27058 92
imp 27046 27059
imp 27060 92
imp 27061 92
imp 27035 27062
imp 27063 92
imp 27064 92
all 27065
imp 27066 92
spec 16644 20 3321
= 1352 5349
imp 27069 92
all 27070
imp 27071 92
+ 5354 54
= 130 27073
imp 27074 92
all 27075
imp 27076 92
imp 27077 92
imp 27072 27078
imp 27079 92
* 1371 145
s 27081
= 1622 27082
imp 27083 92
all 27084
imp 27085 92
* 0 27082
+ 27087 1620
= 504 27088
imp 27089 92
all 27090
imp 27091 92
imp 27092 92
imp 27086 27093
imp 27094 92
imp 1341 27095
imp 1485 27096
all 27097
all 27098
imp 27099 27005
imp 27100 92
imp 27101 92
imp 27080 27102
imp 27103 92
spec 27065 8 3321
mp 27080 3321 3321
* 1696 504
s 27107
= 2823 27108
imp 27109 92
all 27110
imp 27111 92
* 0 27108
+ 27113 2821
= 761 27114
imp 27115 92
all 27116
imp 27117 92
imp 27118 92
imp 27112 27119
imp 27120 92
imp 5468 27121
imp 1805 27122
* 1371 761
s 27124
= 12534 27125
imp 27126 92
all 27127
imp 27128 92
* 0 27125
+ 27130 12532
= 1143 27131
imp 27132 92
all 27133
imp 27134 92
imp 27135 92
imp 27129 27136
imp 27137 92
imp 1152 27138
imp 14698 27139
all 27140
spec 27141 8 3321
spec 27123 0 27142
= 7488 3513
imp 27144 92
all 27145
imp 27146 92
imp 11837 10095
imp 1746 27148
= 503 20
imp 27150 92
all 27151
imp 27152 92
imp 126 5612
imp 27153 27154
all 27155
spec 143 9 3321
spec 27156 761 27157
spec 27149 1403 27158
mp 1485 27159 3321
spec 120 761 3321
mp 27147 27160 27161
mp 6427 27143 27162
mp 1341 27163 3321
intro 27164
intro 27165
gen 27166
gen 27167
mp 27099 3321 27168
mp 5301 27169 3321
intro 27170
mp 27101 27106 27171
intro 27172
mp 27104 27105 27173
intro 27174
mp 27067 27068 27175
intro 27176
mp 16646 3321 27177
* 1785 20
s 27179
= 1552 27180
imp 27181 92
all 27182
imp 27183 92
* 0 27180
+ 27185 1550
= 130 27186
imp 27187 92
all 27188
imp 27189 92
imp 27190 92
imp 27184 27191
imp 27192 92
= 503 27180
imp 27194 92
all 27195
imp 27196 92
+ 27185 145
= 130 27198
imp 27199 92
all 27200
imp 27201 92
imp 27202 92
imp 27197 27203
imp 27204 92
* 4565 130
s 27206
= 2117 27207
imp 27208 92
all 27209
imp 27210 92
* 0 27207
+ 27212 504
= 145 27213
imp 27214 92
all 27215
imp 27216 92
imp 27217 92
imp 27211 27218
imp 27219 92
= 10 27207
imp 27221 92
all 27222
imp 27223 92
+ 27212 8
= 145 27225
imp 27226 92
all 27227
imp 27228 92
imp 27229 92
imp 27224 27230
imp 27231 92
imp 27232 6467
imp 27220 27233
* 4614 145
s 27235
= 187 27236
imp 27237 92
all 27238
imp 27239 92
* 0 27236
+ 27241 20
= 504 27242
imp 27243 92
all 27244
imp 27245 92
imp 27246 92
imp 27240 27247
imp 27248 92
= 10 27236
imp 27250 92
all 27251
imp 27252 92
+ 27241 8
= 504 27254
imp 27255 92
all 27256
imp 27257 92
imp 27258 92
imp 27253 27259
imp 27260 92
imp 27261 122
imp 27249 27262
all 27263
spec 5472 502 5493
spec 27264 130 27265
spec 27234 8823 27266
mp 27205 27267 3321
= 2117 505
imp 27269 92
all 27270
imp 27271 92
= 2753 1403
imp 27273 92
all 27274
imp 27275 92
* 1403 130
s 27277
= 10 27278
imp 27279 92
all 27280
imp 27281 92
* 0 27278
+ 27283 8
= 145 27284
imp 27285 92
all 27286
imp 27287 92
imp 27288 92
imp 27282 27289
imp 27290 92
= 1370 27207
imp 27292 92
all 27293
imp 27294 92
+ 27212 1368
= 145 27296
imp 27297 92
all 27298
imp 27299 92
imp 27300 92
imp 27295 27301
imp 27302 92
imp 27291 27303
imp 27276 27304
imp 6427 27096
all 27306
spec 27307 145 3321
spec 27305 0 27308
spec 110 502 3321
mp 27272 27309 27310
mp 5301 27311 3321
mp 27193 27268 27312
mp 26998 27178 27313
intro 27314
mp 27001 27028 27315
intro 27316
mp 27027 3321 27317
intro 27318
gen 27319
mp 27006 27020 27320
intro 27321
dne 27322
intro 27323
mp 1607 3321 3321
intro 27325
intro 27326
mp 1609 3321 27327
intro 27328
dne 27329
mp 1607 27324 27330
intro 27331
mp 1410 3321 3321
intro 27333
intro 27334
mp 1609 3321 27335
intro 27336
dne 27337
mp 1410 27332 27338
intro 27339
mp 1610 3321 3321
intro 27341
intro 27342
mp 1612 3321 27343
intro 27344
dne 27345
mp 1610 27340 27346
intro 27347
mp 1367 3321 3321
intro 27349
intro 27350
mp 1612 3321 27351
intro 27352
dne 27353
mp 1367 27348 27354
intro 27355
mp 1613 27356 3321
mp 27004 3321 27357
intro 27358
gen 27359
mp 1615 3321 27360
intro 27361
dne 27362
mp 26997 3321 27363
intro 27364
gen 27365
mp 1618 3321 27366
intro 27367
dne 27368
intro 27369
gen 27370
gen 27371
gen 27372
mp 1674 26996 27373
intro 27374
= 503 5349
imp 27376 92
all 27377
imp 27378 92
+ 5354 145
= 130 27380
imp 27381 92
all 27382
imp 27383 92
imp 27384 92
imp 27379 27385
imp 27386 92
imp 5362 4985
imp 27387 27388
all 5413
= 761 1216
imp 27391 92
all 27392
imp 27393 92
imp 27394 92
imp 1215 27395
imp 27396 92
imp 27397 122
imp 11500 27398
all 27399
all 27400
all 27401
spec 1229 8 3321
spec 27402 0 27403
spec 1227 1 27404
spec 27390 20 27405
spec 27389 54 27406
mp 1580 27407 3321
mp 1367 27408 3321
intro 27409
mp 1580 3321 3321
intro 27411
intro 27412
mp 1582 3321 27413
intro 27414
dne 27415
mp 1580 27410 27416
intro 27417
mp 1568 3321 3321
intro 27419
intro 27420
mp 1582 3321 27421
intro 27422
dne 27423
mp 1568 27418 27424
intro 27425
mp 1583 3321 3321
intro 27427
intro 27428
mp 1585 3321 27429
intro 27430
dne 27431
mp 1583 27426 27432
intro 27433
mp 1585 3321 27351
intro 27435
dne 27436
mp 1367 27434 27437
intro 27438
mp 1586 27439 3321
mp 3013 3321 27440
intro 27441
gen 27442
mp 1588 3321 27443
intro 27444
dne 27445
mp 5274 3321 27446
intro 27447
gen 27448
mp 1591 3321 27449
intro 27450
dne 27451
intro 27452
gen 27453
gen 27454
mp 1595 27375 27455
intro 27456
imp 369 1548
all 27458
all 27459
= 10 9
imp 27461 92
all 27462
imp 27463 92
= 10 186
imp 27465 92
all 27466
imp 27467 92
imp 27468 1548
spec 27459 211 3321
spec 27469 0 27470
spec 110 211 3321
mp 27464 27471 27472
gen 27473
intro 27474
all 27469
imp 27459 27476
all 27477
= 10 1
imp 27479 92
all 27480
imp 27481 92
imp 27482 1548
all 27483
ind 27459
imp 115 204
imp 1449 27486
spec 10098 1 10099
spec 27487 0 27488
mp 27482 27489 3321
mp 115 27490 3747
mp 198 10081 27491
intro 27492
dne 27493
intro 27494
gen 27495
mp 27484 27485 27496
spec 907 0 3321
mp 903 3321 3321
intro 27499
intro 27500
mp 906 27498 27501
intro 27502
dne 27503
mp 902 27504 3321
imp 895 6767
imp 27506 92
imp 27507 92
imp 1531 27508
imp 27509 92
imp 27510 92
all 27511
imp 27512 92
imp 27513 92
all 27514
imp 27515 92
imp 27516 92
all 27517
imp 27518 92
imp 286 1548
spec 27520 0 3321
+ 4056 0
= 27522 20
imp 27523 92
all 27524
imp 27525 92
= 10 4056
imp 27527 92
all 27528
imp 27529 92
= 187 4060
imp 27531 92
all 27532
imp 27533 92
+ 4060 0
= 27535 8
imp 27536 92
all 27537
imp 27538 92
imp 27539 204
imp 27534 27540
spec 10098 6182 10099
spec 27541 8 27542
= 211 6182
spec 6643 6182 6644
subst 12163 6182 252 6187 17777
subst 6642 252 6182 27546 17779
mp 27544 27545 27547
mp 27530 27543 27548
= 6191 20
imp 27550 92
all 27551
imp 27552 92
= 27522 6171
imp 27554 92
all 27555
imp 27556 92
= 27535 4167
imp 27558 92
all 27559
imp 27560 92
= 14983 8
imp 27562 92
all 27563
imp 27564 92
imp 27565 27539
imp 27561 27566
+ 4840 0
= 27568 20
imp 27569 92
all 27570
imp 27571 92
= 27568 8
imp 27573 92
all 27574
imp 27575 92
imp 126 27576
imp 27572 27577
all 27578
spec 143 6182 3321
spec 27579 417 27580
spec 27567 8 27581
= 27535 21
imp 27583 92
all 27584
imp 27585 92
imp 256 27586
imp 19867 27587
+ 629 0
= 27589 153
imp 27590 92
all 27591
imp 27592 92
imp 126 27593
imp 19871 27594
all 27595
spec 162 0 3321
spec 161 0 27597
spec 27596 54 27598
spec 27588 0 27599
spec 110 0 3321
mp 110 27600 27601
= 417 1
subst 27603 1 0 3769 16855
subst 546 417 1 27604 3321
mp 302 3321 27605
intro 27606
mp 209 27607 3774
intro 27608
mp 3695 3748 27609
mp 256 27602 27610
mp 27557 27582 27611
= 417 8
= 6171 0
imp 27614 27565
spec 128 417 3321
spec 27615 8 27616
subst 364 8 417 3321 13604
mp 27613 27617 27618
mp 27553 27612 27619
mp 27526 27549 27620
mp 369 27521 27621
mp 210 27622 27607
imp 895 6786
imp 27624 92
imp 27625 92
imp 1531 27626
imp 27627 92
imp 27628 92
all 27629
imp 27630 92
imp 27631 92
all 27632
imp 27633 92
imp 27634 92
all 27635
imp 27636 92
imp 895 6805
imp 27638 92
imp 27639 92
imp 1531 27640
imp 27641 92
imp 27642 92
all 27643
imp 27644 92
imp 27645 92
all 27646
imp 27647 92
imp 27648 92
all 27649
imp 27650 92
imp 895 6843
imp 27652 92
imp 27653 92
imp 1531 27654
imp 27655 92
imp 27656 92
all 27657
imp 27658 92
imp 27659 92
all 27660
imp 27661 92
imp 27662 92
all 27663
imp 27664 92
= 503 12366
imp 27666 92
all 27667
imp 27668 92
+ 12371 145
= 20 27670
imp 27671 92
all 27672
imp 27673 92
imp 27674 92
imp 27669 27675
imp 27676 92
imp 27677 92
imp 14701 27678
imp 27679 92
imp 27680 92
imp 1367 27681
imp 27682 92
imp 27683 92
all 27684
imp 27685 92
imp 27686 92
all 27687
imp 27688 92
imp 27689 27640
imp 27690 92
imp 27691 92
all 27692
imp 27693 92
imp 27694 92
all 27695
imp 27696 92
spec 27663 186 3321
= 16073 6478
imp 27699 92
all 27700
imp 27701 92
+ 6483 16071
= 20 27703
imp 27704 92
all 27705
imp 27706 92
imp 27707 92
imp 27702 27708
imp 27709 92
imp 27710 92
imp 6476 27711
imp 27712 92
imp 27713 92
imp 1367 27714
imp 27715 92
imp 27716 92
all 27717
imp 27718 92
imp 27719 92
all 27720
imp 27721 92
* 14690 0
= 504 27723
imp 27724 92
imp 895 27725
imp 27726 92
imp 27727 92
imp 27722 27728
imp 27729 92
imp 27730 92
all 27731
imp 27732 92
spec 27695 1486 3321
= 14704 1787
imp 27735 92
all 27736
imp 27737 92
+ 1792 14702
= 20 27739
imp 27740 92
all 27741
imp 27742 92
imp 27743 92
imp 27738 27744
imp 27745 92
imp 27746 92
imp 6430 27747
imp 27748 92
imp 27749 92
imp 1367 27750
imp 27751 92
imp 27752 92
all 27753
imp 27754 92
imp 27755 92
all 27756
imp 27757 92
* 1486 0
= 145 27759
imp 27760 92
imp 895 27761
imp 27762 92
imp 27763 92
imp 27758 27764
imp 27765 92
spec 27731 0 3321
= 6375 6478
imp 27768 92
all 27769
imp 27770 92
+ 6483 6373
= 20 27772
imp 27773 92
all 27774
imp 27775 92
imp 27776 92
imp 27771 27777
imp 27778 92
imp 27779 92
imp 6476 27780
imp 27781 92
imp 27782 92
imp 1367 27783
imp 27784 92
imp 27785 92
all 27786
imp 27787 92
imp 27788 92
all 27789
imp 27790 92
imp 3718 27791
spec 6605 20 6606
spec 27792 8 27793
mp 1531 27794 3321
mp 27758 3321 27795
= 6960 0
* 387 62
= 3936 0
+ 67 67
* 14690 8
= 0 27801
= 27801 0
= 4168 0
= 4172 0
+ 67 62
+ 3962 0
= 4175 27807
refl 27806
law 27809
subst 27808 62 67 7090 27810
= 4172 7061
refl 6319
law 27813
subst 27812 62 67 7090 27814
subst 27805 27806 27800 27811 27815
spec 14951 0 14957
subst 27804 6319 27800 27816 27817
= 27801 67
refl 27759
law 27820
subst 27819 1486 6171 15064 27821
subst 27803 6318 27800 27818 27822
subst 27802 27759 27800 27823 27821
* 3985 67
= 3986 0
* 54 67
+ 27827 27827
= 3990 0
+ 67 27827
= 3994 27807
spec 59 67 3321
refl 27830
law 27833
subst 27831 27827 67 27832 27834
+ 0 3989
= 3990 27836
refl 27828
law 27838
subst 27837 27827 67 27832 27839
subst 27829 27830 27800 27835 27840
spec 4010 67 4016
subst 27826 27828 27800 27841 27842
* 3985 62
= 4019 4008
refl 27844
law 27846
subst 27845 62 67 7090 27847
* 0 72
= 3936 27849
refl 27798
law 27851
subst 27850 387 3985 4045 27852
subst 27799 27844 27825 27848 27853
subst 27799 27825 27800 27843 27854
subst 27799 27800 27759 27824 27855
= 3366 399
subst 27857 130 62 3321 7012
subst 6991 27798 27759 27856 27858
= 0 3366
subst 27860 3147 4169 7014 7012
subst 27797 3147 27759 27859 27861
subst 6073 4169 27759 27862 3321
mp 27760 10034 27863
intro 27864
mp 27763 27796 27865
intro 27866
mp 27766 27767 27867
intro 27868
mp 27733 27734 27869
intro 27870
mp 27697 27698 27871
intro 27872
intro 27873
mp 1532 27874 10031
intro 27875
mp 895 27876 10039
intro 27877
mp 1535 27878 10047
intro 27879
mp 1531 27880 10052
intro 27881
mp 1538 27882 3321
mp 27665 3321 27883
intro 27884
gen 27885
mp 1540 3321 27886
intro 27887
dne 27888
mp 27651 3321 27889
intro 27890
gen 27891
mp 1543 3321 27892
intro 27893
dne 27894
mp 27637 3321 27895
intro 27896
gen 27897
mp 1546 27623 27898
intro 27899
dne 27900
mp 27519 3321 27901
intro 27902
gen 27903
mp 420 27505 27904
intro 27905
dne 27906
mp 1547 3321 27907
intro 27908
= 20 62
imp 27910 92
imp 895 27911
imp 27912 92
imp 27913 92
imp 6705 27914
imp 27915 92
imp 27916 92
all 27917
imp 27918 92
imp 27919 92
all 27920
imp 27921 92
spec 1545 1 3321
imp 6681 1469
imp 27924 92
imp 27925 92
imp 1367 27926
imp 27927 92
imp 27928 92
all 27929
imp 27930 92
imp 27931 92
all 27932
imp 27933 92
= 8 58
imp 27935 92
imp 895 27936
imp 27937 92
imp 27938 92
imp 27934 27939
imp 27940 92
imp 27941 92
all 27942
imp 27943 92
spec 27920 54 3321
= 0 58
imp 27946 92
imp 895 27947
imp 27948 92
imp 27949 92
imp 27934 27950
imp 27951 92
spec 27942 0 3321
spec 1480 387 3321
mp 27934 3321 27954
= 0 1353
refl 58
law 27957
subst 27956 58 0 6208 27958
mp 27946 10034 27959
intro 27960
mp 27949 27955 27961
intro 27962
mp 27952 27953 27963
intro 27964
mp 27944 27945 27965
intro 27966
mp 27922 27923 27967
intro 27968
mp 1547 3321 27969
intro 27970
mp 902 27909 27971
intro 27972
dne 27973
intro 27974
intro 27975
imp 311 1548
spec 27977 0 3321
imp 139 204
imp 669 27979
spec 10098 8 10099
spec 27980 20 27981
mp 369 27982 3321
= 525 9
imp 27984 92
all 27985
imp 27986 92
imp 27987 139
spec 250 8 3321
spec 27988 20 27989
mp 1185 27990 3321
mp 1016 27983 27991
mp 286 27978 27992
intro 27993
gen 27994
mp 27459 27976 27995
intro 27996
gen 27997
intro 27998
gen 27999
mp 27478 27497 28000
mp 27460 27475 28001
mp 1549 27457 28002
intro 28003
= 54 1360
imp 28005 92
all 28006
imp 28007 92
imp 28008 92
imp 1358 28009
imp 28010 92
= 54 963
imp 28012 92
all 28013
imp 28014 92
imp 28015 92
imp 952 28016
imp 28017 92
s 13613
+ 28019 0
= 28020 1373
imp 28021 92
all 28022
imp 28023 92
+ 1378 13613
= 54 28025
imp 28026 92
all 28027
imp 28028 92
imp 28029 92
imp 28024 28030
imp 28031 92
imp 28018 28032
imp 1449 28033
all 28034
all 28035
imp 28011 92
imp 28036 28037
imp 28038 92
imp 28039 92
imp 28011 28040
imp 28041 92
imp 28042 92
all 28043
imp 28044 92
spec 1478 54 3321
s 6655
= 1352 28047
imp 28048 92
all 28049
imp 28050 92
* 0 28047
+ 28052 54
= 54 28053
imp 28054 92
all 28055
imp 28056 92
imp 28057 92
imp 28051 28058
imp 28059 92
* 186 54
s 28061
= 10 28062
imp 28063 92
all 28064
imp 28065 92
* 0 28062
+ 28067 8
= 54 28068
imp 28069 92
all 28070
imp 28071 92
imp 28072 92
imp 28066 28073
imp 28074 92
+ 14062 0
* 1371 54
s 28077
= 28076 28078
imp 28079 92
all 28080
imp 28081 92
* 0 28078
+ 28083 14045
= 54 28084
imp 28085 92
all 28086
imp 28087 92
imp 28088 92
imp 28082 28089
imp 28090 92
imp 28075 28091
imp 1449 28092
all 28093
all 28094
imp 28060 92
imp 28095 28096
imp 28097 92
imp 28098 92
imp 28060 28099
imp 28100 92
spec 28043 54 3321
= 19248 28047
spec 28049 1 3321
= 0 28047
= 28047 0
= 28047 211
refl 28047
law 28108
subst 28107 6655 54 6660 28109
subst 28106 387 3985 4045 28110
subst 28105 28047 3985 28111 28109
subst 19251 3985 28047 28112 19256
mp 28103 28104 28113
intro 28114
mp 28051 3321 28115
* 1 28047
+ 28117 54
= 54 28118
spec 28055 1 3321
= 0 28118
= 28118 0
= 28118 6182
= 28117 0
* 1 3985
spec 52 3985 3321
= 28117 51
refl 28117
law 28128
subst 28127 28047 3985 28111 28129
subst 28124 28125 1 28126 28130
refl 28118
law 28132
subst 28123 28117 1 28131 28133
subst 28122 5985 54 5986 28134
subst 28121 28118 54 28135 28133
mp 28119 28120 28136
intro 28137
mp 28057 28116 28138
intro 28139
mp 28060 3321 28140
= 187 20
imp 28142 92
all 28143
imp 28144 92
spec 199 8 3321
= 5 20
imp 28147 92
all 28148
imp 28149 92
imp 115 10095
imp 1695 28151
spec 27156 1 27157
spec 28152 8 28153
mp 1449 28154 3321
spec 115 8 3321
mp 28150 28155 28156
mp 28145 28146 28157
intro 28158
dne 28159
intro 28160
intro 28161
gen 28162
gen 28163
mp 28095 3321 28164
mp 28060 28165 28140
intro 28166
mp 28098 28141 28167
intro 28168
mp 28101 28102 28169
intro 28170
mp 28045 28046 28171
intro 28172
gen 28173
mp 1481 28004 28174
intro 28175
+ 4513 0
= 28177 1787
imp 28178 92
all 28179
imp 28180 92
+ 1792 4512
= 20 28182
imp 28183 92
all 28184
imp 28185 92
imp 28186 92
imp 28181 28187
imp 28188 92
imp 28189 92
imp 16533 28190
imp 28191 92
imp 28192 92
imp 1367 28193
imp 28194 92
imp 28195 92
all 28196
imp 28197 92
imp 28198 92
all 28199
imp 28200 92
s 19698
+ 28202 0
= 28203 6478
imp 28204 92
all 28205
imp 28206 92
+ 6483 19698
= 20 28208
imp 28209 92
all 28210
imp 28211 92
imp 28212 92
imp 28207 28213
imp 28214 92
imp 28215 92
imp 16624 28216
imp 28217 92
imp 28218 92
imp 1367 28219
imp 28220 92
imp 28221 92
all 28222
imp 28223 92
imp 28224 92
all 28225
imp 28226 92
imp 6473 25410
all 28228
all 28229
imp 28230 92
imp 28215 28231
imp 28232 92
imp 28233 92
all 28234
imp 28235 92
imp 28236 92
all 28237
imp 14698 25422
all 28239
all 28240
imp 28241 92
imp 12379 28242
imp 28243 92
imp 28244 92
all 28245
imp 28246 92
imp 28247 92
all 28248
imp 28249 92
spec 1311 264 25458
spec 28250 2383 28251
* 761 1288
s 28253
+ 28254 0
= 28255 12366
imp 28256 92
all 28257
imp 28258 92
+ 12371 28253
= 20 28260
imp 28261 92
all 28262
imp 28263 92
imp 28264 92
imp 28259 28265
imp 28266 92
imp 28267 92
imp 16711 28268
imp 28269 92
imp 28270 92
imp 1367 28271
imp 28272 92
imp 28273 92
all 28274
imp 28275 92
imp 28276 92
all 28277
imp 28278 92
imp 14756 12595
all 28280
all 28281
s 4529
+ 28283 0
= 28284 14762
imp 28285 92
all 28286
imp 28287 92
+ 14767 4529
= 20 28289
imp 28290 92
all 28291
imp 28292 92
imp 28293 92
imp 28288 28294
imp 28295 92
imp 28296 92
imp 28282 28297
imp 28298 92
imp 28299 92
imp 1367 28300
imp 28301 92
imp 28302 92
all 28303
imp 28304 92
imp 28305 92
all 28306
imp 28307 92
= 130 1360
imp 28309 92
all 28310
imp 28311 92
imp 28312 92
imp 1358 28313
imp 28314 92
= 504 12539
imp 28316 92
all 28317
imp 28318 92
imp 28319 92
imp 12538 28320
imp 28321 92
imp 27013 28322
imp 14698 28323
all 28324
all 28325
= 130 28260
imp 28327 92
all 28328
imp 28329 92
imp 28330 92
imp 28259 28331
imp 28332 92
imp 28333 92
imp 28326 28334
imp 28335 92
imp 28336 92
imp 28315 28337
imp 28338 92
imp 28339 92
all 28340
imp 28341 92
spec 28306 8 3321
spec 28340 0 3321
= 1352 5386
imp 28345 92
all 28346
imp 28347 92
+ 5391 54
= 145 28349
imp 28350 92
all 28351
imp 28352 92
imp 28353 92
imp 28348 28354
imp 28355 92
= 252 1403
imp 28357 92
all 28358
imp 28359 92
imp 25569 25574
spec 28229 1 3321
spec 28361 54 28362
spec 262 504 3321
mp 28360 28363 28364
mp 28356 28365 3321
mp 1367 3321 28366
= 8 1143
imp 28368 92
* 1371 504
s 28370
= 2823 28371
imp 28372 92
all 28373
imp 28374 92
* 0 28371
+ 28376 2821
= 761 28377
imp 28378 92
all 28379
imp 28380 92
imp 28381 92
imp 28375 28382
imp 28383 92
+ 1371 0
= 28385 1801
imp 28386 92
all 28387
imp 28388 92
= 5802 5205
imp 28390 92
all 28391
imp 28392 92
imp 11275 1711
imp 28393 28394
imp 1297 5525
imp 14756 28396
all 28397
spec 28398 9 3321
spec 28395 8670 28399
= 5802 9
imp 28401 92
all 28402
imp 28403 92
imp 10095 28404
spec 193 9 3321
spec 28405 1143 28406
mp 2900 28407 3321
mp 28389 28400 28408
= 12534 11262
imp 28410 92
all 28411
imp 28412 92
+ 11267 12532
= 1143 28414
imp 28415 92
all 28416
imp 28417 92
imp 28418 92
imp 28413 28419
imp 28420 92
imp 12009 28421
imp 2186 28422
* 1371 1143
s 28424
= 12582 28425
imp 28426 92
all 28427
imp 28428 92
* 0 28425
+ 28430 12580
= 1288 28431
imp 28432 92
all 28433
imp 28434 92
imp 28435 92
imp 28429 28436
imp 28437 92
imp 1297 28438
imp 4481 28439
all 28440
spec 28441 8 3321
spec 28423 0 28442
mp 2900 28443 3321
all 28398
imp 14817 1331
all 28446
all 28447
imp 1223 12009
imp 12325 28449
imp 28448 28450
imp 16127 25665
all 28452
all 28453
imp 5525 1297
imp 14756 28455
imp 28454 28456
all 28457
imp 735 25681
all 28459
all 28460
imp 669 25685
imp 28461 28462
all 28463
all 28464
= 2716 1145
imp 28466 92
all 28467
imp 28468 92
imp 28469 92
imp 1142 28470
imp 28471 92
imp 21783 28472
imp 735 28473
all 28474
all 28475
= 1288 1242
imp 28477 92
all 28478
imp 28479 92
imp 28480 92
imp 1240 28481
imp 28482 92
imp 28483 21878
imp 669 28484
imp 28476 28485
all 28486
all 28487
all 28488
imp 25712 1152
imp 735 28490
all 28491
all 28492
imp 1341 21829
imp 669 28494
imp 28493 28495
all 28496
all 28497
all 28498
all 28499
= 7664 1323
imp 28501 92
all 28502
imp 28503 92
imp 28504 92
imp 1320 28505
imp 28506 92
imp 28507 1152
imp 735 28508
all 28509
all 28510
= 5176 1145
imp 28512 92
all 28513
imp 28514 92
imp 28515 92
imp 1142 28516
imp 28517 92
imp 1341 28518
imp 669 28519
imp 28511 28520
all 28521
all 28522
all 28523
all 28524
all 28525
spec 1350 504 3321
spec 28526 145 28527
spec 28500 130 28528
spec 28489 20 28529
spec 28465 3513 28530
spec 28458 8 28531
spec 28451 0 28532
mp 28445 28533 3321
mp 6473 28534 3321
mp 970 28535 3321
mp 5525 28444 28536
mp 28384 28409 28537
intro 28538
imp 547 10095
imp 139 28540
spec 228 8 3321
spec 28541 1143 28542
spec 27988 1143 27989
mp 6473 28544 3321
mp 11104 28543 28545
mp 28369 28546 3321
mp 2900 28539 28547
mp 2835 3321 28548
intro 28549
* 20 2716
s 28551
+ 28552 0
* 25988 145
s 28554
= 28553 28555
imp 28556 92
all 28557
imp 28558 92
* 0 28555
+ 28560 28551
= 504 28561
imp 28562 92
all 28563
imp 28564 92
imp 28565 92
imp 28559 28566
imp 28567 92
subst 364 8 1143 3321 13604
* 14821 145
s 28570
= 12534 28571
imp 28572 92
all 28573
imp 28574 92
* 0 28571
+ 28576 12532
= 504 28577
imp 28578 92
all 28579
imp 28580 92
imp 28581 92
imp 28575 28582
imp 28583 92
* 1801 130
s 28585
= 10 28586
imp 28587 92
all 28588
imp 28589 92
* 0 28586
+ 28591 8
= 145 28592
imp 28593 92
all 28594
imp 28595 92
imp 28596 92
imp 28590 28597
imp 28598 92
= 5846 28586
imp 28600 92
all 28601
imp 28602 92
+ 28591 1143
= 145 28604
imp 28605 92
all 28606
imp 28607 92
imp 28608 92
imp 28603 28609
imp 28610 92
* 5205 145
s 28612
= 5859 28613
imp 28614 92
all 28615
imp 28616 92
* 0 28613
+ 28618 1288
= 504 28619
imp 28620 92
all 28621
imp 28622 92
imp 28623 92
imp 28617 28624
imp 28625 92
= 10 28613
imp 28627 92
all 28628
imp 28629 92
+ 28618 8
= 504 28631
imp 28632 92
all 28633
imp 28634 92
imp 28635 92
imp 28630 28636
imp 28637 92
= 1143 0
imp 28638 28639
imp 28626 28640
* 7717 504
s 28642
= 187 28643
imp 28644 92
all 28645
imp 28646 92
* 0 28643
+ 28648 20
= 761 28649
imp 28650 92
all 28651
imp 28652 92
imp 28653 92
imp 28647 28654
imp 28655 92
= 10 28643
imp 28657 92
all 28658
imp 28659 92
+ 28648 8
= 761 28661
imp 28662 92
all 28663
imp 28664 92
imp 28665 92
imp 28660 28666
imp 28667 92
imp 28668 122
imp 28656 28669
all 28670
spec 12013 1143 12027
spec 28671 761 28672
spec 28641 0 28673
= 5846 10362
imp 28675 92
all 28676
imp 28677 92
+ 10367 1143
= 761 28679
imp 28680 92
all 28681
imp 28682 92
imp 28683 92
imp 28678 28684
imp 28685 92
= 5859 1801
imp 28687 92
all 28688
imp 28689 92
= 7770 5205
imp 28691 92
all 28692
imp 28693 92
* 5205 761
s 28695
= 10 28696
imp 28697 92
all 28698
imp 28699 92
* 0 28696
+ 28701 8
= 1143 28702
imp 28703 92
all 28704
imp 28705 92
imp 28706 92
imp 28700 28707
imp 28708 92
imp 28709 28638
imp 28694 28710
spec 28398 1143 3321
spec 28711 761 28712
spec 110 3513 3321
mp 28690 28713 28714
mp 28686 28715 3321
mp 28611 28674 28716
= 187 1058
imp 28718 92
all 28719
imp 28720 92
+ 12035 20
= 504 28722
imp 28723 92
all 28724
imp 28725 92
imp 28726 92
imp 28721 28727
imp 28728 92
subst 28729 8 1143 3321 3321
mp 28599 28717 28730
subst 28584 761 0 28731 3321
subst 28568 1143 8 28569 28732
mp 2835 3321 28733
intro 28734
mp 28369 28550 28735
intro 28736
dne 28737
intro 28738
intro 28739
gen 28740
gen 28741
mp 16624 3321 28742
mp 28215 28743 3321
intro 28744
mp 28218 28367 28745
intro 28746
mp 28221 28344 28747
intro 28748
mp 28342 28343 28749
intro 28750
intro 28751
mp 28230 3321 3321
intro 28753
intro 28754
mp 28232 3321 28755
intro 28756
dne 28757
mp 28230 28752 28758
intro 28759
mp 28215 3321 3321
intro 28761
intro 28762
mp 28232 3321 28763
intro 28764
dne 28765
mp 28215 28760 28766
intro 28767
mp 28233 28768 3321
mp 28308 3321 28769
intro 28770
gen 28771
mp 28235 3321 28772
intro 28773
dne 28774
mp 28279 3321 28775
intro 28776
gen 28777
mp 28238 28252 28778
intro 28779
dne 28780
intro 28781
mp 1392 3321 6098
intro 28783
dne 28784
mp 1277 28782 28785
intro 28786
mp 1390 3321 3321
intro 28788
intro 28789
mp 1392 3321 28790
intro 28791
dne 28792
mp 1390 28787 28793
intro 28794
mp 1393 3321 3321
intro 28796
intro 28797
mp 1395 3321 28798
intro 28799
dne 28800
mp 1393 28795 28801
intro 28802
mp 1395 3321 27351
intro 28804
dne 28805
mp 1367 28803 28806
intro 28807
mp 1396 28808 3321
mp 28227 3321 28809
intro 28810
gen 28811
mp 1398 3321 28812
intro 28813
dne 28814
mp 28201 3321 28815
intro 28816
gen 28817
mp 1401 3321 28818
intro 28819
dne 28820
intro 28821
gen 28822
gen 28823
gen 28824
mp 1445 28176 28825
intro 28826
imp 21402 92
all 28828
spec 18450 8 18463
* 502 1288
s 28831
= 10 28832
imp 28833 92
all 28834
imp 28835 92
* 0 28832
+ 28837 8
= 1321 28838
imp 28839 92
all 28840
imp 28841 92
imp 28842 92
imp 28836 28843
imp 28844 92
* 502 761
s 28846
= 187 28847
imp 28848 92
all 28849
imp 28850 92
* 0 28847
+ 28852 20
= 1143 28853
imp 28854 92
all 28855
imp 28856 92
imp 28857 92
imp 28851 28858
imp 28859 92
= 10 28847
imp 28861 92
all 28862
imp 28863 92
+ 28852 8
= 1143 28865
imp 28866 92
all 28867
imp 28868 92
imp 28869 92
imp 28864 28870
imp 28871 92
imp 28872 122
imp 28860 28873
* 505 1143
s 28875
= 187 28876
imp 28877 92
all 28878
imp 28879 92
* 0 28876
+ 28881 20
= 1288 28882
imp 28883 92
all 28884
imp 28885 92
imp 28886 92
imp 28880 28887
imp 28888 92
= 10 28876
imp 28890 92
all 28891
imp 28892 92
+ 28881 8
= 1288 28894
imp 28895 92
all 28896
imp 28897 92
imp 28898 92
imp 28893 28899
imp 28900 92
imp 28901 122
imp 28889 28902
all 28903
spec 18404 20 18418
spec 28904 0 28905
spec 28874 8 28906
= 525 145
imp 28908 92
all 28909
imp 28910 92
= 503 504
imp 28912 92
all 28913
imp 28914 92
imp 28845 28872
imp 28915 28916
imp 1281 25665
all 28918
spec 28919 20 3321
spec 28917 0 28920
mp 28911 28921 3321
mp 21402 28922 3321
mp 5468 28907 28923
mp 5456 28924 3321
subst 28845 0 8 28925 3321
mp 5769 3321 28926
intro 28927
gen 28928
mp 28829 28830 28929
intro 28930
dne 28931
intro 28932
intro 28933
intro 28934
gen 28935
gen 28936
gen 28937
gen 28938
gen 28939
gen 28940
gen 28941
mp 1351 28827 28942
intro 28943
imp 1005 932
imp 256 28945
all 28946
+ 7817 0
= 28948 8
imp 28949 92
all 28950
imp 28951 92
imp 28952 92
imp 28947 28953
imp 28954 92
imp 28955 92
imp 256 28956
imp 28957 92
imp 28958 92
all 28959
+ 7828 0
= 28961 8
imp 28962 92
all 28963
imp 28964 92
imp 28965 92
imp 935 28966
imp 28967 92
imp 28968 92
imp 256 28969
imp 28970 92
imp 28971 92
all 28972
imp 28973 92
spec 945 131 3321
spec 28974 8 28975
imp 1330 970
imp 1485 28977
all 28978
all 28979
imp 28980 92
imp 1519 28981
imp 28982 92
imp 28983 92
all 28984
imp 28985 92
imp 28986 92
all 28987
imp 28988 92
imp 1297 1249
imp 1281 28990
all 28991
all 28992
imp 28993 92
all 28994
= 11 504
imp 28996 92
all 28997
imp 28998 92
imp 28999 932
imp 256 29000
all 29001
imp 1330 1249
imp 1485 29003
all 29004
all 29005
imp 29006 92
all 29007
imp 29008 92
imp 6060 29009
imp 29002 29010
imp 256 29011
imp 21878 1249
imp 735 29013
all 29014
all 29015
imp 29016 92
all 29017
imp 29018 92
imp 9655 29019
imp 935 29020
imp 256 29021
all 29022
imp 25719 1249
imp 735 29024
all 29025
all 29026
imp 29027 92
all 29028
imp 29029 92
imp 11837 29030
imp 935 29031
imp 256 29032
all 29033
all 29034
spec 1262 145 3321
spec 29035 130 29036
spec 29023 20 29037
spec 29012 0 29038
mp 256 29039 3321
mp 28947 29040 3321
= 3028 7817
imp 29042 92
all 29043
imp 29044 92
= 3060 7828
imp 29046 92
all 29047
imp 29048 92
imp 28965 6060
imp 29049 29050
spec 9658 4190 9659
spec 29051 0 29052
= 4190 4190
spec 29043 8 3321
refl 4190
law 29056
mp 29054 29055 29057
intro 29058
mp 29045 29053 29059
mp 28952 29060 3321
mp 5622 29041 29061
imp 21878 970
imp 2900 29063
all 29064
all 29065
imp 29066 92
imp 3485 29067
imp 29068 92
imp 29069 92
all 29070
imp 29071 92
imp 29072 92
all 29073
imp 29074 92
s 13984
= 503 29076
imp 29077 92
all 29078
imp 29079 92
* 0 29076
+ 29081 145
= 8 29082
imp 29083 92
all 29084
imp 29085 92
imp 29086 92
imp 29080 29087
imp 29088 92
= 145 5518
imp 29090 92
all 29091
imp 29092 92
imp 29093 92
imp 5516 29094
imp 29095 92
= 130 5518
imp 29097 92
all 29098
imp 29099 92
imp 29100 92
imp 5516 29101
imp 29102 92
imp 29096 29103
imp 1485 29104
all 29105
all 29106
imp 29107 92
imp 29089 29108
imp 29109 92
imp 29110 92
all 29111
imp 28999 1053
imp 256 29113
all 29114
= 11 761
imp 29116 92
all 29117
imp 29118 92
imp 29119 1126
imp 256 29120
all 29121
* 1403 145
s 29123
= 187 29124
imp 29125 92
all 29126
imp 29127 92
* 0 29124
+ 29129 20
= 8 29130
imp 29131 92
all 29132
imp 29133 92
imp 29134 92
imp 29128 29135
imp 29136 92
= 504 1145
imp 29138 92
all 29139
imp 29140 92
imp 29141 92
imp 1142 29142
imp 29143 92
imp 29144 1159
imp 2900 29145
all 29146
all 29147
imp 29148 92
imp 29137 29149
imp 29150 92
imp 29151 92
all 29152
imp 29153 92
imp 928 29154
imp 29122 29155
imp 307 29156
imp 928 1009
imp 256 29158
all 29159
= 8 5449
imp 29161 92
all 29162
imp 29163 92
imp 29164 92
imp 5447 29165
imp 29166 92
= 761 1290
imp 29168 92
all 29169
imp 29170 92
imp 29171 92
imp 1287 29172
imp 29173 92
= 130 1290
imp 29175 92
all 29176
imp 29177 92
imp 29178 92
imp 1287 29179
imp 29180 92
imp 29174 29181
imp 735 29182
all 29183
all 29184
imp 29185 92
imp 29167 29186
imp 29187 92
imp 29188 92
all 29189
imp 29190 92
imp 1005 29191
imp 29160 29192
imp 1001 29193
all 29194
spec 1175 0 3321
spec 1174 8 29196
spec 29195 130 29197
spec 29157 20 29198
mp 334 29199 3321
mp 29115 29200 3321
= 28961 20
imp 29202 92
all 29203
imp 29204 92
= 131 7828
imp 29206 92
all 29207
imp 29208 92
= 146 8499
imp 29210 92
all 29211
imp 29212 92
+ 8499 0
= 29214 8
imp 29215 92
all 29216
imp 29217 92
imp 29218 1234
imp 29213 29219
spec 5625 7817 5626
spec 29220 8 29221
= 14589 7817
spec 29207 504 3321
spec 4308 504 4309
mp 29223 29224 29225
intro 29226
mp 29209 29222 29227
mp 29205 29228 3321
mp 135 29201 29229
imp 21829 970
imp 3509 29231
all 29232
all 29233
imp 29234 92
imp 4420 29235
imp 29236 92
imp 29237 92
all 29238
imp 29239 92
imp 29240 92
all 29241
imp 29242 92
spec 29241 0 3321
imp 1330 29103
imp 1485 29245
all 29246
all 29247
imp 29248 92
imp 29089 29249
imp 29250 92
spec 29070 20 3321
mp 29089 3321 3321
= 504 12002
imp 29254 92
all 29255
imp 29256 92
imp 29257 92
imp 12001 29258
imp 29259 92
= 145 12002
imp 29261 92
all 29262
imp 29263 92
imp 29264 92
imp 12001 29265
imp 29266 92
imp 29260 29267
imp 1746 29268
= 504 1290
imp 29270 92
all 29271
imp 29272 92
imp 29273 92
imp 1287 29274
imp 29275 92
imp 29174 29276
imp 3509 29277
all 29278
spec 29279 8 3321
spec 29269 0 29280
mp 1485 29281 3321
imp 21530 29260
imp 1746 29283
imp 21829 29174
imp 3509 29285
all 29286
spec 29287 8 3321
spec 29284 0 29288
mp 1485 29289 3321
mp 1330 29290 3321
mp 29096 29282 29291
intro 29292
intro 29293
gen 29294
gen 29295
mp 29248 29253 29296
intro 29297
mp 29251 29252 29298
intro 29299
mp 29072 29244 29300
intro 29301
intro 29302
mp 29107 3321 3321
intro 29304
intro 29305
mp 29109 3321 29306
intro 29307
dne 29308
mp 29107 29303 29309
intro 29310
intro 29253
intro 29312
mp 29109 3321 29313
intro 29314
dne 29315
mp 29089 29311 29316
intro 29317
mp 29110 29318 3321
mp 29243 3321 29319
intro 29320
gen 29321
mp 29112 29230 29322
intro 29323
dne 29324
mp 29075 3321 29325
intro 29326
gen 29327
mp 28995 29062 29328
intro 29329
dne 29330
intro 29331
mp 28952 3321 3321
intro 29333
intro 29334
mp 28954 3321 29335
intro 29336
dne 29337
mp 28952 29332 29338
intro 29339
mp 28947 3321 3321
intro 29341
intro 29342
mp 28954 3321 29343
intro 29344
dne 29345
mp 28947 29340 29346
intro 29347
mp 28955 3321 3321
intro 29349
intro 29350
mp 28957 3321 29351
intro 29352
dne 29353
mp 28955 29348 29354
intro 29355
mp 256 3321 3321
intro 29357
intro 29358
mp 28957 3321 29359
intro 29360
dne 29361
mp 256 29356 29362
intro 29363
mp 28958 29364 3321
mp 28989 3321 29365
intro 29366
gen 29367
mp 28960 28976 29368
intro 29369
dne 29370
gen 29371
gen 29372
gen 29373
gen 29374
mp 1314 28944 29375
intro 29376
imp 1297 29103
imp 2321 29378
all 29379
all 29380
imp 29381 92
all 29382
imp 29383 92
imp 928 29384
all 29385
spec 29385 8 3321
mp 19867 29387 19893
intro 29388
= 187 502
imp 29390 92
all 29391
imp 29392 92
imp 29393 29378
all 29394
all 29395
imp 29396 92
all 29397
imp 29398 92
imp 286 29399
imp 29385 29400
all 29401
imp 1449 1250
all 29403
all 29404
imp 29405 92
all 29406
imp 29407 92
imp 28150 29408
ind 29385
= 1 963
imp 29411 92
all 29412
imp 29413 92
imp 29414 92
imp 952 29415
imp 29416 92
imp 5525 29417
imp 1449 29418
all 29419
all 29420
spec 29406 1 3321
mp 29421 29422 28164
intro 29423
intro 29424
mp 29409 29410 29425
mp 928 3321 3321
= 187 505
imp 29428 92
all 29429
imp 29430 92
imp 1330 1159
imp 29431 29432
all 29433
all 29434
imp 29435 92
all 29436
imp 29437 92
imp 12009 92
all 29439
spec 18481 8 18494
imp 21878 29181
imp 1407 29442
all 29443
all 29444
imp 29445 92
all 29446
imp 29447 92
= 8 5666
imp 29449 92
all 29450
imp 29451 92
imp 29452 92
imp 5665 29453
imp 29454 92
imp 29276 29181
imp 1281 29456
all 29457
all 29458
imp 29459 92
imp 29455 29460
imp 29461 92
imp 29462 92
all 29463
imp 28999 2368
imp 256 29465
all 29466
= 8 5715
imp 29468 92
all 29469
imp 29470 92
imp 29471 92
imp 5713 29472
imp 29473 92
= 761 1323
imp 29475 92
all 29476
imp 29477 92
imp 29478 92
imp 1320 29479
imp 29480 92
= 130 1323
imp 29482 92
all 29483
imp 29484 92
imp 29485 92
imp 1320 29486
imp 29487 92
imp 29481 29488
imp 1485 29489
all 29490
all 29491
imp 29492 92
imp 29474 29493
imp 29494 92
imp 29495 92
all 29496
imp 29497 92
imp 28999 29498
imp 29467 29499
imp 731 29500
imp 928 5028
imp 256 29502
all 29503
= 8 5762
imp 29505 92
all 29506
imp 29507 92
imp 29508 92
imp 5760 29509
imp 29510 92
= 1143 21871
imp 29512 92
all 29513
imp 29514 92
imp 29515 92
imp 21869 29516
imp 29517 92
= 130 21871
imp 29519 92
all 29520
imp 29521 92
imp 29522 92
imp 21869 29523
imp 29524 92
imp 29518 29525
imp 735 29526
all 29527
all 29528
imp 29529 92
imp 29511 29530
imp 29531 92
imp 29532 92
all 29533
imp 29534 92
imp 29119 29535
imp 29504 29536
imp 9896 29537
all 29538
= 1288 1145
imp 29540 92
all 29541
imp 29542 92
imp 29543 92
imp 1142 29544
imp 29545 92
imp 29546 1159
imp 735 29547
all 29548
all 29549
imp 29550 92
imp 1136 29551
imp 29552 92
imp 29553 92
all 29554
imp 29555 92
imp 928 29556
imp 1129 29557
imp 307 29558
all 29559
all 29560
spec 1175 8 3321
spec 29561 130 29562
spec 29539 20 29563
spec 29501 0 29564
mp 1001 29565 3321
imp 10402 2368
imp 256 29567
spec 29568 0 3321
mp 256 29569 3321
= 146 761
imp 29571 92
all 29572
imp 29573 92
imp 5622 126
imp 19972 29575
spec 143 0 3321
spec 142 130 29577
spec 29576 504 29578
mp 1005 29579 3321
mp 29574 29580 3321
mp 29119 29570 29581
intro 29582
intro 29583
gen 29584
mp 1012 29566 29585
= 7488 145
imp 29587 92
all 29588
imp 29589 92
imp 11837 126
imp 11104 29591
spec 142 761 29577
spec 29592 130 29593
= 11 1288
imp 29595 92
all 29596
imp 29597 92
imp 18445 29598
= 11 1321
imp 29600 92
all 29601
imp 29602 92
imp 1330 29603
all 29604
imp 18457 10889
all 29606
all 29607
spec 1180 761 3321
spec 29608 504 29609
spec 29605 20 29610
spec 29599 0 29611
mp 12009 29612 3321
mp 10402 29594 29613
mp 29590 29614 3321
mp 1005 29586 29615
imp 21829 29488
imp 6427 29617
all 29618
all 29619
imp 29620 92
all 29621
imp 29622 92
spec 29621 0 3321
= 8 504
imp 29625 92
= 761 18393
imp 29627 92
all 29628
imp 29629 92
imp 29630 92
imp 18392 29631
imp 29632 92
= 145 18393
imp 29634 92
all 29635
imp 29636 92
imp 29637 92
imp 18392 29638
imp 29639 92
imp 29633 29640
imp 1831 29641
= 504 21871
imp 29643 92
all 29644
imp 29645 92
imp 29646 92
imp 21869 29647
imp 29648 92
imp 29518 29649
imp 2900 29650
all 29651
spec 29652 8 3321
spec 29642 0 29653
mp 1281 29654 3321
* 264 2716
s 29656
= 10 29657
imp 29658 92
all 29659
imp 29660 92
* 0 29657
+ 29662 8
= 3073 29663
imp 29664 92
all 29665
imp 29666 92
imp 29667 92
imp 29661 29668
imp 29669 92
imp 29670 29633
imp 1831 29671
imp 21783 29518
imp 2900 29673
all 29674
spec 29675 8 3321
spec 29672 0 29676
mp 1281 29677 3321
mp 21878 29678 3321
mp 29276 29655 29679
intro 29680
spec 28541 504 28542
spec 27988 504 27989
mp 1407 29683 3321
mp 5313 29682 29684
mp 29626 29685 3321
mp 1281 29681 29686
mp 29181 3321 29687
intro 29688
* 9 1288
s 29690
= 187 29691
imp 29692 92
all 29693
imp 29694 92
* 0 29691
+ 29696 20
= 145 29697
imp 29698 92
all 29699
imp 29700 92
imp 29701 92
imp 29695 29702
imp 29703 92
subst 364 8 504 3321 13604
= 145 18789
imp 29706 92
all 29707
imp 29708 92
imp 29709 92
imp 18788 29710
imp 29711 92
= 503 18737
imp 29713 92
all 29714
imp 29715 92
+ 18742 145
= 2716 29717
imp 29718 92
all 29719
imp 29720 92
imp 29721 92
imp 29716 29722
imp 29723 92
= 2117 18771
imp 29725 92
all 29726
imp 29727 92
+ 18776 504
= 3073 29729
imp 29730 92
all 29731
imp 29732 92
imp 29733 92
imp 29728 29734
imp 29735 92
= 10 18771
imp 29737 92
all 29738
imp 29739 92
+ 18776 8
= 3073 29741
imp 29742 92
all 29743
imp 29744 92
imp 29745 92
imp 29740 29746
imp 29747 92
imp 29748 6467
imp 29736 29749
* 1801 3073
s 29751
= 187 29752
imp 29753 92
all 29754
imp 29755 92
* 0 29752
+ 29757 20
= 5176 29758
imp 29759 92
all 29760
imp 29761 92
imp 29762 92
imp 29756 29763
imp 29764 92
= 10 29752
imp 29766 92
all 29767
imp 29768 92
+ 29757 8
= 5176 29770
imp 29771 92
all 29772
imp 29773 92
imp 29774 92
imp 29769 29775
imp 29776 92
imp 29777 122
imp 29765 29778
all 29779
* 264 5176
s 29781
= 187 29782
imp 29783 92
all 29784
imp 29785 92
* 0 29782
+ 29787 20
= 7709 29788
imp 29789 92
all 29790
imp 29791 92
imp 29792 92
imp 29786 29793
imp 29794 92
= 10 29782
imp 29796 92
all 29797
imp 29798 92
+ 29787 8
= 7709 29800
imp 29801 92
all 29802
imp 29803 92
imp 29804 92
imp 29799 29805
imp 29806 92
imp 29807 122
imp 29795 29808
all 29809
all 29810
= 7664 1095
imp 29812 92
all 29813
imp 29814 92
imp 29815 92
imp 1093 29816
imp 29817 92
= 7664 1216
imp 29819 92
all 29820
imp 29821 92
imp 29822 92
imp 1215 29823
imp 29824 92
imp 29825 122
imp 29818 29826
all 29827
all 29828
all 29829
spec 1229 1321 3321
spec 29830 1288 29831
spec 29811 504 29832
spec 29780 130 29833
spec 29750 0 29834
mp 29724 29835 3321
mp 21812 29836 3321
subst 29712 130 0 29837 3321
intro 29838
= 187 24293
imp 29840 92
all 29841
imp 29842 92
+ 24298 20
= 3073 29844
imp 29845 92
all 29846
imp 29847 92
imp 29848 92
imp 29843 29849
imp 29850 92
subst 5029 504 8 29705 22580
subst 29851 8 504 29852 3321
mp 21812 29839 29853
subst 29704 504 8 29705 29854
mp 29181 3321 29855
intro 29856
mp 29626 29689 29857
intro 29858
dne 29859
intro 29860
intro 29861
gen 29862
gen 29863
mp 29445 29624 29864
intro 29865
intro 29866
mp 29459 3321 3321
intro 29868
intro 29869
mp 29461 3321 29870
intro 29871
dne 29872
mp 29459 29867 29873
intro 29874
mp 29455 3321 3321
intro 29876
intro 29877
mp 29461 3321 29878
intro 29879
dne 29880
mp 29455 29875 29881
intro 29882
mp 29462 29883 3321
mp 29623 3321 29884
intro 29885
gen 29886
mp 29464 29616 29887
intro 29888
dne 29889
mp 29448 3321 29890
intro 29891
gen 29892
mp 29440 29441 29893
intro 29894
dne 29895
mp 29438 3321 29896
intro 29897
gen 29898
mp 29383 29427 29899
intro 29900
dne 29901
intro 29902
= 28 186
imp 29904 92
all 29905
imp 29906 92
imp 204 126
imp 29907 29908
spec 142 211 29577
spec 29909 20 29910
spec 120 0 3321
mp 120 29911 29912
mp 286 29913 3321
mp 928 29903 29914
intro 29915
intro 29916
gen 29917
mp 29402 29426 29918
mp 29386 29389 29919
intro 29920
intro 29921
intro 29922
gen 29923
gen 29924
gen 29925
gen 29926
mp 1263 29377 29927
intro 29928
+ 1103 8
= 29930 504
imp 29931 92
all 29932
imp 29933 92
imp 29934 92
imp 1215 29935
imp 29936 92
+ 1103 20
= 29938 504
imp 29939 92
all 29940
imp 29941 92
imp 29942 92
imp 1093 29943
imp 29944 92
* 5579 0
+ 29946 130
= 29947 761
imp 29948 92
all 29949
imp 29950 92
imp 29951 92
imp 11629 29952
imp 29953 92
+ 29946 8
= 29955 761
imp 29956 92
all 29957
imp 29958 92
imp 29959 92
imp 5583 29960
imp 29961 92
imp 29962 546
imp 29954 29963
* 5709 0
+ 29965 20
= 29966 1143
imp 29967 92
all 29968
imp 29969 92
imp 29970 92
imp 5713 29971
imp 29972 92
+ 29965 8
= 29974 1143
imp 29975 92
all 29976
imp 29977 92
imp 29978 92
imp 18468 29979
imp 29980 92
imp 29981 122
imp 29973 29982
all 29983
= 1186 1288
imp 29985 92
all 29986
imp 29987 92
imp 29988 92
imp 1185 29989
imp 29990 92
= 270 1288
imp 29992 92
all 29993
imp 29994 92
imp 29995 92
imp 268 29996
imp 29997 92
imp 29998 122
imp 29991 29999
all 30000
all 30001
spec 1205 145 3321
spec 30002 947 30003
spec 29984 8 30004
spec 29964 0 30005
imp 5592 29962
* 1138 0
+ 30008 8
= 30009 1143
imp 30010 92
all 30011
imp 30012 92
imp 30013 92
imp 1142 30014
imp 30015 92
imp 1152 30016
all 30017
= 954 1288
imp 30019 92
all 30020
imp 30021 92
imp 30022 92
imp 952 30023
imp 30024 92
imp 10387 30025
all 30026
all 30027
spec 1210 145 3321
spec 30028 130 30029
spec 30018 20 30030
spec 30007 8 30031
mp 1102 30032 3321
mp 29945 30006 30033
spec 30007 0 30031
mp 1223 30035 3321
mp 29937 30034 30036
intro 30037
intro 30038
gen 30039
gen 30040
gen 30041
gen 30042
gen 30043
mp 1230 29929 30044
intro 30045
mp 952 3321 3321
intro 30047
intro 30048
mp 969 3321 30049
intro 30050
dne 30051
mp 952 3321 30052
mp 967 3321 3321
intro 30054
intro 30055
mp 969 3321 30056
intro 30057
dne 30058
spec 29940 0 3321
* 1061 8
+ 30061 20
= 30062 0
subst 4994 145 963 3321 8489
= 30062 45
= 1103 1094
spec 69 948 3321
spec 30066 0 30067
refl 954
law 30069
subst 30065 953 962 30068 30070
subst 30063 963 145 30064 30071
mp 955 30060 30072
intro 30073
mp 29942 3321 30074
intro 30075
gen 30076
mp 966 30059 30077
intro 30078
dne 30079
mp 958 30053 30080
intro 30081
intro 30082
gen 30083
gen 30084
gen 30085
gen 30086
mp 1211 30046 30087
intro 30088
imp 515 92
all 30090
+ 510 20
= 511 30092
= 4987 2750
imp 30094 18167
= 7482 16
= 504 8
imp 30096 30097
all 30098
spec 49 130 3321
spec 30099 20 30100
spec 30095 510 30101
+ 5287 145
= 30103 0
+ 5738 130
+ 5287 130
= 30105 30106
= 525 505
imp 30108 92
all 30109
imp 30110 92
= 503 1403
imp 30112 92
all 30113
imp 30114 92
+ 1505 130
= 30116 761
+ 5738 145
= 30118 761
imp 30119 222
imp 30117 30120
imp 30115 30121
= 2117 3513
imp 30123 92
all 30124
imp 30125 92
+ 2168 145
= 30127 1143
+ 10990 504
= 30129 1143
imp 30130 222
imp 30128 30131
imp 30126 30132
all 30133
= 2753 1801
imp 30135 92
all 30136
imp 30137 92
+ 3514 504
= 30139 1288
+ 18586 20
= 30141 1288
imp 30142 222
imp 30140 30143
imp 30138 30144
all 30145
all 30146
= 503 5205
imp 30148 92
all 30149
imp 30150 92
+ 4485 130
= 30152 1321
* 1801 0
+ 30154 20
= 30155 1321
imp 30156 222
imp 30153 30157
imp 30151 30158
all 30159
all 30160
all 30161
= 511 2716
= 514 2716
imp 30164 222
imp 30163 30165
imp 509 30166
all 30167
all 30168
all 30169
all 30170
spec 523 504 3321
spec 30171 145 30172
spec 30162 20 30173
spec 30147 130 30174
spec 30134 0 30175
spec 30122 8 30176
mp 30111 30177 3321
mp 515 30178 3321
mp 512 30179 3321
mp 126 19376 30180
= 2117 1403
imp 30182 92
all 30183
imp 30184 92
= 30103 761
= 30105 761
imp 30187 928
imp 30186 30188
imp 30185 30189
+ 2168 504
= 30191 1143
+ 10990 145
= 30193 1143
imp 30194 222
imp 30192 30195
imp 11388 30196
all 30197
= 5846 1801
imp 30199 92
all 30200
imp 30201 92
+ 3514 761
= 30203 1288
imp 30204 30143
imp 30202 30205
all 30206
all 30207
spec 30162 130 30173
spec 30208 20 30209
spec 30198 8 30210
spec 30190 0 30211
mp 509 30212 3321
mp 512 30213 3321
mp 515 30214 3321
mp 222 30181 30215
subst 364 8 0 30216 13604
subst 389 0 8 30217 3768
refl 30092
law 30219
subst 30107 8 0 30218 30220
= 0 30116
refl 514
law 30223
subst 30222 514 504 3321 30224
subst 7812 514 30092 30221 30225
subst 30104 504 30092 30226 3321
mp 30093 30102 30227
mp 16744 3321 30228
intro 30229
gen 30230
mp 30091 3321 30231
intro 30232
dne 30233
mp 40 3321 30234
intro 30235
gen 30236
mp 1189 3321 30237
intro 30238
dne 30239
intro 30240
mp 1197 3321 3321
intro 30242
intro 30243
mp 1199 3321 30244
intro 30245
dne 30246
mp 1197 30241 30247
intro 30248
mp 268 3321 3321
intro 30250
intro 30251
mp 1199 3321 30252
intro 30253
dne 30254
mp 268 30249 30255
intro 30256
mp 1200 30257 3321
intro 30258
mp 1190 3321 3321
intro 30260
intro 30261
mp 1192 3321 30262
intro 30263
dne 30264
mp 1190 30259 30265
intro 30266
mp 1185 3321 3321
intro 30268
intro 30269
mp 1192 3321 30270
intro 30271
dne 30272
mp 1185 30267 30273
intro 30274
mp 1193 30275 3321
intro 30276
intro 30277
gen 30278
gen 30279
gen 30280
gen 30281
mp 1206 30089 30282
intro 30283
+ 8 962
= 30285 145
spec 19970 962 3321
* 8 1061
+ 20 30288
= 30289 0
spec 4057 962 4058
subst 30290 963 145 30064 30291
mp 30286 30287 30292
intro 30293
mp 19972 3321 30294
intro 30295
gen 30296
mp 966 30059 30297
intro 30298
dne 30299
intro 30300
gen 30301
gen 30302
gen 30303
gen 30304
mp 1181 30284 30305
intro 30306
* 21432 0
* 5579 20
s 30309
= 30308 30310
imp 30311 92
all 30312
imp 30313 92
imp 311 30314
all 30315
imp 30316 92
all 30317
imp 222 1009
imp 256 30319
all 30320
* 11013 0
* 11247 20
s 30323
= 30322 30324
imp 30325 92
all 30326
imp 30327 92
imp 286 30328
all 30329
imp 30330 92
all 30331
imp 30332 92
imp 30321 30333
imp 1001 30334
spec 1075 20 3321
spec 30335 8 30336
mp 307 30337 3321
mp 1129 30338 3321
= 8 11630
imp 30340 92
all 30341
imp 30342 92
imp 30343 92
imp 11629 30344
imp 30345 92
imp 1297 29181
imp 1281 30347
all 30348
all 30349
imp 30350 92
imp 30346 30351
imp 30352 92
imp 30353 92
all 30354
imp 30355 92
s 30061
* 1060 504
+ 30358 20
* 30357 30359
+ 504 30360
= 30361 1095
imp 30362 92
all 30363
imp 30364 92
imp 30365 92
imp 1093 30366
imp 30367 92
* 5709 130
s 30369
* 5708 1143
+ 30371 145
* 30370 30372
+ 1143 30373
= 30374 1145
imp 30375 92
all 30376
imp 30377 92
imp 30378 92
imp 1142 30379
imp 30380 92
imp 1152 30381
imp 735 30382
all 30383
all 30384
imp 30385 92
imp 30368 30386
imp 30387 92
s 953
* 947 145
+ 30390 8
* 30389 30391
+ 145 30392
spec 30354 30393 3321
= 28 1060
imp 30395 92
all 30396
imp 30397 92
imp 139 27987
spec 193 8 3321
spec 30399 947 30400
= 146 1060
imp 30402 92
all 30403
imp 30404 92
= 131 504
imp 30406 92
all 30407
imp 30408 92
imp 5622 139
imp 30409 30410
= 146 20
imp 30412 92
all 30413
imp 30414 92
imp 126 1234
imp 30415 30416
all 30417
spec 143 8 3321
spec 30418 130 30419
spec 30411 947 30420
mp 19887 30421 3321
+ 5414 0
= 30423 1060
imp 30424 92
all 30425
imp 30426 92
= 146 5414
imp 30428 92
all 30429
imp 30430 92
= 3028 7522
imp 30432 92
all 30433
imp 30434 92
+ 7522 0
= 30436 8
imp 30437 92
all 30438
imp 30439 92
imp 30440 5622
imp 30435 30441
spec 10880 4207 10881
spec 30442 947 30443
= 130 4207
imp 6467 5622
spec 128 130 3321
spec 30446 4207 30447
= 0 5414
refl 4207
law 30450
subst 30449 4207 130 6998 30451
mp 30445 30448 30452
mp 30431 30444 30453
= 252 502
imp 30455 92
all 30456
imp 30457 92
= 30436 510
imp 30459 92
all 30460
imp 30461 92
imp 5622 30462
imp 30458 30463
= 252 505
imp 30465 92
all 30466
imp 30467 92
+ 4205 0
= 30469 1505
imp 30470 92
all 30471
imp 30472 92
imp 126 30473
imp 30468 30474
all 30475
= 30469 166
imp 30477 92
all 30478
imp 30479 92
imp 126 30480
imp 307 30481
all 30482
all 30483
spec 175 54 3321
spec 30484 186 30485
spec 30476 130 30486
spec 30464 130 30487
mp 5554 30488 5556
mp 5282 30489 6044
mp 30427 30454 30490
mp 30405 30422 30491
mp 30398 30401 30492
mp 1093 3321 30493
* 0 30391
+ 30495 145
* 30496 948
+ 30497 8
= 30393 30498
spec 30363 30496 3321
s 1103
* 30501 30359
+ 504 30502
* 0 30359
+ 30504 504
* 30505 1061
+ 30506 20
= 30503 30507
s 29946
* 5578 761
+ 30510 8
* 30509 30511
+ 761 30512
* 0 30511
+ 30514 761
* 30515 5579
+ 30516 8
= 30513 30517
all 30518
s 29965
* 5708 20
+ 30521 8
* 30520 30522
+ 20 30523
* 0 30522
+ 30525 20
* 30526 5709
+ 30527 8
= 30524 30528
all 30529
all 30530
spec 1088 947 3321
spec 30531 145 30532
spec 30519 8 30533
spec 30508 0 30534
mp 30499 30500 30535
intro 30536
mp 30365 30494 30537
intro 30538
mp 30368 3321 30539
= 30008 30373
imp 30541 92
all 30542
imp 30543 92
* 5756 0
= 30545 8
imp 30546 92
all 30547
imp 30548 92
+ 1288 8
= 30550 5762
imp 30551 92
all 30552
imp 30553 92
imp 30554 92
imp 5760 30555
imp 30556 92
imp 30549 30557
imp 5769 30558
+ 30510 130
* 30310 30560
= 187 28832
imp 30562 92
all 30563
imp 30564 92
+ 28837 20
= 1321 30566
imp 30567 92
all 30568
imp 30569 92
imp 30570 92
imp 30565 30571
imp 30572 92
* 28832 0
= 30574 8
imp 30575 92
all 30576
imp 30577 92
= 8686 30566
imp 30579 92
all 30580
imp 30581 92
imp 30582 92
imp 30565 30583
imp 30584 92
imp 30578 30585
imp 30573 30586
all 30587
* 18611 0
= 30589 8
imp 30590 92
all 30591
imp 30592 92
= 22372 18617
imp 30594 92
all 30595
imp 30596 92
imp 30597 92
imp 18615 30598
imp 30599 92
imp 30593 30600
imp 18624 30601
all 30602
all 30603
= 9485 1095
imp 30605 92
all 30606
imp 30607 92
imp 30608 92
imp 1093 30609
imp 30610 92
imp 1107 30611
imp 21541 30612
all 30613
all 30614
all 30615
spec 1121 761 3321
spec 30616 504 30617
spec 30604 8 30618
spec 30588 0 30619
spec 30559 30561 30620
mp 1152 30621 3321
= 30008 30370
imp 30623 92
all 30624
imp 30625 92
* 10961 145
s 30627
= 30545 30628
imp 30629 92
all 30630
imp 30631 92
* 30628 8
= 30545 30633
imp 30634 92
all 30635
imp 30636 92
imp 30632 30637
= 30574 20
imp 30639 92
all 30640
imp 30641 92
= 30574 72
imp 30643 92
all 30644
imp 30645 92
imp 30642 30646
all 30647
spec 923 21432 3321
spec 30648 30310 30649
spec 30638 30560 30650
= 10 761
imp 30652 92
all 30653
imp 30654 92
* 9 1143
s 30656
* 30657 0
= 30658 30628
imp 30659 92
all 30660
imp 30661 92
imp 30655 30662
spec 30663 8 3321
mp 735 30664 3321
mp 30626 30651 30665
mp 30544 30622 30666
intro 30667
intro 30668
gen 30669
gen 30670
mp 30385 30540 30671
intro 30672
mp 30388 30394 30673
intro 30674
mp 30356 3321 30675
intro 30676
gen 30677
mp 30318 30339 30678
intro 30679
dne 30680
intro 30681
intro 30682
intro 30683
gen 30684
gen 30685
gen 30686
gen 30687
mp 1176 30307 30688
intro 30689
mp 1093 3321 3321
intro 30691
intro 30692
mp 1101 3321 30693
intro 30694
dne 30695
mp 1093 3321 30696
mp 1099 3321 3321
intro 30698
intro 30699
mp 1101 3321 30700
intro 30701
dne 30702
+ 761 20
= 30704 11630
imp 30705 92
all 30706
imp 30707 92
= 29946 20
imp 30709 92
all 30710
+ 5714 145
= 17592 30712
imp 30713 92
all 30714
imp 30715 92
* 11 5579
+ 30717 130
= 30704 30718
spec 30714 11 3321
* 21 5709
+ 30721 145
= 2750 30722
* 8 5579
+ 30724 130
subst 9576 761 30725 3321 22788
* 20 5709
+ 30727 145
+ 30728 0
= 30729 30722
* 5709 8
= 0 30731
refl 29946
law 30733
subst 30732 29946 20 3321 30734
subst 344 20 29946 30735 6016
+ 30728 30731
= 30737 0
* 0 8799
* 8 8799
+ 1450 130
+ 30740 30741
+ 8 30742
+ 8823 30743
+ 30739 30744
+ 0 30745
= 0 30722
= 30722 0
+ 30740 1450
+ 8 30749
+ 8823 30750
+ 30739 30751
+ 0 30752
+ 30753 130
* 8 8514
* 20 8514
+ 30756 14938
+ 20 30757
+ 1550 30758
+ 30755 30759
+ 8 30760
+ 30761 145
= 30762 0
+ 30752 130
+ 0 30764
+ 30760 145
+ 8 30766
= 30767 11
= 30766 0
+ 30751 130
+ 30739 30770
+ 30759 145
+ 30755 30772
+ 30755 0
= 30773 30774
= 30772 0
+ 30750 130
+ 8823 30777
+ 30758 145
+ 1550 30779
+ 1550 0
= 30780 30781
= 30779 0
+ 30749 130
+ 8 30784
+ 30757 145
+ 20 30786
= 30787 28
+ 30757 0
+ 30756 14941
= 30789 30790
* 130 8519
+ 30792 8
+ 30793 0
+ 30792 11
= 30794 30795
all 30796
spec 26 30740 3321
spec 30797 1450 30798
spec 30791 130 30799
refl 30785
law 30801
subst 30788 30784 30742 30800 30802
+ 30758 0
+ 20 30789
= 30804 30805
spec 14988 30749 14989
spec 30806 130 30807
subst 30783 30785 30743 30803 30808
refl 30778
law 30810
subst 30782 30777 30743 30809 30811
+ 30759 0
+ 1550 30804
= 30813 30814
+ 15323 8
+ 30816 0
+ 15323 11
= 30817 30818
all 30819
spec 26 8823 3321
spec 30820 30750 30821
spec 30815 130 30822
subst 30776 30778 30744 30812 30823
refl 30771
law 30825
subst 30775 30770 30744 30824 30826
+ 30760 0
+ 30755 30813
= 30828 30829
* 20 8519
+ 30831 8
+ 30832 0
+ 30831 11
= 30833 30834
all 30835
spec 26 30739 3321
spec 30836 30751 30837
spec 30830 130 30838
subst 30769 30771 30745 30827 30839
refl 30765
law 30841
subst 30768 30764 30745 30840 30842
+ 30761 0
+ 8 30828
= 30844 30845
spec 25 30752 6194
spec 30846 130 30847
subst 30763 30765 30746 30843 30848
= 30722 4987
= 30721 0
+ 8799 504
+ 54 30852
* 16 30853
+ 8 20
+ 54 8518
* 30855 30856
= 30857 0
+ 30739 8823
+ 0 30859
+ 30860 30750
+ 30755 1550
+ 8 30862
+ 30863 30758
= 30864 0
+ 30859 30750
+ 0 30866
+ 30862 30758
+ 8 30868
= 30869 11
+ 30862 0
+ 30755 30781
= 30871 30872
spec 30836 8823 30837
spec 30873 30750 30874
refl 30867
law 30876
subst 30870 30866 30752 30875 30877
+ 30863 0
+ 8 30871
= 30879 30880
spec 25 30859 6194
spec 30881 30750 30882
subst 30865 30867 30753 30878 30883
* 0 30853
* 8 30853
+ 30885 30886
* 8 30856
* 20 30856
+ 30888 30889
= 30890 0
+ 30860 30886
+ 30863 30889
= 30893 30879
= 30889 0
* 8 30852
+ 6330 30896
* 20 8518
+ 4311 30898
= 30899 0
+ 8 30896
+ 20 30898
= 30902 28
* 20 9858
+ 30756 73
= 30904 30905
spec 15055 8799 15056
spec 30906 504 30907
refl 30901
law 30909
subst 30903 30896 30749 30908 30910
+ 0 30898
= 30899 30912
refl 30897
law 30914
subst 30913 6330 8 13413 30915
subst 30900 30901 30750 30911 30916
spec 15051 30852 15057
subst 30895 30897 30750 30917 30918
refl 30892
law 30920
subst 30894 30886 30750 30919 30921
+ 0 30889
= 30890 30923
= 30888 0
* 0 30852
+ 55 30926
* 8 8518
+ 6330 30928
= 30929 0
+ 0 30926
+ 8 30928
= 30932 11
* 8 9858
+ 30755 62
= 30934 30935
spec 76 8799 6349
spec 30936 504 30937
refl 30931
law 30939
subst 30933 30926 30859 30938 30940
+ 0 30928
= 30929 30942
refl 30927
law 30944
subst 30943 55 0 6336 30945
subst 30930 30931 30860 30941 30946
spec 6348 30852 6350
subst 30925 30927 30860 30947 30948
refl 30887
law 30950
subst 30924 30885 30860 30949 30951
subst 30891 30892 30861 30922 30952
* 30855 0
+ 62 73
= 30954 30955
spec 82 8 6321
spec 30956 30853 30957
subst 30858 30887 30861 30953 30958
subst 30858 30861 30753 30884 30959
* 16 5579
* 30855 5709
= 30962 30954
= 5709 0
+ 30852 54
+ 8518 54
= 30966 0
+ 8799 8595
+ 8514 252
+ 54 9858
= 30969 30970
+ 8519 11
+ 8 8562
= 30972 30973
all 30974
spec 37 8799 3321
spec 30975 54 30976
spec 30971 504 30977
+ 8799 8619
+ 8514 8621
= 30980 9858
refl 30979
law 30982
subst 30981 8619 8595 8620 30983
+ 8518 0
+ 8514 3060
= 30985 30986
+ 8519 8
+ 30988 0
= 30989 30972
all 30990
spec 26 8799 3321
spec 30991 504 30992
spec 30987 54 30993
subst 30967 30979 30968 30984 30994
subst 30967 30968 30853 30978 30995
s 30852
= 0 30966
+ 30852 1
s 30999
+ 8518 1
s 31001
= 31002 211
add0 30852
law 31004
refl 31000
law 31006
subst 31003 30999 30852 31005 31007
addS 30852 1
law 31009
subst 30967 31000 30997 31008 31010
refl 30965
law 31012
subst 30998 30965 30997 31011 31013
= 5709 211
= 5708 0
* 13710 504
= 8596 0
+ 504 8799
spec 7500 8799 7501
+ 7522 8799
+ 0 8514
= 8602 31022
refl 31021
law 31024
subst 31023 7522 504 7530 31025
* 8595 0
+ 58 598
= 31027 31028
spec 4014 145 4015
spec 31029 504 31030
subst 31018 31021 31019 31026 31031
subst 31018 31019 30852 31020 31032
= 5708 7542
= 505 0
= 0 8619
= 8619 0
= 8625 211
add0 145
law 31039
refl 14224
law 31041
subst 31038 14223 145 31040 31042
addS 145 1
law 31044
subst 31037 14224 502 31043 31045
refl 13717
law 31047
subst 31036 13717 502 31046 31048
subst 31035 13717 13710 13721 31049
refl 5578
law 31051
subst 31034 502 13710 31050 31052
subst 31016 31017 30852 31033 31053
refl 5579
law 31055
subst 31015 5578 30852 31054 31056
subst 30964 30997 30965 31014 31057
subst 30964 30965 30853 30996 31058
refl 30961
law 31060
subst 30963 5579 30853 31059 31061
= 30721 5714
refl 30717
law 31064
subst 31063 11 16 4917 31065
subst 30851 30961 30854 31062 31066
subst 30851 30854 30753 30960 31067
refl 30718
law 31069
subst 30850 30717 30753 31068 31070
subst 30748 30754 30746 30849 31071
subst 30747 30718 30746 31072 31070
+ 30743 30860
+ 14938 145
+ 30756 31075
+ 20 31076
+ 31077 30863
= 31078 0
+ 8823 30742
+ 30739 31080
+ 0 31081
+ 8 31082
+ 1550 31076
+ 30755 31084
+ 8 31085
+ 20 31086
= 31087 0
+ 8 31081
+ 0 31089
+ 20 31085
+ 8 31091
= 31092 11
= 31091 0
+ 8 31080
+ 30739 31095
+ 20 31084
+ 30755 31097
= 31098 30774
+ 20 30781
+ 1550 28
= 31100 31101
= 14986 17797
all 31103
spec 37 8 3321
spec 31104 8823 31105
spec 31102 30742 31106
refl 31096
law 31108
subst 31099 31095 30744 31107 31109
+ 20 30774
+ 30755 28
= 31111 31112
spec 31104 30739 31105
spec 31113 31080 31114
subst 31094 31096 30745 31110 31115
refl 31090
law 31117
subst 31093 31089 30745 31116 31118
spec 31104 0 31105
spec 35 31081 31120
subst 31088 31090 30746 31119 31121
+ 30742 30860
+ 8 31123
+ 31076 30863
+ 20 31125
= 31126 28
= 31125 0
+ 8823 30741
+ 30739 31129
+ 0 31130
+ 30740 31131
+ 1550 31075
+ 30755 31133
+ 8 31134
+ 30756 31135
= 31136 0
+ 30740 31130
+ 0 31138
+ 30756 31134
+ 8 31140
= 31141 11
= 31140 0
+ 30740 31129
+ 30739 31144
+ 30756 31133
+ 30755 31146
= 31147 30774
+ 30756 30781
+ 30756 0
+ 1550 31150
= 31149 31151
+ 30792 0
+ 8 31153
= 30795 31154
all 31155
spec 37 30740 3321
spec 31156 8823 31157
spec 31152 30741 31158
refl 31145
law 31160
subst 31148 31144 31080 31159 31161
+ 30756 30774
+ 30755 31150
= 31163 31164
spec 31156 30739 31157
spec 31165 31129 31166
subst 31143 31145 31081 31162 31167
refl 31139
law 31169
subst 31142 31138 31081 31168 31170
+ 30756 11
+ 8 31150
= 31172 31173
spec 31156 0 31157
spec 31174 31130 31175
subst 31137 31139 31082 31171 31176
+ 30741 30860
+ 30740 31178
+ 31075 30863
+ 30756 31180
= 31181 31150
= 31180 0
+ 8823 130
+ 30739 31184
+ 0 31185
+ 1450 31186
+ 1550 145
+ 30755 31188
+ 8 31189
+ 14938 31190
= 31191 0
+ 1450 31185
+ 0 31193
+ 14938 31189
+ 8 31195
= 31196 11
= 31195 0
+ 1450 31184
+ 30739 31199
+ 14938 31188
+ 30755 31201
= 31202 30774
+ 14938 30781
+ 1550 14941
= 31204 31205
+ 15086 0
+ 8 31207
= 15089 31208
all 31209
spec 37 1450 3321
spec 31210 8823 31211
spec 31206 130 31212
refl 31200
law 31214
subst 31203 31199 31129 31213 31215
+ 14938 30774
+ 30755 14941
= 31217 31218
spec 31210 30739 31211
spec 31219 31184 31220
subst 31198 31200 31130 31216 31221
refl 31194
law 31223
subst 31197 31193 31130 31222 31224
+ 14938 11
+ 8 14941
= 31226 31227
spec 31210 0 31211
spec 31228 31185 31229
subst 31192 31194 31131 31225 31230
+ 130 30860
+ 1450 31232
+ 145 30863
+ 14938 31234
= 31235 14941
= 31234 0
+ 130 30859
+ 0 31238
+ 145 30862
+ 8 31240
= 31241 11
= 31240 0
+ 130 8823
+ 30739 31244
+ 145 1550
+ 30755 31246
= 31247 30774
spec 14218 8823 14219
refl 31245
law 31250
subst 31248 31244 31184 31249 31251
+ 145 30774
+ 30755 146
= 31253 31254
spec 23067 30739 23068
spec 31255 8823 31256
subst 31243 31245 31185 31252 31257
refl 31239
law 31259
subst 31242 31238 31185 31258 31260
spec 4285 30859 23069
subst 31237 31239 31186 31261 31262
refl 31233
law 31264
subst 31236 31232 31186 31263 31265
+ 31075 0
+ 14938 146
= 31267 31268
spec 15091 130 15092
spec 31269 30860 31270
subst 31183 31233 31187 31266 31271
subst 31183 31187 31131 31231 31272
refl 31179
law 31274
subst 31182 31178 31131 31273 31275
+ 31076 0
+ 30756 31267
= 31277 31278
spec 30797 30741 30798
spec 31279 30860 31280
subst 31128 31179 31132 31276 31281
subst 31128 31132 31082 31177 31282
refl 31124
law 31284
subst 31127 31123 31082 31283 31285
+ 31077 0
+ 20 31277
= 31287 31288
spec 14988 30742 14989
spec 31289 30860 31290
subst 31079 31124 31083 31286 31291
subst 31079 31083 30746 31122 31292
+ 30743 29946
+ 31077 30731
= 31295 31287
= 30731 0
* 30853 0
* 30856 8
= 31299 0
* 30852 0
+ 58 31301
* 8518 8
+ 1353 31303
= 31304 0
+ 0 31301
+ 8 31303
= 31307 11
= 31303 0
+ 24614 598
* 8514 8
+ 31311 762
= 31312 0
+ 30739 598
+ 30755 762
= 31315 30774
spec 8568 0 8569
refl 31314
law 31318
subst 31316 598 8823 31317 31319
+ 0 762
= 31312 31321
= 31311 0
* 145 8823
* 504 1550
= 31325 0
* 6967 504
* 1450 0
* 8 598
= 31328 31329
spec 88 145 13617
spec 31330 504 31331
* 477 504
* 595 761
= 31334 7542
spec 9971 0 9972
refl 31333
law 31337
subst 31335 477 6967 31336 31338
= 0 31334
spec 25081 0 25082
spec 13631 504 31341
subst 31340 31333 31324 31342 31338
subst 31326 31333 31327 31339 31343
subst 31326 31327 30739 31332 31344
* 504 762
= 31346 598
refl 24615
law 31348
subst 31347 598 8823 31317 31349
* 8514 0
* 504 764
= 31351 31352
spec 25081 504 25082
spec 31353 0 31354
subst 31323 24615 31324 31350 31355
subst 31323 31324 30739 31345 31356
refl 31310
law 31358
subst 31322 24614 30739 31357 31359
subst 31313 31314 30859 31320 31360
* 8518 0
+ 31351 764
= 31362 31363
* 30988 0
* 8519 0
+ 31366 62
= 31365 31367
all 31368
spec 83 8799 3321
spec 31369 504 31370
spec 31364 0 31371
subst 31309 31310 30859 31361 31372
refl 31306
law 31374
subst 31308 31301 30859 31373 31375
+ 0 31303
= 31304 31377
refl 31302
law 31379
subst 31378 58 0 6208 31380
subst 31305 31306 30860 31376 31381
* 30856 0
+ 58 31362
= 31383 31384
spec 4014 30852 4015
spec 31385 0 31386
subst 31300 31302 30860 31382 31387
= 30731 67
subst 31389 5579 30853 31059 30734
subst 31297 31298 30860 31388 31390
refl 31294
law 31392
subst 31296 29946 30860 31391 31393
+ 0 30731
= 30737 31395
= 30728 0
= 30728 4987
= 30727 0
= 30727 73
refl 30724
law 31401
subst 31400 5579 30853 31059 31402
subst 31399 30886 30750 30919 31403
refl 30725
law 31405
subst 31398 30724 30750 31404 31406
subst 31397 30777 30743 30809 31407
+ 30725 29946
refl 31409
law 31410
subst 31396 30725 30743 31408 31411
subst 30738 31294 31074 31394 31412
subst 30738 31074 30746 31293 31413
subst 30738 30746 30718 31073 31414
subst 30730 29946 20 30736 31415
subst 30723 30725 761 30726 31416
mp 30719 30720 31417
intro 31418
mp 30716 3321 31419
intro 31420
gen 31421
mp 30711 3321 31422
intro 31423
dne 31424
mp 30708 3321 31425
intro 31426
gen 31427
mp 1098 30703 31428
intro 31429
dne 31430
mp 1112 30697 31431
intro 31432
intro 31433
intro 31434
gen 31435
gen 31436
gen 31437
gen 31438
gen 31439
mp 1122 30690 31440
intro 31441
* 1264 531
+ 130 31443
= 31444 0
* 0 14045
* 130 130
* 20 31447
* 0 31448
+ 8 4093
+ 31449 31450
+ 24479 31451
+ 31446 31452
+ 67 31453
* 8 531
+ 31455 130
* 31456 502
+ 31457 20
= 0 31458
= 31458 0
+ 31449 4093
+ 24479 31461
+ 31446 31462
+ 67 31463
+ 31464 8
* 8 2383
* 145 145
* 130 31467
* 8 31468
+ 130 4105
+ 31469 31470
+ 24584 31471
+ 31466 31472
+ 3962 31473
+ 31474 20
= 31475 0
+ 31463 8
+ 67 31477
+ 31473 20
+ 3962 31479
= 31480 27807
= 31479 0
+ 31462 8
+ 31446 31483
+ 31472 20
+ 31466 31485
+ 31466 0
= 31486 31487
= 31485 0
+ 31461 8
+ 24479 31490
+ 31471 20
+ 24584 31492
+ 24584 0
= 31493 31494
= 31492 0
+ 4093 8
+ 31449 31497
+ 31470 20
+ 31469 31499
+ 31469 0
= 31500 31501
= 31499 0
+ 8 2388
+ 20 31504
+ 130 28
+ 20 131
= 31506 31507
spec 4286 8 4287
spec 31508 2388 31509
+ 2388 8
+ 20 31511
+ 4105 20
+ 130 31513
= 31514 131
+ 0 4105
= 4107 31516
spec 18 2388 3321
spec 31517 8 31518
refl 31512
law 31520
subst 31515 31511 31504 31519 31521
+ 31470 0
+ 130 4107
= 31523 31524
spec 13730 2388 13731
spec 31525 8 31526
subst 31503 31512 31505 31522 31527
subst 31503 31505 31450 31510 31528
refl 31498
law 31530
subst 31502 31497 31450 31529 31531
+ 31471 0
+ 31469 31523
= 31533 31534
* 504 504
* 145 31536
* 20 31537
+ 31538 8
+ 31539 0
+ 31538 11
= 31540 31541
all 31542
spec 26 31449 3321
spec 31543 4093 31544
spec 31535 8 31545
subst 31496 31498 31451 31532 31546
refl 31491
law 31548
subst 31495 31490 31451 31547 31549
+ 31472 0
+ 24584 31533
= 31551 31552
* 20 8799
+ 31554 8
+ 31555 0
+ 31554 11
= 31556 31557
all 31558
spec 26 24479 3321
spec 31559 31461 31560
spec 31553 8 31561
subst 31489 31491 31452 31550 31562
refl 31484
law 31564
subst 31488 31483 31452 31563 31565
+ 31473 0
+ 31466 31551
= 31567 31568
* 20 1411
+ 31570 8
+ 31571 0
+ 31570 11
= 31572 31573
all 31574
spec 26 31446 3321
spec 31575 31462 31576
spec 31569 8 31577
subst 31482 31484 31453 31566 31578
refl 31478
law 31580
subst 31481 31477 31453 31579 31581
+ 31474 0
+ 3962 31567
= 31583 31584
+ 31511 0
+ 2388 11
= 31586 31587
all 31588
spec 26 67 3321
spec 31589 31463 31590
spec 31585 8 31591
subst 31476 31478 31454 31582 31592
= 31458 45
= 31457 0
+ 24479 20
+ 67 31596
* 31597 4871
+ 24584 130
+ 3962 31599
* 31600 13710
= 31601 0
+ 67 31446
+ 31603 31462
+ 3962 31466
+ 31605 0
+ 3962 31487
= 31606 31607
spec 31589 31446 31590
spec 31608 31462 31609
* 67 4871
* 31596 4871
+ 31611 31612
* 3962 13710
* 31599 13710
+ 31614 31615
= 31616 0
+ 31603 31612
+ 31605 31615
= 31619 31606
= 31615 0
+ 24479 31449
+ 31622 4093
+ 24584 31469
+ 31624 0
+ 24584 31501
= 31625 31626
spec 31559 31449 31560
spec 31627 4093 31628
* 24479 4871
* 20 4871
+ 31630 31631
* 24584 13710
* 130 13710
+ 31633 31634
= 31635 0
+ 31622 31631
+ 31624 31634
= 31638 31625
= 31634 0
+ 4311 2388
+ 4313 4105
= 31642 31516
refl 31641
law 31644
subst 31643 4311 20 4323 31645
spec 4330 130 4336
subst 31640 31641 4093 31646 31647
refl 31637
law 31649
subst 31639 31631 4093 31648 31650
+ 0 31634
= 31635 31652
= 31633 0
* 24479 54
* 24479 130
+ 31655 31656
* 24584 54
* 24584 145
+ 31658 31659
= 31660 0
+ 24479 31656
+ 24584 31659
= 31663 31494
= 31659 0
* 2388 130
* 0 31666
* 4105 145
* 8 31668
= 31669 62
spec 24532 130 24533
refl 31667
law 31672
subst 31670 31666 31448 31671 31673
* 24584 0
* 8 24530
= 31675 31676
spec 88 2388 13617
spec 31677 130 31678
subst 31665 31667 31449 31674 31679
refl 31662
law 31681
subst 31664 31656 31449 31680 31682
+ 0 31659
= 31660 31684
spec 56 24479 3321
refl 31657
law 31687
subst 31685 31655 24479 31686 31688
subst 31661 31662 31622 31683 31689
* 24584 252
+ 31658 31675
= 31691 31692
* 31554 11
* 31554 8
* 31554 0
+ 31695 31696
= 31694 31697
all 31698
spec 77 24479 3321
spec 31699 54 31700
spec 31693 130 31701
subst 31654 31657 31622 31690 31702
refl 31632
law 31704
subst 31653 31630 31622 31703 31705
subst 31636 31637 31623 31651 31706
* 31599 0
+ 31675 346
= 31708 31709
* 31555 0
+ 31696 62
= 31711 31712
all 31713
spec 83 24479 3321
spec 31714 20 31715
spec 31710 4871 31716
subst 31621 31632 31623 31707 31717
subst 31621 31623 31462 31629 31718
refl 31618
law 31720
subst 31620 31612 31462 31719 31721
+ 0 31615
= 31616 31723
= 31614 0
* 67 54
* 67 130
+ 31726 31727
* 3962 54
* 3962 145
+ 31729 31730
= 31731 0
+ 67 31727
+ 3962 31730
= 31734 27807
* 3962 0
* 8 73
= 31736 31737
spec 88 8 13617
spec 31738 130 31739
refl 31733
law 31741
subst 31735 31727 31446 31740 31742
+ 0 31730
= 31731 31744
spec 56 67 3321
refl 31728
law 31747
subst 31745 31726 67 31746 31748
subst 31732 31733 31603 31743 31749
* 3962 252
+ 31729 31736
= 31751 31752
* 2388 11
* 2388 8
+ 31755 20808
= 31754 31756
all 31757
spec 77 67 3321
spec 31758 54 31759
spec 31753 130 31760
subst 31725 31728 31603 31750 31761
refl 31613
law 31763
subst 31724 31611 31603 31762 31764
subst 31617 31618 31604 31722 31765
* 31600 0
+ 31736 31708
= 31767 31768
* 31511 0
+ 20808 62
= 31770 31771
all 31772
spec 83 67 3321
spec 31773 31596 31774
spec 31769 4871 31775
subst 31602 31613 31604 31766 31776
subst 31602 31604 31464 31610 31777
* 31597 264
* 31600 502
= 31780 31767
refl 31779
law 31782
subst 31781 264 4871 14237 31783
= 31457 24281
= 31456 0
+ 67 24479
+ 31787 20
+ 3962 24584
+ 31789 0
+ 3962 31494
= 31790 31791
spec 31589 24479 31590
spec 31792 20 31793
= 31456 2750
= 31455 0
* 0 31504
* 8 28
+ 3962 62
= 31798 31799
spec 76 8 6349
spec 31800 2388 31801
= 31455 62
= 531 0
= 531 45
refl 1078
law 31806
subst 31805 312 2388 6970 31807
subst 31804 31511 31504 31519 31808
refl 1081
law 31810
subst 31803 1078 31504 31809 31811
subst 31796 31797 31787 31802 31812
refl 1082
law 31814
subst 31795 1081 31787 31813 31815
subst 31786 31788 31597 31794 31816
refl 1083
law 31818
subst 31785 1082 31597 31817 31819
subst 31595 31779 31598 31784 31820
subst 31595 31598 31464 31778 31821
refl 1084
law 31823
subst 31594 1083 31464 31822 31824
subst 31460 31465 31454 31593 31825
subst 31459 1084 31454 31826 31824
+ 31449 31504
+ 24479 31828
+ 31446 31829
+ 67 31830
+ 20 31831
+ 20 4105
+ 31469 31833
+ 24584 31834
+ 31466 31835
+ 3962 31836
+ 130 31837
= 31838 0
+ 20 31830
+ 67 31840
+ 130 31836
+ 3962 31842
= 31843 27807
= 31842 0
+ 20 31829
+ 31446 31846
+ 130 31835
+ 31466 31848
= 31849 31487
= 31848 0
+ 20 31828
+ 24479 31852
+ 130 31834
+ 24584 31854
= 31855 31494
= 31854 0
+ 31449 31505
+ 130 31833
+ 31469 31859
= 31860 31501
refl 31858
law 31862
subst 31861 31505 31450 31510 31863
+ 130 31501
+ 31469 131
= 31865 31866
spec 4286 31449 4287
spec 31867 31504 31868
subst 31857 31858 31451 31864 31869
refl 31853
law 31871
subst 31856 31852 31451 31870 31872
+ 130 31494
+ 24584 131
= 31874 31875
spec 4286 24479 4287
spec 31876 31828 31877
subst 31851 31853 31452 31873 31878
refl 31847
law 31880
subst 31850 31846 31452 31879 31881
+ 130 31487
+ 31466 131
= 31883 31884
spec 4286 31446 4287
spec 31885 31829 31886
subst 31845 31847 31453 31882 31887
refl 31841
law 31889
subst 31844 31840 31453 31888 31890
+ 130 27807
+ 3962 131
= 31892 31893
spec 4286 67 4287
spec 31894 31830 31895
subst 31839 31841 31454 31891 31896
= 31444 131
= 31443 0
+ 0 1663
+ 54 31900
* 31901 31504
+ 8 13613
+ 54 31903
* 31904 31833
= 31905 0
+ 31446 31622
+ 67 31907
+ 31504 31908
+ 31466 31624
+ 3962 31910
+ 31833 31911
= 31912 0
+ 31449 2388
+ 24479 31914
+ 31446 31915
+ 67 31916
+ 8 31917
+ 31469 4105
+ 24584 31919
+ 31466 31920
+ 3962 31921
+ 20 31922
= 31923 0
+ 8 31916
+ 67 31925
+ 20 31921
+ 3962 31927
= 31928 27807
= 31927 0
+ 8 31915
+ 31446 31931
+ 20 31920
+ 31466 31933
= 31934 31487
= 31933 0
+ 8 31914
+ 24479 31937
+ 20 31919
+ 24584 31939
= 31940 31494
+ 20 31501
+ 31469 28
= 31942 31943
spec 31104 31449 31105
spec 31944 2388 31945
refl 31938
law 31947
subst 31941 31937 31828 31946 31948
+ 20 31494
+ 24584 28
= 31950 31951
spec 31104 24479 31105
spec 31952 31914 31953
subst 31936 31938 31829 31949 31954
refl 31932
law 31956
subst 31935 31931 31829 31955 31957
+ 20 31487
+ 31466 28
= 31959 31960
spec 31104 31446 31105
spec 31961 31915 31962
subst 31930 31932 31830 31958 31963
refl 31926
law 31965
subst 31929 31925 31830 31964 31966
+ 20 27807
+ 3962 28
= 31968 31969
spec 31104 67 31105
spec 31970 31916 31971
subst 31924 31926 31831 31967 31972
+ 2388 31908
+ 8 31974
+ 4105 31911
+ 20 31976
= 31977 28
= 31976 0
+ 2388 31907
+ 67 31980
+ 4105 31910
+ 3962 31982
= 31983 27807
= 31982 0
+ 2388 31622
+ 31446 31986
+ 4105 31624
+ 31466 31988
= 31989 31487
= 31988 0
+ 2388 31449
+ 24479 31992
+ 4105 31469
+ 24584 31994
= 31995 31494
spec 31517 31449 31518
refl 31993
law 31998
subst 31996 31992 31914 31997 31999
+ 4105 31494
+ 24584 4107
= 32001 32002
+ 8799 11
+ 8799 0
+ 8 32005
= 32004 32006
all 32007
spec 37 2388 3321
spec 32008 24479 32009
spec 32003 31449 32010
subst 31991 31993 31915 32000 32011
refl 31987
law 32013
subst 31990 31986 31915 32012 32014
+ 4105 31487
+ 31466 4107
= 32016 32017
spec 32008 31446 32009
spec 32018 31622 32019
subst 31985 31987 31916 32015 32020
refl 31981
law 32022
subst 31984 31980 31916 32021 32023
+ 4105 27807
+ 3962 4107
= 32025 32026
spec 32008 67 32009
spec 32027 31907 32028
subst 31979 31981 31917 32024 32029
refl 31975
law 32031
subst 31978 31974 31917 32030 32032
+ 31833 0
+ 20 4107
= 32034 32035
spec 14988 2388 14989
spec 32036 31908 32037
subst 31913 31975 31918 32033 32038
subst 31913 31918 31831 31973 32039
* 54 31504
* 31900 31504
+ 32041 32042
* 54 31833
* 31903 31833
+ 32044 32045
= 32046 0
+ 31504 32042
+ 31833 32045
= 32049 32034
= 32045 0
+ 31446 31449
+ 31787 32052
+ 31466 31469
+ 31789 32054
= 32055 0
+ 24479 32052
+ 67 32057
+ 24584 32054
+ 3962 32059
= 32060 27807
+ 24584 31487
+ 31466 31494
= 32062 32063
+ 31554 0
+ 8 32065
= 31557 32066
all 32067
spec 37 24479 3321
spec 32068 31446 32069
spec 32064 31449 32070
refl 32058
law 32072
subst 32061 32057 31907 32071 32073
spec 31792 32052 31793
subst 32056 32058 31908 32074 32075
* 1663 31504
+ 31797 32077
* 8 31833
* 13613 31833
+ 32079 32080
= 32081 0
+ 31787 32077
+ 31789 32080
= 32084 31790
= 32080 0
* 1663 8
* 1663 2388
+ 32087 32088
* 13613 20
* 13613 4105
+ 32090 32091
= 32092 0
+ 31446 32088
+ 31466 32091
= 32095 31487
= 32091 0
* 130 2388
* 0 32098
* 145 4105
* 8 32100
= 32101 62
= 32100 0
* 312 130
* 530 145
= 32105 6967
refl 32104
law 32107
subst 32106 312 2388 6970 32108
= 0 32105
* 145 346
= 24466 32111
spec 13632 20 13633
spec 32112 130 32113
subst 32110 32104 32098 32114 32108
subst 32103 32104 31666 32109 32115
subst 32103 31666 31448 31671 32116
refl 32099
law 32118
subst 32102 32098 31448 32117 32119
spec 13616 2388 13618
subst 32097 32099 31449 32120 32121
refl 32094
law 32123
subst 32096 32088 31449 32122 32124
+ 0 32091
= 32092 32126
= 32090 0
* 0 166
* 8 164
= 32130 62
refl 32129
law 32132
subst 32131 166 14045 14056 32133
spec 13616 8 13618
subst 32128 32129 31446 32134 32135
refl 32089
law 32137
subst 32127 32087 31446 32136 32138
subst 32093 32094 32052 32125 32139
* 13613 28
+ 32090 13614
= 32141 32142
* 2378 11
* 2378 8
* 2378 0
+ 32145 32146
= 32144 32147
all 32148
spec 77 1663 3321
spec 32149 8 32150
spec 32143 2388 32151
subst 32086 32089 32052 32140 32152
refl 32083
law 32154
subst 32085 32077 32052 32153 32155
+ 0 32080
= 32081 32157
refl 32078
law 32159
subst 32158 31797 31787 31802 32160
subst 32082 32083 32053 32156 32161
* 31903 0
+ 62 13614
= 32163 32164
spec 82 1663 6321
spec 32165 31504 32166
subst 32051 32078 32053 32162 32167
subst 32051 32053 31908 32076 32168
refl 32048
law 32170
subst 32050 32042 31908 32169 32171
+ 0 32045
= 32046 32173
= 32044 0
+ 1353 3991
+ 4205 7020
= 32177 0
+ 8 3991
+ 20 7020
= 32180 28
refl 32179
law 32182
subst 32181 3991 2388 7025 32183
= 32177 7029
refl 32176
law 32186
subst 32185 1353 8 14205 32187
subst 32178 32179 31504 32184 32188
spec 15014 2388 15015
subst 32175 32176 31504 32189 32190
refl 32043
law 32192
subst 32174 32041 31504 32191 32193
subst 32047 32048 31909 32172 32194
* 31904 0
+ 58 32163
= 32196 32197
spec 4014 31900 4015
spec 32198 31504 32199
subst 31906 32043 31909 32195 32200
subst 31906 31909 31831 32040 32201
* 31901 1078
* 31904 531
= 32204 32196
refl 32203
law 32206
subst 32205 1078 31504 31809 32207
* 0 531
= 31443 32209
= 1264 0
+ 31900 54
+ 31903 54
= 32213 0
+ 54 1663
+ 0 32215
spec 4903 1663 4905
+ 1663 54
+ 0 32218
+ 13613 54
+ 8 32220
= 32221 11
+ 13613 0
+ 0 13613
= 32223 32224
spec 18 1663 3321
spec 32225 54 32226
refl 32219
law 32228
subst 32222 32218 32215 32227 32229
+ 31903 0
+ 8 32223
= 32231 32232
spec 25 1663 6194
spec 32233 54 32234
subst 32214 32219 32216 32230 32235
subst 32214 32216 31901 32217 32236
s 31900
= 0 32213
+ 31900 1
s 32240
+ 31903 1
s 32242
= 32243 211
add0 31900
law 32245
refl 32241
law 32247
subst 32244 32240 31900 32246 32248
addS 31900 1
law 32250
subst 32214 32241 32238 32249 32251
refl 32212
law 32253
subst 32239 32212 32238 32252 32254
= 1264 211
= 510 0
* 4871 0
* 13710 8
= 32259 0
+ 58 346
+ 1353 475
= 32262 0
+ 0 346
+ 8 475
= 32265 11
refl 32264
law 32267
subst 32266 346 1663 13621 32268
+ 0 475
= 32262 32270
refl 32261
law 32272
subst 32271 58 0 6208 32273
subst 32263 32264 31900 32269 32274
spec 14212 0 14213
subst 32260 32261 31900 32275 32276
= 510 67
refl 269
law 32279
subst 32278 264 4871 14237 32280
subst 32257 32258 31900 32277 32281
refl 1077
law 32283
subst 32256 269 31900 32282 32284
subst 32211 32238 32212 32255 32285
subst 32211 32212 31901 32237 32286
refl 1079
law 32288
subst 32210 1077 31901 32287 32289
subst 31899 32203 31902 32208 32290
subst 31899 31902 31831 32202 32291
refl 1080
law 32293
subst 31898 1079 31831 32292 32294
subst 31445 31832 31454 31897 32295
subst 31445 31454 1084 31827 32296
gen 32297
gen 32298
gen 32299
gen 32300
mp 1089 31442 32301
intro 32302
imp 286 30314
all 32304
imp 32305 92
all 32306
imp 32307 92
imp 222 32308
all 32309
spec 32309 0 3321
mp 110 32311 27601
intro 32312
imp 268 30314
all 32314
imp 32315 92
all 32316
imp 32317 92
imp 369 32318
imp 32309 32319
all 32320
imp 27482 1067
all 32322
imp 32323 92
all 32324
imp 32325 92
imp 115 32326
ind 32309
* 11797 0
* 948 1
s 32330
= 32329 32331
imp 32332 92
all 32333
imp 32334 92
imp 27482 32335
all 32336
spec 32324 1 3321
mp 32337 32338 27496
intro 32339
intro 32340
mp 32327 32328 32341
spec 29909 8 29910
mp 120 32343 29912
mp 369 32344 3321
mp 222 3321 32345
* 5709 20
s 32347
= 30322 32348
imp 32349 92
all 32350
imp 32351 92
imp 19981 32352
all 32353
imp 32354 92
all 32355
imp 32356 92
* 1021 8
= 32358 30509
imp 32359 92
all 32360
imp 32361 92
imp 32362 92
all 32363
* 1138 8
= 32365 30520
imp 32366 92
all 32367
imp 32368 92
imp 32369 92
all 32370
imp 32371 92
imp 311 32372
imp 5282 32373
imp 29467 32374
imp 731 32375
imp 29119 5028
imp 256 32377
all 32378
* 1283 8
s 30545
= 32380 32381
imp 32382 92
all 32383
imp 32384 92
imp 32385 92
all 32386
imp 32387 92
imp 369 32388
imp 19972 32389
imp 32379 32390
imp 9896 32391
all 32392
imp 1005 9575
imp 256 32394
all 32395
* 1316 8
* 10552 0
s 32398
= 32397 32399
imp 32400 92
all 32401
imp 32402 92
imp 32403 92
all 32404
imp 32405 92
imp 369 32406
imp 1016 32407
imp 32396 32408
imp 9900 32409
all 32410
all 32411
spec 1037 130 3321
spec 32412 20 32413
spec 32393 20 32414
spec 32376 8 32415
mp 1001 32416 3321
mp 1012 32417 3321
spec 110 20 3321
mp 19871 32418 32419
mp 669 32420 3321
= 10 505
imp 32422 92
all 32423
imp 32424 92
* 10961 20
s 32426
= 30658 32427
imp 32428 92
all 32429
imp 32430 92
imp 32425 32431
all 32432
imp 32433 92
all 32434
imp 32435 92
= 10 1403
imp 32437 92
all 32438
imp 32439 92
* 29691 0
* 18557 20
s 32442
= 32441 32443
imp 32444 92
all 32445
imp 32446 92
imp 32440 32447
all 32448
imp 32449 92
all 32450
imp 32451 92
* 145 32427
+ 32453 20
* 10961 32454
s 32455
= 30658 32456
imp 32457 92
all 32458
imp 32459 92
imp 32425 32460
all 32461
* 20 30509
+ 32463 0
spec 32450 32464 3321
* 1316 0
= 32466 8
imp 32467 92
all 32468
imp 32469 92
s 30731
* 30370 32471
* 130 32471
+ 32473 8
* 5709 32474
s 32475
= 0 32456
* 10961 0
s 32478
* 145 32479
+ 32480 0
* 10961 32481
s 32482
* 30628 32479
= 32483 32484
* 18557 0
s 32486
* 8 32487
+ 32488 0
* 18557 32489
s 32490
* 18557 8
s 32492
* 32493 32487
= 32491 32494
all 32495
spec 1048 5709 3321
spec 32496 130 32497
spec 32485 8 32498
refl 32476
law 32500
subst 32477 32476 32472 32499 32501
imp 3467 92
* 30628 32427
= 30658 32504
imp 32505 92
all 32506
imp 32507 92
* 18557 504
s 32509
= 32466 32510
imp 32511 92
all 32512
imp 32513 92
* 32510 8
= 32466 32515
imp 32516 92
all 32517
imp 32518 92
imp 32514 32519
= 30589 20
imp 32521 92
all 32522
imp 32523 92
= 30589 72
imp 32525 92
all 32526
imp 32527 92
imp 32524 32528
all 32529
* 211 761
s 32531
spec 923 32532 3321
spec 32530 30370 32533
spec 32520 32471 32534
= 32441 32510
imp 32536 92
all 32537
imp 32538 92
imp 30655 32539
spec 32540 0 3321
spec 227 145 10198
spec 249 145 6639
mp 32425 32543 3321
mp 28999 32542 32544
mp 32503 32545 3321
mp 539 32541 32546
mp 30662 32535 32547
mp 32508 3321 32548
intro 32549
* 18557 130
s 32551
* 32510 32552
= 32441 32553
imp 32554 92
all 32555
imp 32556 92
subst 389 0 145 3321 3768
* 1403 1288
s 32559
* 32560 0
= 32561 8
imp 32562 92
all 32563
imp 32564 92
* 32471 30370
= 0 32504
* 30628 0
* 0 30628
= 32568 32569
spec 69 30370 3321
spec 32570 32471 32571
refl 32472
law 32573
subst 32567 32472 32566 32572 32574
* 28876 0
= 32576 32427
imp 32577 92
all 32578
imp 32579 92
= 32561 32552
imp 32581 92
all 32582
imp 32583 92
* 32552 8
= 32561 32585
imp 32586 92
all 32587
imp 32588 92
imp 32584 32589
* 3513 1321
s 32591
* 32592 0
= 32593 20
imp 32594 92
all 32595
imp 32596 92
= 32593 72
imp 32598 92
all 32599
imp 32600 92
imp 32597 32601
all 32602
spec 923 28847 3321
spec 32603 32471 32604
spec 32590 30370 32605
* 28847 20
= 32607 32471
spec 32578 20 3321
mp 32608 32609 3321
intro 32610
mp 32580 32606 32611
subst 32565 32566 32472 32575 32612
subst 32557 145 0 32558 32613
mp 32508 3321 32614
intro 32615
mp 32503 32550 32616
intro 32617
dne 32618
subst 32470 32472 32476 32502 32619
intro 32620
gen 32621
mp 32462 32465 32622
intro 32623
mp 32452 3321 32624
intro 32625
gen 32626
mp 32361 3321 32627
intro 32628
dne 32629
mp 32436 3321 32630
intro 32631
gen 32632
mp 32364 32421 32633
intro 32634
dne 32635
mp 32357 3321 32636
intro 32637
gen 32638
mp 32307 32346 32639
intro 32640
dne 32641
intro 32642
intro 32643
gen 32644
mp 32321 32342 32645
mp 32310 32313 32646
intro 32647
intro 32648
gen 32649
gen 32650
mp 1076 32303 32651
intro 32652
* 20 14011
+ 32654 8
* 130 32655
s 32656
= 32657 0
* 20 20
* 8 32659
* 0 32660
+ 4199 3962
+ 32661 32662
+ 54 32663
s 312
* 32665 14011
= 0 32666
= 32666 0
+ 54 3962
+ 54 4199
* 32669 32670
+ 54 2388
* 32672 14046
= 32673 0
+ 32661 3962
+ 32670 32675
* 8 31448
+ 32677 2388
+ 14046 32678
= 32679 0
+ 4199 32675
+ 54 32681
+ 14045 32678
+ 54 32683
= 32684 252
+ 32677 0
+ 14045 32686
+ 14045 0
+ 32677 32688
= 32687 32689
+ 2383 11
+ 8 14050
= 32691 32692
all 32693
spec 37 4199 3321
spec 32694 32661 32695
spec 32690 3962 32696
refl 32682
law 32698
subst 32685 32681 32663 32697 32699
+ 14046 0
+ 54 32688
= 32701 32702
spec 3977 4199 3978
spec 32703 32675 32704
subst 32680 32682 32664 32700 32705
* 54 32670
* 3962 32670
+ 32707 32708
* 54 14046
* 2388 14046
+ 32710 32711
= 32712 0
+ 32670 32708
+ 14046 32711
= 32715 32701
= 32711 0
+ 3962 32661
spec 4135 32661 4136
* 3962 4199
+ 31729 32720
* 2388 54
* 2388 14045
+ 32722 32723
= 32724 0
+ 3962 32720
+ 2388 32723
= 32727 3996
= 32723 0
* 0 32659
* 8 32730
* 8 31447
* 20 32732
= 32733 0
* 67 32659
spec 31738 32659 31739
* 62 32659
* 72 31447
* 0 31447
= 32738 32739
refl 32737
law 32741
subst 32740 62 67 7090 32742
= 0 32738
spec 20811 0 20812
spec 87 32659 32745
subst 32744 32737 32731 32746 32742
subst 32734 32737 32735 32743 32747
subst 32734 32735 32661 32736 32748
* 20 4199
* 8 32750
* 130 14045
* 20 32752
= 32753 73
= 32752 0
* 4199 20
spec 20734 20 20735
* 73 20
* 166 130
= 32759 1663
refl 32758
law 32761
subst 32760 73 4199 19534 32762
= 0 32759
spec 20746 20 20749
subst 32764 32758 32750 32765 32762
subst 32755 32758 32756 32763 32766
subst 32755 32756 32730 32757 32767
refl 32751
law 32769
subst 32754 32750 32730 32768 32770
spec 20810 4199 20813
subst 32729 32751 32731 32771 32772
subst 32729 32731 32661 32749 32773
refl 32726
law 32775
subst 32728 32720 32661 32774 32776
+ 0 32723
= 32724 32778
spec 56 3962 3321
refl 32721
law 32781
subst 32779 31729 3962 32780 32782
subst 32725 32726 32718 32777 32783
* 2388 252
+ 32722 20808
= 32785 32786
* 4105 11
+ 24507 24530
= 32788 32789
all 32790
spec 77 3962 3321
spec 32791 54 32792
spec 32787 4199 32793
subst 32717 32721 32718 32784 32794
subst 32717 32718 32675 32719 32795
refl 32714
law 32797
subst 32716 32708 32675 32796 32798
+ 0 32711
= 32712 32800
= 32710 0
* 54 4199
+ 6655 32803
* 54 14045
+ 6655 32805
= 32806 0
+ 54 32803
+ 54 32805
= 32809 252
spec 59 4199 3321
refl 32808
law 32812
subst 32810 32803 4199 32811 32813
+ 0 32805
= 32806 32815
refl 32804
law 32817
subst 32816 6655 54 6660 32818
subst 32807 32808 32670 32814 32819
spec 8136 4199 8142
subst 32802 32804 32670 32820 32821
refl 32709
law 32823
subst 32801 32707 32670 32822 32824
subst 32713 32714 32676 32799 32825
* 32672 0
+ 58 20808
= 32827 32828
spec 4014 3962 4015
spec 32829 32670 32830
subst 32674 32709 32676 32826 32831
subst 32674 32676 32664 32706 32832
* 32669 1039
* 32672 14011
= 32835 32827
= 14011 0
+ 4199 54
+ 0 14045
= 32688 32839
spec 18 4199 3321
spec 32840 54 32841
s 4199
= 0 14049
= 14049 0
+ 4199 1
s 32846
= 14067 211
add0 4199
law 32849
refl 32847
law 32851
subst 32848 32846 4199 32850 32852
addS 4199 1
law 32854
subst 32845 32847 32843 32853 32855
refl 32838
law 32857
subst 32844 32838 32843 32856 32858
= 14011 211
refl 1039
law 32861
subst 32860 73 4199 19534 32862
subst 32837 32843 32838 32859 32863
subst 32837 32838 32670 32842 32864
refl 32834
law 32866
subst 32836 1039 32670 32865 32867
* 0 14011
= 32666 32869
= 32665 0
+ 3962 54
spec 4135 54 4136
s 3962
+ 2388 54
= 0 32875
= 32875 0
+ 3962 1
s 32878
+ 2388 1
s 32880
= 32881 211
add0 3962
law 32883
refl 32879
law 32885
subst 32882 32878 3962 32884 32886
addS 3962 1
law 32888
subst 32877 32879 32874 32887 32889
refl 32872
law 32891
subst 32876 32872 32874 32890 32892
= 32665 211
refl 1044
law 32895
subst 32894 72 3962 4024 32896
subst 32871 32874 32872 32893 32897
subst 32871 32872 32669 32873 32898
refl 1045
law 32900
subst 32870 1044 32669 32899 32901
subst 32668 32834 32671 32868 32902
subst 32668 32671 32664 32833 32903
subst 32667 1045 32664 32904 32901
+ 32663 54
+ 14045 2388
+ 32677 32907
+ 32908 54
= 32909 0
+ 54 32662
+ 32661 32911
+ 32677 252
+ 54 32686
= 32913 32914
* 20 31468
+ 32916 11
+ 32916 0
+ 8 32918
= 32917 32919
all 32920
spec 37 32661 3321
spec 32921 54 32922
spec 32915 32662 32923
+ 32662 54
+ 32661 32925
+ 32907 54
+ 32677 32927
= 32928 32686
= 32927 0
+ 4199 32669
+ 14045 252
= 32932 32702
spec 32694 54 32695
spec 32933 3962 32934
+ 4199 32872
+ 14045 32875
= 32937 32688
refl 32936
law 32939
subst 32938 32872 32669 32873 32940
+ 32907 0
+ 14045 3996
= 32942 32943
+ 2383 8
+ 32945 0
= 32946 32691
all 32947
spec 26 4199 3321
spec 32948 3962 32949
spec 32944 54 32950
subst 32930 32936 32931 32941 32951
subst 32930 32931 32911 32935 32952
refl 32926
law 32954
subst 32929 32925 32911 32953 32955
+ 32908 0
+ 32677 32942
= 32957 32958
+ 32916 8
+ 32960 0
= 32961 32917
all 32962
spec 26 32661 3321
spec 32963 32662 32964
spec 32959 54 32965
subst 32910 32926 32912 32956 32966
subst 32910 32912 32664 32924 32967
s 32663
= 0 32909
+ 32663 1
s 32971
+ 32908 1
s 32973
= 32974 211
add0 32663
law 32976
refl 32972
law 32978
subst 32975 32971 32663 32977 32979
addS 32663 1
law 32981
subst 32910 32972 32969 32980 32982
refl 32906
law 32984
subst 32970 32906 32969 32983 32985
= 32657 211
= 32656 0
* 0 3962
+ 32989 8
+ 0 32990
* 20 32991
* 8 2388
+ 32993 20
+ 8 32994
* 130 32995
= 32996 0
* 20 32990
+ 73 32998
* 130 32994
+ 166 33000
= 33001 0
+ 4199 32998
+ 14045 33000
= 33004 32688
= 33000 0
* 20 32989
+ 33007 72
* 130 32993
+ 33009 312
= 33010 0
+ 32661 72
+ 32677 312
= 33013 32686
refl 33012
law 33015
subst 33014 72 3962 4024 33016
= 33010 4181
= 33009 0
* 20 3962
* 0 33020
* 8 32098
= 33022 62
= 32098 0
* 3962 20
spec 20810 20 20813
* 72 20
= 32104 1663
refl 33027
law 33029
subst 33028 72 3962 4024 33030
= 0 32104
spec 20823 20 20824
subst 33032 33027 33020 33033 33030
subst 33024 33027 33025 33031 33034
subst 33024 33025 32660 33026 33035
refl 33021
law 33037
subst 33023 33020 32660 33036 33038
* 4199 3962
spec 20734 3962 20735
* 73 3962
* 166 2388
= 33043 24479
refl 33042
law 33045
subst 33044 73 4199 19534 33046
= 0 33043
spec 20746 3962 20749
subst 33048 33042 33007 33049 33046
subst 33019 33042 33040 33047 33050
subst 33019 33040 33021 33041 33051
subst 33019 33021 32661 33039 33052
refl 33008
law 33054
subst 33018 33007 32661 33053 33055
subst 33011 33012 32675 33017 33056
+ 32993 0
* 130 33058
+ 33009 346
= 33059 33060
spec 4334 32989 4335
spec 33061 8 33062
subst 33006 33008 32675 33057 33063
refl 33003
law 33065
subst 33005 32998 32675 33064 33066
+ 0 33000
= 33001 33068
refl 32999
law 33070
subst 33069 73 4199 19534 33071
subst 33002 33003 32681 33067 33072
spec 4334 0 4335
spec 15054 32990 33074
subst 32997 32999 32681 33073 33075
subst 32997 32681 32663 32697 33076
= 32656 346
= 32655 0
+ 32990 0
+ 32994 8
= 33081 0
+ 32989 16
+ 32993 11
+ 8 33058
= 33084 33085
* 20 4105
+ 33087 11
+ 33087 0
+ 8 33089
= 33088 33090
all 33091
spec 37 32989 3321
spec 33092 0 33093
spec 33086 8 33094
+ 32989 11
+ 32993 21
= 33097 33058
refl 33096
law 33099
subst 33098 11 16 4917 33100
+ 32994 0
+ 32993 28
= 33102 33103
+ 33087 8
+ 33105 0
= 33106 33088
all 33107
spec 26 32989 3321
spec 33108 8 33109
spec 33104 0 33110
subst 33082 33096 33083 33101 33111
subst 33082 33083 32991 33095 33112
= 32655 16
= 32654 0
* 8 32670
* 20 14046
= 33117 0
+ 8 32989
spec 4057 32989 4058
* 8 4199
+ 6330 33121
* 20 14045
+ 4311 33123
= 33124 0
+ 8 33121
+ 20 33123
= 33127 28
= 33123 0
* 67 20
spec 31738 20 31739
* 62 20
* 72 130
= 33133 1663
refl 33132
law 33135
subst 33134 62 67 7090 33136
= 0 33133
spec 87 20 32745
subst 33138 33132 33121 33139 33136
subst 33129 33132 33130 33137 33140
subst 33129 33130 32989 33131 33141
refl 33126
law 33143
subst 33128 33121 32989 33142 33144
+ 0 33123
= 33124 33146
refl 33122
law 33148
subst 33147 6330 8 13413 33149
subst 33125 33126 33119 33145 33150
spec 15051 4199 15057
subst 33118 33122 33119 33151 33152
subst 33118 33119 32990 33120 33153
= 32654 73
refl 1040
law 33156
subst 33155 1039 32670 32865 33157
subst 33115 33116 32990 33154 33158
refl 1041
law 33160
subst 33114 1040 32990 33159 33161
subst 33079 33080 32991 33113 33162
refl 1042
law 33164
subst 33078 1041 32991 33163 33165
subst 32988 32992 32663 33077 33166
refl 1043
law 33168
subst 32987 1042 32663 33167 33169
subst 32658 32969 32906 32986 33170
subst 32658 32906 32664 32968 33171
subst 32658 32664 1045 32905 33172
gen 33173
gen 33174
gen 33175
mp 1049 32653 33176
intro 33177
* 11247 8
* 28847 0
s 33180
= 33179 33181
imp 33182 92
all 33183
imp 33184 92
imp 33185 92
all 33186
imp 33187 92
= 61 504
imp 33189 92
all 33190
spec 29466 211 3321
spec 262 0 3321
mp 262 33192 33193
= 131 145
imp 33195 92
all 33196
imp 33197 92
spec 19988 130 19989
+ 211 8
= 33200 20
spec 284 8 3321
+ 9 20
= 33203 0
= 0 3947
subst 33205 10 4900 4927 4925
+ 252 8
spec 3977 0 3978
spec 3976 8 33208
= 33203 45
refl 33200
law 33211
subst 33210 211 252 17779 33212
subst 33204 33207 4900 33209 33213
subst 33204 4900 10 33206 33214
subst 33204 10 20 3321 33215
mp 33201 33202 33216
intro 33217
mp 286 33199 33218
mp 33198 33219 3321
mp 311 33194 33220
* 18432 8
s 32576
= 33222 33223
imp 33224 92
all 33225
imp 33226 92
imp 33227 92
all 33228
imp 33229 92
* 11247 0
* 11246 11246
* 11246 33232
s 33233
= 33231 33234
imp 33235 92
all 33236
= 252 11246
imp 33238 92
all 33239
imp 33240 92
spec 989 1017 3321
= 252 510
imp 33243 92
all 33244
imp 33245 92
imp 256 33246
imp 30458 33247
spec 915 186 3321
spec 33248 504 33249
mp 5554 33250 5556
mp 9896 33251 3321
mp 33241 33242 33252
* 18714 8
s 32561
= 33254 33255
imp 33256 92
all 33257
imp 33258 92
imp 33259 92
all 33260
imp 33261 92
* 502 18431
* 13974 33263
+ 33264 8
* 18432 33265
= 33266 33223
imp 33267 92
all 33268
imp 33269 92
* 264 11246
* 3150 33271
+ 33272 0
spec 33260 33273 3321
* 11247 33273
* 28847 33272
s 33276
= 33275 33277
spec 33268 33272 3321
= 33266 0
* 11247 33272
+ 33281 33231
* 18432 33264
+ 33283 33222
= 33284 0
+ 33281 33234
* 18431 18431
* 18431 33287
s 33288
+ 33283 33289
= 33290 0
* 1137 33272
s 33292
+ 33281 33293
* 5755 33264
s 33295
+ 33283 33296
= 33297 0
+ 11247 1137
* 33299 33272
s 33300
+ 18432 5755
* 33302 33264
s 33303
* 0 33264
s 33305
= 33304 33306
= 0 28876
= 28876 0
+ 264 186
* 33310 761
s 33311
+ 502 264
* 33313 1143
s 33314
= 33315 0
+ 11246 1137
s 33317
= 0 33302
+ 18432 0
+ 18431 0
s 33321
= 33320 33322
spec 14 11246 3321
spec 33323 1137 33324
refl 33299
law 33326
subst 33319 33299 33318 33325 33327
= 33315 211
* 33313 0
+ 513 269
= 33330 33331
+ 505 8
* 33333 0
+ 5738 62
= 33334 33335
all 33336
spec 83 264 3321
spec 33337 186 33338
spec 33332 761 33339
refl 33312
law 33341
subst 33329 33311 33317 33340 33342
subst 33316 33318 33299 33328 33343
s 8538
= 28876 33345
+ 264 20
s 33347
= 0 33313
addS 264 20
law 33350
refl 33310
law 33352
subst 33349 33310 33348 33351 33353
= 505 211
+ 502 130
= 0 33356
refl 33347
law 33358
subst 33357 33347 145 3321 33359
subst 33355 145 33347 33360 8088
subst 31035 33348 33310 33354 33361
refl 28847
law 33363
subst 33346 502 33310 33362 33364
subst 33309 33312 33299 33344 33365
subst 33308 28847 33299 33366 33364
refl 33301
law 33368
subst 33307 33299 28847 33367 33369
+ 33281 33292
s 33371
+ 33283 33295
s 33373
= 33374 211
= 0 33303
* 33302 0
* 18432 0
* 5755 0
+ 33378 33379
= 33377 33380
+ 18714 8
* 33382 0
* 18714 0
+ 33384 62
= 33383 33385
all 33386
spec 83 11247 3321
spec 33387 1137 33388
spec 33381 33272 33389
refl 33300
law 33391
subst 33376 33300 33371 33390 33392
refl 33372
law 33394
subst 33375 33371 33300 33393 33395
addS 33281 33292
law 33397
subst 33298 33372 33301 33396 33398
subst 33298 33301 33277 33370 33399
+ 33283 211
= 33290 33401
= 0 33295
= 33295 0
* 186 3150
* 761 33271
* 33405 33406
* 1143 33263
* 0 33408
= 33409 33288
* 264 13974
= 0 33411
= 33411 0
* 264 7082
* 264 20
* 502 33415
= 33416 513
refl 33414
law 33418
subst 33417 7082 761 3321 33419
+ 32993 14045
+ 3962 33421
+ 8 33422
= 0 33416
= 33416 0
* 4871 4090
* 13710 4093
= 33427 0
+ 4090 33421
+ 4093 0
= 33430 4103
spec 14988 3962 14989
spec 33431 33421 33432
* 54 4090
* 130 4090
+ 33434 33435
* 54 4093
* 145 4093
+ 33437 33438
= 33439 0
+ 4090 33435
+ 4093 33438
= 33442 33430
= 33438 0
+ 14045 32993
spec 14052 32993 14053
* 130 3962
+ 166 33447
* 145 2388
+ 164 33449
= 33450 0
+ 14045 33447
+ 2383 33449
= 33453 14050
= 33449 0
* 8 312
* 20 530
= 33457 73
refl 33456
law 33459
subst 33458 312 2388 6970 33460
* 14045 20
spec 24593 20 24594
* 166 20
* 164 130
= 33465 1663
refl 33464
law 33467
subst 33466 166 14045 14056 33468
= 0 33465
spec 24602 20 24603
subst 33470 33464 33447 33471 33468
subst 33455 33464 33462 33469 33472
subst 33455 33462 33456 33463 33473
subst 33455 33456 32993 33461 33474
refl 33452
law 33476
subst 33454 33447 32993 33475 33477
+ 0 33449
= 33450 33479
refl 33448
law 33481
subst 33480 166 14045 14056 33482
subst 33451 33452 33445 33478 33483
* 145 28
+ 164 477
= 33485 33486
* 504 11
+ 595 598
= 33488 33489
all 33490
spec 77 130 3321
spec 33491 8 33492
spec 33487 3962 33493
subst 33444 33448 33445 33484 33494
subst 33444 33445 33421 33446 33495
refl 33441
law 33497
subst 33443 33435 33421 33496 33498
+ 0 33438
= 33439 33500
= 33437 0
+ 1353 3989
+ 4205 3991
= 33504 0
+ 8 3989
+ 20 3991
= 33507 28
refl 33506
law 33509
subst 33508 3989 3962 3998 33510
= 33504 4002
refl 33503
law 33513
subst 33512 1353 8 14205 33514
subst 33505 33506 4090 33511 33515
spec 15014 3962 15015
subst 33502 33503 4090 33516 33517
refl 33436
law 33519
subst 33501 33434 4090 33518 33520
subst 33440 33441 33429 33499 33521
spec 14212 4090 14213
subst 33428 33436 33429 33522 33523
subst 33428 33429 33423 33433 33524
* 4871 7082
* 13710 33415
= 33527 14210
= 33415 0
* 4871 20
= 33530 0
+ 4205 312
= 33532 0
+ 20 312
= 33534 28
refl 7085
law 33536
subst 33535 72 3962 4024 33537
= 33532 4181
refl 7097
law 33540
subst 33539 1353 8 14205 33541
subst 33533 7085 4090 33538 33542
= 32258 32261
spec 4014 20 4015
spec 33544 8 33545
subst 33531 7097 4090 33543 33546
= 33415 4199
refl 7082
law 33549
subst 33548 186 3970 4857 33550
subst 33529 7095 4090 33547 33551
refl 33526
law 33553
subst 33528 7082 4090 33552 33554
* 0 33415
= 33416 33556
subst 33557 264 4871 14237 33419
subst 33425 33526 33426 33555 33558
subst 33425 33426 33423 33525 33559
subst 33424 33414 33423 33560 33419
* 3970 14188
+ 20 2383
* 4871 33563
= 33564 0
+ 3962 32993
+ 14188 33566
+ 2388 33087
+ 33563 33568
= 33569 0
+ 14045 33566
+ 8 33571
+ 2383 33568
+ 20 33573
= 33574 28
= 33573 0
+ 3962 33445
+ 2383 33087
+ 2388 33578
= 33579 3996
refl 33577
law 33581
subst 33580 33445 33421 33446 33582
+ 2383 3996
+ 2388 14050
= 33584 33585
+ 1411 11
+ 1411 0
+ 8 33588
= 33587 33589
all 33590
spec 37 14045 3321
spec 33591 3962 33592
spec 33586 32993 33593
subst 33576 33577 33422 33583 33594
refl 33572
law 33596
subst 33575 33571 33422 33595 33597
+ 33563 0
+ 20 14050
= 33599 33600
spec 14988 14045 14989
spec 33601 33566 33602
subst 33570 33572 33423 33598 33603
* 54 14188
* 20 14188
+ 33605 33606
* 54 33563
* 130 33563
+ 33608 33609
= 33610 0
+ 14188 33606
+ 33563 33609
= 33613 33599
= 33609 0
+ 72 33123
* 130 2383
+ 312 33617
= 33618 0
+ 3962 33123
+ 2388 33617
= 33621 3996
= 33617 0
* 3962 130
spec 20810 130 20813
* 312 145
= 33626 6967
refl 33133
law 33628
subst 33627 72 3962 4024 33629
= 0 33626
spec 20823 130 20824
subst 33631 33133 33123 33632 33629
subst 33623 33133 33624 33630 33633
subst 33623 33624 32993 33625 33634
refl 33620
law 33636
subst 33622 33123 32993 33635 33637
+ 0 33617
= 33618 33639
refl 33616
law 33641
subst 33640 72 3962 4024 33642
subst 33619 33620 33566 33638 33643
* 130 28
+ 312 346
= 33645 33646
spec 4334 8 4335
spec 33647 14045 33648
subst 33615 33616 33566 33644 33649
refl 33612
law 33651
subst 33614 33606 33566 33650 33652
+ 0 33609
= 33610 33654
= 33608 0
+ 1353 32805
* 54 2383
+ 4205 33658
= 33659 0
+ 8 32805
+ 20 33658
= 33662 28
spec 59 14045 3321
refl 33661
law 33665
subst 33663 32805 14045 33664 33666
+ 0 33658
= 33659 33668
refl 33657
law 33670
subst 33669 1353 8 14205 33671
subst 33660 33661 14188 33667 33672
spec 15014 14045 15015
subst 33656 33657 14188 33673 33674
refl 33607
law 33676
subst 33655 33605 14188 33675 33677
subst 33611 33612 33567 33653 33678
spec 33544 14188 33545
subst 33565 33607 33567 33679 33680
subst 33565 33567 33423 33604 33681
* 3970 3150
* 4871 13974
= 33684 32258
refl 33683
law 33686
subst 33685 3150 14188 14241 33687
* 0 13974
= 33411 33689
refl 33405
law 33691
subst 33690 186 3970 4857 33692
subst 33413 33683 33562 33688 33693
subst 33413 33562 33423 33682 33694
subst 33413 33423 33414 33561 33695
subst 33413 33414 11246 33420 33696
subst 33412 33405 11246 33697 33692
* 18431 0
= 33699 33288
= 0 33408
= 33408 0
* 761 264
* 33703 11246
* 1143 502
* 33705 18431
* 0 18431
= 33706 33707
spec 8539 264 8540
refl 33704
law 33710
subst 33708 33703 11246 33709 33711
= 0 33706
* 33705 0
* 1143 513
= 33714 33715
spec 20705 264 20706
spec 33716 11246 33717
subst 33713 33704 33406 33718 33711
subst 33702 33704 33232 33712 33719
refl 33406
law 33721
subst 33701 33406 33232 33720 33722
refl 33233
law 33724
subst 33700 33232 33406 33723 33725
subst 33410 11246 33405 33698 33726
* 13974 0
* 5755 33728
* 33411 7748
= 33729 33730
* 28831 62
* 510 8669
= 33732 33733
all 33734
* 5287 62
* 1505 73
= 33736 33737
all 33738
all 33739
spec 996 186 3321
spec 33740 761 33741
spec 33735 3150 33742
spec 33731 33271 33743
subst 33404 33407 33233 33727 33744
refl 33292
law 33746
subst 33403 33292 33233 33745 33747
refl 33286
law 33749
subst 33402 33233 33292 33748 33750
subst 33291 33294 33277 33400 33751
+ 33283 0
= 33284 33753
refl 33282
law 33755
subst 33754 33231 33234 3321 33756
subst 33285 33286 33277 33752 33757
+ 33264 0
* 18432 33759
+ 33283 33378
= 33760 33761
* 18714 11
+ 33254 33384
= 33763 33764
all 33765
spec 77 11247 3321
spec 33766 33272 33767
spec 33762 0 33768
subst 33280 33282 33277 33758 33769
mp 33278 33279 33770
intro 33771
mp 33270 33274 33772
intro 33773
mp 33262 3321 33774
intro 33775
gen 33776
mp 33237 33253 33777
intro 33778
dne 33779
mp 33230 3321 33780
intro 33781
gen 33782
mp 33191 33221 33783
intro 33784
dne 33785
mp 33188 3321 33786
intro 33787
gen 33788
mp 368 3321 33789
intro 33790
dne 33791
intro 33792
intro 33793
intro 33794
intro 33795
gen 33796
gen 33797
gen 33798
gen 33799
mp 1038 33178 33800
intro 33801
* 530 72
= 33803 0
* 130 86
* 130 72
* 145 33806
= 33807 0
* 130 31737
* 164 166
= 0 33810
spec 24602 73 24603
refl 992
law 33813
subst 33811 992 33809 33812 33814
= 33807 477
= 33806 0
* 20 166
= 0 33818
= 33818 0
= 33818 73
refl 31737
law 33822
subst 33821 73 4199 19534 33823
subst 33820 33121 32989 33142 33824
subst 33819 31737 32989 33825 33823
* 20 67
= 33447 0
= 33456 62
refl 27849
law 33830
subst 33829 72 3962 4024 33831
* 4199 8
spec 20734 8 20735
* 73 8
= 33464 4199
refl 33835
law 33837
subst 33836 73 4199 19534 33838
= 0 33464
spec 20746 8 20749
subst 33840 33835 33827 33841 33838
subst 33828 33835 33833 33839 33842
subst 33828 33833 27849 33834 33843
subst 33828 27849 32989 33832 33844
= 33806 346
refl 86
law 33847
subst 33846 62 67 7090 33848
subst 33817 33827 32989 33845 33849
subst 33817 32989 31737 33826 33850
refl 33805
law 33852
subst 33816 86 31737 33851 33853
subst 33808 33809 992 33815 33854
spec 32112 62 32113
subst 33804 33805 992 33855 33856
gen 33857
gen 33858
gen 33859
gen 33860
mp 997 33802 33861
intro 33862
spec 257 0 3321
mp 256 33864 3321
* 20 32659
s 33866
= 25176 33867
imp 33868 92
all 33869
imp 33870 92
s 62
* 9 33872
= 33873 984
spec 33869 33872 3321
s 67
* 211 33876
* 0 0
* 0 33878
s 33879
= 33877 33880
subst 364 8 211 3321 13604
* 9 8
s 33883
* 25988 33884
= 33885 0
+ 33878 33879
+ 33878 33887
+ 33878 33888
+ 0 33889
+ 0 33890
+ 0 33891
+ 54 33892
+ 54 33893
* 211 211
* 211 33895
s 33896
* 9 9
* 9 33898
s 33899
= 0 33900
= 33900 0
+ 33893 54
+ 982 983
+ 982 33904
+ 982 33905
+ 8 33906
+ 8 33907
+ 8 33908
+ 54 33909
+ 33910 54
= 33911 0
+ 33892 54
+ 54 33913
+ 33909 54
+ 54 33915
= 33916 252
= 33915 0
+ 54 33891
+ 0 33919
spec 4903 33891 4905
+ 33891 54
+ 0 33922
+ 33908 54
+ 8 33924
= 33925 11
= 33924 0
+ 54 33890
+ 0 33928
spec 4903 33890 4905
+ 33890 54
+ 0 33931
+ 33907 54
+ 8 33933
= 33934 11
= 33933 0
+ 54 33889
+ 0 33937
spec 4903 33889 4905
+ 33889 54
+ 0 33940
+ 33906 54
+ 8 33942
= 33943 11
= 33942 0
+ 54 33888
+ 33878 33946
+ 982 252
+ 982 0
+ 54 33949
= 33948 33950
+ 32659 11
+ 32659 0
+ 8 33953
= 33952 33954
all 33955
spec 37 33878 3321
spec 33956 54 33957
spec 33951 33888 33958
+ 33888 54
+ 33878 33960
+ 33905 54
+ 982 33962
= 33963 33949
= 33962 0
+ 54 33887
+ 33878 33966
spec 33951 33887 33958
+ 33887 54
+ 33878 33969
+ 33904 54
+ 982 33971
= 33972 33949
= 33971 0
+ 54 33879
+ 33878 33975
spec 33951 33879 33958
+ 33879 54
+ 33878 33978
+ 983 54
+ 982 33980
= 33981 33949
+ 983 0
+ 0 983
= 33983 33984
spec 18 33879 3321
spec 33985 54 33986
refl 33979
law 33988
subst 33982 33978 33975 33987 33989
+ 33904 0
+ 982 33983
= 33991 33992
+ 32659 8
+ 33994 0
= 33995 33952
all 33996
spec 26 33878 3321
spec 33997 33879 33998
spec 33993 54 33999
subst 33974 33979 33976 33990 34000
subst 33974 33976 33966 33977 34001
refl 33970
law 34003
subst 33973 33969 33966 34002 34004
+ 33905 0
+ 982 33991
= 34006 34007
spec 33997 33887 33998
spec 34008 54 34009
subst 33965 33970 33967 34005 34010
subst 33965 33967 33946 33968 34011
refl 33961
law 34013
subst 33964 33960 33946 34012 34014
+ 33906 0
+ 982 34006
= 34016 34017
spec 33997 33888 33998
spec 34018 54 34019
subst 33945 33961 33947 34015 34020
subst 33945 33947 33937 33959 34021
refl 33941
law 34023
subst 33944 33940 33937 34022 34024
+ 33907 0
+ 8 34016
= 34026 34027
spec 25 33889 6194
spec 34028 54 34029
subst 33936 33941 33938 34025 34030
subst 33936 33938 33928 33939 34031
refl 33932
law 34033
subst 33935 33931 33928 34032 34034
+ 33908 0
+ 8 34026
= 34036 34037
spec 25 33890 6194
spec 34038 54 34039
subst 33927 33932 33929 34035 34040
subst 33927 33929 33919 33930 34041
refl 33923
law 34043
subst 33926 33922 33919 34042 34044
+ 33909 0
+ 8 34036
= 34046 34047
spec 25 33891 6194
spec 34048 54 34049
subst 33918 33923 33920 34045 34050
subst 33918 33920 33893 33921 34051
refl 33914
law 34053
subst 33917 33913 33893 34052 34054
+ 33910 0
+ 54 34046
= 34056 34057
spec 3977 33892 3978
spec 34058 54 34059
subst 33912 33914 33894 34055 34060
s 33893
= 0 33911
+ 33893 1
s 34064
+ 33910 1
s 34066
= 34067 211
add0 33893
law 34069
refl 34065
law 34071
subst 34068 34064 33893 34070 34072
addS 33893 1
law 34074
subst 33912 34065 34062 34073 34075
refl 33903
law 34077
subst 34063 33903 34062 34076 34078
= 33900 211
= 33899 0
+ 0 33878
+ 0 34082
+ 54 34083
* 252 34084
+ 8 982
+ 8 34086
+ 54 34087
* 3246 34088
= 34089 0
+ 0 33888
+ 34084 34091
+ 8 33905
+ 34088 34093
= 34094 0
+ 34083 34091
+ 54 34096
+ 34087 34093
+ 54 34098
= 34099 252
= 34098 0
+ 34082 34091
+ 0 34102
+ 34086 34093
+ 8 34104
= 34105 11
= 34104 0
+ 33878 34091
+ 0 34108
+ 982 34093
+ 8 34110
= 34111 11
+ 982 11
+ 8 33949
= 34113 34114
spec 33956 0 33957
spec 34115 33888 34116
refl 34109
law 34118
subst 34112 34108 33890 34117 34119
+ 34086 0
= 34121 34114
spec 25 33878 6194
spec 34122 34091 34123
subst 34107 34109 33891 34120 34124
refl 34103
law 34126
subst 34106 34102 33891 34125 34127
+ 34087 0
+ 8 34121
= 34129 34130
spec 25 34082 6194
spec 34131 34091 34132
subst 34101 34103 33892 34128 34133
refl 34097
law 34135
subst 34100 34096 33892 34134 34136
+ 34088 0
+ 54 34129
= 34138 34139
spec 3977 34083 3978
spec 34140 34091 34141
subst 34095 34097 33893 34137 34142
* 54 34084
* 0 34084
+ 34144 34145
* 54 34088
* 8 34088
+ 34147 34148
= 34149 0
+ 34084 34145
+ 34088 34148
= 34152 34138
= 34148 0
* 0 34083
+ 55 34155
* 8 34087
+ 6330 34157
= 34158 0
+ 0 34155
+ 8 34157
= 34161 11
= 34157 0
* 0 34082
+ 33878 34164
* 8 34086
+ 982 34166
= 34167 33949
* 8 11
+ 982 62
= 34169 34170
spec 76 0 6349
spec 34171 33878 34172
refl 34165
law 34174
subst 34168 34164 33887 34173 34175
spec 34171 34082 34172
subst 34163 34165 33888 34176 34177
refl 34160
law 34179
subst 34162 34155 33888 34178 34180
+ 0 34157
= 34158 34182
refl 34156
law 34184
subst 34183 55 0 6336 34185
subst 34159 34160 34091 34181 34186
spec 6348 34083 6350
subst 34154 34156 34091 34187 34188
refl 34151
law 34190
subst 34153 34145 34091 34189 34191
+ 0 34148
= 34149 34193
= 34147 0
* 54 34083
+ 6655 34196
* 54 34087
+ 6655 34198
= 34199 0
+ 54 34196
+ 54 34198
= 34202 252
= 34198 0
* 54 34082
+ 58 34205
* 54 34086
+ 1353 34207
= 34208 0
+ 0 34205
+ 8 34207
= 34211 11
= 34207 0
* 54 33878
+ 58 34214
* 54 982
+ 1353 34216
= 34217 0
+ 0 34214
+ 8 34216
= 34220 11
spec 59 33878 3321
refl 34219
law 34223
subst 34221 34214 33878 34222 34224
+ 0 34216
= 34217 34226
refl 34215
law 34228
subst 34227 58 0 6208 34229
subst 34218 34219 34082 34225 34230
spec 8139 33878 15215
subst 34213 34215 34082 34231 34232
refl 34210
law 34234
subst 34212 34205 34082 34233 34235
+ 0 34207
= 34208 34237
refl 34206
law 34239
subst 34238 58 0 6208 34240
subst 34209 34210 34083 34236 34241
spec 8139 34082 15215
subst 34204 34206 34083 34242 34243
refl 34201
law 34245
subst 34203 34196 34083 34244 34246
+ 0 34198
= 34199 34248
refl 34197
law 34250
subst 34249 6655 54 6660 34251
subst 34200 34201 34084 34247 34252
spec 8136 34083 8142
subst 34195 34197 34084 34253 34254
refl 34146
law 34256
subst 34194 34144 34084 34255 34257
subst 34150 34151 34092 34192 34258
spec 4014 0 4015
spec 4013 34084 34260
subst 34090 34146 34092 34259 34261
subst 34090 34092 33893 34143 34262
* 252 33895
* 3246 33898
= 34265 4011
= 33898 0
* 252 252
* 3246 3246
= 34269 0
+ 252 34082
spec 3976 34082 33208
* 0 252
+ 8134 34273
* 54 3246
* 8 3246
+ 34275 34276
= 34277 0
+ 252 34273
+ 3246 34276
= 34280 3974
= 34276 0
+ 55 33878
+ 6330 982
+ 0 982
= 34284 34285
refl 34283
law 34287
subst 34286 55 0 6336 34288
spec 6348 0 6350
subst 34282 34283 34082 34289 34290
refl 34279
law 34292
subst 34281 34273 34082 34291 34293
+ 0 34276
= 34277 34295
= 34275 0
+ 6655 1353
= 34298 0
+ 54 58
+ 54 1353
= 34301 252
refl 34300
law 34303
subst 34302 58 0 6208 34304
= 34298 6212
refl 8135
law 34307
subst 34306 6655 54 6660 34308
subst 34299 34300 252 34305 34309
spec 8136 0 8142
subst 34297 8135 252 34310 34311
refl 34274
law 34313
subst 34296 8134 252 34312 34314
subst 34278 34279 34271 34294 34315
spec 4013 252 34260
subst 34270 34274 34271 34316 34317
subst 34270 34271 34084 34272 34318
* 252 211
* 3246 9
= 34321 4011
refl 34320
law 34323
subst 34322 211 252 17779 34324
* 0 9
= 33898 34326
refl 33895
law 34328
subst 34327 211 252 17779 34329
subst 34267 34320 34268 34325 34330
subst 34267 34268 34084 34319 34331
refl 34264
law 34333
subst 34266 33895 34084 34332 34334
* 0 33898
= 33899 34336
refl 33896
law 34338
subst 34337 211 252 17779 34339
subst 34081 34264 34085 34335 34340
subst 34081 34085 33893 34263 34341
refl 33897
law 34343
subst 34080 33896 33893 34342 34344
subst 33902 34062 33903 34079 34345
subst 33902 33903 33894 34061 34346
subst 33901 33897 33894 34347 34344
+ 54 34082
* 8033 34349
+ 54 3246
+ 54 34086
* 34351 34352
= 34353 0
+ 0 34091
+ 54 34355
+ 34349 34356
+ 8 34093
+ 54 34358
+ 34352 34359
= 34360 0
+ 34082 34356
+ 54 34362
+ 34086 34359
+ 54 34364
= 34365 252
= 34364 0
+ 33878 34356
+ 0 34368
+ 982 34359
+ 8 34370
= 34371 11
= 34370 0
+ 33878 34355
+ 54 34374
+ 982 34358
+ 54 34376
= 34377 252
= 34376 0
spec 34115 34091 34116
subst 34379 34109 33891 34120 34380
refl 34375
law 34382
subst 34378 34374 33891 34381 34383
spec 33951 34355 33958
subst 34373 34375 33919 34384 34385
refl 34369
law 34387
subst 34372 34368 33919 34386 34388
spec 34122 34356 34123
subst 34367 34369 33920 34389 34390
subst 34367 33920 33893 33921 34391
refl 34363
law 34393
subst 34366 34362 33893 34392 34394
+ 34352 0
+ 54 34121
= 34396 34397
spec 3977 34082 3978
spec 34398 34356 34399
subst 34361 34363 33894 34395 34400
* 54 34349
* 252 34349
+ 34402 34403
* 54 34352
* 3246 34352
+ 34405 34406
= 34407 0
+ 34349 34403
+ 34352 34406
= 34410 34396
= 34406 0
+ 0 33887
+ 34349 34413
+ 8 33904
+ 34352 34415
= 34416 0
+ 34082 34413
+ 54 34418
+ 34086 34415
+ 54 34420
= 34421 252
= 34420 0
+ 33878 34413
+ 0 34424
+ 982 34415
+ 8 34426
= 34427 11
spec 34115 33887 34116
refl 34425
law 34430
subst 34428 34424 34091 34429 34431
spec 34122 34413 34123
subst 34423 34425 34355 34432 34433
refl 34419
law 34435
subst 34422 34418 34355 34434 34436
spec 34398 34413 34399
subst 34417 34419 34356 34437 34438
* 0 34349
+ 34402 34440
* 8 34352
+ 34405 34442
= 34443 0
+ 34349 34440
+ 34352 34442
= 34446 34396
= 34442 0
+ 55 34164
+ 6330 34166
= 34450 0
+ 0 34164
+ 8 34166
= 34453 11
refl 34452
law 34455
subst 34454 34164 33887 34173 34456
+ 0 34166
= 34450 34458
refl 34449
law 34460
subst 34459 55 0 6336 34461
subst 34451 34452 34413 34457 34462
spec 6348 34082 6350
subst 34448 34449 34413 34463 34464
refl 34445
law 34466
subst 34447 34440 34413 34465 34467
+ 0 34442
= 34443 34469
= 34405 0
+ 6655 34205
+ 6655 34207
= 34473 0
+ 54 34205
+ 54 34207
= 34476 252
refl 34475
law 34478
subst 34477 34205 34082 34233 34479
= 34473 34237
refl 34472
law 34482
subst 34481 6655 54 6660 34483
subst 34474 34475 34349 34480 34484
spec 8136 34082 8142
subst 34471 34472 34349 34485 34486
refl 34441
law 34488
subst 34470 34402 34349 34487 34489
subst 34444 34445 34414 34468 34490
spec 4013 34349 34260
subst 34412 34441 34414 34491 34492
subst 34412 34414 34356 34439 34493
refl 34409
law 34495
subst 34411 34403 34356 34494 34496
+ 0 34406
= 34407 34498
refl 34404
law 34500
subst 34499 34402 34349 34487 34501
subst 34408 34409 34357 34497 34502
* 34351 0
+ 58 4011
= 34504 34505
spec 4014 252 4015
spec 34506 34349 34507
subst 34354 34404 34357 34503 34508
subst 34354 34357 33894 34401 34509
* 211 0
s 34511
* 8033 34512
* 34351 33884
= 34514 34504
= 33884 0
+ 34082 54
+ 34086 54
= 34518 0
+ 54 33878
+ 0 34520
spec 4903 33878 4905
+ 33878 54
+ 0 34523
+ 982 54
+ 8 34525
= 34526 11
= 33949 34285
spec 18 33878 3321
spec 34528 54 34529
refl 34524
law 34531
subst 34527 34523 34520 34530 34532
spec 34122 54 34123
subst 34519 34524 34521 34533 34534
subst 34519 34521 34349 34522 34535
s 34082
= 0 34518
+ 34082 1
s 34539
+ 34086 1
s 34541
= 34542 211
add0 34082
law 34544
refl 34540
law 34546
subst 34543 34539 34082 34545 34547
addS 34082 1
law 34549
subst 34519 34540 34537 34548 34550
refl 34517
law 34552
subst 34538 34517 34537 34551 34553
= 33884 211
= 33883 0
* 252 0
* 3246 8
= 34558 0
+ 58 33878
+ 1353 982
= 34561 34285
refl 34560
law 34563
subst 34562 58 0 6208 34564
spec 4013 0 34260
subst 34559 34560 34082 34565 34566
= 33883 67
refl 34511
law 34569
subst 34568 211 252 17779 34570
subst 34556 34557 34082 34567 34571
refl 34512
law 34573
subst 34555 34511 34082 34572 34574
subst 34516 34537 34517 34554 34575
subst 34516 34517 34349 34536 34576
refl 34513
law 34578
subst 34515 34512 34349 34577 34579
* 0 33884
= 33885 34581
s 211
= 25988 0
+ 252 54
+ 3246 54
= 34586 0
+ 54 6182
+ 54 4056
= 34589 252
refl 34588
law 34591
subst 34590 6182 252 6187 34592
spec 3976 54 33208
subst 34587 34588 8033 34593 34594
s 252
= 0 34586
+ 252 1
s 34598
+ 3246 1
s 34600
= 34601 211
add0 252
law 34603
refl 34599
law 34605
subst 34602 34598 252 34604 34606
addS 252 1
law 34608
subst 34587 34599 34596 34607 34609
refl 34585
law 34611
subst 34597 34585 34596 34610 34612
= 25988 211
refl 34583
law 34615
subst 34614 211 252 17779 34616
subst 34584 34596 34585 34613 34617
subst 34584 34585 8033 34595 34618
* 34583 34512
refl 34620
law 34621
subst 34582 34583 8033 34619 34622
subst 33886 34513 34350 34580 34623
subst 33886 34350 33894 34510 34624
subst 33886 33894 33897 34348 34625
subst 33881 211 8 33882 34626
mp 33874 33875 34627
intro 34628
mp 33871 3321 34629
intro 34630
gen 34631
mp 214 33865 34632
intro 34633
dne 34634
intro 34635
gen 34636
mp 990 33863 34637
intro 34638
imp 961 92
all 34640
= 29930 20
imp 34642 92
all 34643
imp 34644 92
imp 34645 92
imp 1215 34646
imp 34647 92
imp 34648 92
all 34649
imp 34650 92
* 211 8
spec 281 34652 3321
spec 34651 20 34653
imp 5512 92
spec 5511 0 3321
imp 29937 1223
* 1018 0
+ 34658 8
= 34659 761
imp 34660 92
all 34661
imp 34662 92
imp 34663 92
imp 5516 34664
imp 34665 92
imp 34666 5525
all 34667
= 954 1143
imp 34669 92
all 34670
imp 34671 92
imp 34672 92
imp 952 34673
imp 34674 92
imp 34675 5535
all 34676
all 34677
spec 974 130 3321
spec 34678 20 34679
spec 34668 8 34680
spec 34657 0 34681
mp 961 34682 3321
mp 970 34656 34683
intro 34684
mp 34655 3321 34685
intro 34686
gen 34687
mp 34641 34654 34688
intro 34689
dne 34690
gen 34691
gen 34692
gen 34693
mp 981 34639 34694
intro 34695
mp 960 3321 30049
intro 34697
dne 34698
mp 952 3321 34699
mp 958 3321 3321
intro 34701
intro 34702
mp 960 3321 34703
intro 34704
dne 34705
spec 1097 0 3321
= 0 30062
subst 34708 954 145 3321 30070
subst 6073 954 963 30071 34709
mp 964 34707 34710
intro 34711
mp 1099 3321 34712
intro 34713
gen 34714
mp 957 34706 34715
intro 34716
dne 34717
mp 967 34700 34718
intro 34719
intro 34720
gen 34721
gen 34722
gen 34723
gen 34724
mp 975 34696 34725
intro 34726
= 11 264
imp 34728 92
all 34729
imp 34730 92
imp 34731 932
imp 256 34732
all 34733
imp 34734 936
imp 34735 92
imp 34736 92
imp 256 34737
imp 34738 92
imp 34739 92
all 34740
imp 34741 92
imp 944 34742
all 34743
imp 434 932
imp 256 34745
all 34746
imp 34747 218
imp 34748 92
imp 34749 92
imp 256 34750
imp 34751 92
imp 34752 92
all 34753
imp 34754 92
ind 944
= 62 186
imp 34757 92
all 34758
imp 34759 92
imp 434 34760
imp 256 34761
all 34762
imp 120 92
imp 34763 34764
imp 34765 92
imp 34766 92
imp 262 34767
imp 34768 92
spec 34753 211 3321
mp 262 3321 33193
= 252 1
imp 34772 92
all 34773
imp 34774 92
spec 199 1 3321
spec 3754 0 3755
spec 3753 1 34777
mp 256 34778 3321
mp 434 34779 3321
mp 34775 34776 34780
intro 34781
dne 34782
intro 34783
intro 34784
gen 34785
mp 34763 3321 34786
mp 120 34787 29912
intro 34788
mp 34766 34771 34789
intro 34790
mp 34769 34770 34791
intro 34792
mp 34755 34756 34793
= 11 502
imp 34795 92
all 34796
imp 34797 92
imp 34798 932
imp 256 34799
all 34800
imp 1234 92
imp 34801 34802
imp 34803 92
imp 34804 92
imp 256 34805
imp 34806 92
imp 34807 92
all 34808
imp 34809 92
* 8 186
= 252 34811
imp 34812 92
all 34813
imp 34814 92
* 20 264
= 62 34816
imp 34817 92
all 34818
imp 34819 92
imp 34731 34820
imp 256 34821
all 34822
= 131 34811
imp 34824 92
all 34825
imp 34826 92
imp 34827 92
imp 34823 34828
imp 34829 92
imp 34830 92
imp 34815 34831
imp 34832 92
spec 34808 34326 3321
= 252 186
imp 34835 92
all 34836
imp 34837 92
spec 914 9 26968
mp 256 34839 3321
spec 262 8 3321
mp 34838 34840 34841
mp 34815 3321 34842
imp 4242 92
spec 19200 186 19202
imp 1005 1053
imp 256 34846
spec 34847 0 3321
mp 256 34848 3321
spec 249 20 6639
spec 227 186 10198
mp 34731 34851 3321
mp 34844 34852 3321
mp 268 34850 34853
mp 928 34849 34854
mp 932 34845 34855
mp 34820 3321 34856
intro 34857
= 67 34811
spec 34818 8 3321
= 4199 34816
subst 389 0 186 3321 3768
* 0 264
= 269 34863
spec 69 186 3321
spec 34864 8 34865
subst 34861 186 0 34862 34866
mp 34859 34860 34867
intro 34868
mp 34820 3321 34869
intro 34870
mp 34844 34858 34871
intro 34872
dne 34873
intro 34874
intro 34875
gen 34876
mp 34823 3321 34877
= 11 34811
imp 34879 92
all 34880
imp 34881 92
spec 5625 0 5626
spec 30417 34326 34883
mp 139 34884 3321
spec 588 0 3321
spec 587 9 34886
mp 34838 34887 34841
mp 34882 34885 34888
mp 34827 34878 34889
intro 34890
mp 34830 34843 34891
intro 34892
mp 34833 34834 34893
intro 34894
intro 34895
mp 139 3321 3321
intro 34897
intro 34898
mp 937 3321 34899
intro 34900
dne 34901
mp 139 34896 34902
intro 34903
mp 935 3321 3321
intro 34905
intro 34906
mp 937 3321 34907
intro 34908
dne 34909
mp 935 34904 34910
intro 34911
mp 938 3321 3321
intro 34913
intro 34914
mp 940 3321 34915
intro 34916
dne 34917
mp 938 34912 34918
intro 34919
mp 940 3321 29359
intro 34921
dne 34922
mp 256 34920 34923
intro 34924
mp 941 34925 3321
mp 34810 3321 34926
intro 34927
gen 34928
mp 943 3321 34929
intro 34930
dne 34931
intro 34932
gen 34933
mp 34744 34794 34934
gen 34935
mp 946 34727 34936
intro 34937
= 477 312
imp 34939 92
all 34940
imp 34941 92
* 130 67
= 34943 72
spec 34940 67 3321
* 145 3962
= 34946 0
* 346 8
* 475 20
= 34949 4199
refl 34948
law 34951
subst 34950 346 20 3321 34952
= 0 34949
spec 13628 8 13634
subst 34954 34948 34943 34955 34952
subst 34947 34948 72 34953 34956
mp 34944 34945 34957
intro 34958
mp 34942 3321 34959
intro 34960
gen 34961
mp 439 3321 34962
intro 34963
dne 34964
intro 34965
gen 34966
gen 34967
gen 34968
mp 924 34938 34969
intro 34970
+ 6655 0
= 34972 72
imp 34973 92
all 34974
imp 34975 92
= 252 6655
imp 34977 92
all 34978
imp 34979 92
= 34972 8
imp 34981 92
all 34982
imp 34983 92
imp 34984 256
imp 34980 34985
spec 3754 6655 3755
spec 34986 62 34987
= 54 6655
imp 10163 256
spec 128 54 3321
spec 34990 6655 34991
= 0 6655
refl 6655
law 34994
subst 34993 6655 54 6660 34995
mp 34989 34992 34996
mp 34980 34988 34997
= 34972 166
imp 34999 92
all 35000
imp 35001 92
imp 256 35002
imp 307 35003
= 30469 475
imp 35005 92
all 35006
imp 35007 92
imp 126 35008
imp 1001 35009
all 35010
spec 30484 8 30485
spec 35011 54 35012
spec 35004 0 35013
mp 334 35014 3321
mp 256 35015 3321
mp 34976 34998 35016
intro 35017
intro 35018
gen 35019
gen 35020
mp 916 34971 35021
intro 35022
mp 867 6147 3321
mp 895 3321 35024
intro 35025
dne 35026
intro 35027
mp 903 3321 35028
mp 421 12510 3321
intro 35030
intro 35031
mp 904 35029 35032
intro 35033
gen 35034
mp 908 35023 35035
intro 35036
imp 388 209
= 2241 20
imp 35039 92
imp 398 35040
imp 35041 92
imp 35042 92
all 35043
imp 35044 92
imp 394 35045
imp 35046 92
imp 35038 35047
imp 35048 92
imp 35049 92
all 35050
spec 342 0 3321
spec 341 387 35052
imp 388 364
= 400 130
imp 35055 92
all 35056
imp 35057 92
imp 35058 92
imp 398 35059
imp 35060 92
imp 394 35061
imp 35062 92
imp 35054 35063
imp 35064 92
imp 35065 92
all 35066
imp 851 92
all 35068
imp 35069 92
spec 385 8 3321
spec 35070 387 35071
= 20 877
spec 4670 8 3321
+ 2488 54
= 0 35075
= 35075 0
imp 388 302
= 8247 130
imp 35079 92
imp 398 35080
imp 35081 92
imp 35082 92
all 35083
imp 35084 92
imp 394 35085
imp 35086 92
imp 35078 35087
imp 35088 92
imp 388 301
= 16955 145
imp 35091 92
imp 398 35092
imp 35093 92
imp 35094 92
all 35095
imp 35096 92
imp 394 35097
imp 35098 92
imp 35090 35099
imp 35100 92
imp 388 344
= 400 145
imp 35103 92
all 35104
imp 35105 92
imp 35106 92
imp 398 35107
imp 35108 92
imp 394 35109
imp 35110 92
imp 35102 35111
imp 35112 92
imp 35113 35079
imp 35101 35114
= 8247 504
imp 35116 92
imp 398 35117
imp 35118 92
imp 35119 92
all 35120
imp 35121 92
imp 394 35122
imp 35123 92
imp 35078 35124
imp 35125 92
imp 388 3467
= 400 504
imp 35128 92
all 35129
imp 35130 92
imp 35131 92
imp 398 35132
imp 35133 92
imp 394 35134
imp 35135 92
imp 35127 35136
imp 35137 92
= 2241 145
imp 35138 35139
imp 35126 35140
all 35141
= 313 761
imp 35143 92
imp 311 35144
imp 35145 92
imp 35146 92
all 35147
imp 35148 92
imp 307 35149
imp 35150 92
imp 303 35151
imp 35152 92
imp 301 4994
= 347 761
imp 35155 92
all 35156
imp 35157 92
imp 35158 92
imp 286 35159
imp 35160 92
imp 307 35161
imp 35162 92
imp 35154 35163
imp 35164 92
= 287 504
imp 35165 35166
imp 35153 35167
all 35168
all 35169
spec 569 20 3321
spec 35170 387 35171
spec 35142 8 35172
spec 35115 0 35173
mp 35089 35174 3321
mp 35065 35175 3321
= 35075 8247
imp 35113 412
imp 3401 92
all 35178
imp 35179 35180
imp 35180 35179
imp 35182 92
imp 35181 35183
spec 874 20 3321
mp 35181 3321 3321
intro 35186
intro 35187
mp 35184 35185 35188
intro 35189
dne 35190
mp 35179 35191 3321
spec 35178 0 35192
mp 35065 35193 3321
subst 389 0 54 35194 3768
refl 877
law 35196
subst 35177 54 0 35195 35197
subst 35077 2241 20 35176 35198
subst 35076 877 20 35199 35197
mp 35073 35074 35200
intro 35201
mp 4672 3321 35202
intro 35203
gen 35204
mp 35067 35072 35205
intro 35206
dne 35207
mp 2012 3321 35208
intro 35209
gen 35210
mp 35051 35053 35211
intro 35212
dne 35213
intro 35214
mp 896 3321 35215
spec 889 0 3321
subst 867 891 8 19288 35217
mp 25007 3321 35218
intro 35219
gen 35220
mp 894 3321 35221
intro 35222
dne 35223
intro 35224
mp 897 35216 35225
intro 35226
gen 35227
mp 901 35037 35228
intro 35229
spec 883 0 3321
imp 888 882
imp 882 888
imp 35233 92
imp 35232 35234
spec 430 891 3321
mp 35232 3321 3321
intro 35237
intro 35238
mp 35235 35236 35239
intro 35240
dne 35241
mp 888 35242 3321
mp 882 35231 35243
intro 35244
gen 35245
mp 890 35230 35246
intro 35247
= 399 35075
imp 35249 92
spec 880 8 3321
spec 35250 0 35251
mp 878 35252 3321
mp 92 3321 35253
intro 35254
gen 35255
mp 880 3321 35256
intro 35257
dne 35258
intro 35259
gen 35260
mp 884 35248 35261
intro 35262
imp 222 92
s 35075
+ 35265 0
= 35266 35075
imp 35267 92
all 35268
imp 35269 92
spec 199 877 3321
+ 35075 0
= 35272 35075
imp 35273 92
all 35274
imp 35275 92
+ 3147 54
s 35277
+ 35278 0
= 35279 35277
imp 35280 92
all 35281
imp 35282 92
+ 35277 0
= 35284 8
imp 35285 92
all 35286
imp 35287 92
= 35279 8
imp 35289 92
all 35290
imp 35291 92
imp 35288 35292
imp 35283 35293
+ 3366 54
s 35295
+ 35296 0
= 35297 20
imp 35298 92
all 35299
imp 35300 92
= 35297 8
imp 35302 92
all 35303
imp 35304 92
imp 126 35305
imp 35301 35306
all 35307
s 877
spec 143 35309 3321
spec 35308 877 35310
spec 35294 877 35311
* 387 186
+ 35313 0
= 35314 35075
imp 35315 92
all 35316
imp 35317 92
= 35266 35313
imp 35319 92
all 35320
imp 35321 92
= 35279 24133
imp 35323 92
all 35324
imp 35325 92
+ 24133 0
= 35327 8
imp 35328 92
all 35329
imp 35330 92
imp 35331 35292
imp 35326 35332
* 387 9
spec 35308 35334 35310
spec 35333 877 35335
= 35309 35334
= 35265 0
imp 35338 35292
spec 128 35309 3321
spec 35339 35334 35340
+ 54 6171
+ 54 35342
= 0 35313
= 35313 0
* 3985 3246
* 3985 3970
= 35347 0
+ 3246 3246
+ 3970 3970
= 35350 0
+ 8 3246
+ 54 35352
+ 20 3970
+ 54 35354
= 35355 252
= 17753 3972
spec 31104 54 31105
spec 35357 8 35358
refl 35353
law 35360
subst 35356 35352 35342 35359 35361
spec 3973 3246 3979
subst 35351 35353 35343 35362 35363
+ 34275 34275
* 54 3970
+ 35366 35366
= 35367 0
+ 3246 34275
+ 3970 35366
= 35370 3971
= 35366 0
+ 6655 4205
= 35373 0
+ 54 4205
= 35375 252
refl 34301
law 35377
subst 35376 1353 8 14205 35378
= 35373 15006
refl 34298
law 35381
subst 35380 6655 54 6660 35382
subst 35374 34301 3246 35379 35383
spec 8136 8 8142
subst 35372 34298 3246 35384 35385
refl 35369
law 35387
subst 35371 34275 3246 35386 35388
+ 0 35366
= 35367 35390
refl 35365
law 35392
subst 35391 34275 3246 35386 35393
subst 35368 35369 35349 35389 35394
spec 4010 3246 4016
subst 35348 35365 35349 35395 35396
subst 35348 35349 35343 35364 35397
* 3985 9
* 3985 186
= 35400 4008
refl 35399
law 35402
subst 35401 9 3246 4079 35403
= 35313 4358
refl 35334
law 35406
subst 35405 387 3985 4045 35407
subst 35345 35399 35346 35404 35408
subst 35345 35346 35343 35398 35409
subst 35344 35334 35343 35410 35407
+ 35342 54
+ 54 4167
+ 35413 54
= 35414 0
+ 54 6178
+ 4167 54
+ 54 35417
= 35418 252
= 35417 0
+ 20 4060
= 35421 28
refl 6184
law 35423
subst 35422 4056 3246 4059 35424
spec 14985 54 14990
subst 35420 6184 35352 35425 35426
subst 35420 35352 35342 35359 35427
refl 35416
law 35429
subst 35419 6178 35342 35428 35430
+ 35413 0
+ 54 14983
= 35432 35433
spec 3977 6171 3978
spec 35434 54 35435
subst 35415 35416 35343 35431 35436
s 35342
= 0 35414
+ 35342 1
s 35440
+ 35413 1
s 35442
= 35443 211
add0 35342
law 35445
refl 35441
law 35447
subst 35444 35440 35342 35446 35448
addS 35342 1
law 35450
subst 35415 35441 35438 35449 35451
refl 35412
law 35453
subst 35439 35412 35438 35452 35454
= 35265 211
= 35075 6182
subst 35457 876 6171 15150 35197
subst 35077 6178 35342 35428 35458
refl 35309
law 35460
subst 35456 877 35342 35459 35461
subst 35338 35438 35412 35455 35462
subst 35338 35412 35343 35437 35463
subst 35338 35343 35334 35411 35464
mp 35337 35341 35465
mp 35322 35336 35466
= 2241 35075
imp 35468 92
all 35469
imp 35470 92
= 35314 876
imp 35472 92
all 35473
imp 35474 92
= 35327 2488
imp 35476 92
all 35477
imp 35478 92
= 8247 8
imp 35480 92
all 35481
imp 35482 92
imp 35483 35331
imp 35479 35484
+ 21259 0
= 35486 20
imp 35487 92
all 35488
imp 35489 92
= 35486 8
imp 35491 92
all 35492
imp 35493 92
imp 126 35494
imp 35490 35495
all 35496
spec 143 35334 3321
spec 35497 399 35498
spec 35485 877 35499
= 35327 876
imp 35501 92
all 35502
imp 35503 92
imp 10095 35504
imp 8240 35505
spec 8254 9 8264
spec 35506 0 35507
mp 8240 35508 8267
spec 500 0 3321
spec 499 8 35510
mp 35264 35511 3321
mp 204 35509 35512
mp 35475 35500 35513
imp 6200 35483
spec 128 399 3321
spec 35515 877 35516
mp 878 35517 3321
mp 35471 35514 35518
mp 35318 35467 35519
mp 35270 35312 35520
spec 110 877 3321
mp 35276 35521 35522
mp 35270 35271 35523
mp 92 3321 35524
intro 35525
+ 12131 0
= 35527 2488
imp 35528 92
all 35529
imp 35530 92
spec 199 876 3321
= 8247 2488
imp 35533 92
all 35534
imp 35535 92
= 3149 3147
imp 35537 92
all 35538
imp 35539 92
= 16955 8
imp 35541 92
all 35542
imp 35543 92
= 3149 8
imp 35545 92
all 35546
imp 35547 92
imp 35544 35548
imp 35540 35549
= 3368 20
imp 35551 92
all 35552
imp 35553 92
= 3368 8
imp 35555 92
all 35556
imp 35557 92
imp 126 35558
imp 35554 35559
all 35560
spec 143 2966 3321
spec 35561 876 35562
spec 35550 876 35563
= 2241 2488
imp 35565 92
all 35566
imp 35567 92
= 35527 876
imp 35569 92
all 35570
imp 35571 92
= 3149 2488
imp 35573 92
all 35574
imp 35575 92
imp 35483 35548
imp 35576 35577
spec 35561 399 35562
spec 35578 876 35579
= 2966 399
= 12131 0
imp 35582 35548
spec 128 2966 3321
spec 35583 399 35584
= 0 876
subst 35586 399 877 3321 6222
subst 35076 877 35342 35459 35197
= 0 35417
+ 4167 1
s 35590
= 35591 211
add0 6171
law 35593
refl 6234
law 35595
subst 35592 6233 6171 35594 35596
addS 6171 1
law 35598
subst 35420 6234 6172 35597 35599
refl 6178
law 35601
subst 35589 6178 6172 35600 35602
= 12131 211
refl 2966
law 35605
subst 35604 876 6171 15150 35606
subst 35582 6172 6178 35603 35607
subst 35582 6178 35342 35428 35608
subst 35582 35342 877 35588 35609
subst 35582 877 399 35587 35610
mp 35581 35585 35611
mp 35572 35580 35612
spec 8254 0 8264
spec 8253 8 35614
mp 8240 35615 8267
mp 222 35616 3321
mp 35568 35613 35617
mp 35531 35564 35618
spec 110 876 3321
mp 35536 35619 35620
mp 35531 35532 35621
mp 92 3321 35622
intro 35623
mp 35264 35526 35624
intro 35625
dne 35626
intro 35627
gen 35628
gen 35629
mp 881 35263 35630
intro 35631
imp 35065 413
spec 415 8 3321
spec 35633 0 35634
mp 411 35635 3321
mp 25038 3321 3321
intro 35637
intro 35638
mp 25040 25041 35639
intro 35640
dne 35641
imp 209 25024
imp 25024 209
imp 35644 92
imp 35643 35645
imp 209 25028
imp 25028 209
imp 35648 92
imp 35647 35649
imp 35650 92
imp 35065 35651
imp 209 3110
imp 3110 209
imp 35654 92
imp 35653 35655
imp 35656 92
imp 851 35657
all 35658
spec 829 8 3321
spec 35659 387 35660
spec 35652 0 35661
mp 411 35662 3321
mp 35643 3321 3321
intro 35664
intro 35665
mp 35646 35663 35666
intro 35667
dne 35668
mp 209 35669 3321
mp 25024 35642 35670
mp 3365 3321 35671
intro 35672
mp 210 35636 35673
intro 35674
gen 35675
intro 35676
mp 870 3321 35677
imp 411 92
all 35679
spec 384 387 19962
= 1 54
= 252 54
imp 35683 92
all 35684
imp 35685 92
spec 3696 54 3697
spec 262 1 3321
mp 35686 35687 35688
imp 35065 412
spec 35690 0 3321
mp 411 35691 3321
imp 35065 209
all 35693
imp 3365 35694
imp 35694 3365
imp 35696 92
imp 35695 35697
spec 865 8 3321
mp 35695 3321 3321
intro 35700
intro 35701
mp 35698 35699 35702
intro 35703
dne 35704
mp 3365 35705 3321
spec 35693 0 35706
mp 411 35707 3321
subst 389 0 1 35708 3768
subst 3694 0 54 35692 35709
mp 35682 35689 35710
mp 92 3321 35711
intro 35712
gen 35713
mp 35680 35681 35714
intro 35715
dne 35716
intro 35717
intro 35718
mp 871 35678 35719
intro 35720
gen 35721
mp 875 35632 35722
intro 35723
+ 20 876
+ 1 399
= 35725 35726
imp 35727 92
all 35728
imp 35729 92
imp 35730 92
all 35731
imp 35732 92
imp 381 209
all 35734
imp 256 35735
imp 20312 35736
spec 857 0 3321
spec 856 1 35738
spec 35737 387 35739
imp 425 35733
spec 627 387 3321
spec 35741 0 35742
mp 425 35743 19275
mp 35733 35740 35744
= 3985 387
spec 392 54 3321
mp 35746 35747 6652
intro 35748
mp 394 35745 35749
intro 35750
mp 861 3321 35751
imp 35733 425
spec 473 387 3321
spec 35753 0 35754
+ 130 876
= 35756 35726
imp 35757 92
all 35758
imp 35759 92
imp 35760 92
all 35761
imp 35762 92
+ 145 876
+ 20 399
= 35764 35765
imp 35766 92
all 35767
imp 35768 92
imp 35769 92
all 35770
imp 35771 92
spec 35693 0 3321
mp 411 35773 3321
+ 130 399
= 35725 35775
imp 35776 92
all 35777
imp 35778 92
imp 35779 92
all 35780
imp 35781 92
= 35756 35765
imp 35783 92
all 35784
imp 35785 92
imp 35786 92
all 35787
imp 35788 92
imp 35789 35782
all 35790
spec 497 387 3321
spec 35791 0 35792
spec 35790 8 35793
+ 145 399
= 35725 35795
imp 35796 92
all 35797
imp 35798 92
imp 35799 92
all 35800
imp 35801 92
imp 35065 35802
imp 851 20384
all 35804
spec 581 8 3321
spec 35805 387 35806
spec 35803 0 35807
mp 411 35808 3321
mp 35782 35794 35809
subst 35772 0 1 35774 35810
mp 35763 3321 35811
intro 35812
gen 35813
mp 35680 35681 35814
intro 35815
dne 35816
mp 35733 35755 35817
mp 425 25113 35818
intro 35819
mp 862 35752 35820
intro 35821
gen 35822
mp 866 35724 35823
intro 35824
imp 311 122
imp 2321 35826
imp 684 35827
all 35828
spec 674 8 3321
spec 35829 0 35830
spec 672 20 35831
= 20339 571
imp 35833 92
all 35834
imp 35835 92
imp 35836 92
all 35837
imp 35838 92
+ 761 477
= 476 35840
imp 35841 92
all 35842
imp 35843 92
imp 35844 92
all 35845
imp 35846 92
+ 761 475
= 35848 478
imp 35849 92
all 35850
imp 35851 92
imp 35852 92
all 35853
imp 35854 92
imp 35855 485
imp 35847 35856
+ 130 762
= 35858 20389
imp 35859 92
all 35860
imp 35861 92
imp 35862 92
all 35863
imp 35864 92
= 20189 20389
imp 35866 92
all 35867
imp 35868 92
imp 35869 92
all 35870
imp 35871 92
imp 35865 35872
imp 20621 35873
all 35874
all 35875
spec 696 8 3321
spec 35876 0 35877
spec 694 130 35878
spec 35857 20 35879
imp 301 3467
= 347 504
imp 35882 92
all 35883
imp 35884 92
imp 35885 92
imp 286 35886
imp 35887 92
imp 307 35888
imp 35889 92
imp 35881 35890
imp 35891 92
= 486 35840
imp 35893 92
all 35894
imp 35895 92
imp 35896 92
all 35897
imp 35898 92
imp 35892 35899
imp 302 4994
= 370 761
imp 35902 92
all 35903
imp 35904 92
imp 35905 92
imp 369 35906
imp 35907 92
imp 334 35908
imp 35909 92
imp 35901 35910
imp 35911 92
+ 1143 346
= 459 35913
imp 35914 92
all 35915
imp 35916 92
imp 35917 92
all 35918
imp 35919 92
imp 35912 35920
all 35921
spec 581 130 3321
spec 35922 8 35923
spec 35900 0 35924
mp 851 35925 3321
mp 20384 35880 35926
mp 35839 35927 3321
mp 578 35832 35928
mp 848 3321 3321
intro 35930
intro 35931
mp 850 3321 35932
intro 35933
dne 35934
imp 5612 256
imp 30458 35936
spec 3754 186 3755
spec 35937 8 35938
imp 115 262
spec 193 1 3321
spec 35940 20 35941
mp 5954 35942 5956
mp 5554 35939 35943
mp 10091 35944 3321
mp 334 35935 35945
mp 369 3321 3321
intro 35947
intro 35948
mp 846 35946 35949
intro 35950
dne 35951
mp 369 35929 35952
mp 10091 35953 3321
intro 35954
gen 35955
intro 35956
intro 35957
gen 35958
gen 35959
gen 35960
mp 858 35825 35961
intro 35962
= 20330 460
imp 35964 92
all 35965
imp 35966 92
imp 35967 92
all 35968
imp 35969 92
+ 1 477
= 486 35971
imp 35972 92
all 35973
imp 35974 92
imp 35975 92
all 35976
imp 35977 92
imp 35978 448
spec 473 8 3321
spec 35979 20 35980
+ 20 595
= 35982 608
imp 35983 92
all 35984
imp 35985 92
imp 35986 92
all 35987
imp 35988 92
imp 684 35989
all 35990
spec 497 8 3321
spec 35991 0 35992
spec 495 20 35993
+ 504 477
= 486 35995
imp 35996 92
all 35997
imp 35998 92
imp 35999 92
all 36000
imp 36001 92
imp 358 36002
spec 20288 8 20289
spec 36003 0 36004
mp 381 36005 3321
mp 578 35994 36006
subst 20370 0 1 3321 36007
mp 35970 35981 36008
intro 36009
mp 822 3321 36010
= 347 1
imp 36012 92
all 36013
imp 36014 92
imp 36015 92
imp 286 36016
imp 36017 92
imp 307 36018
imp 36019 92
imp 5566 36020
imp 36021 92
imp 36022 92
all 36023
imp 814 92
all 36025
imp 36026 92
spec 385 1 3321
spec 36027 8 36028
+ 477 8
= 36030 1
imp 36031 92
all 36032
imp 36033 92
imp 36034 92
imp 311 36035
imp 36036 92
imp 1001 36037
imp 36038 92
imp 5593 36039
imp 36040 92
imp 36041 209
spec 816 20 3321
spec 36042 0 36043
mp 36022 36044 3321
= 20356 35971
imp 36046 92
all 36047
imp 36048 92
imp 36049 92
all 36050
imp 36051 92
imp 36052 122
imp 122 36052
imp 36054 92
imp 36053 36055
= 20 145
imp 2315 36057
+ 477 130
= 36059 504
imp 36060 92
all 36061
imp 36062 92
imp 36063 92
imp 28911 36064
imp 36065 92
imp 1001 36066
imp 36067 92
imp 36058 36068
imp 36069 92
+ 761 595
+ 1 598
= 36071 36072
imp 36073 92
all 36074
imp 36075 92
imp 36076 92
all 36077
imp 36078 92
imp 36079 546
imp 546 36079
imp 36081 92
imp 36080 36082
imp 36083 92
imp 36041 36084
imp 36070 36085
imp 725 29625
= 736 761
imp 36088 92
all 36089
imp 36090 92
imp 36091 92
imp 735 36092
imp 36093 92
imp 731 36094
imp 36095 92
imp 36087 36096
imp 36097 92
= 749 1
imp 36099 92
all 36100
imp 36101 92
imp 36102 92
imp 539 36103
imp 36104 92
imp 731 36105
imp 36106 92
imp 5302 36107
imp 36108 92
+ 1143 762
+ 1 764
= 36110 36111
imp 36112 92
all 36113
imp 36114 92
imp 36115 92
all 36116
imp 36117 92
imp 36118 122
imp 122 36118
imp 36120 92
imp 36119 36121
imp 36122 92
imp 36109 36123
imp 36098 36124
all 36125
= 8 761
imp 9750 36127
= 20047 1143
imp 36129 92
all 36130
imp 36131 92
imp 36132 92
imp 1281 36133
imp 36134 92
imp 9896 36135
imp 36136 92
imp 36128 36137
imp 36138 92
imp 9750 364
+ 764 8
= 36141 130
imp 36142 92
all 36143
imp 36144 92
imp 36145 92
imp 30655 36146
imp 36147 92
imp 9896 36148
imp 36149 92
imp 36140 36150
imp 36151 92
+ 1288 9722
= 36153 20622
imp 36154 92
all 36155
imp 36156 92
imp 36157 92
all 36158
imp 36159 92
imp 36160 122
imp 122 36160
imp 36162 92
imp 36161 36163
imp 36164 92
imp 36152 36165
imp 36139 36166
all 36167
all 36168
imp 15768 726
= 20080 145
imp 36171 92
all 36172
imp 36173 92
imp 36174 92
imp 1485 36175
imp 36176 92
imp 9900 36177
imp 36178 92
imp 36170 36179
imp 36180 92
imp 15768 364
= 10 1143
imp 36183 92
all 36184
imp 36185 92
+ 7748 8
= 36187 130
imp 36188 92
all 36189
imp 36190 92
imp 36191 92
imp 36186 36192
imp 36193 92
imp 9900 36194
imp 36195 92
imp 36182 36196
imp 36197 92
+ 504 20220
+ 145 8669
= 36199 36200
imp 36201 92
all 36202
imp 36203 92
imp 36204 92
all 36205
imp 36206 92
imp 36207 122
imp 122 36207
imp 36209 92
imp 36208 36210
imp 36211 92
imp 36198 36212
imp 36181 36213
all 36214
all 36215
all 36216
spec 783 20 3321
spec 36217 130 36218
spec 36169 1 36219
spec 36126 8 36220
spec 36086 0 36221
mp 797 36222 3321
mp 36022 36223 3321
mp 36053 3321 3321
intro 36225
intro 36226
mp 36056 36224 36227
intro 36228
dne 36229
= 35982 36072
imp 36231 92
all 36232
imp 36233 92
imp 36234 92
all 36235
imp 36236 92
imp 6909 36237
spec 627 20 3321
spec 36238 130 36239
mp 2364 36240 3321
mp 36052 36230 36241
subst 546 0 1 36045 36242
mp 302 3321 36243
intro 36244
gen 36245
mp 36024 36029 36246
intro 36247
dne 36248
intro 36249
mp 823 36011 36250
intro 36251
intro 36252
gen 36253
gen 36254
gen 36255
mp 830 35963 36256
intro 36257
imp 302 5363
+ 73 1
= 36260 1
imp 36261 92
all 36262
imp 36263 92
imp 36264 92
imp 334 36265
imp 36266 92
imp 334 36267
imp 36268 92
imp 36259 36269
imp 36270 92
= 786 1
imp 36272 92
all 36273
imp 36274 92
imp 36275 92
imp 669 36276
imp 36277 92
imp 307 36278
imp 36279 92
imp 303 36280
imp 36281 92
imp 36022 122
imp 36282 36283
imp 2315 302
= 2322 1
imp 36286 92
all 36287
imp 36288 92
imp 36289 92
imp 2321 36290
imp 36291 92
imp 1001 36292
imp 36293 92
imp 36285 36294
imp 36295 92
imp 36041 122
imp 36296 36297
all 36298
all 36284
all 36300
spec 802 1 3321
spec 36301 8 36302
spec 36299 0 36303
spec 36284 1 36304
mp 814 36305 3321
intro 3773
mp 36259 3321 36307
mp 334 3321 3321
* 8 1
+ 36310 1
= 36311 1
spec 36262 1 3321
* 20 1
+ 36314 1
= 36315 0
= 36315 2
mul0 8
law 36318
refl 36311
law 36320
subst 36317 36310 1 36319 36321
subst 36316 16850 1 16855 36322
mp 36312 36313 36323
intro 36324
mp 36264 36309 36325
intro 36326
intro 36327
mp 36268 36308 36328
intro 36329
mp 36271 36306 36330
intro 36331
gen 36332
gen 36333
mp 817 36258 36334
intro 36335
imp 28911 788
imp 36337 92
= 2322 504
imp 36339 92
all 36340
imp 36341 92
imp 36342 92
imp 2321 36343
imp 36344 92
imp 529 36340
imp 36346 92
imp 16744 92
imp 122 36348
+ 475 130
= 36350 504
imp 36351 92
imp 28915 36352
imp 36353 92
= 2117 761
imp 36355 92
all 36356
imp 36357 92
+ 19739 145
= 36359 761
imp 36360 92
imp 36358 36361
imp 36362 92
+ 595 0
= 36364 761
imp 36365 92
imp 30655 36366
imp 36367 92
imp 6467 92
imp 40 36369
imp 36370 92
imp 36368 36371
imp 36363 36372
= 2753 1143
imp 36374 92
all 36375
imp 36376 92
+ 12810 504
= 36378 1143
imp 36379 92
imp 36377 36380
imp 36381 92
+ 762 0
= 36383 1143
imp 36384 92
imp 36186 36385
imp 36386 92
imp 6073 92
imp 545 36388
imp 36389 92
imp 36387 36390
imp 36382 36391
all 36392
+ 12840 20
= 36394 1288
imp 36395 92
imp 1746 36396
imp 36397 92
= 10 1288
imp 36399 92
all 36400
imp 36401 92
+ 9722 0
= 36403 1288
imp 36404 92
imp 36402 36405
imp 36406 92
imp 7822 547
imp 36408 92
imp 36407 36409
imp 36398 36410
all 36411
all 36412
+ 13050 20
= 36414 1321
imp 36415 92
imp 2186 36416
imp 36417 92
= 10 1321
imp 36419 92
all 36420
imp 36421 92
+ 20220 0
= 36423 1321
imp 36424 92
imp 36422 36425
imp 36426 92
imp 36427 549
imp 36418 36428
all 36429
all 36430
all 36431
= 531 2716
imp 36433 92
imp 529 36434
imp 36435 92
= 540 2716
imp 36437 92
imp 539 36438
imp 36439 92
imp 36440 549
imp 36436 36441
all 36442
all 36443
all 36444
all 36445
spec 556 504 3321
spec 36446 145 36447
spec 36432 8 36448
spec 36413 130 36449
spec 36393 0 36450
spec 36373 20 36451
mp 36354 36452 3321
mp 36347 36453 3321
mp 16744 3321 3321
intro 36455
intro 36456
mp 36349 36454 36457
intro 36458
dne 36459
intro 36460
mp 529 3321 3321
mp 36339 36462 3321
intro 36463
mp 36347 36461 36464
mp 16744 3321 36465
intro 36466
gen 36467
mp 36341 3321 36468
intro 36469
dne 36470
intro 36471
mp 36342 3321 3321
intro 36473
intro 36474
mp 36344 3321 36475
intro 36476
dne 36477
mp 36342 36472 36478
intro 36479
mp 2321 3321 3321
intro 36481
intro 36482
mp 36344 3321 36483
intro 36484
dne 36485
mp 2321 36480 36486
intro 36487
imp 2315 20045
imp 1001 36345
imp 36490 92
imp 36489 36491
mp 36490 3321 3321
intro 36493
intro 36494
mp 36492 3321 36495
intro 36496
dne 36497
mp 2315 3321 7598
intro 36499
mp 7587 7594 36500
mp 1001 36498 36501
mp 36345 36488 36502
intro 36503
mp 28911 3321 3321
mp 787 36505 3321
intro 36506
mp 36338 36504 36507
mp 40 3321 36508
intro 36509
gen 36510
mp 789 3321 36511
intro 36512
dne 36513
intro 36514
mp 790 3321 3321
intro 36516
intro 36517
mp 792 3321 36518
intro 36519
dne 36520
mp 790 36515 36521
intro 36522
mp 669 3321 3321
intro 36524
intro 36525
mp 792 3321 36526
intro 36527
dne 36528
mp 669 36523 36529
intro 36530
mp 794 3321 3321
intro 36532
intro 36533
mp 796 3321 36534
intro 36535
dne 36536
mp 307 36537 5961
mp 793 36531 36538
mp 122 3321 36539
intro 36540
mp 345 3321 3321
intro 36542
intro 36543
mp 357 3321 36544
intro 36545
dne 36546
mp 301 36547 3321
subst 389 0 130 36548 3768
mp 785 3321 3321
intro 36550
intro 36551
mp 796 3321 36552
intro 36553
dne 36554
mp 301 36555 3321
subst 546 130 0 36549 36556
mp 122 3321 36557
intro 36558
mp 2102 36541 36559
intro 36560
dne 36561
intro 36562
intro 36563
gen 36564
gen 36565
gen 36566
gen 36567
mp 803 36336 36568
intro 36569
+ 145 9722
= 36571 20402
imp 36572 92
all 36573
imp 36574 92
imp 36575 92
all 36576
imp 36577 92
imp 30655 546
imp 3168 36579
imp 36578 36580
imp 36186 122
imp 1485 36582
imp 20551 36583
all 36584
spec 674 145 3321
spec 36585 8 36586
spec 36581 0 36587
= 35858 20190
imp 36589 92
all 36590
imp 36591 92
imp 36592 92
all 36593
imp 36594 92
= 36571 20568
imp 36596 92
all 36597
imp 36598 92
imp 36599 92
all 36600
imp 36601 92
imp 20566 36578
imp 36602 36603
= 36199 20222
imp 36605 92
all 36606
imp 36607 92
imp 36608 92
all 36609
imp 36610 92
= 36199 20544
imp 36612 92
all 36613
imp 36614 92
imp 36615 92
all 36616
imp 36617 92
imp 20551 36618
imp 36611 36619
all 36620
* 1321 8
+ 145 36622
+ 130 8688
= 36623 36624
imp 36625 92
all 36626
imp 36627 92
imp 36628 92
all 36629
imp 36630 92
+ 130 36622
+ 20 8688
= 36632 36633
imp 36634 92
all 36635
imp 36636 92
imp 36637 92
all 36638
imp 36639 92
= 36623 36633
imp 36641 92
all 36642
imp 36643 92
imp 36644 92
all 36645
imp 36646 92
imp 36640 36647
imp 36631 36648
all 36649
all 36650
spec 696 145 3321
spec 36651 8 36652
spec 36621 130 36653
spec 36604 0 36654
imp 9750 3467
= 36141 504
imp 36657 92
all 36658
imp 36659 92
imp 36660 92
imp 30655 36661
imp 36662 92
imp 9896 36663
imp 36664 92
imp 36656 36665
imp 36666 92
imp 36667 20575
spec 35922 145 35923
spec 36668 8 36669
mp 747 36670 3321
mp 36595 36655 36671
+ 504 7748
= 20559 36673
imp 36674 92
all 36675
imp 36676 92
imp 36677 92
all 36678
imp 36679 92
imp 20536 20566
imp 36680 36681
+ 1143 20220
= 36683 20222
imp 36684 92
all 36685
imp 36686 92
imp 36687 92
all 36688
imp 36689 92
= 36683 20544
imp 36691 92
all 36692
imp 36693 92
imp 36694 92
all 36695
imp 36696 92
imp 20551 36697
imp 36690 36698
all 36699
spec 36651 130 36652
spec 36700 20 36701
spec 36682 0 36702
mp 772 36703 3321
= 20258 765
imp 36705 92
all 36706
imp 36707 92
imp 36708 92
all 36709
imp 36710 92
= 20567 20201
imp 36712 92
all 36713
imp 36714 92
imp 36715 92
all 36716
imp 36717 92
imp 20409 36718
spec 20586 0 20587
spec 36719 20 36720
imp 9750 344
= 36141 145
imp 36723 92
all 36724
imp 36725 92
imp 36726 92
imp 30655 36727
imp 36728 92
imp 9896 36729
imp 36730 92
imp 36722 36731
imp 36732 92
= 20567 36673
imp 36734 92
all 36735
imp 36736 92
imp 36737 92
all 36738
imp 36739 92
imp 36733 36740
spec 20288 145 20289
spec 36741 0 36742
mp 760 36743 3321
mp 36711 36721 36744
mp 35872 36704 36745
mp 20396 36672 36746
mp 35865 36588 36747
mp 744 3321 3321
intro 36749
intro 36750
mp 746 3321 36751
intro 36752
dne 36753
imp 8004 92
spec 3744 145 3745
spec 115 145 3321
mp 5348 36756 36757
subst 209 1 145 3321 3773
mp 725 3321 36759
intro 36760
mp 36755 36758 36761
mp 731 36754 36762
mp 735 3321 3321
intro 36764
intro 36765
mp 742 36763 36766
intro 36767
dne 36768
mp 735 36748 36769
mp 757 3321 3321
intro 36771
intro 36772
mp 759 3321 36773
intro 36774
dne 36775
mp 731 36776 36762
mp 539 3321 3321
intro 36778
intro 36779
mp 755 36777 36780
intro 36781
dne 36782
mp 539 36770 36783
mp 122 3321 36784
intro 36785
mp 748 3321 3321
intro 36787
intro 36788
mp 759 3321 36789
intro 36790
dne 36791
mp 725 36792 3321
subst 389 0 20 36793 3768
+ 504 708
+ 145 51
= 36795 36796
imp 36797 92
all 36798
imp 36799 92
imp 36800 92
all 36801
imp 36802 92
imp 36803 16744
imp 16744 36803
imp 36805 92
imp 36804 36806
+ 761 708
= 36808 710
imp 36809 92
all 36810
imp 36811 92
imp 36812 92
all 36813
imp 36814 92
imp 36815 6467
imp 6467 36815
imp 36817 92
imp 36816 36818
imp 36819 92
spec 723 130 3321
spec 36820 20 36821
mp 36804 3321 3321
intro 36823
intro 36824
mp 36807 36822 36825
intro 36826
dne 36827
+ 761 72
= 36829 20521
imp 36830 92
all 36831
imp 36832 92
imp 36833 92
all 36834
imp 36835 92
subst 36836 145 1 3321 3321
mp 36803 36828 36837
subst 6467 20 0 36794 36838
mp 727 3321 3321
intro 36840
intro 36841
mp 746 3321 36842
intro 36843
dne 36844
mp 725 36845 3321
subst 546 130 0 36839 36846
mp 122 3321 36847
intro 36848
mp 5303 36786 36849
intro 36850
dne 36851
intro 36852
mp 773 3321 36853
= 35858 765
imp 36855 92
all 36856
imp 36857 92
imp 36858 92
all 36859
imp 36860 92
= 763 20614
imp 36862 92
all 36863
imp 36864 92
imp 36865 92
all 36866
imp 36867 92
= 20559 20622
imp 36869 92
all 36870
imp 36871 92
imp 36872 92
all 36873
imp 36874 92
imp 36578 20566
imp 36875 36876
spec 36700 8 36701
spec 36877 20 36878
= 20567 20622
imp 36880 92
all 36881
imp 36882 92
imp 36883 92
all 36884
imp 36885 92
imp 36578 36886
spec 20586 8 20587
spec 36887 130 36888
mp 36595 36889 36671
mp 36868 36879 36890
subst 364 8 0 3321 13604
subst 36740 0 8 36892 36744
mp 36861 36891 36893
intro 36894
mp 774 36854 36895
intro 36896
intro 36897
intro 36898
gen 36899
gen 36900
gen 36901
gen 36902
gen 36903
mp 784 36570 36904
intro 36905
* 1 20
+ 145 36907
= 36908 0
= 709 0
= 709 131
refl 710
law 36912
subst 36911 51 1 19422 36913
subst 36910 4065 20 4847 36914
subst 36909 710 20 36915 3321
= 0 36908
= 36908 146
spec 52 8 3321
refl 709
law 36920
subst 36918 708 1 36919 36921
subst 36909 4843 130 14227 36922
subst 36917 709 130 36923 36921
subst 6467 709 20 36916 36924
mp 16744 3321 36925
intro 36926
gen 36927
mp 713 3321 36928
intro 36929
dne 36930
mp 40 3321 36931
intro 36932
gen 36933
mp 716 3321 36934
intro 36935
dne 36936
intro 36937
mp 718 3321 36938
+ 145 708
= 36940 710
imp 36941 92
all 36942
imp 36943 92
imp 36944 92
all 36945
imp 36946 92
+ 20 708
= 36948 710
imp 36949 92
all 36950
imp 36951 92
imp 36952 92
all 36953
imp 36954 92
spec 706 1 3321
spec 36955 8 36956
subst 36947 8 0 3321 36957
intro 36958
mp 719 36939 36959
intro 36960
gen 36961
gen 36962
mp 724 36906 36963
intro 36964
+ 8 36314
+ 8 73
= 36966 36967
imp 36968 92
all 36969
imp 36970 92
spec 703 1 3321
+ 0 36310
= 36973 36973
spec 36969 1 3321
refl 36973
law 36976
mp 36974 36975 36977
intro 36978
mp 36971 36972 36979
intro 36980
gen 36981
gen 36982
mp 707 36965 36983
intro 36984
= 36683 20631
imp 36986 92
all 36987
imp 36988 92
imp 36989 92
all 36990
imp 36991 92
+ 1288 36622
+ 761 8688
= 36993 36994
imp 36995 92
all 36996
imp 36997 92
imp 36998 92
all 36999
imp 37000 92
* 1288 151
+ 1143 37002
= 37003 20631
imp 37004 92
all 37005
imp 37006 92
spec 36999 153 3321
* 1143 153
+ 761 37009
* 1143 28
+ 145 37011
= 37010 37012
spec 37005 28 3321
= 37003 0
+ 761 12995
+ 37016 9722
* 1288 145
+ 1143 37018
+ 37019 9734
= 37020 0
+ 504 9720
+ 37022 9722
+ 761 13050
+ 37024 9734
= 37025 0
+ 20200 9720
+ 761 9734
+ 37028 13050
= 37029 0
+ 20622 9720
+ 36199 13050
= 37032 0
+ 15323 145
+ 8538 37034
* 1288 153
+ 504 37036
= 0 37037
= 37037 0
+ 8538 15323
+ 145 37040
+ 1620 15456
+ 504 37042
= 37043 0
+ 145 15323
+ 8538 37045
+ 504 15456
+ 1620 37047
+ 1620 0
= 37048 37049
spec 13686 15323 13687
refl 37046
law 37052
subst 37050 37045 37034 37051 37053
+ 504 37049
+ 1620 3028
= 37055 37056
spec 13695 8538 13696
spec 37057 15323 37058
subst 37044 37046 37035 37054 37059
= 37037 3028
= 37036 0
* 1143 45
* 1288 656
= 37064 0
+ 7748 9720
+ 20220 13050
= 37067 0
+ 8538 9720
+ 1620 13050
= 37070 37049
spec 8671 20 8672
refl 37069
law 37073
subst 37071 9720 15323 37072 37074
+ 0 13050
= 37067 37076
spec 8671 0 8672
refl 37066
law 37079
subst 37077 7748 8538 37078 37080
subst 37068 37069 37040 37075 37081
* 1288 11
+ 20220 8669
= 37083 37084
* 1321 11
+ 36622 8688
= 37086 37087
all 37088
spec 77 1143 3321
spec 37089 0 37090
spec 37085 20 37091
subst 37065 37066 37040 37082 37092
= 37036 8669
refl 37011
law 37095
subst 37094 28 45 17758 37096
subst 37062 37063 37040 37093 37097
refl 37012
law 37099
subst 37061 37011 37040 37098 37100
subst 37039 37041 37035 37060 37101
subst 37038 37012 37035 37102 37100
+ 8538 145
+ 37104 15323
+ 1620 504
+ 37106 15456
= 37107 0
+ 37106 0
= 37109 37056
* 20 1321
+ 37111 8
+ 37112 0
+ 37111 11
= 37113 37114
all 37115
spec 26 8538 3321
spec 37116 145 37117
spec 37110 15323 37118
subst 37108 37046 37035 37054 37119
+ 37104 9720
+ 37106 13050
= 37122 37109
refl 37121
law 37124
subst 37123 9720 15323 37072 37125
= 37032 37076
= 36199 0
+ 145 8538
spec 13686 8538 13687
= 36199 3028
refl 20622
law 37132
subst 37131 7748 8538 37078 37133
subst 37128 37129 37104 37130 37134
refl 37031
law 37136
subst 37127 20622 37104 37135 37137
subst 37033 37121 37105 37126 37138
subst 37033 37105 37035 37120 37139
subst 37033 37035 37012 37103 37140
= 37029 37076
refl 37027
law 37143
subst 37142 20200 20622 3321 37144
subst 37030 37031 37012 37141 37145
+ 15323 504
+ 1368 37147
= 0 37029
+ 1368 504
+ 37150 15323
* 20 1288
+ 37152 761
+ 37153 15456
= 37154 0
+ 504 15323
+ 1368 37156
+ 761 15456
+ 37152 37158
+ 37152 0
= 37159 37160
spec 7500 15323 7501
refl 37157
law 37163
subst 37161 37156 37147 37162 37164
+ 37153 0
+ 37152 3060
= 37166 37167
+ 13842 8
+ 37169 0
+ 13842 11
= 37170 37171
all 37172
spec 26 1368 3321
spec 37173 504 37174
spec 37168 15323 37175
subst 37155 37157 37148 37165 37176
+ 37150 9720
+ 37153 13050
= 37179 37166
refl 37178
law 37181
subst 37180 9720 15323 37072 37182
= 37028 0
+ 504 1368
spec 7500 1368 7501
= 37028 3060
spec 8671 8 8672
refl 20200
law 37189
subst 37187 9722 1368 37188 37190
subst 37184 37185 37150 37186 37191
subst 37142 20200 37150 37192 37144
subst 37030 37178 37151 37183 37193
subst 37030 37151 37148 37177 37194
subst 37149 37027 37148 37195 37144
+ 37147 1368
+ 15456 761
+ 37198 37152
= 37199 0
+ 15323 37150
+ 15456 37160
+ 37152 16018
= 37202 37203
+ 7335 11
+ 7335 0
+ 8 37206
= 37205 37207
all 37208
spec 37 15323 3321
spec 37209 1368 37210
spec 37204 504 37211
+ 15323 37185
+ 761 37152
+ 15456 37214
= 37215 16018
refl 37213
law 37217
subst 37216 37185 37150 37186 37218
+ 37198 0
+ 15456 3060
= 37220 37221
+ 7335 8
+ 37223 0
= 37224 37205
all 37225
spec 26 15323 3321
spec 37226 504 37227
spec 37222 1368 37228
subst 37200 37213 37201 37219 37229
subst 37200 37201 37148 37212 37230
+ 37147 9722
+ 37198 9734
= 37233 37220
refl 37232
law 37235
subst 37234 9722 1368 37188 37236
+ 0 9734
= 37025 37238
= 37024 0
= 37024 3060
refl 37022
law 37242
subst 37241 9720 15323 37072 37243
subst 37240 37156 37147 37162 37244
refl 37023
law 37246
subst 37239 37022 37147 37245 37247
subst 37026 37232 37197 37237 37248
subst 37026 37197 37148 37231 37249
subst 37026 37148 37027 37196 37250
subst 37026 37027 37012 37146 37251
= 37020 37238
refl 37017
law 37254
subst 37253 37016 37022 3321 37255
subst 37021 37023 37012 37252 37256
+ 15086 761
+ 1368 37258
= 0 37020
+ 37258 1368
+ 4684 1143
+ 37262 37152
= 37263 0
+ 1368 761
+ 15086 37265
+ 4684 37160
+ 4684 0
+ 37152 37268
= 37267 37269
* 504 1321
+ 37271 11
+ 37271 0
+ 8 37273
= 37272 37274
all 37275
spec 37 15086 3321
spec 37276 1368 37277
spec 37270 761 37278
+ 761 1368
+ 15086 37280
+ 1143 37152
+ 4684 37282
= 37283 37268
spec 8553 1368 8554
refl 37281
law 37286
subst 37284 37280 37265 37285 37287
+ 37262 0
+ 4684 7488
= 37289 37290
+ 37271 8
+ 37292 0
= 37293 37272
all 37294
spec 26 15086 3321
spec 37295 761 37296
spec 37291 1368 37297
subst 37264 37281 37266 37288 37298
subst 37264 37266 37259 37279 37299
+ 37258 9722
+ 37262 9734
= 37302 37289
refl 37301
law 37304
subst 37303 9722 1368 37188 37305
= 37019 0
+ 761 15086
spec 8553 15086 8554
= 37019 7488
spec 8671 130 8672
refl 37016
law 37312
subst 37310 12995 15086 37311 37313
subst 37307 37308 37258 37309 37314
subst 37253 37016 37258 37315 37255
subst 37021 37301 37261 37306 37316
subst 37021 37261 37259 37300 37317
subst 37260 37017 37259 37318 37255
+ 1368 15086
+ 761 37320
+ 37152 4684
+ 1143 37322
= 37323 0
+ 1368 37308
+ 1143 4684
+ 37152 37326
= 37327 37160
refl 37325
law 37329
subst 37328 37308 37258 37309 37330
+ 1143 37160
+ 37152 7488
= 37332 37333
+ 1288 11
+ 8 5808
= 37335 37336
all 37337
spec 37 761 3321
spec 37338 1368 37339
spec 37334 15086 37340
subst 37324 37325 37259 37331 37341
= 37003 7488
= 37002 0
* 1143 656
* 1288 594
= 37346 0
+ 9722 12995
+ 9734 37018
= 37349 0
+ 1368 12995
+ 37152 37018
= 37352 37160
refl 37351
law 37354
subst 37353 12995 15086 37311 37355
+ 0 37018
= 37349 37357
refl 37348
law 37359
subst 37358 9722 1368 37188 37360
subst 37350 37351 37320 37356 37361
* 1288 28
+ 9734 8669
= 37363 37364
spec 37089 8 37090
spec 37365 130 37366
subst 37347 37348 37320 37362 37367
= 37002 8669
spec 14218 8 14219
refl 37009
law 37371
subst 37369 153 656 37370 37372
subst 37344 37345 37320 37368 37373
refl 37010
law 37375
subst 37343 37009 37320 37374 37376
subst 37015 37321 37259 37342 37377
subst 37015 37259 37017 37319 37378
subst 37015 37017 37012 37257 37379
mp 37013 37014 37380
intro 37381
mp 37007 37008 37382
intro 37383
mp 37001 3321 37384
intro 37385
gen 37386
mp 20625 3321 37387
intro 37388
dne 37389
mp 36992 3321 37390
intro 37391
gen 37392
mp 20628 3321 37393
intro 37394
dne 37395
mp 36875 3321 37396
intro 37397
gen 37398
mp 611 3321 37399
intro 37400
dne 37401
mp 36868 3321 37402
intro 37403
gen 37404
mp 614 3321 37405
intro 37406
dne 37407
intro 37408
intro 37409
gen 37410
gen 37411
gen 37412
gen 37413
mp 697 36985 37414
intro 37415
= 525 4986
imp 37417 92
all 37418
imp 37419 92
imp 37420 139
imp 691 37421
= 187 5169
imp 37423 92
all 37424
imp 37425 92
imp 37426 126
imp 35865 37427
all 37428
spec 664 20 3321
spec 37429 8 37430
spec 37422 0 37431
mp 485 37432 3321
= 131 656
imp 37434 92
all 37435
imp 37436 92
imp 1234 10095
imp 28911 37438
spec 27156 20 27157
spec 37439 45 37440
mp 669 37441 3321
spec 37435 0 3321
mp 4057 37443 17758
intro 37444
mp 37437 37442 37445
mp 660 37433 37446
mp 126 19376 37447
= 10 597
imp 37449 92
all 37450
imp 37451 92
= 187 4986
imp 37453 92
all 37454
imp 37455 92
imp 37456 126
imp 684 37457
spec 37429 0 37430
spec 37458 8 37459
= 35982 20181
imp 37461 92
all 37462
imp 37463 92
imp 37464 92
all 37465
imp 37466 92
imp 691 37467
= 20258 20614
imp 37469 92
all 37470
imp 37471 92
imp 37472 92
all 37473
imp 37474 92
imp 35865 37475
all 37476
spec 497 20 3321
spec 37477 8 37478
spec 37468 0 37479
mp 485 37480 3321
mp 494 37460 37481
= 131 597
imp 37483 92
all 37484
imp 37485 92
spec 19988 30855 19989
mp 286 37487 3321
= 21 30855
spec 37484 8 3321
spec 4308 8 4309
mp 37489 37490 37491
intro 37492
mp 37486 37488 37493
mp 37452 37482 37494
mp 222 37448 37495
intro 37496
intro 37497
intro 37498
gen 37499
gen 37500
gen 37501
mp 675 37416 37502
intro 37503
= 17796 20
imp 37505 92
all 37506
imp 37507 92
= 525 594
imp 37509 92
all 37510
imp 37511 92
+ 594 0
= 37513 8
imp 37514 92
all 37515
imp 37516 92
imp 37517 10095
imp 37512 37518
spec 27156 45 27157
spec 37519 8 37520
mp 660 37521 3321
imp 204 37517
imp 684 37523
+ 14589 0
= 37525 8
imp 37526 92
all 37527
imp 37528 92
imp 204 37529
imp 35865 37530
all 37531
spec 654 20 3321
spec 37532 0 37533
spec 37524 8 37534
mp 494 37535 37481
imp 936 286
spec 500 8 3321
spec 37537 0 37538
mp 218 37539 3321
mp 369 37536 37540
mp 37508 37522 37541
mp 28145 28146 37542
intro 37543
dne 37544
intro 37545
intro 37546
gen 37547
gen 37548
gen 37549
mp 665 37504 37550
intro 37551
imp 10095 139
imp 5604 37553
spec 30418 9 30419
spec 37554 0 37555
spec 120 8 3321
mp 29907 37556 37557
mp 204 37558 3321
+ 130 145
+ 37560 0
= 37561 20
imp 37562 92
all 37563
imp 37564 92
= 177 20
imp 37566 92
all 37567
imp 37568 92
= 37561 153
imp 37570 92
all 37571
imp 37572 92
+ 145 504
+ 37574 0
= 37575 151
imp 37576 92
all 37577
imp 37578 92
= 152 8
imp 37580 92
all 37581
imp 37582 92
= 37575 8
imp 37584 92
all 37585
imp 37586 92
imp 37583 37587
imp 37579 37588
+ 504 761
+ 37590 0
= 37591 20
imp 37592 92
all 37593
imp 37594 92
= 37591 8
imp 37596 92
all 37597
imp 37598 92
imp 126 37599
imp 37595 37600
all 37601
spec 143 597 3321
spec 37602 28 37603
spec 37589 8 37604
= 37575 4190
imp 37606 92
all 37607
imp 37608 92
imp 5622 37609
imp 5282 37610
= 28948 1108
imp 37612 92
all 37613
imp 37614 92
imp 126 37615
imp 5286 37616
all 37617
= 3060 130
imp 37619 92
all 37620
imp 37621 92
+ 30704 0
= 37623 153
imp 37624 92
all 37625
imp 37626 92
imp 126 37627
imp 37622 37628
all 37629
all 37630
spec 162 20 3321
spec 37631 20 37632
spec 37618 130 37633
spec 37611 0 37634
mp 19871 37635 32419
imp 210 5622
imp 12798 37637
spec 592 130 3321
spec 37638 0 37639
+ 151 598
= 607 37641
imp 37642 92
all 37643
imp 37644 92
imp 37645 92
all 37646
imp 37647 92
imp 37648 6909
imp 6909 37648
imp 37650 92
imp 37649 37651
+ 7817 764
= 763 37653
imp 37654 92
all 37655
imp 37656 92
imp 37657 92
all 37658
imp 37659 92
imp 37660 12798
imp 12798 37660
imp 37662 92
imp 37661 37663
imp 37664 92
+ 629 7748
= 20401 37666
imp 37667 92
all 37668
imp 37669 92
imp 37670 92
all 37671
imp 37672 92
= 764 8
imp 37674 92
all 37675
imp 37676 92
imp 37673 37677
imp 37677 37673
imp 37679 92
imp 37678 37680
imp 37681 92
all 37682
spec 644 130 3321
spec 37683 20 37684
spec 37665 0 37685
mp 37649 3321 3321
intro 37687
intro 37688
mp 37652 37686 37689
intro 37690
dne 37691
= 0 153
subst 37693 28 8 3321 18127
subst 20396 8 28 37694 3321
mp 37648 37692 37695
mp 6909 37640 37696
mp 210 37697 3321
mp 1234 37636 37698
mp 37573 37605 37699
= 153 0
imp 37701 37583
spec 128 28 3321
spec 37702 8 37703
mp 123 37704 3321
mp 37569 37700 37705
intro 37706
imp 5612 25827
spec 207 20 3321
spec 37708 8 37709
mp 10091 37710 3321
= 4843 0
= 4843 131
subst 37713 1 0 3769 13432
subst 37712 28 8 3321 37714
subst 4985 4065 8 37715 13433
mp 40 37711 37716
intro 37717
mp 210 37707 37718
mp 37565 3321 37719
intro 37720
gen 37721
mp 125 37559 37722
intro 37723
dne 37724
intro 37725
intro 37726
gen 37727
gen 37728
gen 37729
mp 655 37552 37730
intro 37731
imp 36237 6909
spec 473 20 3321
spec 37733 0 37734
+ 629 475
+ 4843 477
= 37736 37737
imp 37738 92
all 37739
imp 37740 92
imp 37741 92
all 37742
imp 37743 92
+ 597 595
+ 4065 598
= 37745 37746
imp 37747 92
all 37748
imp 37749 92
imp 37750 92
all 37751
imp 37752 92
= 676 36072
imp 37754 92
all 37755
imp 37756 92
imp 37757 92
all 37758
imp 37759 92
imp 37753 37760
+ 594 762
+ 597 764
= 37762 37763
imp 37764 92
all 37765
imp 37766 92
imp 37767 92
all 37768
imp 37769 92
imp 37770 20621
all 37771
+ 594 9722
+ 597 7748
= 37773 37774
imp 37775 92
all 37776
imp 37777 92
imp 37778 92
all 37779
imp 37780 92
= 36571 20201
imp 37782 92
all 37783
imp 37784 92
imp 37785 92
all 37786
imp 37787 92
imp 37781 37788
all 37789
all 37790
spec 619 20 3321
spec 37791 0 37792
spec 37772 1 37793
spec 37761 8 37794
+ 24063 595
= 37796 677
imp 37797 92
all 37798
imp 37799 92
imp 37800 92
all 37801
imp 37802 92
subst 17738 4063 8 4069 17741
refl 11
law 37805
spec 37468 11 37479
mp 637 37807 3321
subst 37467 11 11 37806 37808
subst 37803 8 4063 37804 37809
mp 37744 37795 37810
mp 35978 37735 37811
intro 37812
mp 638 3321 37813
= 37736 487
imp 37815 92
all 37816
imp 37817 92
imp 37818 92
all 37819
imp 37820 92
+ 24063 598
= 35982 37822
imp 37823 92
all 37824
imp 37825 92
imp 37826 92
all 37827
imp 37828 92
imp 37803 37829
spec 37477 11 37478
spec 37830 8 37831
+ 14223 598
= 35982 37833
imp 37834 92
all 37835
imp 37836 92
imp 37837 92
all 37838
imp 37839 92
imp 37760 37753
imp 20621 37770
all 37842
imp 37788 37781
all 37844
all 37845
spec 624 20 3321
spec 37846 0 37847
spec 37843 1 37848
spec 37841 8 37849
spec 36238 0 36239
mp 448 37851 3321
mp 35978 37850 37852
subst 37840 11 11 37806 37853
subst 37803 4063 8 4069 37854
mp 37821 37832 37855
intro 37856
mp 639 37814 37857
intro 37858
gen 37859
gen 37860
gen 37861
mp 645 37732 37862
intro 37863
= 476 35971
imp 37865 92
all 37866
imp 37867 92
imp 37868 92
all 37869
imp 37870 92
* 130 1
+ 20 37872
= 37873 460
imp 37874 92
all 37875
imp 37876 92
spec 37869 1 3321
= 36966 20305
spec 37875 0 3321
= 37873 0
= 166 0
+ 1 166
= 0 37883
= 37883 0
+ 1 4199
spec 6 4199 3321
= 37883 5
refl 20305
law 37889
subst 37888 73 4199 19534 37890
subst 37885 37886 4199 37887 37891
subst 37884 20305 4199 37892 37890
subst 37882 4199 20305 37893 19534
subst 19533 73 8 3321 19536
subst 546 73 20305 37894 37895
= 37873 28
mul0 20
law 37898
refl 36966
law 37900
subst 37897 36314 1 37899 37901
subst 37881 4063 8 4069 37902
subst 37881 8 20305 37896 37903
mp 37879 37880 37904
intro 37905
mp 37877 37878 37906
intro 37907
mp 37871 3321 37908
intro 37909
gen 37910
mp 470 3321 37911
intro 37912
dne 37913
intro 37914
gen 37915
gen 37916
mp 628 37864 37917
intro 37918
+ 13707 762
+ 37560 764
= 37920 37921
imp 37922 92
all 37923
imp 37924 92
imp 37925 92
all 37926
imp 37927 92
+ 12200 9722
+ 37574 7748
= 37929 37930
imp 37931 92
all 37932
imp 37933 92
imp 37934 92
all 37935
imp 37936 92
+ 13707 19746
= 37938 37921
imp 37939 92
all 37940
imp 37941 92
spec 37935 8 3321
spec 37940 0 3321
= 37938 0
+ 20 607
+ 130 20658
= 37947 0
+ 20 608
+ 130 20189
= 37950 0
+ 8823 597
+ 37560 762
= 0 37953
= 37953 0
+ 597 8823
+ 37560 1550
= 37957 0
+ 20 31184
+ 130 30781
+ 1550 131
= 37960 37961
spec 4286 8823 4287
spec 37962 130 37963
+ 20 31244
+ 130 31246
= 37966 131
refl 37965
law 37968
subst 37967 31244 31184 31249 37969
= 37561 23964
spec 13730 130 13731
spec 37971 8823 37972
subst 37958 37965 37959 37970 37973
subst 37958 37959 37952 37964 37974
= 37953 37561
refl 599
law 37977
subst 37976 598 8823 31317 37978
subst 37955 37956 37952 37975 37979
subst 37954 599 37952 37980 37978
= 37950 131
= 20189 146
subst 37983 598 8823 31317 20784
subst 20660 31244 31184 31249 37984
refl 37949
law 37986
subst 37982 608 31184 37985 37987
subst 37951 37959 37952 37964 37988
subst 37951 37952 599 37981 37989
= 37947 131
refl 37946
law 37992
subst 37991 607 608 3321 37993
subst 37948 37949 599 37990 37994
+ 1450 594
= 0 37947
+ 1450 145
+ 20 37998
+ 130 14941
+ 14938 131
= 38000 38001
spec 4286 1450 4287
spec 38002 145 38003
+ 145 1450
spec 13686 1450 13687
= 20658 3028
spec 8568 8 8569
refl 607
law 38009
subst 38007 595 1450 38008 38010
subst 20659 38005 37998 38006 38011
subst 37991 607 37998 38012 37993
subst 37948 37999 37996 38004 38013
subst 37997 37946 37996 38014 37993
+ 594 1450
+ 13707 14938
= 38017 0
+ 20 38005
+ 504 14938
+ 130 38020
= 38021 131
refl 38019
law 38023
subst 38022 38005 37998 38006 38024
spec 13727 1450 13732
subst 38018 38019 37999 38025 38026
subst 38018 37999 37996 38004 38027
= 37938 13725
refl 596
law 38030
subst 38029 595 1450 38008 38031
subst 37945 38016 37996 38028 38032
subst 37945 37996 37946 38015 38033
subst 37945 37946 599 37995 38034
mp 600 37944 38035
intro 38036
mp 37942 37943 38037
intro 38038
mp 37937 3321 38039
intro 38040
gen 38041
mp 611 3321 38042
intro 38043
dne 38044
mp 37928 3321 38045
intro 38046
gen 38047
mp 614 3321 38048
intro 38049
dne 38050
intro 38051
gen 38052
gen 38053
gen 38054
gen 38055
mp 625 37919 38056
intro 38057
= 20658 765
imp 38059 92
all 38060
imp 38061 92
spec 36678 8 3321
spec 38060 0 3321
= 37946 37949
+ 0 20658
+ 0 20189
= 38066 38067
= 20658 20189
imp 38068 38069
+ 0 37016
= 38071 16
= 37016 8
imp 38072 38073
all 38074
spec 49 607 3321
spec 38075 608 38076
spec 38070 20 38077
= 0 37950
subst 38079 37949 37952 37989 37987
subst 37955 37952 37949 38080 37980
subst 37945 599 37949 38081 3321
= 0 37938
subst 38083 596 37996 38033 38031
subst 37948 37996 596 38084 38014
subst 37948 596 37949 38082 38085
mp 38065 38078 38086
mp 609 38064 38087
intro 38088
mp 38062 38063 38089
intro 38090
mp 36680 3321 38091
intro 38092
gen 38093
mp 602 3321 38094
intro 38095
dne 38096
mp 772 3321 38097
intro 38098
gen 38099
mp 605 3321 38100
intro 38101
dne 38102
intro 38103
gen 38104
gen 38105
gen 38106
gen 38107
mp 620 38058 38108
intro 38109
+ 166 0
= 38111 20
imp 38112 92
all 38113
imp 38114 92
= 131 166
imp 38116 92
all 38117
imp 38118 92
= 146 164
imp 38120 92
all 38121
imp 38122 92
= 165 8
imp 38124 92
all 38125
imp 38126 92
imp 38127 1234
imp 38123 38128
spec 5625 73 5626
spec 38129 8 38130
= 146 475
imp 38132 92
all 38133
imp 38134 92
imp 256 38135
spec 588 20 3321
spec 38136 0 38137
mp 209 3321 3774
intro 38139
mp 3695 3748 38140
mp 256 38138 38141
mp 38119 38131 38142
imp 37882 38127
spec 128 73 3321
spec 38144 8 38145
mp 468 38146 3321
mp 38115 38143 38147
intro 38148
= 166 346
subst 38150 0 1 3321 19536
subst 37882 36314 1 37899 38151
subst 546 73 1 38152 37895
mp 302 3321 38153
intro 38154
mp 210 38149 38155
mp 135 3321 38156
intro 38157
gen 38158
mp 470 3321 38159
intro 38160
dne 38161
intro 38162
intro 38163
gen 38164
gen 38165
mp 593 38110 38166
intro 38167
+ 4311 0
= 38169 72
imp 38170 92
all 38171
imp 38172 92
= 28 4311
imp 38174 92
all 38175
imp 38176 92
= 131 4313
imp 38178 92
all 38179
imp 38180 92
+ 4313 0
= 38182 8
imp 38183 92
all 38184
imp 38185 92
imp 38186 139
imp 38181 38187
spec 30418 6330 30419
spec 38188 62 38189
= 8 6330
spec 12078 6330 12079
= 0 4311
refl 6330
law 38194
subst 38193 6330 8 13413 38195
mp 38191 38192 38196
mp 38177 38190 38197
= 38182 166
imp 38199 92
all 38200
imp 38201 92
imp 256 38202
imp 19871 38203
= 165 475
imp 38205 92
all 38206
imp 38207 92
imp 126 38208
imp 5282 38209
all 38210
= 3028 130
imp 38212 92
all 38213
imp 38214 92
+ 19739 0
= 38216 166
imp 38217 92
all 38218
imp 38219 92
imp 126 38220
imp 38215 38221
all 38222
all 38223
spec 175 8 3321
spec 38224 8 38225
spec 38211 54 38226
spec 38204 0 38227
mp 19867 38228 19893
mp 256 38229 3321
mp 38173 38198 38230
intro 38231
gen 38232
gen 38233
mp 589 38168 38234
intro 38235
= 38111 145
imp 38237 92
imp 311 38238
imp 38239 92
imp 38240 92
all 38241
imp 38242 92
imp 307 38243
imp 38244 92
imp 5566 38245
imp 38246 92
imp 38247 92
all 38248
imp 35166 92
imp 286 38250
imp 38251 92
imp 38252 92
all 38253
imp 38254 92
imp 334 38255
imp 38256 92
imp 330 38257
imp 38258 92
imp 38259 92
all 38260
imp 38261 92
spec 342 20 3321
spec 38262 8 38263
= 476 35995
imp 38265 92
all 38266
imp 38267 92
imp 38268 92
all 38269
imp 38270 92
spec 38269 0 3321
+ 130 36314
= 36967 38273
spec 573 1 3321
= 459 0
+ 166 20
= 38277 0
+ 145 37872
= 0 38279
= 38279 0
= 38279 146
refl 38273
law 38283
subst 38282 36314 1 37899 38284
subst 38281 4843 130 14227 38285
subst 38280 38273 130 38286 38284
= 165 504
imp 38288 92
imp 539 38289
imp 38290 92
imp 38291 92
all 38292
imp 38293 92
imp 1001 38294
imp 38295 92
imp 36285 38296
imp 38297 92
imp 2315 3467
= 36030 504
imp 38300 92
all 38301
imp 38302 92
imp 38303 92
imp 311 38304
imp 38305 92
imp 1001 38306
imp 38307 92
imp 38299 38308
imp 38309 92
imp 38310 38237
imp 38298 38311
imp 725 302
= 38216 761
imp 38314 92
imp 30655 38315
imp 38316 92
imp 38317 92
all 38318
imp 38319 92
imp 731 38320
imp 38321 92
imp 38313 38322
imp 38323 92
imp 725 4994
= 749 761
imp 38326 92
all 38327
imp 38328 92
imp 38329 92
imp 539 38330
imp 38331 92
imp 731 38332
imp 38333 92
imp 38325 38334
imp 38335 92
imp 38336 541
imp 38324 38337
all 38338
= 313 1143
imp 38340 92
imp 311 38341
imp 38342 92
imp 38343 92
all 38344
imp 38345 92
imp 307 38346
imp 38347 92
imp 303 38348
imp 38349 92
imp 301 5029
= 347 1143
imp 38352 92
all 38353
imp 38354 92
imp 38355 92
imp 286 38356
imp 38357 92
imp 307 38358
imp 38359 92
imp 38351 38360
imp 38361 92
= 287 761
imp 38362 38363
imp 38350 38364
all 38365
all 38366
spec 569 130 3321
spec 38367 20 38368
spec 38339 0 38369
spec 38312 8 38370
mp 38247 38371 3321
mp 797 38372 3321
subst 38278 130 38273 38287 38373
+ 4199 8
= 0 38277
= 38277 45
refl 370
law 38378
subst 38377 73 4199 19534 38379
subst 38376 370 38375 38380 38379
+ 8 4199
spec 4057 4199 4058
= 459 28
refl 36967
law 38385
subst 38384 73 4199 19534 38386
subst 38276 38382 38375 38383 38387
subst 38276 38375 370 38381 38388
subst 38276 370 38273 38374 38389
mp 38274 38275 38390
intro 38391
mp 575 38272 38392
intro 38393
mp 38271 3321 38394
intro 38395
gen 38396
mp 38249 38264 38397
intro 38398
dne 38399
intro 38400
gen 38401
gen 38402
gen 38403
mp 582 38236 38404
intro 38405
+ 530 0
= 38407 504
imp 38408 92
imp 539 38409
imp 38410 92
imp 38411 92
all 38412
imp 38413 92
imp 1001 38414
imp 38415 92
imp 5275 38416
imp 38417 92
imp 38310 317
imp 38418 38419
imp 1001 38420
imp 38336 544
imp 38324 38422
imp 731 38423
all 38424
imp 38363 92
imp 286 38426
imp 38427 92
imp 38362 38428
imp 38350 38429
imp 307 38430
all 38431
all 38432
spec 563 130 3321
spec 38433 20 38434
spec 38425 8 38435
spec 38421 0 38436
mp 307 38437 5961
mp 324 38438 3321
mp 358 38439 3321
mp 288 3321 3321
intro 38441
intro 38442
mp 290 38440 38443
intro 38444
dne 38445
mp 288 3321 38446
intro 38447
= 1078 0
spec 6 0 3321
= 1078 16
= 312 0
= 312 4199
subst 38453 20 1 3321 19349
subst 38452 708 1 36919 38454
refl 287
law 38456
subst 38451 72 1 38455 38457
subst 38449 5 0 38450 38458
subst 38449 0 130 36548 38459
mp 288 3321 38460
intro 38461
mp 2102 38448 38462
intro 38463
dne 38464
intro 38465
intro 38466
gen 38467
gen 38468
gen 38469
gen 38470
mp 570 38406 38471
intro 38472
mp 321 3321 3321
intro 38474
intro 38475
mp 323 3321 38476
intro 38477
dne 38478
mp 307 38479 3321
= 1078 145
imp 38481 92
imp 2321 38482
imp 38483 92
+ 3787 0
= 38485 761
imp 38486 92
imp 30655 38487
imp 38488 92
imp 2316 92
imp 4985 38490
= 19337 504
imp 38492 92
imp 735 38493
imp 38494 92
+ 3787 20
= 38496 761
imp 38497 92
imp 3168 38498
imp 38499 92
imp 36368 36409
imp 38500 38501
= 503 1143
imp 38503 92
all 38504
imp 38505 92
+ 3899 130
= 38507 1143
imp 38508 92
imp 38506 38509
imp 38510 92
imp 30097 25827
imp 38512 92
imp 36387 38513
imp 38511 38514
all 38515
+ 3271 20
= 38517 1288
imp 38518 92
imp 1746 38519
imp 38520 92
imp 8506 547
imp 38522 92
imp 36407 38523
imp 38521 38524
all 38525
all 38526
spec 36432 130 36448
spec 38527 8 38528
spec 38516 0 38529
spec 38502 20 38530
mp 38495 38531 3321
mp 36347 38532 3321
mp 2316 3321 3321
intro 38534
intro 38535
mp 38491 38533 38536
intro 38537
dne 38538
subst 38489 8 20 38539 3321
intro 38540
mp 36347 38541 36464
mp 535 3321 38542
intro 38543
gen 38544
mp 36341 3321 38545
intro 38546
dne 38547
intro 38548
mp 36342 38549 36478
intro 38550
mp 2321 38551 36486
intro 38552
mp 1001 36498 3321
mp 36345 38553 38554
intro 38555
mp 314 3321 3321
intro 38557
intro 38558
mp 316 3321 38559
intro 38560
dne 38561
mp 314 38556 38562
intro 38563
mp 311 3321 3321
intro 38565
intro 38566
mp 316 3321 38567
intro 38568
dne 38569
mp 311 38564 38570
intro 38571
mp 317 38572 3321
mp 38484 3321 38573
intro 38574
gen 38575
mp 319 38480 38576
intro 38577
dne 38578
intro 38579
intro 38580
intro 38581
gen 38582
gen 38583
gen 38584
gen 38585
mp 564 38473 38586
intro 38587
spec 257 145 3321
spec 35937 145 35938
mp 5554 38590 35943
intro 36462
intro 38592
mp 534 3321 38593
intro 38594
dne 38595
mp 529 38591 38596
mp 731 38589 38597
= 145 20
imp 545 92
imp 38599 38600
imp 38601 92
* 211 145
+ 38603 130
= 38604 761
imp 38605 92
imp 25835 38606
imp 38607 92
* 211 20
+ 38609 8
= 38610 761
imp 38611 92
imp 191 38612
imp 38613 92
imp 29119 6073
imp 6060 38615
spec 232 145 3321
spec 38616 20 38617
= 525 186
imp 38619 92
all 38620
imp 38621 92
+ 11796 20
= 38623 1143
+ 61 145
= 38625 1143
imp 38626 1005
imp 38624 38627
imp 38622 38628
= 503 264
imp 38630 92
all 38631
imp 38632 92
+ 7082 130
= 38634 1288
+ 25176 504
= 38636 1288
imp 38637 222
imp 38635 38638
imp 38633 38639
all 38640
= 2117 502
imp 38642 92
all 38643
imp 38644 92
+ 3150 145
= 38646 1321
= 1186 1321
imp 38648 222
imp 38647 38649
imp 38645 38650
all 38651
all 38652
= 511 3073
= 514 3073
imp 38655 222
imp 38654 38656
imp 509 38657
all 38658
all 38659
all 38660
all 38661
spec 523 761 3321
spec 38662 0 38663
spec 30170 8 38664
spec 38653 130 38665
spec 38641 20 38666
spec 38629 145 38667
mp 191 38668 3321
mp 38611 38669 3321
mp 38605 38670 3321
mp 38215 38618 38671
= 2117 186
imp 38673 92
all 38674
imp 38675 92
+ 21431 145
= 38677 1143
+ 61 20
= 38679 1143
imp 38680 29119
imp 38678 38681
imp 38676 38682
= 2753 264
imp 38684 92
all 38685
imp 38686 92
+ 7082 504
= 38688 1288
+ 25176 130
= 38690 1288
imp 38691 222
imp 38689 38692
imp 38687 38693
all 38694
= 5846 502
imp 38696 92
all 38697
imp 38698 92
+ 3150 761
= 38700 1321
imp 38701 38649
imp 38699 38702
all 38703
all 38704
spec 30170 130 38664
spec 38705 8 38706
spec 38695 145 38707
spec 38683 20 38708
mp 25835 38709 3321
mp 38605 38710 3321
mp 38611 38711 3321
mp 30409 38672 38712
mp 38599 3321 38713
+ 38603 8
= 38604 38715
= 4987 45
imp 38717 38599
spec 30099 8 30100
spec 38718 38603 38719
= 38677 0
= 38623 38679
subst 4994 145 20 38713 8489
refl 38610
law 38724
subst 38722 20 145 38723 38725
= 0 38623
subst 38727 38610 761 3321 38725
subst 28639 38610 38715 38726 38728
subst 38721 761 38715 38729 3321
mp 38716 38720 38730
mp 545 38714 38731
intro 38732
intro 38733
mp 38611 3321 3321
intro 38735
intro 38736
mp 38613 3321 38737
intro 38738
dne 38739
mp 38611 38734 38740
intro 38741
mp 191 3321 3321
intro 38743
intro 38744
mp 38613 3321 38745
intro 38746
dne 38747
mp 191 38742 38748
intro 38749
+ 1663 20
= 38751 1143
imp 38752 92
imp 10095 38753
imp 38754 92
subst 38755 504 211 3321 3321
mp 38614 38750 38756
intro 38757
mp 38605 3321 3321
intro 38759
intro 38760
mp 38607 3321 38761
intro 38762
dne 38763
mp 38605 38758 38764
intro 38765
mp 25835 3321 3321
intro 38767
intro 38768
mp 38607 3321 38769
intro 38770
dne 38771
mp 25835 38766 38772
intro 38773
+ 8823 145
= 38775 1143
imp 38776 92
imp 10871 38777
imp 38778 92
subst 38779 504 211 3321 3321
mp 38608 38774 38780
mp 38602 3321 38781
intro 38782
gen 38783
mp 8002 38598 38784
intro 38785
dne 38786
intro 38787
intro 38788
gen 38789
gen 38790
gen 38791
gen 38792
gen 38793
gen 38794
mp 557 38588 38795
intro 38796
s 30103
+ 38798 0
= 38799 30103
imp 38800 92
all 38801
imp 38802 92
spec 199 511 3321
+ 30116 0
= 38805 30103
imp 38806 92
all 38807
imp 38808 92
= 38799 30116
imp 38810 92
all 38811
imp 38812 92
+ 27277 504
s 38814
+ 38815 0
+ 14261 145
= 38816 38817
imp 38818 92
all 38819
imp 38820 92
+ 38817 0
= 38822 8
imp 38823 92
all 38824
imp 38825 92
= 38816 8
imp 38827 92
all 38828
imp 38829 92
imp 38826 38830
imp 38821 38831
* 3513 145
+ 38833 761
s 38834
+ 38835 0
= 38836 20
imp 38837 92
all 38838
imp 38839 92
= 38836 8
imp 38841 92
all 38842
imp 38843 92
imp 126 38844
imp 38840 38845
all 38846
s 511
spec 143 38848 3321
spec 38847 514 38849
spec 38832 511 38850
+ 5287 505
+ 38852 0
= 38853 30116
imp 38854 92
all 38855
imp 38856 92
= 38799 38852
imp 38858 92
all 38859
imp 38860 92
+ 27277 1403
= 38816 38862
imp 38863 92
all 38864
imp 38865 92
+ 38862 0
= 38867 8
imp 38868 92
all 38869
imp 38870 92
imp 38871 38830
imp 38866 38872
+ 510 502
spec 38847 38874 38849
spec 38873 514 38875
+ 5287 502
+ 38877 0
= 38878 38852
imp 38879 92
all 38880
imp 38881 92
= 38799 38877
imp 38883 92
all 38884
imp 38885 92
+ 27277 505
= 38816 38887
imp 38888 92
all 38889
imp 38890 92
+ 38887 0
= 38892 8
imp 38893 92
all 38894
imp 38895 92
imp 38896 38830
imp 38891 38897
+ 510 264
spec 38847 38899 38849
spec 38898 38874 38900
= 38848 38899
= 38798 0
imp 38903 38830
spec 128 38848 3321
spec 38904 38899 38905
= 0 38877
addS 510 130
law 38908
refl 38899
law 38910
subst 38907 38899 38848 38909 38911
mp 38902 38906 38912
mp 38886 38901 38913
+ 5287 0
= 38915 5287
imp 38916 92
all 38917
imp 38918 92
+ 27277 0
= 38920 27277
imp 38921 92
all 38922
imp 38923 92
+ 27277 8
= 38892 38925
imp 38926 92
all 38927
imp 38928 92
imp 10871 38929
imp 38924 38930
+ 38833 0
= 38932 38833
imp 38933 92
all 38934
imp 38935 92
+ 38833 20
+ 38937 0
+ 38833 8
= 38938 38939
imp 38940 92
all 38941
imp 38942 92
imp 126 38943
imp 38936 38944
all 38945
+ 10361 0
= 38947 130
imp 38948 92
all 38949
imp 38950 92
+ 10361 20
+ 38952 0
= 38953 153
imp 38954 92
all 38955
imp 38956 92
imp 126 38957
imp 38951 38958
all 38959
all 38960
spec 162 510 3321
spec 38961 510 38962
spec 38946 264 38963
spec 38931 502 38964
spec 110 510 3321
mp 38919 38965 38966
mp 509 38967 3321
mp 38882 38914 38968
mp 38861 38876 38969
+ 1505 0
= 38971 30116
imp 38972 92
all 38973
imp 38974 92
= 38853 1505
imp 38976 92
all 38977
imp 38978 92
= 38867 14261
imp 38980 92
all 38981
imp 38982 92
= 14262 8
imp 38984 92
all 38985
imp 38986 92
imp 38987 38871
imp 38983 38988
+ 38833 3513
+ 38990 0
= 38991 20
imp 38992 92
all 38993
imp 38994 92
= 38991 8
imp 38996 92
all 38997
imp 38998 92
imp 126 38999
imp 38995 39000
all 39001
spec 143 38874 3321
spec 39002 513 39003
spec 38989 514 39004
* 505 186
+ 39006 0
= 39007 1505
imp 39008 92
all 39009
imp 39010 92
= 38853 39006
imp 39012 92
all 39013
imp 39014 92
* 1403 264
= 38867 39016
imp 39017 92
all 39018
imp 39019 92
+ 39016 0
= 39021 8
imp 39022 92
all 39023
imp 39024 92
imp 39025 38871
imp 39020 39026
* 502 9
spec 39002 39028 39003
spec 39027 513 39029
= 38874 39028
= 38852 0
imp 39032 38871
spec 128 38874 3321
spec 39033 39028 39034
= 0 39006
mulS 502 8
law 39037
refl 39028
law 39039
subst 39036 39028 38874 39038 39040
mp 39031 39035 39041
mp 39015 39030 39042
= 39021 2168
imp 39044 92
all 39045
imp 39046 92
imp 10095 39047
imp 27276 39048
= 5846 3513
imp 39050 92
all 39051
imp 39052 92
= 14274 3514
imp 39054 92
all 39055
imp 39056 92
imp 126 39057
imp 39053 39058
all 39059
= 5859 130
imp 39061 92
all 39062
imp 39063 92
+ 18203 0
= 39065 166
imp 39066 92
all 39067
imp 39068 92
imp 126 39069
imp 39064 39070
all 39071
all 39072
spec 175 502 3321
spec 39073 502 39074
spec 39060 9 39075
spec 39049 0 39076
mp 27272 39077 27310
mp 204 39078 3321
mp 39011 39043 39079
mp 38979 39005 39080
= 514 514
spec 38973 20 3321
mp 39082 39083 30224
intro 39084
mp 38975 39081 39085
mp 38857 38970 39086
mp 38813 38851 39087
= 514 511
= 30116 0
imp 39090 38826
spec 128 514 3321
spec 39091 511 39092
= 0 30103
refl 511
law 39095
subst 39094 511 504 3321 39096
subst 39090 504 511 39097 3321
mp 39089 39093 39098
mp 38809 39088 39099
mp 38803 38804 39100
intro 39101
mp 204 39102 35512
intro 39103
dne 39104
intro 39105
intro 39106
intro 39107
gen 39108
gen 39109
gen 39110
gen 39111
gen 39112
gen 39113
mp 524 38797 39114
intro 39115
imp 389 92
spec 227 8 10198
imp 936 928
spec 224 8 3321
spec 39119 0 39120
mp 218 39121 3321
mp 222 39118 39122
subst 389 0 8 3321 3768
mp 122 12080 39124
mp 126 3321 39125
intro 39126
mp 39117 39123 39127
intro 39128
gen 39129
gen 39130
mp 501 39116 39131
intro 39132
spec 20195 0 3321
= 478 476
spec 20183 8 3321
+ 145 19739
= 0 39137
refl 476
law 39139
subst 39138 476 478 3321 39140
mp 39135 39136 39141
intro 39142
mp 20185 39134 39143
intro 39144
mp 20197 3321 39145
intro 39146
gen 39147
mp 481 3321 39148
intro 39149
dne 39150
mp 20188 3321 39151
intro 39152
gen 39153
mp 484 3321 39154
intro 39155
dne 39156
intro 39157
gen 39158
gen 39159
gen 39160
mp 498 39133 39161
intro 39162
+ 130 164
= 477 39164
imp 39165 92
all 39166
imp 39167 92
= 477 164
imp 39169 92
all 39170
imp 39171 92
= 598 4190
imp 39173 92
all 39174
imp 39175 92
= 598 145
imp 39177 92
all 39178
imp 39179 92
imp 39176 39180
imp 12798 39181
= 764 21
imp 39183 92
all 39184
imp 39185 92
= 764 20
imp 39187 92
all 39188
imp 39189 92
imp 39186 39190
imp 37677 39191
all 39192
spec 457 130 3321
spec 39193 20 39194
spec 39182 166 39195
= 166 166
spec 39170 8 3321
refl 166
law 39199
mp 39197 39198 39200
intro 39201
mp 39172 39196 39202
= 346 459
spec 39166 0 3321
= 0 39164
refl 459
law 39207
subst 39206 459 460 3321 39208
+ 1 475
= 0 39210
= 39210 0
+ 1 1663
spec 6 1663 3321
= 39210 5
refl 460
law 39216
subst 39215 346 1663 13621 39217
subst 39212 39213 1663 39214 39218
subst 39211 460 1663 39219 39217
subst 12879 1663 460 39220 13621
subst 12879 460 459 39209 39221
mp 39204 39205 39222
intro 39223
mp 39168 39203 39224
mp 2285 3321 39225
intro 39226
gen 39227
mp 463 3321 39228
intro 39229
dne 39230
mp 440 3321 39231
intro 39232
gen 39233
mp 466 3321 39234
intro 39235
dne 39236
intro 39237
gen 39238
gen 39239
mp 474 39163 39240
intro 39241
= 346 30855
imp 39243 92
all 39244
imp 39245 92
= 598 21
imp 39247 92
all 39248
imp 39249 92
imp 39250 12798
imp 19683 39251
all 39252
spec 452 20 3321
spec 39253 0 39254
spec 6911 8 39255
mp 448 39256 3321
subst 6909 11 16 4917 3321
mp 39246 39257 39258
intro 39259
intro 39260
gen 39261
gen 39262
gen 39263
mp 458 39242 39264
intro 39265
= 477 629
imp 39267 92
all 39268
+ 24063 0
= 39270 145
imp 39271 92
all 39272
imp 39273 92
spec 105 145 3321
subst 37677 1 20 6017 39275
intro 39276
= 131 1
imp 39278 92
all 39279
imp 39280 92
spec 435 20 3321
+ 1 145
= 37561 39283
imp 39284 92
all 39285
imp 39286 92
+ 1 8
= 13728 39288
imp 39289 92
all 39290
imp 39291 92
= 146 1
imp 39293 92
all 39294
imp 39295 92
imp 39292 39296
= 23108 21
imp 39298 92
all 39299
imp 39300 92
imp 39301 5618
all 39302
spec 184 20 3321
spec 39303 1 39304
spec 39297 130 39305
= 39270 39283
imp 39307 92
all 39308
imp 39309 92
= 37561 24063
imp 39311 92
all 39312
imp 39313 92
+ 504 145
= 37575 39315
imp 39316 92
all 39317
imp 39318 92
+ 39315 0
= 39320 8
imp 39321 92
all 39322
imp 39323 92
imp 39324 37587
imp 39319 39325
+ 1 130
spec 37602 629 37603
spec 39326 39327 39328
= 597 629
= 37560 0
imp 39331 37587
spec 128 597 3321
spec 39332 629 39333
= 0 24063
refl 629
law 39336
subst 39335 629 597 24066 39337
mp 39330 39334 39338
mp 39314 39329 39339
= 146 39283
imp 39341 92
all 39342
imp 39343 92
= 39320 504
imp 39345 92
all 39346
imp 39347 92
imp 5622 39324
imp 39348 39349
+ 761 504
+ 39351 0
= 39352 20
imp 39353 92
all 39354
imp 39355 92
= 39352 8
imp 39357 92
all 39358
imp 39359 92
imp 126 39360
imp 39356 39361
all 39362
spec 143 629 3321
spec 39363 130 39364
spec 39350 39327 39365
mp 39274 39366 3321
= 130 39327
spec 30446 39327 30447
= 0 39283
spec 6 130 3321
refl 39327
law 39372
subst 39370 39327 130 39371 39373
mp 39368 39369 39374
mp 39344 39367 39375
mp 39310 39340 39376
mp 39287 39306 39377
mp 39281 39282 39378
mp 301 39277 39379
intro 39380
= 36364 145
imp 39382 92
all 39383
imp 39384 92
= 39270 595
imp 39386 92
all 39387
imp 39388 92
= 39320 19746
imp 39390 92
all 39391
imp 39392 92
+ 19746 0
= 39394 8
imp 39395 92
all 39396
imp 39397 92
imp 39398 39324
imp 39393 39399
spec 39363 477 39364
spec 39400 130 39401
= 629 477
= 24063 0
imp 39404 39324
spec 128 629 3321
spec 39405 477 39406
= 0 595
refl 477
law 39409
subst 39408 477 629 3321 39410
mp 39403 39407 39411
mp 39389 39402 39412
= 38216 145
imp 39414 92
all 39415
imp 39416 92
= 36364 19739
imp 39418 92
all 39419
imp 39420 92
= 39394 12810
imp 39422 92
all 39423
imp 39424 92
+ 12810 0
= 39426 8
imp 39427 92
all 39428
imp 39429 92
imp 39430 39398
imp 39425 39431
+ 12995 0
= 39433 20
imp 39434 92
all 39435
imp 39436 92
= 39433 8
imp 39438 92
all 39439
imp 39440 92
imp 126 39441
imp 39437 39442
all 39443
spec 143 477 3321
spec 39444 475 39445
spec 39432 130 39446
= 39394 762
imp 39448 92
all 39449
imp 39450 92
imp 126 39451
imp 9709 39452
spec 9729 0 9745
spec 39453 8 39454
mp 5286 39455 9748
mp 222 39456 39122
mp 39421 39447 39457
= 475 130
= 19739 0
imp 39460 39430
spec 128 475 3321
spec 39461 130 39462
mp 39459 39463 3321
mp 39417 39458 39464
mp 39385 39413 39465
mp 39274 39381 39466
mp 25063 3321 39467
intro 39468
= 764 145
imp 39470 92
all 39471
imp 39472 92
spec 39471 0 3321
= 20181 24063
= 31321 4987
= 762 145
imp 39476 39477
+ 0 9720
= 39479 16
= 9720 8
imp 39480 39481
all 39482
spec 49 598 3321
spec 39483 130 39484
spec 39478 145 39485
= 763 0
+ 19739 598
+ 12810 762
= 39489 0
* 504 28
* 761 153
= 39492 0
= 39492 764
refl 39491
law 39495
subst 39494 28 8 3321 39496
subst 39493 595 24063 3321 39497
= 0 39492
* 761 131
+ 12810 764
= 39500 39501
* 1143 11
+ 9722 7748
= 39503 39504
all 39505
spec 77 504 3321
spec 39506 20 39507
spec 39502 0 39508
subst 39499 39491 39488 39509 39496
subst 39490 39491 24063 39498 39510
= 763 31321
= 0 12810
refl 19739
law 39514
subst 39513 19739 145 3321 39515
refl 20181
law 39517
subst 39512 145 19739 39516 39518
subst 39487 39488 24063 39511 39519
mp 39475 39486 39520
mp 25060 39474 39521
intro 39522
mp 39473 3321 39523
intro 39524
gen 39525
mp 125 3321 39526
intro 39527
dne 39528
mp 25063 3321 39529
intro 39530
mp 218 39469 39531
intro 39532
dne 39533
mp 25063 3321 39534
intro 39535
gen 39536
mp 39269 3321 39537
intro 39538
dne 39539
mp 6901 3321 39540
intro 39541
gen 39542
mp 439 3321 39543
intro 39544
dne 39545
intro 39546
intro 39547
gen 39548
gen 39549
gen 39550
mp 453 39266 39551
intro 39552
spec 232 0 3321
spec 231 1 39554
mp 434 39555 3321
mp 115 39556 3747
intro 39557
gen 39558
mp 436 39553 39559
intro 39560
spec 25022 0 3321
subst 6200 417 8 27618 6224
mp 422 39562 39563
intro 39564
mp 25024 3321 39565
intro 39566
gen 39567
mp 420 3321 39568
intro 39569
dne 39570
intro 39571
mp 426 3321 39572
spec 3363 0 3321
subst 35586 399 8 3321 6222
subst 546 399 417 6224 39575
mp 418 39574 39576
intro 39577
mp 3365 3321 39578
intro 39579
gen 39580
mp 424 3321 39581
intro 39582
dne 39583
intro 39584
mp 427 39573 39585
intro 39586
gen 39587
mp 431 39561 39588
intro 39589
spec 231 54 39554
mp 408 3321 3321
intro 39592
intro 39593
mp 410 3321 39594
intro 39595
dne 39596
mp 394 39597 3737
mp 398 3321 3321
intro 39599
intro 39600
mp 406 39598 39601
intro 39602
dne 39603
mp 398 6640 39604
mp 6635 39591 39605
mp 256 39606 38141
intro 39607
intro 39608
gen 39609
gen 39610
mp 416 39590 39611
intro 39612
= 287 145
imp 39614 92
imp 286 39615
imp 39616 92
imp 39617 92
all 39618
imp 39619 92
imp 39620 92
all 39621
imp 39622 92
imp 256 39623
spec 299 8 3321
spec 39624 0 39625
mp 256 39626 38141
imp 358 92
all 39628
imp 39629 92
imp 38310 92
all 39631
imp 39632 92
spec 39631 0 3321
imp 317 38310
imp 544 38336
all 39636
imp 38428 38362
all 39638
all 39639
spec 362 130 3321
spec 39640 20 39641
spec 39637 8 39642
spec 39635 0 39643
mp 291 39644 3321
mp 358 39634 39645
intro 39646
mp 39633 3321 39647
intro 39648
gen 39649
mp 293 3321 39650
intro 39651
dne 39652
mp 39630 3321 39653
intro 39654
gen 39655
mp 296 39627 39656
intro 39657
dne 39658
mp 384 3321 39659
intro 39660
imp 209 17844
+ 62 20
= 39663 20
imp 39664 92
all 39665
imp 39666 92
imp 39667 92
imp 204 39668
imp 39669 92
imp 256 39670
imp 39671 92
imp 39662 39672
imp 39673 92
spec 382 8 3321
mp 39662 3321 18138
mp 256 3749 3321
mp 3694 39677 3769
intro 39678
dne 39679
intro 39680
mp 39671 39676 39681
intro 39682
mp 39674 39675 39683
intro 39684
mp 384 3321 39685
intro 39686
mp 210 39661 39687
intro 39688
dne 39689
gen 39690
gen 39691
mp 386 39613 39692
intro 39693
imp 204 256
imp 34838 39695
spec 3754 211 3755
spec 39696 20 39697
spec 35940 0 35941
mp 115 39699 3747
mp 262 39698 39700
mp 290 3321 20000
intro 39702
dne 39703
mp 286 39701 39704
mp 307 10259 39705
mp 5949 39706 6017
intro 39707
dne 39708
intro 39709
mp 345 3321 39710
mp 286 3321 39704
spec 349 8 3321
mp 290 3321 38443
intro 39714
dne 39715
mp 288 39713 39716
intro 39717
mp 351 39712 39718
intro 39719
intro 39720
mp 355 39711 39721
intro 39722
intro 39723
gen 39724
gen 39725
gen 39726
gen 39727
mp 363 39694 39728
intro 39729
imp 38249 92
imp 544 92
all 39732
imp 39733 92
imp 1001 39734
imp 39735 92
imp 5593 39736
imp 39737 92
imp 39738 92
all 39739
imp 39740 92
spec 39739 8 3321
imp 317 38418
imp 544 38324
all 39744
imp 38428 38350
all 39746
all 39747
spec 328 130 3321
spec 39748 20 39749
spec 39745 8 39750
spec 39743 0 39751
mp 291 39752 3321
mp 324 39742 39753
intro 39754
mp 39741 3321 39755
intro 39756
gen 39757
mp 293 3321 39758
intro 39759
dne 39760
mp 39731 3321 39761
intro 39762
gen 39763
mp 296 39627 39764
intro 39765
dne 39766
mp 341 3321 39767
intro 39768
imp 209 5363
+ 36310 0
= 39771 20
imp 39772 92
imp 369 39773
imp 39774 92
imp 39775 92
all 39776
imp 39777 92
imp 256 39778
imp 39779 92
imp 39770 39780
imp 39781 92
spec 339 1 3321
mp 39770 3321 36307
mp 39779 39784 39681
intro 39785
mp 39782 39783 39786
intro 39787
mp 341 3321 39788
intro 39789
mp 210 39769 39790
intro 39791
dne 39792
gen 39793
gen 39794
mp 343 39730 39795
intro 39796
mp 303 3321 39710
spec 318 0 3321
mp 291 39799 3321
intro 39800
intro 39801
mp 321 39798 39802
intro 39803
intro 39804
gen 39805
gen 39806
gen 39807
gen 39808
mp 329 39797 39809
intro 39810
imp 38243 92
all 39812
imp 39813 92
imp 38255 92
all 39815
imp 39816 92
+ 25176 8
= 39818 145
imp 39819 92
all 39820
imp 39821 92
imp 39822 92
imp 27468 39823
imp 39824 92
imp 39825 92
all 39826
spec 281 0 3321
spec 280 20 39828
+ 3150 0
= 39830 504
imp 39831 92
imp 19981 39832
imp 39833 92
imp 39834 92
all 39835
imp 39836 92
imp 39837 92
all 39838
imp 39839 92
+ 510 0
= 39841 761
imp 39842 92
imp 32425 39843
imp 39844 92
imp 39845 92
all 39846
imp 39847 92
imp 39848 92
all 39849
imp 39850 92
spec 39849 0 3321
imp 1185 39820
imp 39853 92
spec 39835 8 3321
mp 39819 30268 3321
intro 39856
mp 39854 39855 39857
intro 39858
mp 39837 39852 39859
intro 39860
mp 39851 3321 39861
intro 39862
gen 39863
mp 39821 3321 39864
intro 39865
dne 39866
intro 39867
mp 39822 3321 3321
intro 39869
intro 39870
mp 39824 3321 39871
intro 39872
dne 39873
mp 39822 39868 39874
intro 39875
mp 27468 3321 3321
intro 39877
intro 39878
mp 39824 3321 39879
intro 39880
dne 39881
mp 27468 39876 39882
intro 39883
mp 39825 39884 3321
mp 39840 3321 39885
intro 39886
gen 39887
mp 39827 39829 39888
intro 39889
dne 39890
subst 39817 211 8 33882 39891
mp 39814 3321 39892
intro 39893
gen 39894
mp 214 33865 39895
intro 39896
dne 39897
intro 39898
gen 39899
gen 39900
mp 300 39811 39901
intro 39902
= 270 186
imp 39904 92
all 39905
imp 39906 92
imp 39907 92
imp 268 39908
imp 39909 92
imp 39910 92
all 39911
imp 39912 92
imp 280 39913
all 39914
= 39818 1
imp 39916 92
all 39917
imp 39918 92
imp 39919 92
imp 27468 39920
imp 39921 92
imp 39922 92
all 39923
imp 39924 92
ind 280
+ 61 1
= 39927 1
imp 39928 92
all 39929
imp 39930 92
imp 39931 92
imp 262 39932
imp 39933 92
spec 39923 1 3321
* 211 1
+ 39936 1
= 39937 1
spec 39929 1 3321
* 9 1
+ 39940 1
= 39941 0
mul0 211
law 39943
add0 39936
law 39945
subst 39942 39936 1 39944 39946
mp 39938 39939 39947
intro 39948
mp 39931 34771 39949
intro 39950
mp 39934 39935 39951
intro 39952
mp 39925 39926 39953
+ 513 8
= 39955 264
imp 39956 92
all 39957
imp 39958 92
imp 39959 92
imp 19981 39960
imp 39961 92
imp 39962 92
all 39963
imp 39964 92
mp 274 3321 3321
intro 39966
intro 39967
mp 276 3321 39968
intro 39969
dne 39970
+ 5738 8
= 39972 502
imp 39973 92
all 39974
imp 39975 92
imp 39976 92
imp 32425 39977
imp 39978 92
imp 39979 92
all 39980
imp 39981 92
= 9 264
imp 39983 92
= 28385 502
imp 39985 92
all 39986
imp 39987 92
+ 513 186
= 39989 264
imp 39990 92
all 39991
imp 39992 92
imp 39993 92
imp 39988 39994
imp 39995 92
spec 39980 9 3321
imp 4055 92
= 5802 8
imp 39999 92
all 40000
imp 40001 92
imp 39998 40002
imp 10095 40003
spec 228 9 3321
spec 40004 264 40005
mp 29393 40006 3321
mp 39984 40007 3321
mp 39988 3321 40008
+ 269 9
= 40010 186
spec 39991 0 3321
+ 510 186
= 40013 0
s 270
s 30092
= 40016 211
refl 40015
law 40018
subst 40017 270 20 3321 40019
addS 269 8
law 40021
subst 40014 40015 186 40020 40022
mp 40011 40012 40023
intro 40024
mp 39993 40009 40025
intro 40026
mp 39996 39997 40027
intro 40028
mp 39982 3321 40029
intro 40030
+ 513 1
= 40032 264
imp 40033 92
all 40034
imp 40035 92
imp 40036 92
imp 30458 40037
imp 40038 92
spec 39980 1 3321
spec 262 130 3321
mp 30458 3321 40041
* 264 211
+ 40043 1
= 40044 186
spec 40034 211 3321
+ 39028 1
= 40047 0
+ 269 264
= 38874 0
+ 67 0
+ 67 186
= 40051 40052
= 0 502
subst 4242 9 264 3321 4244
subst 40054 264 9 40055 6079
+ 61 9
refl 40057
law 40058
subst 40053 9 264 40056 40059
subst 40050 40010 186 40023 40060
mulS 264 0
law 40062
add0 40043
law 40064
subst 40048 40043 40049 40063 40065
subst 40048 40049 186 40061 40066
mp 40045 40046 40067
intro 40068
mp 40036 40042 40069
intro 40070
mp 40039 40040 40071
intro 40072
mp 39982 3321 40073
intro 40074
mp 39984 40031 40075
intro 40076
dne 40077
mp 39982 3321 40078
intro 40079
gen 40080
mp 273 39971 40081
intro 40082
dne 40083
intro 40084
mp 276 3321 30252
intro 40086
dne 40087
mp 268 40085 40088
mp 39965 3321 40089
intro 40090
gen 40091
mp 279 3321 40092
intro 40093
dne 40094
intro 40095
gen 40096
mp 39915 39954 40097
gen 40098
mp 282 39903 40099
intro 40100
gen 39700
mp 263 40101 40102
intro 40103
spec 216 0 3321
mp 210 40105 39679
intro 40106
gen 40107
mp 258 40104 40108
intro 40109
= 27535 4056
imp 40111 92
all 40112
imp 40113 92
= 13728 21
imp 40115 92
all 40116
imp 40117 92
imp 40118 30415
all 40119
spec 184 8 3321
spec 40120 0 40121
spec 182 54 40122
= 187 4056
imp 40124 92
all 40125
imp 40126 92
= 27535 186
imp 40128 92
all 40129
imp 40130 92
= 27568 264
imp 40132 92
all 40133
imp 40134 92
imp 10095 27576
imp 40135 40136
+ 13717 0
= 40138 20
imp 40139 92
all 40140
imp 40141 92
= 40138 8
imp 40143 92
all 40144
imp 40145 92
imp 126 40146
imp 40142 40147
all 40148
spec 143 4056 3321
spec 40149 9 40150
spec 40137 6182 40151
= 4056 9
imp 4062 27576
spec 128 4056 3321
spec 40154 9 40155
subst 4242 9 3246 4079 4244
subst 4062 3246 9 40157 4059
mp 40153 40156 40158
mp 40131 40152 40159
imp 204 10095
imp 38622 40161
spec 27156 211 27157
spec 40162 6182 40163
mp 191 40164 3321
mp 27530 40165 27548
mp 40127 40160 40166
mp 40114 40123 40167
intro 40168
gen 40169
gen 40170
mp 251 40110 40171
intro 40172
imp 135 92
= 239 238
= 238 24565
imp 40176 20020
imp 33198 40177
= 24565 239
imp 40179 545
imp 30415 40180
all 40181
spec 244 8 3321
spec 40182 20 40183
spec 40178 0 40184
imp 34802 1005
spec 224 20 3321
spec 40186 8 40187
mp 40174 40188 3321
mp 1016 40185 40189
* 130 9
= 0 40191
refl 238
law 40193
subst 40192 238 239 3321 40194
mp 40175 40190 40195
subst 364 8 20 40196 13604
mp 40 3321 40197
intro 40198
= 24565 238
imp 40200 16744
imp 150 40201
= 8495 239
imp 40203 7822
imp 5618 40204
all 40205
spec 244 20 3321
spec 40206 8 40207
spec 40202 0 40208
mp 135 40209 3321
mp 240 40210 3321
mp 40 3321 40211
intro 40212
mp 40174 40199 40213
intro 40214
dne 40215
intro 40216
gen 40217
gen 40218
gen 40219
mp 248 40173 40220
intro 40221
= 34326 1
= 145 146
= 0 14223
refl 4843
law 40226
subst 40225 4843 130 14227 40227
subst 40224 1 0 3769 40228
subst 6467 131 20 3321 40229
intro 40230
= 40051 1
= 27807 1
imp 40233 209
spec 236 67 3321
spec 40234 0 40235
= 4129 0
= 0 34811
mulS 0 8
law 40239
refl 34326
law 40241
subst 40238 34326 40051 40240 40242
subst 40237 34326 1 3321 40243
mp 40232 40236 40244
mp 209 40231 40245
intro 40246
+ 40191 34326
+ 40191 1
= 40248 40249
+ 0 34811
= 40251 2
= 34811 1
imp 40252 40253
+ 0 34816
= 40255 16
= 34816 8
imp 40256 40257
all 40258
spec 49 34326 3321
spec 40259 1 40260
spec 40254 40191 40261
* 145 186
+ 40263 34811
= 40264 0
* 131 9
* 4190 186
= 40267 0
* 20 9
* 130 186
= 40270 0
+ 40263 1
= 0 40272
add0 40191
law 40274
refl 40249
law 40276
subst 40273 40249 40191 40275 40277
= 0 40263
refl 40191
law 40280
subst 40279 40191 40269 3321 40281
subst 40271 40191 40249 40278 40282
= 40267 4358
refl 40266
law 40285
subst 40284 131 20 3321 40286
subst 40268 40269 40249 40283 40287
+ 14045 130
+ 67 40289
+ 0 40290
= 0 40267
* 2750 3246
* 4986 3970
= 40294 0
+ 7084 40289
+ 4090 0
+ 8 27807
= 40297 40298
spec 25 67 6194
spec 40299 40289 40300
* 0 3246
* 130 3246
+ 40302 40303
* 8 3970
* 145 3970
+ 40305 40306
= 40307 0
+ 7084 40303
+ 4090 40306
= 40310 40297
= 40306 0
+ 130 14045
spec 14218 14045 14219
+ 4313 166
+ 7814 164
= 40316 0
+ 130 166
+ 145 164
= 40319 146
refl 40318
law 40321
subst 40320 166 14045 14056 40322
= 40316 14203
spec 56 130 3321
refl 40315
law 40326
subst 40324 4313 130 40325 40327
subst 40317 40318 40313 40323 40328
* 145 252
+ 7814 477
= 40330 40331
spec 33491 54 33492
spec 40332 8 40333
subst 40312 40315 40313 40329 40334
subst 40312 40313 40289 40314 40335
refl 40309
law 40337
subst 40311 40303 40289 40336 40338
+ 0 40306
= 40307 40340
= 40305 0
+ 55 67
+ 6330 3962
+ 0 3962
= 40344 40345
refl 40343
law 40347
subst 40346 55 0 6336 40348
spec 6348 8 6350
subst 40342 40343 7084 40349 40350
refl 40304
law 40352
subst 40341 40302 7084 40351 40353
subst 40308 40309 40296 40339 40354
* 4986 0
+ 62 477
= 40356 40357
spec 82 130 6321
spec 40358 3246 40359
subst 40295 40304 40296 40355 40360
subst 40295 40296 40291 40301 40361
* 2750 9
* 4986 186
= 40364 40356
refl 40363
law 40366
subst 40365 9 3246 4079 40367
subst 40284 131 2750 23385 40286
subst 40268 40363 40293 40368 40369
subst 40268 40293 40291 40362 40370
subst 40292 40266 40291 40371 40286
+ 40289 7084
+ 2383 145
+ 40374 4090
= 40375 0
+ 67 130
+ 0 40377
+ 14045 40378
+ 3962 145
+ 8 40380
+ 2383 40381
= 40382 0
+ 14045 40377
+ 0 40384
+ 2383 40380
+ 8 40386
= 40387 11
+ 2383 27807
+ 3962 14050
= 40389 40390
spec 33591 67 33592
spec 40391 130 40392
refl 40385
law 40394
subst 40388 40384 40290 40393 40395
spec 33591 0 33592
spec 32693 40377 40397
subst 40383 40385 40291 40396 40398
+ 130 7084
+ 14045 40400
+ 145 4090
+ 2383 40402
= 40403 14050
= 40402 0
+ 130 67
+ 0 40406
+ 145 3962
+ 8 40408
= 40409 11
spec 14218 67 14219
refl 40407
law 40412
subst 40410 40406 40377 40411 40413
spec 4285 67 23069
subst 40405 40407 40378 40414 40415
refl 40401
law 40417
subst 40404 40400 40378 40416 40418
+ 40374 0
+ 2383 146
= 40420 40421
+ 1411 8
+ 40423 0
= 40424 33587
all 40425
spec 26 14045 3321
spec 40426 130 40427
spec 40422 7084 40428
subst 40376 40401 40379 40419 40429
subst 40376 40379 40291 40399 40430
+ 40289 34326
+ 40374 34811
= 40433 40420
= 34811 0
= 34811 62
subst 40436 9 3246 4079 40242
subst 40435 40302 7084 40351 40437
refl 40432
law 40439
subst 40434 34326 7084 40438 40440
= 40264 40251
= 40263 0
= 40263 477
subst 40444 9 3246 4079 40281
subst 40443 40303 40289 40336 40445
refl 40248
law 40447
subst 40442 40191 40289 40446 40448
subst 40265 40432 40373 40441 40449
subst 40265 40373 40291 40431 40450
subst 40265 40291 40266 40372 40451
subst 40265 40266 40249 40288 40452
mp 40250 40262 40453
mp 40223 40247 40454
mp 16744 3321 40455
intro 40456
gen 40457
mp 134 3321 40458
intro 40459
dne 40460
intro 40461
intro 40462
gen 40463
gen 40464
gen 40465
mp 245 40222 40466
intro 40467
+ 8 211
= 40469 1
= 211 1
imp 40470 40471
imp 235 40472
all 40473
= 2 1
imp 40475 5363
ind 235
mp 40476 40477 36307
= 12 1
nz 11
law 40480
s 21
= 40482 0
+ 20 9
= 0 40484
addS 8 0
law 40486
refl 40469
law 40488
subst 40485 40469 12 40487 40489
subst 40483 40469 1 3321 40490
mp 40479 40481 40491
intro 40492
dne 40493
intro 40494
intro 40495
gen 40496
mp 40474 40478 40497
gen 40498
mp 237 40468 40499
intro 40500
spec 27156 0 27157
spec 10097 8 40502
spec 28541 0 28542
mp 126 40504 3321
mp 205 40505 3321
mp 204 40503 40506
mp 222 40507 3321
mp 28145 28146 40508
intro 40509
dne 40510
intro 40511
intro 40512
gen 40513
gen 40514
mp 233 40501 40515
intro 40516
mp 210 40105 3321
spec 2805 0 3321
+ 502 8
= 40520 0
= 0 151
refl 153
law 40523
subst 40522 153 20 3321 40524
subst 344 20 153 40525 6016
= 40520 146
+ 54 2750
+ 130 211
+ 145 9
= 0 40530
= 40530 0
+ 145 3246
= 40533 0
+ 54 4190
= 40535 252
refl 13713
law 40537
subst 40536 131 2750 23385 40538
spec 23165 0 23166
subst 40534 13713 40528 40539 40540
= 40530 146
refl 40529
law 40543
subst 40542 211 252 17779 40544
subst 40532 13712 40528 40541 40545
subst 40531 40529 40528 40546 40544
+ 4871 0
+ 13710 8
= 40549 0
spec 24234 0 24235
subst 40550 13713 40528 40539 40551
= 40520 16
refl 525
law 40554
subst 40553 264 4871 14237 40555
subst 40521 40548 40528 40552 40556
subst 40521 40528 40529 40547 40557
subst 40527 211 8 33882 40558
subst 40521 153 20 40526 40559
mp 10088 40519 40560
intro 40561
mp 2807 3321 40562
intro 40563
gen 40564
mp 214 40518 40565
intro 40566
dne 40567
mp 10091 3321 40568
intro 40569
= 130 131
subst 40571 1 0 3769 13433
subst 4985 28 8 3321 40572
mp 40 3321 40573
intro 40574
dne 40575
mp 10091 3321 40576
intro 40577
mp 210 40570 40578
intro 40579
dne 40580
mp 10091 3321 40581
intro 40582
gen 40583
mp 125 3321 40584
intro 40585
dne 40586
intro 40587
intro 40588
gen 40589
gen 40590
mp 229 40517 40591
intro 40592
imp 204 92
= 11 186
imp 40595 92
all 40596
imp 40597 92
imp 40594 40598
all 40599
imp 224 40600
all 40601
imp 115 92
imp 40603 434
all 40604
ind 224
mp 115 3321 3747
intro 40607
dne 40608
intro 40609
gen 40610
mp 40605 40606 40611
spec 193 0 3321
spec 192 20 40613
spec 40186 0 3321
imp 1234 25835
spec 193 20 3321
spec 40616 0 40617
mp 139 40618 3321
subst 5612 211 8 33882 40619
mp 10091 3321 40620
intro 40621
mp 936 40615 40622
mp 928 40614 40623
subst 34798 211 8 33882 40624
mp 19902 3321 40625
intro 40626
gen 40627
mp 214 40518 40628
intro 40629
dne 40630
mp 40598 3321 40631
intro 40632
spec 115 9 3321
subst 34731 1 0 3769 40634
mp 40598 3321 40635
intro 40636
mp 210 40633 40637
intro 40638
dne 40639
intro 40640
gen 40641
intro 40642
gen 40643
mp 40602 40612 40644
mp 225 40593 40645
intro 40646
imp 40471 92
= 9 211
imp 40649 92
all 40650
imp 40651 92
imp 40648 40652
imp 216 40653
all 40654
= 1 211
imp 40656 92
all 40657
imp 40658 92
imp 5365 40659
ind 216
mp 40660 40661 5504
= 211 211
spec 40650 0 3321
refl 211
law 40665
mp 40663 40664 40666
intro 40667
intro 40668
intro 40669
gen 40670
mp 40655 40662 40671
mp 217 40647 40672
intro 40673
mp 204 40503 3321
spec 128 0 3321
spec 127 8 40676
mp 389 40677 36892
mp 222 40675 40678
mp 28145 28146 40679
intro 40680
intro 40681
gen 40682
gen 40683
mp 208 40674 40684
intro 40685
nz 0
law 40687
= 40469 4063
= 3949 2
imp 40690 5333
= 4164 16
= 186 8
imp 40692 40693
all 40694
spec 49 211 3321
spec 40695 1 40696
spec 40691 8 40697
= 40484 0
subst 3948 8 4063 37804 3321
+ 20 3246
= 40701 0
spec 35357 0 35358
subst 40702 3975 4900 4920 40703
= 40484 28
subst 40705 211 252 17779 40489
subst 40699 4902 4900 40704 40706
subst 40699 4900 10 33206 40707
subst 40699 10 4063 40700 40708
mp 40689 40698 40709
mp 40471 40688 40710
mp 92 3321 40711
intro 40712
gen 40713
mp 197 3321 40714
intro 40715
dne 40716
intro 40717
gen 40718
mp 200 40686 40719
intro 40720
spec 38620 0 3321
+ 264 8
= 40723 211
subst 364 8 28 37694 13604
= 40723 0
= 0 17747
subst 40727 17745 17749 17826 17823
+ 4871 8
= 40729 0
= 40548 13713
spec 3977 20 3978
spec 40731 0 40732
subst 40730 3972 17749 17761 40733
= 40723 16
refl 187
law 40736
subst 40735 186 3970 4857 40737
subst 40726 3971 17749 40734 40738
subst 40726 17749 17745 40728 40739
subst 40724 28 8 40725 40740
mp 188 40722 40741
intro 40742
mp 38622 3321 40743
intro 40744
gen 40745
mp 125 3321 40746
intro 40747
dne 40748
intro 40749
gen 40750
gen 40751
mp 194 40721 40752
intro 40753
spec 148 0 3321
+ 131 8
= 40756 21
= 13728 131
= 4190 130
imp 40758 40759
= 28948 11
= 7817 8
imp 40761 40762
all 40763
spec 43 131 3321
spec 40764 20 40765
spec 40760 8 40766
+ 4190 20
= 40768 0
+ 0 656
+ 151 8
= 0 40771
= 40771 0
+ 594 8
= 40774 0
+ 8 2750
spec 35 130 31120
+ 20 4190
= 40778 28
refl 17797
law 40780
subst 40779 131 2750 23385 40781
+ 20 146
= 37513 40783
spec 14988 130 14989
spec 40784 0 40785
subst 40775 17797 40776 40782 40786
subst 40775 40776 40770 40777 40787
= 40771 16
refl 177
law 40790
subst 40789 153 656 37370 40791
subst 40773 17796 40770 40788 40792
subst 40772 177 40770 40793 40791
+ 2750 8
+ 4986 20
= 40796 0
+ 0 153
+ 8 151
= 40799 11
refl 40798
law 40801
subst 40800 153 656 37370 40802
+ 4986 0
= 40804 4284
spec 25 130 6194
spec 40805 8 40806
subst 40797 40798 40770 40803 40807
= 40768 45
refl 40756
law 40810
subst 40809 131 2750 23385 40811
subst 40769 40795 40770 40808 40812
subst 40769 40770 177 40794 40813
subst 40769 177 21 3321 40814
mp 40757 40767 40815
mp 132 40755 40816
intro 40817
mp 150 3321 40818
intro 40819
gen 40820
mp 180 3321 40821
intro 40822
dne 40823
intro 40824
gen 40825
gen 40826
gen 40827
mp 185 40754 40828
intro 40829
= 9670 164
imp 40831 92
all 40832
imp 40833 92
= 9683 2858
imp 40835 92
all 40836
imp 40837 92
+ 14045 477
+ 2858 40839
= 40840 164
spec 40836 40839 3321
+ 2383 67
+ 7799 40843
= 40844 1663
= 0 30704
refl 1108
law 40847
subst 40846 1108 145 3321 40848
subst 4994 145 1108 40849 8489
* 30704 8
+ 2383 40851
+ 7799 40852
* 30704 0
= 40853 40854
= 0 4190
refl 131
law 40857
subst 40856 131 20 3321 40858
subst 344 20 131 40859 6016
= 40853 0
+ 14045 1411
+ 8823 40862
+ 67 40863
* 1108 131
* 30704 4190
= 0 40866
= 40866 0
* 5169 2750
+ 20 761
* 40870 4986
= 40871 0
+ 67 14045
+ 8823 1411
+ 40873 40874
+ 3962 2383
+ 1550 4512
+ 40876 40877
= 40878 0
+ 14045 40874
+ 67 40880
+ 2383 40877
+ 3962 40882
= 40883 27807
+ 2383 30781
+ 1550 14050
= 40885 40886
spec 33591 8823 33592
spec 40887 1411 40888
refl 40881
law 40890
subst 40884 40880 40863 40889 40891
+ 40876 0
= 40893 40390
spec 31589 14045 31590
spec 40894 40874 40895
subst 40879 40881 40864 40892 40896
* 8 2750
* 504 2750
+ 40898 40899
* 20 4986
* 761 4986
+ 40901 40902
= 40903 0
+ 40873 40899
+ 40876 40902
= 40906 40893
= 40902 0
+ 598 2858
+ 762 7799
= 40910 0
+ 8823 2858
+ 1550 7799
= 40913 30781
refl 40912
law 40915
subst 40914 2858 1411 8570 40916
+ 0 7799
= 40910 40918
refl 40909
law 40920
subst 40919 598 8823 31317 40921
subst 40911 40912 40874 40917 40922
* 761 11
+ 762 764
= 40924 40925
spec 39506 0 39507
spec 40926 130 40927
subst 40908 40909 40874 40923 40928
refl 40905
law 40930
subst 40907 40899 40874 40929 40931
+ 0 40902
= 40903 40933
= 40901 0
+ 62 14045
+ 72 2383
= 40937 14051
refl 40936
law 40939
subst 40938 62 67 7090 40940
spec 15055 0 15056
spec 75 130 40942
subst 40935 40936 40873 40941 40943
refl 40900
law 40945
subst 40934 40898 40873 40944 40946
subst 40904 40905 40875 40932 40947
* 40870 0
+ 73 764
= 40949 40950
spec 14955 504 14956
spec 40951 2750 40952
subst 40872 40900 40875 40948 40953
subst 40872 40875 40864 40897 40954
* 5169 131
* 40870 4190
= 40957 40949
refl 40956
law 40959
subst 40958 131 2750 23385 40960
* 0 4190
= 40866 40962
spec 7500 8 7501
refl 40865
law 40965
subst 40963 1108 5169 40964 40966
subst 40868 40956 40869 40961 40967
subst 40868 40869 40864 40955 40968
subst 40867 40865 40864 40969 40966
+ 8823 14045
+ 67 40971
+ 1411 40972
+ 1550 2383
+ 3962 40974
+ 4512 40975
= 40976 0
+ 1411 40971
+ 67 40978
+ 4512 40974
+ 3962 40980
= 40981 27807
= 40980 0
+ 1411 14045
+ 8823 40984
+ 4512 2383
+ 1550 40986
= 40987 30781
+ 0 4512
= 8536 40989
spec 18 1411 3321
spec 40990 14045 40991
refl 40985
law 40993
subst 40988 40984 40862 40992 40994
+ 4512 30781
+ 1550 8536
= 40996 40997
+ 19698 11
+ 19698 0
+ 8 41000
= 40999 41001
all 41002
spec 37 1411 3321
spec 41003 8823 41004
spec 40998 14045 41005
subst 40983 40985 40863 40995 41006
refl 40979
law 41008
subst 40982 40978 40863 41007 41009
+ 4512 27807
+ 3962 8536
= 41011 41012
spec 41003 67 41004
spec 41013 40971 41014
subst 40977 40979 40864 41010 41015
+ 14045 6983
+ 1411 41017
+ 4512 40852
= 41019 8536
= 40852 0
+ 67 8823
+ 14045 41022
+ 3962 1550
+ 2383 41024
= 41025 0
+ 14045 8823
+ 67 41027
+ 2383 1550
+ 3962 41029
= 41030 27807
spec 14052 8823 14053
refl 41028
law 41033
subst 41031 41027 40971 41032 41034
spec 40391 8823 40392
subst 41026 41028 40972 41035 41036
= 40852 14050
= 40851 0
* 5169 0
* 40870 8
= 41041 0
+ 62 598
+ 72 762
= 41044 0
+ 67 598
+ 3962 762
= 41047 27807
refl 41046
law 41049
subst 41048 598 8823 31317 41050
= 41044 31321
refl 41043
law 41053
subst 41052 62 67 7090 41054
subst 41045 41046 41022 41051 41055
spec 40951 0 40952
subst 41042 41043 41022 41056 41057
= 40851 67
refl 6983
law 41060
subst 41059 1108 5169 40964 41061
subst 41039 41040 41022 41058 41062
refl 41017
law 41064
subst 41038 6983 41022 41063 41065
subst 41021 41023 40972 41037 41066
refl 41018
law 41068
subst 41020 41017 40972 41067 41069
+ 0 40852
= 40853 41071
+ 2858 41017
refl 41073
law 41074
subst 41072 2858 1411 8570 41075
subst 40861 41018 40973 41070 41076
subst 40861 40973 40864 41016 41077
subst 40861 40864 40865 40970 41078
subst 40855 131 20 40860 41079
subst 40845 1108 145 40850 41080
mp 40841 40842 41081
intro 41082
mp 40838 3321 41083
intro 41084
gen 41085
mp 134 3321 41086
intro 41087
dne 41088
mp 40834 3321 41089
intro 41090
gen 41091
mp 149 3321 41092
intro 41093
dne 41094
intro 41095
intro 41096
gen 41097
gen 41098
gen 41099
gen 41100
mp 176 40830 41101
intro 41102
+ 2523 0
= 41104 151
imp 41105 92
all 41106
imp 41107 92
+ 2861 0
= 41109 2523
imp 41110 92
all 41111
imp 41112 92
+ 2523 11
= 41114 151
spec 41111 11 3321
+ 2861 21
= 41117 2750
= 41117 37623
= 41117 0
+ 8 13707
+ 0 41121
+ 1108 131
+ 30704 4190
= 0 41124
= 41124 0
+ 5169 2750
+ 40870 4986
= 41128 0
+ 0 13707
+ 8 41130
spec 35 13707 31120
+ 504 2750
+ 8 41133
+ 761 4986
+ 20 41135
= 41136 28
= 41135 0
+ 0 2523
+ 8 2861
= 41140 11
spec 7500 130 7501
refl 41139
law 41143
subst 41141 2523 13707 41142 41144
spec 7486 130 7493
subst 41138 41139 41130 41145 41146
refl 41134
law 41148
subst 41137 41133 41130 41147 41149
+ 40870 0
+ 20 3060
= 41151 41152
spec 14988 504 14989
spec 41153 2750 41154
subst 41129 41134 41131 41150 41155
subst 41129 41131 41122 41132 41156
+ 5169 131
+ 40870 4190
= 41159 41151
refl 41158
law 41161
subst 41160 131 2750 23385 41162
+ 0 4190
= 41124 41164
refl 41123
law 41166
subst 41165 1108 5169 40964 41167
subst 41126 41158 41127 41163 41168
subst 41126 41127 41122 41157 41169
subst 41125 41123 41122 41170 41167
+ 13707 16
+ 12200 30855
= 41173 0
+ 0 5169
+ 130 41175
+ 8 40870
+ 145 41177
= 41178 0
+ 130 5169
+ 0 41180
+ 145 40870
+ 8 41182
= 41183 11
+ 145 28
= 41185 40783
spec 23067 8 23068
spec 41186 504 41187
refl 41181
law 41189
subst 41184 41180 41121 41188 41190
spec 4285 5169 23069
subst 41179 41181 41122 41191 41192
+ 504 16
+ 130 41194
+ 761 30855
+ 145 41196
= 41197 146
= 41196 0
+ 0 1108
+ 8 30704
= 41201 11
refl 41200
law 41203
subst 41202 1108 5169 40964 41204
spec 7486 8 7493
subst 41199 41200 41175 41205 41206
refl 41195
law 41208
subst 41198 41194 41175 41207 41209
+ 12200 0
+ 145 3060
= 41211 41212
spec 23110 504 23111
spec 41213 16 41214
subst 41174 41195 41176 41210 41215
subst 41174 41176 41122 41193 41216
+ 13707 11
+ 12200 21
= 41219 41211
refl 41218
law 41221
subst 41220 11 16 4917 41222
+ 0 21
= 41117 41224
refl 41114
law 41226
subst 41225 2523 13707 41142 41227
subst 41120 41218 41172 41223 41228
subst 41120 41172 41122 41217 41229
subst 41120 41122 41123 41171 41230
subst 41119 131 20 40860 41231
subst 41118 1108 145 40850 41232
mp 41115 41116 41233
intro 41234
mp 41113 3321 41235
intro 41236
gen 41237
mp 134 3321 41238
intro 41239
dne 41240
mp 41108 3321 41241
intro 41242
gen 41243
mp 149 3321 41244
intro 41245
dne 41246
intro 41247
intro 41248
gen 41249
gen 41250
gen 41251
gen 41252
mp 163 41103 41253
intro 41254
= 4283 20
spec 38213 11 3321
+ 504 21
= 41258 0
= 41258 16
= 0 7817
subst 41261 4190 130 3321 29057
subst 3467 130 4190 41262 3469
+ 0 4986
+ 7817 8
= 0 41265
= 41265 0
+ 14589 8
= 41268 0
+ 8 4987
spec 35 145 31120
+ 20 1108
= 41272 28
spec 13686 0 13687
refl 4284
law 41275
subst 41273 146 4987 41274 41276
+ 20 3028
= 37525 41278
spec 14988 145 14989
spec 41279 0 41280
subst 41269 4284 41270 41277 41281
subst 41269 41270 41264 41271 41282
= 41265 16
spec 13686 8 13687
refl 13728
law 41286
subst 41284 4190 4986 41285 41287
subst 41267 40804 41264 41283 41288
subst 41266 13728 41264 41289 41287
+ 145 16
+ 504 30855
= 41292 0
+ 8 7817
= 41294 11
refl 41164
law 41296
subst 41295 4190 4986 41285 41297
spec 13695 0 13696
spec 23066 8 41299
subst 41293 41164 41264 41298 41300
= 41258 3028
refl 4283
law 41303
subst 41302 11 16 4917 41304
subst 41259 41291 41264 41301 41305
subst 41259 41264 13728 41290 41306
subst 41260 4190 130 41263 41307
subst 41259 131 20 40860 41308
mp 41256 41257 41309
intro 41310
mp 38215 3321 41311
intro 41312
gen 41313
mp 134 3321 41314
intro 41315
dne 41316
mp 30415 3321 41317
intro 41318
gen 41319
mp 134 3321 41320
intro 41321
dne 41322
intro 41323
intro 41324
gen 41325
gen 41326
gen 41327
mp 144 41255 41328
intro 41329
= 4063 0
spec 124 1 3321
= 4065 0
subst 41333 8 0 3321 4069
mp 41331 41332 41334
intro 41335
intro 41336
gen 41337
gen 41338
mp 129 41330 41339
intro 41340
= 6182 211
spec 118 54 3321
= 0 9
subst 41344 211 252 17779 40666
subst 17765 252 211 41345 6187
mp 41342 41343 41346
intro 41347
gen 41348
mp 121 41341 41349
intro 41350
spec 113 0 3321
mp 6 41352 38450
intro 41353
gen 41354
mp 116 41351 41355
intro 41356
spec 108 1 3321
mp 3 41358 17769
intro 41359
gen 41360
mp 111 41357 41361
intro 41362
= 21450 1
spec 103 1 3321
mul0 0
law 41366
mp 41364 41365 41367
intro 41368
gen 41369
mp 106 41363 41370
intro 41371
spec 98 0 3321
mp 59 41373 6208
intro 41374
gen 41375
mp 101 41372 41376
intro 41377
spec 93 54 3321
mp 56 41379 6336
intro 41380
gen 41381
mp 96 41378 41382
intro 41383
* 72 211
* 20 239
= 41385 41386
imp 87 41387
all 41388
* 62 1
* 8 21450
= 41390 41391
ind 87
* 72 1
= 41394 0
= 36314 73
= 0 36310
refl 21450
law 41398
subst 41397 21450 1 41367 41399
refl 36310
law 41401
subst 41396 1 21450 41400 41402
= 0 36314
subst 41404 36310 1 36319 41402
subst 3694 36310 41391 41403 41405
mul0 62
law 41407
subst 41395 1 41391 41406 41408
mp 41392 41393 41409
* 312 9
= 41411 0
+ 85 72
* 312 8
+ 41414 312
= 41415 0
+ 86 72
+ 33806 312
= 41418 0
+ 62 8
* 20 41420
+ 72 20
* 130 41422
= 41423 346
= 0 40269
mulS 8 0
law 41426
refl 239
law 41428
subst 41425 239 41420 41427 41429
refl 41421
law 41431
subst 41424 41420 239 41430 41432
= 0 41423
* 130 287
+ 33806 346
= 41435 41436
spec 4334 62 4335
spec 41437 8 41438
subst 41434 41421 41417 41439 41432
subst 41419 41421 41386 41433 41440
= 41415 4181
refl 41413
law 41443
subst 41442 85 86 3321 41444
subst 41416 41417 41386 41441 41445
mulS 72 0
law 41447
subst 41412 41413 41386 41446 41448
intro 41449
gen 41450
mp 41389 41410 41451
gen 41452
gen 41453
mp 90 41384 41454
intro 41455
* 629 8
= 41457 0
* 0 21
* 8 629
= 41460 0
+ 4199 67
+ 14045 3962
= 41463 0
+ 73 67
+ 166 3962
= 41466 38111
spec 69 0 3321
spec 68 8 41468
refl 41465
law 41470
subst 41467 67 62 41469 41471
= 41463 40345
spec 68 20 41468
refl 41462
law 41475
subst 41473 4199 73 41474 41476
subst 41464 41465 80 41472 41477
* 8 131
+ 14045 62
= 41479 41480
spec 76 20 6349
spec 41481 8 41482
subst 41461 41462 80 41478 41483
* 629 0
* 0 629
= 41485 41486
spec 69 21 3321
spec 41487 0 41488
subst 41458 41459 80 41484 41489
gen 41490
gen 41491
gen 41492
mp 84 41456 41493
intro 41494
* 20 40469
+ 72 238
= 41496 41497
imp 75 41498
all 41499
* 8 2
+ 62 36310
= 41501 41502
ind 75
* 20 4063
= 41505 0
+ 62 1
+ 72 1
= 41508 287
refl 41507
law 41510
subst 41509 1 36310 41405 41511
= 0 41508
add0 62
law 41514
subst 41513 41507 62 41515 41511
subst 6925 41507 41502 41512 41516
= 41505 73
refl 41501
law 41519
subst 41518 2 0 17769 41520
subst 41506 62 41502 41517 41521
mp 41503 41504 41522
* 130 40484
= 41524 0
* 20 12
* 130 40482
= 41527 0
+ 71 20
* 130 21
+ 41530 130
= 41531 0
+ 74 20
+ 312 166
+ 41534 130
= 41535 0
+ 73 20
+ 72 41537
+ 166 130
+ 312 41539
= 41540 313
mulS 20 0
law 41542
subst 40192 238 41537 41543 40194
refl 41538
law 41545
subst 41541 41537 238 41544 41546
+ 41534 0
+ 312 38111
= 41548 41549
+ 19337 0
+ 530 11
= 41551 41552
all 41553
spec 26 72 3321
spec 41554 73 41555
spec 41550 20 41556
subst 41536 41538 41497 41547 41557
= 41531 2750
refl 41529
law 41560
subst 41559 71 74 3321 41561
subst 41532 41533 41497 41558 41562
mulS 20 11
law 41564
subst 41528 41529 41497 41563 41565
= 41524 346
refl 41496
law 41568
subst 41567 40469 12 40487 41569
subst 41525 41526 41497 41566 41570
intro 41571
gen 41572
mp 41500 41523 41573
gen 41574
gen 41575
mp 78 41495 41576
intro 41577
= 239 34652
imp 68 41579
all 41580
= 21450 51
ind 68
= 36310 0
subst 19423 51 1 19422 19425
subst 41584 1 51 41585 41367
mp 41582 41583 41586
= 40269 0
= 41422 0
+ 67 8
= 0 6930
spec 65 0 3321
spec 64 8 41592
refl 34652
law 41594
subst 41591 34652 41590 41593 41595
= 41422 45
refl 41420
law 41598
subst 41597 62 67 3321 41599
subst 41589 41590 34652 41596 41600
subst 41588 41420 34652 41601 41427
intro 41602
gen 41603
mp 41581 41587 41604
gen 41605
mp 70 41578 41606
intro 41607
* 9 211
+ 239 211
= 41609 41610
imp 64 41611
all 41612
+ 21450 1
= 39936 41614
ind 64
= 39940 0
= 0 36311
add0 21450
law 41619
refl 41614
law 41621
subst 41618 41614 21450 41620 41622
subst 3694 21450 41614 41623 41400
subst 41617 1 41614 41624 39944
mp 41615 41616 41625
* 186 9
= 41627 0
+ 7082 186
= 41629 0
+ 63 9
+ 72 8
+ 41632 186
= 41633 0
+ 63 8
s 41635
+ 41632 20
s 41637
= 41638 0
+ 41420 0
s 41640
+ 41422 8
s 41642
= 41643 0
+ 41420 211
+ 41422 9
= 41646 3949
refl 41645
law 41648
subst 41647 41420 239 41430 41649
= 0 41646
addS 41420 0
law 41652
subst 41651 41645 41641 41653 41649
subst 41644 41645 41610 41650 41654
= 41638 211
+ 41632 0
+ 287 8
= 41657 41658
+ 1078 0
+ 313 8
= 41660 41661
all 41662
spec 32 62 3321
spec 41663 0 41664
spec 41659 8 41665
refl 41636
law 41667
subst 41656 41635 41640 41666 41668
subst 41639 41641 41610 41655 41669
addS 63 8
law 41671
subst 41634 41636 41610 41670 41672
= 41629 4164
subst 41674 61 63 3321 40059
subst 41630 41631 41610 41673 41675
mulS 9 0
law 41677
subst 41628 40057 41610 41676 41678
intro 41679
gen 41680
mp 41613 41626 41681
gen 41682
mp 66 41608 41683
intro 41684
* 54 211
= 41686 211
imp 59 41687
all 41688
= 26297 1
ind 59
mp 41690 41691 26361
* 54 9
= 41693 0
+ 58 54
+ 1353 54
= 41696 0
+ 58 1
s 41698
+ 1353 1
s 41700
= 41701 0
s 58
= 1354 211
refl 41703
law 41705
subst 41704 58 0 3321 41706
= 41701 211
add0 58
law 41709
refl 41699
law 41711
subst 41708 41698 58 41710 41712
subst 41702 41703 211 41707 41713
addS 58 1
law 41715
subst 41697 41699 211 41714 41716
mulS 54 0
law 41718
subst 41694 41695 211 41717 41719
intro 41720
gen 41721
mp 41689 41692 41722
mp 60 41685 41723
intro 41724
= 6330 0
+ 21450 0
+ 36310 8
= 41728 0
= 41728 16
refl 41727
law 41731
subst 41730 21450 1 41367 41732
subst 41729 5 0 38450 41733
mulS 0 1
law 41735
subst 41726 41727 0 41734 41736
gen 41737
mp 57 41725 41738
intro 41739
* 1 211
= 41741 1
imp 52 41742
all 41743
* 1 1
= 41745 1
ind 52
mul0 1
law 41748
mp 41746 41747 41749
* 1 9
= 41751 0
+ 51 1
+ 708 1
= 41754 0
add0 51
law 41756
subst 41755 51 1 3321 41757
mulS 1 0
law 41759
subst 41752 41753 1 41758 41760
intro 41761
gen 41762
mp 41744 41750 41763
mp 53 41740 41764
intro 41765
= 131 28
imp 41767 16744
= 146 11
imp 41769 7822
all 41770
spec 43 20 3321
spec 41771 8 41772
spec 41768 0 41773
spec 17 8 6186
subst 14359 16 11 41775 3321
subst 37701 45 11 41776 17758
mp 39 41774 41777
intro 41778
gen 41779
gen 41780
gen 41781
mp 50 41766 41782
intro 41783
= 17746 40469
imp 41785 40
imp 41 41786
all 41787
= 4063 2
imp 41789 122
ind 41
subst 41333 2 0 17769 3321
subst 546 4063 0 41792 37804
intro 41793
mp 41790 41791 41794
= 17745 12
inj 28 11
law 41797
subst 17752 40469 12 40487 3321
addS 20 0
law 41800
subst 17751 17746 17745 41801 17781
subst 17748 17746 12 41799 41802
mp 41796 41798 41803
mp 39 3321 41804
intro 41805
intro 41806
gen 41807
mp 41788 41795 41808
gen 41809
gen 41810
mp 44 41784 41811
intro 41812
+ 130 21
= 41814 0
+ 629 8
= 41816 0
+ 30855 0
= 646 31507
spec 14988 20 14989
spec 41819 0 41820
= 41816 16
refl 22
law 41823
subst 41822 21 30855 37491 41824
subst 41817 41818 34 41821 41825
= 0 41816
= 27589 31506
spec 13730 8 13731
spec 41828 0 41829
subst 41827 22 23 41830 41824
subst 41815 22 34 41826 41831
gen 41832
gen 41833
gen 41834
mp 38 41813 41835
intro 41836
+ 20 16
+ 153 20
= 0 41839
spec 13730 0 13731
spec 14987 8 41841
refl 29
law 41843
subst 41840 29 41838 41842 41844
= 41814 131
refl 23
law 41847
subst 41846 11 16 4917 41848
subst 41815 41838 29 41845 41849
subst 41817 23 29 41850 41830
gen 41851
gen 41852
gen 41853
mp 33 41837 41854
intro 41855
+ 21 211
+ 20 40469
= 41857 41858
imp 24 41859
all 41860
+ 11 1
+ 8 2
= 41862 41863
ind 24
+ 21 1
= 41866 0
= 21 28
= 0 4063
refl 2
law 41870
subst 41869 2 0 17769 41871
subst 41868 0 2 41872 37806
add0 11
law 41874
subst 41867 11 41863 41873 41875
mp 41864 41865 41876
+ 629 9
= 41878 0
s 22
s 41816
= 41881 0
s 23
s 41814
= 41884 0
+ 20 12
+ 130 40482
= 41887 131
refl 41886
law 41889
subst 41888 12 40469 40490 41890
= 0 41887
addS 20 11
law 41893
subst 41892 41886 41883 41894 41890
subst 41885 41886 41858 41891 41895
= 41881 211
refl 41880
law 41898
subst 41897 22 23 3321 41899
subst 41882 41883 41858 41896 41900
addS 21 0
law 41902
subst 41879 41880 41858 41901 41903
intro 41904
gen 41905
mp 41861 41877 41906
gen 41907
gen 41908
mp 27 41856 41909
intro 41910
= 40469 33200
imp 17 41912
all 41913
= 2 5
ind 17
= 0 39288
refl 5
law 41918
subst 41917 5 0 38450 41919
subst 41331 0 5 41920 17769
mp 41915 41916 41921
s 16
= 0 33203
spec 14 0 3321
spec 13 8 41925
subst 41924 33200 41923 41926 33212
= 40482 211
refl 12
law 41929
subst 41928 11 16 3321 41930
subst 40483 41923 33200 41927 41931
subst 40699 12 33200 41932 40487
intro 41933
gen 41934
mp 41914 41922 41935
gen 41936
mp 19 41911 41937
intro 41938
+ 9 211
s 40469
= 41940 41941
imp 13 41942
all 41943
+ 211 1
= 41945 17766
ind 13
+ 9 1
= 41948 0
subst 40649 0 2 41872 40666
add0 211
law 41951
subst 41949 211 17766 41950 41952
mp 41946 41947 41953
+ 186 9
= 41955 0
s 10
s 3947
= 41958 0
s 12
s 40482
= 41961 211
refl 41960
law 41963
subst 41962 12 40469 40490 41964
= 41958 211
refl 41957
law 41967
subst 41966 10 12 3321 41968
subst 41959 41960 41941 41965 41969
addS 9 0
law 41971
subst 41956 41957 41941 41970 41972
intro 41973
gen 41974
mp 41944 41954 41975
gen 41976
mp 15 41939 41977
intro 41978
= 5987 211
imp 6 41980
all 41981
= 16850 1
ind 6
mp 41983 41984 16855
+ 1 9
= 41986 0
s 5
s 39288
= 41989 211
refl 41988
law 41991
subst 41990 5 0 3321 41992
addS 1 0
law 41994
subst 41987 41988 211 41993 41995
intro 41996
gen 41997
mp 41982 41985 41998
mp 7 41979 41999
intro 42000
gen 17769
mp 4 42001 42002"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (((((n0 = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) * n6) = n0) → False)) → False) → (n5 = (n4 + (Nat.succ n3)))) → (((((∀ n6 : Nat, ((((Nat.succ n3) * n6) = n0) → False)) → False) → False) → (n5 = n4)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((((Nat.succ n3) = ((Nat.succ (Nat.succ 0)) * n2)) → ((n0 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((((Nat.succ n3) = ((Nat.succ (Nat.succ 0)) * n2)) → ((n0 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (((((n0 = 0) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) * n6) = n0) → False)) → False) → (n5 = (n4 + (Nat.succ n3)))) → (((((∀ n6 : Nat, ((((Nat.succ n3) * n6) = n0) → False)) → False) → False) → (n5 = n4)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (n0 = (n1 + n1))) ∧ (((n0 = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ (((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + ((Nat.succ (Nat.succ 0)) * n0))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n3) * n6) = n0)) → (n5 = (n4 + (Nat.succ n3)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) * n6) = n0)) → False) → (n5 = n4))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) ∧ (((Nat.succ n3) = ((Nat.succ (Nat.succ 0)) * n2)) ∧ (n0 = (n2 * n3))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) ∧ (((Nat.succ n3) = ((Nat.succ (Nat.succ 0)) * n2)) ∧ (n0 = (n2 * n3)))))))) → ((∃ n1 : Nat, (n0 = (n1 + n1))) ∧ (((n0 = 0) → False) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ (((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + ((Nat.succ (Nat.succ 0)) * n0))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n3) * n6) = n0)) → (n5 = (n4 + (Nat.succ n3)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) * n6) = n0)) → False) → (n5 = n4)))))))))))))))))) :=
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
