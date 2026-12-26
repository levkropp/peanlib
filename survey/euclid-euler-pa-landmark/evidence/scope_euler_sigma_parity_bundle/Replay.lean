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
  peanis_table% "v n2
z
= 0 1
bot
imp 2 3
s 1
v n0
+ 5 6
v n1
* 5 8
s 9
= 7 10
imp 11 3
all 12
imp 13 3
* 6 10
+ 15 1
= 0 16
imp 17 3
all 18
imp 19 3
imp 20 3
imp 14 21
imp 22 3
v n4
s 24
+ 25 6
v n5
s 27
* 28 8
s 29
= 26 30
imp 31 3
all 32
imp 33 3
* 6 30
+ 35 24
= 0 36
imp 37 3
all 38
imp 39 3
imp 40 3
imp 34 41
imp 42 3
v n3
s 44
+ 45 6
v n8
= 46 47
imp 48 3
all 49
imp 50 3
s 0
+ 52 6
* 45 24
s 54
= 53 55
imp 56 3
all 57
imp 58 3
* 6 55
+ 60 0
= 27 61
imp 62 3
all 63
imp 64 3
imp 65 3
imp 59 66
imp 67 3
s 8
+ 69 6
s 45
* 71 24
s 72
= 70 73
imp 74 3
all 75
imp 76 3
* 6 73
+ 78 8
= 27 79
imp 80 3
all 81
imp 82 3
imp 83 3
imp 77 84
imp 85 3
* 45 6
= 87 47
imp 88 3
all 89
imp 90 3
s 5
* 92 6
+ 93 5
= 45 94
imp 95 3
all 96
imp 97 3
imp 98 3
imp 91 99
imp 100 3
+ 8 52
= 6 102
imp 101 103
imp 101 3
= 6 8
imp 105 106
imp 107 3
imp 104 108
imp 109 3
imp 86 110
imp 68 111
imp 51 112
all 113
all 114
all 115
imp 116 3
imp 43 117
imp 118 3
imp 119 3
imp 23 120
imp 121 3
imp 122 3
all 123
imp 124 3
imp 125 3
all 126
imp 127 3
* 92 27
s 129
* 130 8
s 131
= 46 132
imp 133 3
all 134
imp 135 3
* 6 132
+ 137 44
= 0 138
imp 139 3
all 140
imp 141 3
imp 142 3
imp 136 143
imp 144 3
* 92 47
= 46 146
imp 147 3
all 148
imp 149 3
= 87 146
imp 151 3
all 152
imp 153 3
imp 154 99
imp 155 3
imp 156 103
imp 156 3
imp 158 106
imp 159 3
imp 157 160
imp 161 3
imp 86 162
imp 68 163
imp 150 164
all 165
all 166
all 167
imp 168 3
imp 145 169
imp 170 3
imp 171 3
imp 23 172
imp 173 3
imp 174 3
all 175
imp 176 3
imp 177 3
all 178
imp 179 3
imp 180 106
imp 128 181
imp 4 182
all 183
all 184
all 185
= 24 94
imp 187 3
all 188
imp 189 3
v n9
= 87 191
imp 192 3
all 193
imp 194 3
imp 195 103
imp 195 3
imp 197 106
imp 198 3
imp 196 199
imp 200 3
imp 86 201
imp 68 202
imp 51 203
all 204
all 205
all 206
imp 207 3
imp 43 208
imp 209 3
imp 210 3
imp 23 211
imp 212 3
imp 213 3
all 214
imp 215 3
imp 216 3
all 217
imp 218 3
= 46 30
imp 220 3
all 221
imp 222 3
+ 35 44
= 0 224
imp 225 3
all 226
imp 227 3
imp 228 3
imp 223 229
imp 230 3
imp 195 99
imp 232 3
imp 233 103
imp 233 3
imp 235 106
imp 236 3
imp 234 237
imp 238 3
imp 86 239
imp 68 240
imp 51 241
all 242
all 243
all 244
imp 245 3
imp 231 246
imp 247 3
imp 248 3
imp 23 249
imp 250 3
imp 251 3
all 252
imp 253 3
imp 254 3
all 255
imp 256 3
= 8 6
imp 257 258
imp 219 259
imp 190 260
all 261
all 262
all 263
all 264
= 44 1
imp 266 3
+ 28 6
v n6
* 92 269
s 270
* 271 8
s 272
= 268 273
imp 274 3
all 275
imp 276 3
* 6 273
+ 278 27
= 0 279
imp 280 3
all 281
imp 282 3
imp 283 3
imp 277 284
imp 285 3
* 92 191
= 46 287
imp 288 3
all 289
imp 290 3
= 87 287
imp 292 3
all 293
imp 294 3
imp 295 103
imp 295 3
imp 297 106
imp 298 3
imp 296 299
imp 300 3
imp 86 301
imp 68 302
imp 291 303
all 304
all 305
all 306
imp 307 3
imp 286 308
imp 309 3
imp 310 3
imp 23 311
imp 312 3
imp 313 3
all 314
imp 315 3
imp 316 3
all 317
imp 318 3
s 269
* 320 8
s 321
= 26 322
imp 323 3
all 324
imp 325 3
* 6 322
+ 327 24
= 0 328
imp 329 3
all 330
imp 331 3
imp 332 3
imp 326 333
imp 334 3
= 46 191
imp 336 3
all 337
imp 338 3
imp 339 203
all 340
all 341
all 342
imp 343 3
imp 335 344
imp 345 3
imp 346 3
imp 23 347
imp 348 3
imp 349 3
all 350
imp 351 3
imp 352 3
all 353
imp 354 3
= 46 322
imp 356 3
all 357
imp 358 3
+ 327 44
= 0 360
imp 361 3
all 362
imp 363 3
imp 364 3
imp 359 365
imp 366 3
imp 339 241
all 368
all 369
all 370
imp 371 3
imp 367 372
imp 373 3
imp 374 3
imp 23 375
imp 376 3
imp 377 3
all 378
imp 379 3
imp 380 3
all 381
imp 382 3
* 92 8
+ 384 6
= 0 385
imp 383 386
imp 355 387
imp 319 388
imp 267 389
all 390
all 391
all 392
all 393
imp 394 3
imp 265 395
imp 396 3
imp 397 3
imp 186 398
imp 399 3"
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
= 10 20
imp 249 92
all 250
imp 251 92
imp 218 252
all 253
all 254
s 145
+ 256 0
v n5
s 258
= 257 259
imp 260 92
all 261
imp 262 92
* 256 8
+ 264 130
= 265 258
* 256 0
+ 267 20
= 268 258
imp 269 222
imp 266 270
imp 263 271
all 272
all 273
all 274
all 275
all 276
all 277
s 130
= 187 279
imp 280 92
all 281
imp 282 92
* 279 0
+ 284 20
= 285 145
imp 286 92
all 287
imp 288 92
imp 289 92
imp 283 290
imp 291 92
= 10 279
imp 293 92
all 294
imp 295 92
+ 284 8
= 297 145
imp 298 92
all 299
imp 300 92
imp 301 92
imp 296 302
imp 303 92
imp 304 122
imp 292 305
all 306
all 307
all 308
all 309
* 186 130
s 311
= 10 312
imp 313 92
all 314
imp 315 92
* 0 312
+ 317 8
= 145 318
imp 319 92
all 320
imp 321 92
imp 322 92
imp 316 323
imp 324 92
* 312 0
+ 326 8
= 327 145
imp 328 92
all 329
imp 330 92
imp 331 92
imp 316 332
imp 333 92
imp 325 334
all 335
all 336
all 337
all 338
* 279 145
s 340
= 187 341
imp 342 92
all 343
imp 344 92
* 0 341
+ 346 20
= 258 347
imp 348 92
all 349
imp 350 92
imp 351 92
imp 345 352
imp 353 92
= 10 341
imp 355 92
all 356
imp 357 92
+ 346 8
= 258 359
imp 360 92
all 361
imp 362 92
imp 363 92
imp 358 364
imp 365 92
imp 366 122
imp 354 367
all 368
all 369
all 370
all 371
all 372
+ 54 0
= 374 9
imp 375 92
all 376
imp 377 92
all 378
= 297 20
imp 380 92
all 381
imp 382 92
imp 383 92
imp 296 384
imp 385 92
imp 386 92
all 387
imp 388 92
all 389
all 390
imp 334 325
all 392
all 393
all 394
all 395
imp 325 92
all 397
imp 398 92
all 399
all 400
all 401
imp 234 92
all 403
imp 404 92
imp 405 209
all 406
= 62 20
imp 408 92
all 409
imp 410 92
imp 411 411
imp 105 412
all 413
imp 414 92
imp 95 415
imp 416 92
imp 417 92
imp 105 418
imp 419 92
all 420
= 374 8
imp 422 92
all 423
imp 424 92
imp 425 215
all 426
= 10 130
imp 428 92
all 429
imp 430 92
+ 72 0
= 432 130
imp 433 92
imp 431 434
imp 435 92
imp 436 92
all 437
imp 438 92
imp 439 92
all 440
imp 441 92
imp 425 442
all 443
all 444
= 20 1
= 0 130
imp 446 447
= 374 130
imp 449 92
all 450
imp 451 92
* 130 0
+ 453 8
= 454 145
imp 455 92
all 456
imp 457 92
imp 458 92
imp 431 459
imp 460 92
imp 452 461
imp 462 92
imp 448 463
imp 464 92
imp 436 465
all 466
all 467
all 468
all 469
= 8 1
= 0 20
imp 471 472
= 374 20
imp 474 92
all 475
imp 476 92
+ 73 8
= 478 130
imp 479 92
all 480
imp 481 92
imp 482 92
imp 252 483
imp 484 92
imp 477 485
imp 486 92
imp 473 487
imp 488 92
imp 489 92
all 490
imp 491 92
all 492
all 493
imp 191 126
all 495
all 496
= 62 130
imp 498 92
all 499
imp 500 92
= 62 145
imp 502 92
all 503
imp 504 92
imp 501 411
imp 505 506
all 507
imp 508 92
imp 411 509
imp 510 92
imp 511 92
imp 501 512
imp 513 92
imp 505 411
imp 501 515
all 516
imp 517 92
imp 501 518
imp 519 92
imp 520 92
imp 411 521
imp 522 92
imp 514 523
all 524
all 525
all 526
= 453 20
imp 528 92
all 529
imp 530 92
= 453 21
imp 532 92
all 533
imp 534 92
= 453 8
imp 536 92
all 537
imp 538 92
imp 535 539
imp 531 540
all 541
all 542
all 543
imp 535 531
imp 539 545
all 546
all 547
all 548
+ 20 166
+ 1 453
= 550 551
imp 552 92
all 553
imp 554 92
imp 555 92
all 556
imp 557 92
= 73 8
imp 559 92
all 560
imp 561 92
imp 558 562
all 563
all 564
* 258 8
+ 145 566
* 258 0
+ 130 568
= 567 569
imp 570 92
all 571
imp 572 92
imp 573 92
all 574
imp 575 92
+ 130 566
+ 20 568
= 577 578
imp 579 92
all 580
imp 581 92
imp 582 92
all 583
imp 584 92
= 567 578
imp 586 92
all 587
imp 588 92
imp 589 92
all 590
imp 591 92
imp 585 592
imp 576 593
all 594
all 595
all 596
all 597
* 145 8
+ 130 599
* 145 0
+ 20 601
= 600 602
imp 603 92
all 604
imp 605 92
imp 606 92
all 607
imp 608 92
+ 20 599
+ 130 601
= 610 611
imp 612 92
all 613
imp 614 92
imp 615 92
all 616
imp 617 92
imp 609 618
all 619
all 620
all 621
= 601 130
imp 623 92
all 624
imp 625 92
imp 609 585
imp 626 627
all 628
all 629
all 630
all 631
imp 562 558
all 633
all 634
= 62 258
imp 636 92
all 637
imp 638 92
imp 639 411
imp 505 640
all 641
imp 642 92
imp 505 643
imp 644 92
imp 645 92
imp 501 646
imp 647 92
imp 501 640
all 649
imp 650 92
imp 505 651
imp 652 92
imp 653 92
imp 411 654
imp 655 92
imp 648 656
imp 576 657
all 658
all 659
all 660
all 661
imp 446 471
= 10 145
imp 664 92
all 665
imp 666 92
* 130 20
+ 668 0
= 669 145
imp 670 92
imp 667 671
imp 672 92
imp 673 92
all 674
imp 675 92
imp 452 676
imp 677 92
imp 663 678
imp 679 92
imp 436 680
all 681
all 682
all 683
all 684
imp 471 209
imp 477 439
imp 687 92
imp 686 688
imp 689 92
imp 690 92
all 691
imp 692 92
all 693
all 694
+ 279 0
= 696 258
imp 697 92
all 698
imp 699 92
* 145 130
+ 701 20
= 702 258
imp 703 92
imp 700 704
imp 705 92
= 10 258
imp 707 92
all 708
imp 709 92
+ 599 0
= 711 258
imp 712 92
imp 710 713
imp 714 92
= 130 8
= 20 0
imp 717 92
imp 716 718
imp 719 92
imp 715 720
imp 706 721
all 722
all 723
all 724
all 725
all 726
all 727
imp 465 436
imp 680 729
imp 452 730
all 731
all 732
all 733
all 734
imp 465 433
imp 680 736
all 737
all 738
all 739
all 740
+ 145 453
= 550 742
imp 743 92
all 744
imp 745 92
imp 746 92
all 747
imp 748 92
imp 489 749
all 750
all 751
all 752
= 130 1
= 8 20
imp 754 755
= 374 145
imp 757 92
all 758
imp 759 92
= 187 145
imp 761 92
all 762
imp 763 92
+ 601 20
= 765 130
imp 766 92
all 767
imp 768 92
imp 769 92
imp 764 770
imp 771 92
imp 760 772
imp 773 92
imp 756 774
imp 775 92
imp 639 515
all 777
imp 778 92
imp 501 779
imp 780 92
imp 781 92
imp 505 782
imp 783 92
imp 656 784
imp 776 785
all 786
all 787
all 788
all 789
= 28 130
imp 791 92
all 792
imp 793 92
imp 514 92
all 795
imp 796 92
imp 794 797
all 798
all 799
all 800
all 797
all 802
imp 562 539
imp 531 804
all 805
all 806
all 807
* 668 0
= 809 166
imp 810 92
all 811
imp 812 92
imp 562 813
all 814
all 815
all 816
imp 446 92
imp 813 562
imp 818 819
all 820
all 821
all 822
= 453 258
imp 824 92
all 825
imp 826 92
= 453 145
imp 828 92
all 829
imp 830 92
v n6
= 62 832
imp 833 92
all 834
imp 835 92
imp 639 505
imp 836 837
all 838
imp 839 92
imp 831 840
imp 841 92
imp 842 92
imp 827 843
imp 844 92
* 20 258
= 62 846
imp 847 92
all 848
imp 849 92
* 20 145
= 62 851
imp 852 92
all 853
imp 854 92
* 20 130
= 62 856
imp 857 92
all 858
imp 859 92
imp 855 860
imp 850 861
imp 845 862
all 863
all 864
all 865
all 866
all 867
imp 122 562
all 869
all 870
= 0 54
imp 411 872
imp 501 873
all 874
= 58 20
imp 876 92
all 877
imp 878 92
= 62 54
imp 880 92
all 881
imp 882 92
imp 411 883
imp 501 884
all 885
imp 886 92
imp 100 887
imp 888 92
imp 889 92
imp 879 890
imp 891 92
imp 875 892
all 893
all 894
= 453 72
imp 896 92
all 897
imp 898 92
imp 531 899
all 900
all 901
all 902
imp 501 872
imp 411 904
all 905
= 62 668
imp 907 92
all 908
imp 909 92
imp 910 501
imp 501 910
imp 912 92
imp 911 913
imp 914 92
imp 906 915
all 916
all 917
all 918
s 54
= 920 1
= 0 8
imp 921 922
= 374 920
imp 924 92
all 925
imp 926 92
= 10 920
imp 928 92
all 929
imp 930 92
* 920 0
+ 932 8
= 933 20
imp 934 92
all 935
imp 936 92
imp 937 92
imp 931 938
imp 939 92
imp 927 940
imp 941 92
imp 923 942
imp 943 92
imp 210 872
imp 944 945
all 946
all 947
+ 0 0
= 8 949
imp 950 92
all 951
imp 952 92
= 932 8
imp 954 92
all 955
imp 956 92
imp 953 957
imp 957 953
imp 959 92
imp 958 960
imp 961 92
all 962
= 28 72
imp 964 92
all 965
imp 966 92
imp 425 967
all 968
all 969
imp 210 126
imp 562 971
all 972
all 973
+ 20 145
+ 975 566
+ 20 130
+ 977 568
= 976 978
imp 979 92
all 980
imp 981 92
imp 982 92
all 983
imp 984 92
imp 985 576
all 986
all 987
all 988
all 989
imp 576 985
all 991
all 992
all 993
all 994
+ 130 20
+ 996 601
= 600 997
imp 998 92
all 999
imp 1000 92
imp 1001 92
all 1002
imp 1003 92
imp 1004 539
imp 539 1004
imp 1006 92
imp 1005 1007
imp 1008 92
all 1009
all 1010
all 1011
+ 977 0
= 1013 8
imp 1014 92
all 1015
imp 1016 92
imp 204 1017
imp 609 1018
all 1019
all 1020
all 1021
+ 8 130
= 187 1023
imp 1024 92
all 1025
imp 1026 92
imp 1027 126
imp 609 1028
all 1029
all 1030
all 1031
= 187 130
imp 1033 92
all 1034
imp 1035 92
imp 431 122
imp 1036 1037
imp 609 1038
all 1039
all 1040
all 1041
+ 20 453
= 550 1043
imp 1044 92
all 1045
imp 1046 92
imp 1047 92
all 1048
imp 1049 92
all 1050
all 1051
* 1 8
+ 130 1053
+ 20 51
= 1054 1055
imp 1056 92
all 1057
imp 1058 92
imp 1059 92
all 1060
imp 1061 92
imp 1062 122
imp 122 1062
imp 1064 92
imp 1063 1065
imp 1066 92
all 1067
all 1068
= 145 1
= 8 130
imp 1070 1071
= 374 258
imp 1073 92
all 1074
imp 1075 92
= 187 258
imp 1077 92
all 1078
imp 1079 92
+ 568 20
= 1081 145
imp 1082 92
all 1083
imp 1084 92
imp 1085 92
imp 1080 1086
imp 1087 92
imp 1076 1088
imp 1089 92
imp 1072 1090
imp 1091 92
imp 1070 472
+ 568 8
= 1094 130
imp 1095 92
all 1096
imp 1097 92
imp 1098 92
imp 710 1099
imp 1100 92
imp 1076 1101
imp 1102 92
imp 1093 1103
imp 1104 92
* 832 8
+ 258 1106
* 832 0
+ 145 1108
= 1107 1109
imp 1110 92
all 1111
imp 1112 92
imp 1113 92
all 1114
imp 1115 92
imp 1116 122
imp 122 1116
imp 1118 92
imp 1117 1119
imp 1120 92
imp 1105 1121
imp 1092 1122
all 1123
all 1124
all 1125
all 1126
all 1127
imp 446 1071
+ 453 20
= 1130 145
imp 1131 92
all 1132
imp 1133 92
imp 1134 92
imp 1036 1135
imp 1136 92
imp 452 1137
imp 1138 92
imp 1129 1139
imp 1140 92
imp 465 122
imp 1141 1142
all 1143
all 1144
all 1145
all 1146
= 478 1
imp 1148 92
all 1149
imp 1150 92
imp 1151 92
imp 252 1152
imp 1153 92
imp 477 1154
imp 1155 92
imp 686 1156
imp 1157 92
imp 1158 209
all 1159
all 1160
= 73 130
imp 1162 92
all 1163
imp 1164 92
imp 209 1165
imp 1165 209
imp 1167 92
imp 1166 1168
imp 1169 92
imp 489 1170
all 1171
all 1172
all 1173
+ 145 72
+ 130 73
= 1175 1176
imp 1177 92
all 1178
imp 1179 92
imp 1180 92
all 1181
imp 1182 92
imp 471 447
= 478 145
imp 1185 92
all 1186
imp 1187 92
imp 1188 92
imp 252 1189
imp 1190 92
imp 477 1191
imp 1192 92
imp 1184 1193
imp 1194 92
imp 1195 472
all 1196
imp 204 1197
imp 1183 1198
all 1199
all 1200
all 1201
imp 944 209
all 1203
imp 953 1204
imp 1204 953
imp 1206 92
imp 1205 1207
imp 1208 92
all 1209
imp 953 92
imp 944 872
all 1212
imp 1211 1213
imp 1213 1211
imp 1215 92
imp 1214 1216
imp 1217 92
all 1218
* 920 8
+ 1220 54
= 932 1221
imp 1222 92
all 1223
all 1224
imp 1224 92
imp 1226 92
all 1227
= 1221 949
imp 1229 92
all 1230
imp 1231 92
imp 1232 92
all 1233
+ 932 54
= 8 1235
imp 1236 92
all 1237
imp 1238 92
imp 1211 1239
imp 1239 1211
imp 1241 92
imp 1240 1242
imp 1243 92
all 1244
imp 875 906
all 1246
all 1247
= 51 8
imp 1249 92
all 1250
imp 1251 92
imp 1252 209
all 1253
imp 411 122
imp 562 1255
all 1256
all 1257
imp 883 872
all 1259
+ 668 54
= 62 1261
imp 1262 92
all 1263
imp 1264 92
imp 1265 873
all 1266
all 1267
all 1268
= 62 920
imp 1270 92
all 1271
imp 1272 92
imp 1273 873
all 1274
imp 1275 1239
imp 1239 1275
imp 1277 92
imp 1276 1278
imp 1279 92
all 1280
imp 1273 872
imp 411 1282
all 1283
imp 1284 1239
imp 1239 1284
imp 1286 92
imp 1285 1287
imp 1288 92
all 1289
* 920 20
= 62 1291
imp 1292 92
all 1293
imp 1294 92
imp 1295 411
imp 411 1295
imp 1297 92
imp 1296 1298
imp 1299 92
imp 1239 1300
all 1301
all 1302
* 54 8
s 1304
= 374 1305
imp 1306 92
all 1307
imp 1308 92
* 0 1305
+ 1310 1
= 20 1311
imp 1312 92
all 1313
imp 1314 92
imp 1315 92
imp 1309 1316
imp 1317 92
* 259 8
s 1319
= 257 1320
imp 1321 92
all 1322
imp 1323 92
* 0 1320
+ 1325 145
= 20 1326
imp 1327 92
all 1328
imp 1329 92
imp 1330 92
imp 1324 1331
imp 1332 92
v n8
= 696 1334
imp 1335 92
all 1336
imp 1337 92
s 279
* 1339 145
s 1340
= 10 1341
imp 1342 92
all 1343
imp 1344 92
* 0 1341
+ 1346 8
= 258 1347
imp 1348 92
all 1349
imp 1350 92
imp 1351 92
imp 1345 1352
imp 1353 92
v n9
* 920 1355
= 284 1356
imp 1357 92
all 1358
imp 1359 92
= 279 1235
imp 1361 92
all 1362
imp 1363 92
imp 1364 92
imp 1360 1365
imp 1366 92
+ 8 186
= 0 1368
imp 1367 1369
imp 1367 92
imp 1371 922
imp 1372 92
imp 1370 1373
imp 1374 92
imp 1354 1375
imp 354 1376
imp 1338 1377
all 1378
all 1379
all 1380
imp 1381 92
imp 1333 1382
imp 1383 92
imp 1384 92
imp 1318 1385
imp 1386 92
imp 1387 92
all 1388
imp 1389 92
imp 1390 92
all 1391
imp 1392 92
= 696 1320
imp 1394 92
all 1395
imp 1396 92
+ 1325 130
= 20 1398
imp 1399 92
all 1400
imp 1401 92
imp 1402 92
imp 1397 1403
imp 1404 92
= 284 1355
imp 1406 92
all 1407
imp 1408 92
imp 1409 1365
imp 1410 92
imp 1411 1369
imp 1411 92
imp 1413 922
imp 1414 92
imp 1412 1415
imp 1416 92
imp 1354 1417
imp 354 1418
imp 1338 1419
all 1420
all 1421
all 1422
imp 1423 92
imp 1405 1424
imp 1425 92
imp 1426 92
imp 1318 1427
imp 1428 92
imp 1429 92
all 1430
imp 1431 92
imp 1432 92
all 1433
imp 1434 92
imp 1435 122
imp 1393 1436
all 1437
all 1438
all 1439
all 1440
= 374 72
imp 1442 92
all 1443
imp 1444 92
imp 425 1445
imp 477 1446
all 1447
all 1448
= 11 130
imp 1450 92
all 1451
imp 1452 92
imp 1453 411
imp 425 1454
all 1455
imp 139 92
imp 1456 1457
imp 1458 92
imp 1459 92
imp 425 1460
imp 1461 92
imp 1462 92
all 1463
imp 1464 92
all 1465
all 1466
* 8 8
* 8 1468
s 1469
= 61 1470
imp 1471 92
all 1472
imp 1473 92
imp 425 1474
all 1475
* 668 62
* 166 73
= 1477 1478
all 1479
all 1480
all 1481
all 1482
= 11 145
imp 1484 92
all 1485
imp 1486 92
imp 1487 639
imp 425 1488
all 1489
* 186 258
s 1491
* 1492 8
* 279 258
s 1494
* 1495 0
s 1496
= 1493 1497
imp 1498 92
all 1499
imp 1500 92
imp 1501 92
all 1502
imp 1503 92
imp 252 1504
imp 794 1505
imp 1490 1506
imp 760 1507
all 1508
all 1509
all 1510
all 1511
s 73
* 8 1513
+ 1514 0
* 20 1515
s 1516
s 72
* 1518 1513
= 1517 1519
all 1520
all 1521
all 1522
imp 222 501
imp 425 1524
all 1525
* 9 145
s 1527
* 1528 0
* 341 20
s 1530
= 1529 1531
imp 1532 92
all 1533
imp 1534 92
imp 431 1535
all 1536
imp 1537 92
all 1538
imp 1539 92
imp 1526 1540
imp 477 1541
all 1542
all 1543
s 284
+ 668 8
* 1545 1546
+ 20 1547
* 0 1546
+ 1549 20
* 1550 279
+ 1551 8
= 1548 1552
all 1553
all 1554
all 1555
all 1556
* 341 0
= 1558 8
imp 1559 92
all 1560
imp 1561 92
+ 258 8
= 1563 347
imp 1564 92
all 1565
imp 1566 92
imp 1567 92
imp 345 1568
imp 1569 92
imp 1562 1570
imp 354 1571
all 1572
all 1573
all 1574
all 1575
all 1576
imp 1453 505
imp 425 1578
all 1579
= 8 347
imp 1581 92
all 1582
imp 1583 92
imp 1584 92
imp 345 1585
imp 1586 92
* 186 832
s 1588
= 10 1589
imp 1590 92
all 1591
imp 1592 92
v n7
* 0 1589
+ 1595 8
= 1594 1596
imp 1597 92
all 1598
imp 1599 92
imp 1600 92
imp 1593 1601
imp 1602 92
= 130 1596
imp 1604 92
all 1605
imp 1606 92
imp 1607 92
imp 1593 1608
imp 1609 92
imp 1603 1610
imp 1080 1611
all 1612
all 1613
imp 1614 92
imp 1587 1615
imp 1616 92
imp 1617 92
all 1618
imp 1619 92
imp 1453 1620
imp 1580 1621
imp 452 1622
all 1623
all 1624
all 1625
all 1626
imp 325 1487
all 1628
all 1629
all 1630
all 1631
= 146 8
imp 1633 92
all 1634
imp 1635 92
* 186 145
s 1637
= 10 1638
imp 1639 92
all 1640
imp 1641 92
* 0 1638
+ 1643 8
= 130 1644
imp 1645 92
all 1646
imp 1647 92
imp 1648 92
imp 1642 1649
imp 1650 92
imp 1603 1651
imp 1080 1652
all 1653
all 1654
imp 1655 92
all 1656
imp 1657 92
imp 1636 1658
imp 1456 1659
imp 425 1660
all 1661
all 1662
all 1663
all 1664
s 264
= 696 1666
imp 1667 92
all 1668
imp 1669 92
* 0 1666
+ 1671 130
= 20 1672
imp 1673 92
all 1674
imp 1675 92
imp 1676 92
imp 1670 1677
imp 1678 92
= 187 832
imp 1680 92
all 1681
imp 1682 92
* 186 1594
s 1684
= 10 1685
imp 1686 92
all 1687
imp 1688 92
* 0 1685
+ 1690 8
= 1334 1691
imp 1692 92
all 1693
imp 1694 92
imp 1695 92
imp 1689 1696
imp 1697 92
imp 1698 325
imp 1683 1699
all 1700
all 1701
imp 1702 92
imp 1679 1703
imp 1704 92
imp 1705 92
all 1706
imp 1707 92
imp 1708 92
all 1709
imp 1710 92
all 1711
all 1712
all 1713
all 1714
* 186 1334
s 1716
= 10 1717
imp 1718 92
all 1719
imp 1720 92
* 0 1717
+ 1722 8
= 1355 1723
imp 1724 92
all 1725
imp 1726 92
imp 1727 92
imp 1721 1728
imp 1729 92
imp 1730 1603
imp 1080 1731
all 1732
all 1733
= 258 1644
imp 1735 92
all 1736
imp 1737 92
imp 1738 92
imp 1642 1739
imp 1740 92
imp 1741 1603
imp 1036 1742
imp 1734 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
imp 1333 1424
imp 1752 92
imp 1753 92
imp 1318 1754
imp 1755 92
imp 1756 92
all 1757
imp 1758 92
imp 1759 92
all 1760
imp 1761 92
= 284 145
imp 1763 92
all 1764
imp 1765 92
imp 1766 1365
imp 1767 92
imp 1768 1369
imp 1768 92
imp 1770 922
imp 1771 92
imp 1769 1772
imp 1773 92
s 259
* 1775 8
s 1776
= 696 1777
imp 1778 92
all 1779
imp 1780 92
* 0 1777
+ 1782 130
= 20 1783
imp 1784 92
all 1785
imp 1786 92
imp 1787 92
imp 1781 1788
imp 1789 92
s 1334
= 696 1791
imp 1792 92
all 1793
imp 1794 92
imp 1795 1419
all 1796
all 1797
all 1798
imp 1799 92
imp 1790 1800
imp 1801 92
imp 1802 92
imp 1318 1803
imp 1804 92
imp 1805 92
all 1806
imp 1807 92
imp 1808 92
all 1809
imp 1810 92
imp 1774 1811
imp 1762 1812
all 1813
all 1814
all 1815
all 1816
imp 471 92
= 696 1594
imp 1819 92
all 1820
imp 1821 92
= 284 1594
imp 1823 92
all 1824
imp 1825 92
imp 1826 1365
imp 1827 92
imp 1828 1369
imp 1828 92
imp 1830 922
imp 1831 92
imp 1829 1832
imp 1833 92
imp 1354 1834
imp 354 1835
imp 1822 1836
all 1837
all 1838
all 1839
imp 1840 92
imp 1679 1841
imp 1842 92
imp 1843 92
imp 1318 1844
imp 1845 92
imp 1846 92
all 1847
imp 1848 92
imp 1849 92
all 1850
imp 1851 92
+ 258 130
s 1853
* 1854 8
s 1855
= 257 1856
imp 1857 92
all 1858
imp 1859 92
* 0 1856
+ 1861 145
= 20 1862
imp 1863 92
all 1864
imp 1865 92
imp 1866 92
imp 1860 1867
imp 1868 92
+ 1334 832
= 696 1870
imp 1871 92
all 1872
imp 1873 92
= 284 1334
imp 1875 92
all 1876
imp 1877 92
imp 1878 1365
imp 1879 92
imp 1880 1369
imp 1880 92
imp 1882 922
imp 1883 92
imp 1881 1884
imp 1885 92
imp 1354 1886
imp 354 1887
imp 1874 1888
all 1889
all 1890
all 1891
imp 1892 92
imp 1869 1893
imp 1894 92
imp 1895 92
imp 1318 1896
imp 1897 92
imp 1898 92
all 1899
imp 1900 92
imp 1901 92
all 1902
imp 1903 92
all 1904
imp 1852 1905
imp 1818 1906
all 1907
all 1908
imp 1338 1888
all 1910
all 1911
all 1912
imp 1913 92
imp 1333 1914
imp 1915 92
imp 1916 92
imp 1318 1917
imp 1918 92
imp 1919 92
all 1920
imp 1921 92
imp 1922 92
all 1923
imp 1924 92
* 920 258
s 1926
* 1927 8
s 1928
= 696 1929
imp 1930 92
all 1931
imp 1932 92
* 0 1929
+ 1934 130
= 20 1935
imp 1936 92
all 1937
imp 1938 92
imp 1939 92
imp 1933 1940
imp 1941 92
* 920 1334
= 696 1943
imp 1944 92
all 1945
imp 1946 92
= 284 1943
imp 1948 92
all 1949
imp 1950 92
imp 1951 1365
imp 1952 92
imp 1953 1369
imp 1953 92
imp 1955 922
imp 1956 92
imp 1954 1957
imp 1958 92
imp 1354 1959
imp 354 1960
imp 1947 1961
all 1962
all 1963
all 1964
imp 1965 92
imp 1942 1966
imp 1967 92
imp 1968 92
imp 1318 1969
imp 1970 92
imp 1971 92
all 1972
imp 1973 92
imp 1974 92
all 1975
imp 1976 92
imp 1977 922
imp 1925 1978
imp 818 1979
all 1980
all 1981
all 1982
imp 957 92
imp 1239 1984
all 1985
= 20 1235
imp 1987 92
all 1988
imp 1989 92
imp 562 1990
imp 1239 1991
all 1992
all 1993
= 145 1235
imp 1995 92
all 1996
imp 1997 92
imp 1409 1369
imp 1409 92
imp 2000 922
imp 2001 92
imp 1999 2002
imp 2003 92
imp 1354 2004
imp 354 2005
imp 1338 2006
all 2007
all 2008
all 2009
imp 2010 92
imp 1333 2011
imp 2012 92
imp 2013 92
imp 1318 2014
imp 2015 92
imp 2016 92
all 2017
imp 2018 92
imp 2019 92
all 2020
imp 2021 92
imp 2022 1436
imp 1998 2023
all 2024
all 2025
all 2026
all 2027
= 696 1
imp 2029 92
all 2030
imp 2031 92
= 284 832
imp 2033 92
all 2034
imp 2035 92
imp 2036 1365
imp 2037 92
imp 2038 1369
imp 2038 92
imp 2040 922
imp 2041 92
imp 2039 2042
imp 2043 92
imp 1354 2044
imp 354 2045
imp 2032 2046
all 2047
all 2048
all 2049
imp 2050 92
imp 1318 2051
imp 2052 92
imp 2053 92
imp 1318 2054
imp 2055 92
imp 2056 92
all 2057
imp 2058 92
imp 2059 92
all 2060
imp 2061 92
all 2062
imp 1822 1888
all 2064
all 2065
all 2066
imp 2067 92
imp 1679 2068
imp 2069 92
imp 2070 92
imp 1318 2071
imp 2072 92
imp 2073 92
all 2074
imp 2075 92
imp 2076 92
all 2077
imp 2078 92
imp 2079 92
all 2080
imp 2081 92
all 2082
all 2083
+ 259 0
* 920 832
s 2086
* 2087 8
s 2088
= 2085 2089
imp 2090 92
all 2091
imp 2092 92
* 0 2089
+ 2094 258
= 20 2095
imp 2096 92
all 2097
imp 2098 92
imp 2099 92
imp 2093 2100
imp 2101 92
= 696 1356
imp 2103 92
all 2104
imp 2105 92
imp 1360 1369
imp 1360 92
imp 2108 922
imp 2109 92
imp 2107 2110
imp 2111 92
imp 1354 2112
imp 354 2113
imp 2106 2114
all 2115
all 2116
all 2117
imp 2118 92
imp 2102 2119
imp 2120 92
imp 2121 92
imp 1318 2122
imp 2123 92
imp 2124 92
all 2125
imp 2126 92
imp 2127 92
all 2128
imp 2129 92
s 832
* 2131 8
s 2132
= 257 2133
imp 2134 92
all 2135
imp 2136 92
* 0 2133
+ 2138 145
= 20 2139
imp 2140 92
all 2141
imp 2142 92
imp 2143 92
imp 2137 2144
imp 2145 92
= 696 1355
imp 2147 92
all 2148
imp 2149 92
imp 2150 2006
all 2151
all 2152
all 2153
imp 2154 92
imp 2146 2155
imp 2156 92
imp 2157 92
imp 1318 2158
imp 2159 92
imp 2160 92
all 2161
imp 2162 92
imp 2163 92
all 2164
imp 2165 92
= 696 2089
imp 2167 92
all 2168
imp 2169 92
+ 2094 130
= 20 2171
imp 2172 92
all 2173
imp 2174 92
imp 2175 92
imp 2170 2176
imp 2177 92
imp 2106 1377
all 2179
all 2180
all 2181
imp 2182 92
imp 2178 2183
imp 2184 92
imp 2185 92
imp 1318 2186
imp 2187 92
imp 2188 92
all 2189
imp 2190 92
imp 2191 92
all 2192
imp 2193 92
+ 1220 0
= 20 2195
imp 2194 2196
imp 2166 2197
imp 2130 2198
all 2199
all 2200
all 2201
all 2202
imp 754 92
= 696 2133
imp 2205 92
all 2206
imp 2207 92
+ 2138 130
= 20 2209
imp 2210 92
all 2211
imp 2212 92
imp 2213 92
imp 2208 2214
imp 2215 92
imp 2150 1419
all 2217
all 2218
all 2219
imp 2220 92
imp 2216 2221
imp 2222 92
imp 2223 92
imp 1318 2224
imp 2225 92
imp 2226 92
all 2227
imp 2228 92
imp 2229 92
all 2230
imp 2231 92
imp 2232 2196
imp 2166 2233
imp 2130 2234
imp 2204 2235
all 2236
all 2237
all 2238
all 2239
imp 2240 92
imp 2028 2241
imp 2242 92
hyp
mp 1983 2244 2244
mp 2028 2244 2244
mp 2240 2246 2244
intro 2247
mp 2243 2245 2248
intro 2249
intro 2250
* 920 1594
s 2252
* 2253 8
s 2254
= 696 2255
imp 2256 92
all 2257
imp 2258 92
* 0 2255
+ 2260 130
= 20 2261
imp 2262 92
all 2263
imp 2264 92
imp 2265 92
imp 2259 2266
imp 2267 92
v n10
* 920 2269
= 696 2270
imp 2271 92
all 2272
imp 2273 92
= 284 2270
imp 2275 92
all 2276
imp 2277 92
imp 2278 1365
imp 2279 92
imp 2280 1369
imp 2280 92
imp 2282 922
imp 2283 92
imp 2281 2284
imp 2285 92
imp 1354 2286
imp 354 2287
imp 2274 2288
all 2289
all 2290
all 2291
imp 2292 92
imp 2268 2293
imp 2294 92
imp 2295 92
imp 1318 2296
imp 2297 92
imp 2298 92
all 2299
imp 2300 92
imp 2301 92
all 2302
imp 2303 92
imp 2304 92
all 2305
v n11
* 920 2307
= 284 2308
imp 2309 92
all 2310
imp 2311 92
imp 2312 1365
imp 2313 92
imp 2314 1369
imp 2314 92
imp 2316 922
imp 2317 92
imp 2315 2318
imp 2319 92
imp 1354 2320
imp 354 2321
imp 1822 2322
all 2323
all 2324
all 2325
imp 2326 92
imp 1679 2327
imp 2328 92
imp 2329 92
imp 1318 2330
imp 2331 92
imp 2332 92
all 2333
imp 2334 92
imp 2335 92
all 2336
imp 2337 92
imp 2338 92
all 2339
imp 2340 92
* 920 130
spec 2083 2342 2244
spec 2341 2342 2343
+ 1291 8
= 130 2345
= 145 0
+ 1291 0
+ 2342 8
+ 2342 0
= 2349 2350
s 1594
* 2352 8
s 2353
= 257 2354
imp 2355 92
all 2356
imp 2357 92
* 0 2354
+ 2359 145
= 20 2360
imp 2361 92
all 2362
imp 2363 92
imp 2364 92
imp 2358 2365
imp 2366 92
= 696 2269
imp 2368 92
all 2369
imp 2370 92
= 284 2269
imp 2372 92
all 2373
imp 2374 92
imp 2375 1365
imp 2376 92
imp 2377 1369
imp 2377 92
imp 2379 922
imp 2380 92
imp 2378 2381
imp 2382 92
imp 1354 2383
imp 354 2384
imp 2371 2385
all 2386
all 2387
all 2388
imp 2389 92
imp 2367 2390
imp 2391 92
imp 2392 92
imp 1318 2393
imp 2394 92
imp 2395 92
all 2396
imp 2397 92
imp 2398 92
all 2399
imp 2400 92
imp 1070 92
= 258 1
imp 2403 92
* 1791 8
s 2405
= 2085 2406
imp 2407 92
all 2408
imp 2409 92
* 0 2406
+ 2411 258
= 20 2412
imp 2413 92
all 2414
imp 2415 92
imp 2416 92
imp 2410 2417
imp 2418 92
= 696 2307
imp 2420 92
all 2421
imp 2422 92
= 284 2307
imp 2424 92
all 2425
imp 2426 92
imp 2427 1365
imp 2428 92
imp 2429 1369
imp 2429 92
imp 2431 922
imp 2432 92
imp 2430 2433
imp 2434 92
imp 1354 2435
imp 354 2436
imp 2423 2437
all 2438
all 2439
all 2440
imp 2441 92
imp 2419 2442
imp 2443 92
imp 2444 92
imp 1318 2445
imp 2446 92
imp 2447 92
all 2448
imp 2449 92
imp 2450 92
all 2451
imp 2452 92
s 1943
* 2454 8
s 2455
= 696 2456
imp 2457 92
all 2458
imp 2459 92
* 0 2456
+ 2461 130
= 20 2462
imp 2463 92
all 2464
imp 2465 92
imp 2466 92
imp 2460 2467
imp 2468 92
= 696 2308
imp 2470 92
all 2471
imp 2472 92
imp 2473 2322
all 2474
all 2475
all 2476
imp 2477 92
imp 2469 2478
imp 2479 92
imp 2480 92
imp 1318 2481
imp 2482 92
imp 2483 92
all 2484
imp 2485 92
imp 2486 92
all 2487
imp 2488 92
imp 2489 472
imp 2453 2490
imp 2404 2491
= 832 1
imp 2493 92
s 1355
* 2495 8
s 2496
= 257 2497
imp 2498 92
all 2499
imp 2500 92
* 0 2497
+ 2502 145
= 20 2503
imp 2504 92
all 2505
imp 2506 92
imp 2507 92
imp 2501 2508
imp 2509 92
v n12
= 696 2511
imp 2512 92
all 2513
imp 2514 92
= 284 2511
imp 2516 92
all 2517
imp 2518 92
imp 2519 1365
imp 2520 92
imp 2521 1369
imp 2521 92
imp 2523 922
imp 2524 92
imp 2522 2525
imp 2526 92
imp 1354 2527
imp 354 2528
imp 2515 2529
all 2530
all 2531
all 2532
imp 2533 92
imp 2510 2534
imp 2535 92
imp 2536 92
imp 1318 2537
imp 2538 92
imp 2539 92
all 2540
imp 2541 92
imp 2542 92
all 2543
imp 2544 92
s 1356
* 2546 8
s 2547
= 696 2548
imp 2549 92
all 2550
imp 2551 92
* 0 2548
+ 2553 130
= 20 2554
imp 2555 92
all 2556
imp 2557 92
imp 2558 92
imp 2552 2559
imp 2560 92
* 920 2511
= 696 2562
imp 2563 92
all 2564
imp 2565 92
= 284 2562
imp 2567 92
all 2568
imp 2569 92
imp 2570 1365
imp 2571 92
imp 2572 1369
imp 2572 92
imp 2574 922
imp 2575 92
imp 2573 2576
imp 2577 92
imp 1354 2578
imp 354 2579
imp 2566 2580
all 2581
all 2582
all 2583
imp 2584 92
imp 2561 2585
imp 2586 92
imp 2587 92
imp 1318 2588
imp 2589 92
imp 2590 92
all 2591
imp 2592 92
imp 2593 92
all 2594
imp 2595 92
imp 2596 922
imp 2545 2597
imp 2494 2598
all 2599
spec 1982 145 2244
spec 2600 8 2601
spec 2492 0 2602
mp 2402 2603 2244
mp 2401 2604 2244
mp 2304 2605 2244
refl 2348
law 2607
subst 2351 0 8 2606 2608
= 2085 2354
imp 2610 92
all 2611
imp 2612 92
+ 2359 258
= 20 2614
imp 2615 92
all 2616
imp 2617 92
imp 2618 92
imp 2613 2619
imp 2620 92
imp 2375 1369
imp 2375 92
imp 2623 922
imp 2624 92
imp 2622 2625
imp 2626 92
imp 1354 2627
imp 354 2628
imp 2371 2629
all 2630
all 2631
all 2632
imp 2633 92
imp 2621 2634
imp 2635 92
imp 2636 92
imp 1318 2637
imp 2638 92
imp 2639 92
all 2640
imp 2641 92
imp 2642 92
all 2643
imp 2644 92
+ 2131 0
= 2646 2255
imp 2647 92
all 2648
imp 2649 92
+ 2260 832
= 20 2651
imp 2652 92
all 2653
imp 2654 92
imp 2655 92
imp 2650 2656
imp 2657 92
imp 2278 1369
imp 2278 92
imp 2660 922
imp 2661 92
imp 2659 2662
imp 2663 92
imp 1354 2664
imp 354 2665
imp 2274 2666
all 2667
all 2668
all 2669
imp 2670 92
imp 2658 2671
imp 2672 92
imp 2673 92
imp 1318 2674
imp 2675 92
imp 2676 92
all 2677
imp 2678 92
imp 2679 92
all 2680
imp 2681 92
+ 2352 0
= 2683 2456
imp 2684 92
all 2685
imp 2686 92
+ 2461 1594
= 20 2688
imp 2689 92
all 2690
imp 2691 92
imp 2692 92
imp 2687 2693
imp 2694 92
imp 2312 1369
imp 2312 92
imp 2697 922
imp 2698 92
imp 2696 2699
imp 2700 92
imp 1354 2701
imp 354 2702
imp 2473 2703
all 2704
all 2705
all 2706
imp 2707 92
imp 2695 2708
imp 2709 92
imp 2710 92
imp 1318 2711
imp 2712 92
imp 2713 92
all 2714
imp 2715 92
imp 2716 92
all 2717
imp 2718 92
= 2646 2406
imp 2720 92
all 2721
imp 2722 92
+ 2411 832
= 20 2724
imp 2725 92
all 2726
imp 2727 92
imp 2728 92
imp 2723 2729
imp 2730 92
imp 2427 1369
imp 2427 92
imp 2733 922
imp 2734 92
imp 2732 2735
imp 2736 92
imp 1354 2737
imp 354 2738
imp 2423 2739
all 2740
all 2741
all 2742
imp 2743 92
imp 2731 2744
imp 2745 92
imp 2746 92
imp 1318 2747
imp 2748 92
imp 2749 92
all 2750
imp 2751 92
imp 2752 92
all 2753
imp 2754 92
= 145 2350
imp 2489 2756
imp 2755 2757
imp 2719 2758
+ 1791 0
= 2760 2548
imp 2761 92
all 2762
imp 2763 92
+ 2553 1334
= 20 2765
imp 2766 92
all 2767
imp 2768 92
imp 2769 92
imp 2764 2770
imp 2771 92
imp 2570 1369
imp 2570 92
imp 2774 922
imp 2775 92
imp 2773 2776
imp 2777 92
imp 1354 2778
imp 354 2779
imp 2566 2780
all 2781
all 2782
all 2783
imp 2784 92
imp 2772 2785
imp 2786 92
imp 2787 92
imp 1318 2788
imp 2789 92
imp 2790 92
all 2791
imp 2792 92
imp 2793 92
all 2794
imp 2795 92
imp 2519 1369
imp 2519 92
imp 2798 922
imp 2799 92
imp 2797 2800
imp 2801 92
imp 1354 2802
imp 354 2803
imp 2515 2804
all 2805
all 2806
all 2807
imp 2808 92
imp 2510 2809
imp 2810 92
imp 2811 92
imp 1318 2812
imp 2813 92
imp 2814 92
all 2815
imp 2816 92
imp 2817 92
all 2818
imp 2819 92
= 258 2195
imp 2596 2821
imp 2820 2822
imp 2796 2823
all 2824
s 2270
* 2826 8
s 2827
= 2085 2828
imp 2829 92
all 2830
imp 2831 92
* 0 2828
+ 2833 258
= 20 2834
imp 2835 92
all 2836
imp 2837 92
imp 2838 92
imp 2832 2839
imp 2840 92
v n13
* 920 2842
= 696 2843
imp 2844 92
all 2845
imp 2846 92
= 284 2843
imp 2848 92
all 2849
imp 2850 92
imp 2851 1369
imp 2851 92
imp 2853 922
imp 2854 92
imp 2852 2855
imp 2856 92
imp 1354 2857
imp 354 2858
imp 2847 2859
all 2860
all 2861
all 2862
imp 2863 92
imp 2841 2864
imp 2865 92
imp 2866 92
imp 1318 2867
imp 2868 92
imp 2869 92
all 2870
imp 2871 92
imp 2872 92
all 2873
imp 2874 92
s 2269
* 2876 8
s 2877
= 257 2878
imp 2879 92
all 2880
imp 2881 92
* 0 2878
+ 2883 145
= 20 2884
imp 2885 92
all 2886
imp 2887 92
imp 2888 92
imp 2882 2889
imp 2890 92
= 696 2842
imp 2892 92
all 2893
imp 2894 92
= 284 2842
imp 2896 92
all 2897
imp 2898 92
imp 2899 1369
imp 2899 92
imp 2901 922
imp 2902 92
imp 2900 2903
imp 2904 92
imp 1354 2905
imp 354 2906
imp 2895 2907
all 2908
all 2909
all 2910
imp 2911 92
imp 2891 2912
imp 2913 92
imp 2914 92
imp 1318 2915
imp 2916 92
imp 2917 92
all 2918
imp 2919 92
imp 2920 92
all 2921
imp 2922 92
= 696 2828
imp 2924 92
all 2925
imp 2926 92
+ 2833 130
= 20 2928
imp 2929 92
all 2930
imp 2931 92
imp 2932 92
imp 2927 2933
imp 2934 92
imp 2851 1365
imp 2936 92
imp 2937 1369
imp 2937 92
imp 2939 922
imp 2940 92
imp 2938 2941
imp 2942 92
imp 1354 2943
imp 354 2944
imp 2847 2945
all 2946
all 2947
all 2948
imp 2949 92
imp 2935 2950
imp 2951 92
imp 2952 92
imp 1318 2953
imp 2954 92
imp 2955 92
all 2956
imp 2957 92
imp 2958 92
all 2959
imp 2960 92
imp 2961 2196
imp 2923 2962
imp 2875 2963
all 2964
all 2965
spec 2202 145 2244
spec 2966 130 2967
spec 2825 20 2968
spec 2759 0 2969
mp 2682 2970 2244
mp 2645 2971 2244
mp 2304 2972 2244
subst 2347 2348 2345 2609 2973
mp 2346 2244 2974
intro 2975
gen 2976
mp 2306 2344 2977
intro 2978
dne 2979
intro 2980
intro 2981
intro 2982
intro 2983
gen 2984
gen 2985
gen 2986
gen 2987
mp 2240 2251 2988
intro 2989
+ 2342 20
= 145 2991
* 920 145
+ 2993 130
= 258 2994
+ 1926 145
= 832 2996
= 2683 2828
imp 2998 92
all 2999
imp 3000 92
+ 2833 1594
= 20 3002
imp 3003 92
all 3004
imp 3005 92
imp 3006 92
imp 3001 3007
imp 3008 92
imp 3009 2950
imp 3010 92
imp 3011 92
imp 1318 3012
imp 3013 92
imp 3014 92
all 3015
imp 3016 92
imp 3017 92
all 3018
+ 2086 258
= 1594 3020
+ 2252 832
= 1334 3022
* 2876 130
s 3024
= 2760 3025
imp 3026 92
all 3027
imp 3028 92
* 0 3025
+ 3030 1334
= 145 3031
imp 3032 92
all 3033
imp 3034 92
imp 3035 92
imp 3029 3036
imp 3037 92
+ 2495 0
* 2826 258
s 3040
= 3039 3041
imp 3042 92
all 3043
imp 3044 92
* 0 3041
+ 3046 1355
= 832 3047
imp 3048 92
all 3049
imp 3050 92
imp 3051 92
imp 3045 3052
imp 3053 92
+ 2269 0
= 3055 2269
imp 3056 92
all 3057
imp 3058 92
+ 2307 0
= 3060 2307
imp 3061 92
all 3062
imp 3063 92
+ 2876 0
s 2308
* 3066 832
s 3067
= 3065 3068
imp 3069 92
all 3070
imp 3071 92
* 0 3068
+ 3073 2269
= 1594 3074
imp 3075 92
all 3076
imp 3077 92
imp 3078 92
imp 3072 3079
imp 3080 92
s 2307
* 3082 145
s 3083
= 3039 3084
imp 3085 92
all 3086
imp 3087 92
* 0 3084
+ 3089 1355
= 258 3090
imp 3091 92
all 3092
imp 3093 92
imp 3094 92
imp 3088 3095
imp 3096 92
* 3066 20
s 3098
= 10 3099
imp 3100 92
all 3101
imp 3102 92
* 0 3099
+ 3104 8
= 130 3105
imp 3106 92
all 3107
imp 3108 92
imp 3109 92
imp 3103 3110
imp 3111 92
+ 1943 0
= 1355 3113
imp 3112 3114
imp 3097 3115
imp 3081 3116
imp 3064 3117
+ 2511 0
= 3119 2511
imp 3120 92
all 3121
imp 3122 92
+ 3082 0
s 2562
* 3125 1594
s 3126
= 3124 3127
imp 3128 92
all 3129
imp 3130 92
* 0 3127
+ 3132 2307
= 1334 3133
imp 3134 92
all 3135
imp 3136 92
imp 3137 92
imp 3131 3138
imp 3139 92
s 2511
* 3141 258
s 3142
= 187 3143
imp 3144 92
all 3145
imp 3146 92
* 0 3143
+ 3148 20
= 832 3149
imp 3150 92
all 3151
imp 3152 92
imp 3153 92
imp 3147 3154
imp 3155 92
* 3125 130
s 3157
= 10 3158
imp 3159 92
all 3160
imp 3161 92
* 0 3158
+ 3163 8
= 145 3164
imp 3165 92
all 3166
imp 3167 92
imp 3168 92
imp 3162 3169
imp 3170 92
= 2269 2195
imp 3171 3172
imp 3156 3173
imp 3140 3174
imp 3123 3175
all 3176
+ 2842 0
= 3178 2842
imp 3179 92
all 3180
imp 3181 92
s 2843
* 3183 1334
s 3184
= 696 3185
imp 3186 92
all 3187
imp 3188 92
* 0 3185
+ 3190 130
= 1355 3191
imp 3192 92
all 3193
imp 3194 92
imp 3195 92
imp 3189 3196
imp 3197 92
s 2842
* 3199 832
s 3200
= 187 3201
imp 3202 92
all 3203
imp 3204 92
* 0 3201
+ 3206 20
= 1594 3207
imp 3208 92
all 3209
imp 3210 92
imp 3211 92
imp 3205 3212
imp 3213 92
* 3183 145
s 3215
= 10 3216
imp 3217 92
all 3218
imp 3219 92
* 0 3216
+ 3221 8
= 258 3222
imp 3223 92
all 3224
imp 3225 92
imp 3226 92
imp 3220 3227
imp 3228 92
imp 3229 2196
imp 3214 3230
imp 3198 3231
imp 3182 3232
all 3233
all 3234
v n14
= 146 3236
imp 3237 92
all 3238
imp 3239 92
s 2993
* 3241 1355
s 3242
= 696 3243
imp 3244 92
all 3245
imp 3246 92
* 0 3243
+ 3248 130
= 2269 3249
imp 3250 92
all 3251
imp 3252 92
imp 3253 92
imp 3247 3254
imp 3255 92
* 256 1594
s 3257
= 187 3258
imp 3259 92
all 3260
imp 3261 92
* 0 3258
+ 3263 20
= 1334 3264
imp 3265 92
all 3266
imp 3267 92
imp 3268 92
imp 3262 3269
imp 3270 92
* 3241 258
s 3272
= 10 3273
imp 3274 92
all 3275
imp 3276 92
* 0 3273
+ 3278 8
= 832 3279
imp 3280 92
all 3281
imp 3282 92
imp 3283 92
imp 3277 3284
imp 3285 92
imp 3286 2196
imp 3271 3287
imp 3256 3288
imp 3240 3289
all 3290
all 3291
all 3292
= 257 3236
imp 3294 92
all 3295
imp 3296 92
* 920 256
s 3298
* 3299 1355
s 3300
= 696 3301
imp 3302 92
all 3303
imp 3304 92
* 0 3301
+ 3306 130
= 2269 3307
imp 3308 92
all 3309
imp 3310 92
imp 3311 92
imp 3305 3312
imp 3313 92
s 256
* 3315 1594
s 3316
= 187 3317
imp 3318 92
all 3319
imp 3320 92
* 0 3317
+ 3322 20
= 1334 3323
imp 3324 92
all 3325
imp 3326 92
imp 3327 92
imp 3321 3328
imp 3329 92
* 3299 258
s 3331
= 10 3332
imp 3333 92
all 3334
imp 3335 92
* 0 3332
+ 3337 8
= 832 3338
imp 3339 92
all 3340
imp 3341 92
imp 3342 92
imp 3336 3343
imp 3344 92
imp 3345 2196
imp 3330 3346
imp 3314 3347
imp 3297 3348
all 3349
all 3350
all 3351
imp 3293 3352
all 3353
= 5 2842
imp 3355 92
all 3356
imp 3357 92
* 920 1
s 3359
* 3360 1334
s 3361
= 696 3362
imp 3363 92
all 3364
imp 3365 92
* 0 3362
+ 3367 130
= 1355 3368
imp 3369 92
all 3370
imp 3371 92
imp 3372 92
imp 3366 3373
imp 3374 92
* 54 832
s 3376
= 187 3377
imp 3378 92
all 3379
imp 3380 92
* 0 3377
+ 3382 20
= 1594 3383
imp 3384 92
all 3385
imp 3386 92
imp 3387 92
imp 3381 3388
imp 3389 92
* 3360 145
s 3391
= 10 3392
imp 3393 92
all 3394
imp 3395 92
* 0 3392
+ 3397 8
= 258 3398
imp 3399 92
all 3400
imp 3401 92
imp 3402 92
imp 3396 3403
imp 3404 92
imp 3405 2196
imp 3390 3406
imp 3375 3407
imp 3358 3408
all 3409
all 3410
all 3411
ind 3293
= 130 0
= 1 0
+ 3359 1
= 3416 0
+ 1220 1
+ 1291 1
= 3419 2348
* 54 145
s 3421
= 374 3422
imp 3423 92
all 3424
imp 3425 92
* 0 3422
+ 3427 1
= 258 3428
imp 3429 92
all 3430
imp 3431 92
imp 3432 92
imp 3426 3433
imp 3434 92
= 10 3422
imp 3436 92
all 3437
imp 3438 92
+ 3427 8
= 258 3440
imp 3441 92
all 3442
imp 3443 92
imp 3444 92
imp 3439 3445
imp 3446 92
* 54 258
s 3448
= 187 3449
imp 3450 92
all 3451
imp 3452 92
* 0 3449
+ 3454 20
= 832 3455
imp 3456 92
all 3457
imp 3458 92
imp 3459 92
imp 3453 3460
imp 3461 92
= 10 3449
imp 3463 92
all 3464
imp 3465 92
+ 3454 8
= 832 3467
imp 3468 92
all 3469
imp 3470 92
imp 3471 92
imp 3466 3472
imp 3473 92
imp 3474 122
imp 3462 3475
= 10 3377
imp 3477 92
all 3478
imp 3479 92
+ 3382 8
= 1594 3481
imp 3482 92
all 3483
imp 3484 92
imp 3485 92
imp 3480 3486
imp 3487 92
imp 3488 122
imp 3390 3489
all 3490
* 279 1594
s 3492
= 187 3493
imp 3494 92
all 3495
imp 3496 92
* 0 3493
+ 3498 20
= 1334 3499
imp 3500 92
all 3501
imp 3502 92
imp 3503 92
imp 3497 3504
imp 3505 92
= 10 3493
imp 3507 92
all 3508
imp 3509 92
+ 3498 8
= 1334 3511
imp 3512 92
all 3513
imp 3514 92
imp 3515 92
imp 3510 3516
imp 3517 92
imp 3518 122
imp 3506 3519
all 3520
all 3521
= 1355 347
imp 3523 92
all 3524
imp 3525 92
imp 3526 92
imp 345 3527
imp 3528 92
= 1355 359
imp 3530 92
all 3531
imp 3532 92
imp 3533 92
imp 358 3534
imp 3535 92
imp 3536 122
imp 3529 3537
all 3538
all 3539
all 3540
spec 372 145 2244
spec 3541 130 3542
spec 3522 1 3543
spec 3491 0 3544
spec 3476 1 3545
* 9 258
s 3547
= 187 3548
imp 3549 92
all 3550
imp 3551 92
* 0 3548
+ 3553 20
= 832 3554
imp 3555 92
all 3556
imp 3557 92
imp 3558 92
imp 3552 3559
imp 3560 92
= 3359 0
+ 54 54
* 3563 1
mul0 3563
law 3565
* 0 1
= 3359 3567
= 0 3563
= 3563 0
+ 54 1
s 3571
= 3572 211
add0 54
law 3574
refl 3572
law 3576
subst 3573 3571 54 3575 3577
addS 54 1
law 3579
subst 3570 3572 920 3578 3580
refl 3563
law 3582
subst 3569 3563 920 3581 3583
refl 3359
law 3585
subst 3568 920 3563 3584 3586
subst 3562 3564 1 3566 3587
subst 3561 3359 1 3588 2244
mp 3447 3546 3589
mp 3435 3590 2244
refl 0
law 3592
subst 922 0 1 3591 3593
refl 3418
law 3595
subst 3420 1 0 3594 3596
+ 932 1
= 3416 3598
= 374 3377
imp 3600 92
all 3601
imp 3602 92
+ 3382 1
= 1594 3604
imp 3605 92
all 3606
imp 3607 92
imp 3608 92
imp 3603 3609
imp 3610 92
* 54 1594
s 3612
= 696 3613
imp 3614 92
all 3615
imp 3616 92
* 0 3613
+ 3618 130
= 1334 3619
imp 3620 92
all 3621
imp 3622 92
imp 3623 92
imp 3617 3624
imp 3625 92
= 10 3613
imp 3627 92
all 3628
imp 3629 92
+ 3618 8
= 1334 3631
imp 3632 92
all 3633
imp 3634 92
imp 3635 92
imp 3630 3636
imp 3637 92
imp 3638 717
imp 3626 3639
* 54 1334
s 3641
= 187 3642
imp 3643 92
all 3644
imp 3645 92
* 0 3642
+ 3647 20
= 1355 3648
imp 3649 92
all 3650
imp 3651 92
imp 3652 92
imp 3646 3653
imp 3654 92
= 10 3642
imp 3656 92
all 3657
imp 3658 92
+ 3647 8
= 1355 3660
imp 3661 92
all 3662
imp 3663 92
imp 3664 92
imp 3659 3665
imp 3666 92
imp 3667 122
imp 3655 3668
all 3669
* 279 1355
s 3671
= 187 3672
imp 3673 92
all 3674
imp 3675 92
* 0 3672
+ 3677 20
= 2269 3678
imp 3679 92
all 3680
imp 3681 92
imp 3682 92
imp 3676 3683
imp 3684 92
= 10 3672
imp 3686 92
all 3687
imp 3688 92
+ 3677 8
= 2269 3690
imp 3691 92
all 3692
imp 3693 92
imp 3694 92
imp 3689 3695
imp 3696 92
imp 3697 122
imp 3685 3698
all 3699
all 3700
= 2307 347
imp 3702 92
all 3703
imp 3704 92
imp 3705 92
imp 345 3706
imp 3707 92
= 2307 359
imp 3709 92
all 3710
imp 3711 92
imp 3712 92
imp 358 3713
imp 3714 92
imp 3715 122
imp 3708 3716
all 3717
all 3718
all 3719
spec 372 832 2244
spec 3720 258 3721
spec 3701 1 3722
spec 3670 8 3723
spec 3640 1 3724
mp 3390 3725 2244
mp 3611 3726 2244
refl 8
law 3728
subst 472 8 1 3727 3729
refl 3416
law 3731
subst 3599 1 8 3730 3732
subst 3417 3418 2195 3597 3733
= 0 3416
+ 1 1
add0 1
law 3737
= 3416 2
subst 3739 3359 1 3588 3732
subst 3417 3736 1 3738 3740
subst 3735 3416 1 3741 3732
subst 3415 3416 2195 3734 3742
= 374 3642
imp 3744 92
all 3745
imp 3746 92
+ 3647 1
= 1355 3748
imp 3749 92
all 3750
imp 3751 92
imp 3752 92
imp 3747 3753
imp 3754 92
= 696 3642
imp 3756 92
all 3757
imp 3758 92
+ 3647 130
= 1355 3760
imp 3761 92
all 3762
imp 3763 92
imp 3764 92
imp 3759 3765
imp 3766 92
* 54 1355
s 3768
= 257 3769
imp 3770 92
all 3771
imp 3772 92
* 0 3769
+ 3774 145
= 2269 3775
imp 3776 92
all 3777
imp 3778 92
imp 3779 92
imp 3773 3780
imp 3781 92
= 10 3769
imp 3783 92
all 3784
imp 3785 92
+ 3774 8
= 2269 3787
imp 3788 92
all 3789
imp 3790 92
imp 3791 92
imp 3786 3792
imp 3793 92
imp 3794 3414
imp 3782 3795
* 54 2269
s 3797
= 187 3798
imp 3799 92
all 3800
imp 3801 92
* 0 3798
+ 3803 20
= 2307 3804
imp 3805 92
all 3806
imp 3807 92
imp 3808 92
imp 3802 3809
imp 3810 92
= 10 3798
imp 3812 92
all 3813
imp 3814 92
+ 3803 8
= 2307 3816
imp 3817 92
all 3818
imp 3819 92
imp 3820 92
imp 3815 3821
imp 3822 92
imp 3823 122
imp 3811 3824
all 3825
* 279 2307
s 3827
= 187 3828
imp 3829 92
all 3830
imp 3831 92
* 0 3828
+ 3833 20
= 2511 3834
imp 3835 92
all 3836
imp 3837 92
imp 3838 92
imp 3832 3839
imp 3840 92
= 10 3828
imp 3842 92
all 3843
imp 3844 92
+ 3833 8
= 2511 3846
imp 3847 92
all 3848
imp 3849 92
imp 3850 92
imp 3845 3851
imp 3852 92
imp 3853 122
imp 3841 3854
all 3855
all 3856
= 2842 347
imp 3858 92
all 3859
imp 3860 92
imp 3861 92
imp 345 3862
imp 3863 92
= 2842 359
imp 3865 92
all 3866
imp 3867 92
imp 3868 92
imp 358 3869
imp 3870 92
imp 3871 122
imp 3864 3872
all 3873
all 3874
all 3875
spec 372 1334 2244
spec 3876 1594 3877
spec 3857 1 3878
spec 3826 20 3879
spec 3796 1 3880
* 9 1355
s 3882
= 257 3883
imp 3884 92
all 3885
imp 3886 92
* 0 3883
+ 3888 145
= 2269 3889
imp 3890 92
all 3891
imp 3892 92
imp 3893 92
imp 3887 3894
imp 3895 92
subst 3896 3359 1 3588 2244
mp 3767 3881 3897
mp 3755 3898 2244
subst 3414 1 2195 3743 3899
intro 3900
intro 3901
intro 3902
intro 3903
gen 3904
gen 3905
gen 3906
mp 3412 3413 3907
s 3241
s 3909
* 3910 1355
s 3911
= 696 3912
imp 3913 92
all 3914
imp 3915 92
* 0 3912
+ 3917 130
= 2269 3918
imp 3919 92
all 3920
imp 3921 92
imp 3922 92
imp 3916 3923
imp 3924 92
* 3910 258
s 3926
= 10 3927
imp 3928 92
all 3929
imp 3930 92
* 0 3927
+ 3932 8
= 832 3933
imp 3934 92
all 3935
imp 3936 92
imp 3937 92
imp 3931 3938
imp 3939 92
* 1927 2269
s 3941
= 10 3942
imp 3943 92
all 3944
imp 3945 92
* 0 3942
+ 3947 8
= 2307 3948
imp 3949 92
all 3950
imp 3951 92
imp 3952 92
imp 3946 3953
imp 3954 92
imp 3955 92
all 3956
* 186 2307
s 3958
= 10 3959
imp 3960 92
all 3961
imp 3962 92
* 0 3959
+ 3964 8
= 2511 3965
imp 3966 92
all 3967
imp 3968 92
imp 3969 92
imp 3963 3970
imp 3971 92
imp 3972 92
all 3973
imp 3974 92
= 2842 318
imp 3976 92
all 3977
imp 3978 92
imp 3979 92
imp 316 3980
imp 3981 92
imp 3982 92
all 3983
imp 3984 92
all 3985
spec 401 1355 2244
spec 3986 1334 3987
spec 3975 2342 3988
* 2131 1355
s 3990
= 10 3991
imp 3992 92
all 3993
imp 3994 92
* 0 3991
+ 3996 8
= 2269 3997
imp 3998 92
all 3999
imp 4000 92
imp 4001 92
imp 3995 4002
imp 4003 92
imp 4004 92
all 4005
* 186 2269
s 4007
= 10 4008
imp 4009 92
all 4010
imp 4011 92
* 0 4008
+ 4013 8
= 2307 4014
imp 4015 92
all 4016
imp 4017 92
imp 4018 92
imp 4012 4019
imp 4020 92
imp 4021 92
all 4022
imp 4023 92
= 2511 318
imp 4025 92
all 4026
imp 4027 92
imp 4028 92
imp 316 4029
imp 4030 92
imp 4031 92
all 4032
imp 4033 92
all 4034
spec 401 1334 2244
spec 4035 1594 4036
spec 4024 145 4037
* 2253 1334
s 4039
= 10 4040
imp 4041 92
all 4042
imp 4043 92
* 0 4040
+ 4045 8
= 1355 4046
imp 4047 92
all 4048
imp 4049 92
imp 4050 92
imp 4044 4051
imp 4052 92
imp 4053 92
all 4054
* 186 1355
s 4056
= 10 4057
imp 4058 92
all 4059
imp 4060 92
* 0 4057
+ 4062 8
= 2269 4063
imp 4064 92
all 4065
imp 4066 92
imp 4067 92
imp 4061 4068
imp 4069 92
imp 4070 92
all 4071
imp 4072 92
= 2307 318
imp 4074 92
all 4075
imp 4076 92
imp 4077 92
imp 316 4078
imp 4079 92
imp 4080 92
all 4081
imp 4082 92
all 4083
spec 401 1594 2244
spec 4084 832 4085
spec 4073 1926 4086
s 2454
* 4088 2842
s 4089
= 10 4090
imp 4091 92
all 4092
imp 4093 92
* 0 4090
+ 4095 8
= 3236 4096
imp 4097 92
all 4098
imp 4099 92
imp 4100 92
imp 4094 4101
imp 4102 92
imp 4103 92
all 4104
* 186 3236
s 4106
= 10 4107
imp 4108 92
all 4109
imp 4110 92
v n15
* 0 4107
+ 4113 8
= 4112 4114
imp 4115 92
all 4116
imp 4117 92
imp 4118 92
imp 4111 4119
imp 4120 92
imp 4121 92
all 4122
imp 4123 92
v n16
= 4125 318
imp 4126 92
all 4127
imp 4128 92
imp 4129 92
imp 316 4130
imp 4131 92
imp 4132 92
all 4133
imp 4134 92
all 4135
spec 401 2511 2244
spec 4136 2307 4137
spec 4124 2087 4138
s 2546
* 4140 2269
s 4141
= 10 4142
imp 4143 92
all 4144
imp 4145 92
* 0 4142
+ 4147 8
= 2307 4148
imp 4149 92
all 4150
imp 4151 92
imp 4152 92
imp 4146 4153
imp 4154 92
imp 4155 92
all 4156
spec 3975 2253 3988
= 8 2350
* 2495 0
v n19
= 4160 4161
imp 4162 92
all 4163
imp 4164 92
imp 4165 92
= 1334 0
+ 2993 8
= 4168 0
+ 2086 0
+ 2252 8
+ 2252 0
= 4171 4172
= 0 832
* 4140 0
* 920 4161
= 4175 4176
imp 4177 92
all 4178
imp 4179 92
= 4140 1235
imp 4181 92
all 4182
imp 4183 92
imp 4184 92
imp 4180 4185
imp 4186 92
imp 4187 92
+ 0 4088
= 258 4189
imp 4187 4190
= 258 0
imp 4188 4192
imp 4193 92
imp 4191 4194
s 4140
* 4196 2269
s 4197
= 2646 4198
imp 4199 92
all 4200
imp 4201 92
* 0 4198
+ 4203 832
= 2307 4204
imp 4205 92
all 4206
imp 4207 92
imp 4208 92
imp 4202 4209
imp 4210 92
+ 4140 0
= 4212 4176
imp 4213 92
all 4214
imp 4215 92
s 2826
+ 4217 0
v n20
* 920 4219
= 4218 4220
imp 4221 92
all 4222
imp 4223 92
* 4217 2307
s 4225
= 187 4226
imp 4227 92
all 4228
imp 4229 92
* 0 4226
+ 4231 20
= 2511 4232
imp 4233 92
all 4234
imp 4235 92
imp 4236 92
imp 4230 4237
imp 4238 92
s 4217
* 4240 2307
s 4241
= 10 4242
imp 4243 92
all 4244
imp 4245 92
* 0 4242
+ 4247 8
= 2511 4248
imp 4249 92
all 4250
imp 4251 92
imp 4252 92
imp 4246 4253
imp 4254 92
* 4217 0
= 4256 4220
imp 4257 92
all 4258
imp 4259 92
= 4217 1235
imp 4261 92
all 4262
imp 4263 92
imp 4264 92
imp 4260 4265
imp 4266 92
+ 8 4140
= 0 4268
imp 4267 4269
imp 4267 92
imp 4271 922
imp 4272 92
imp 4270 4273
imp 4274 92
imp 4255 4275
imp 4239 4276
imp 4224 4277
s 3066
+ 4279 0
v n21
* 920 4281
= 4280 4282
imp 4283 92
all 4284
imp 4285 92
* 4279 2511
s 4287
= 187 4288
imp 4289 92
all 4290
imp 4291 92
* 0 4288
+ 4293 20
= 2842 4294
imp 4295 92
all 4296
imp 4297 92
imp 4298 92
imp 4292 4299
imp 4300 92
s 4279
* 4302 2511
s 4303
= 10 4304
imp 4305 92
all 4306
imp 4307 92
* 0 4304
+ 4309 8
= 2842 4310
imp 4311 92
all 4312
imp 4313 92
imp 4314 92
imp 4308 4315
imp 4316 92
* 4279 0
= 4318 4282
imp 4319 92
all 4320
imp 4321 92
= 4279 1235
imp 4323 92
all 4324
imp 4325 92
imp 4326 92
imp 4322 4327
imp 4328 92
+ 8 4217
= 0 4330
imp 4329 4331
imp 4329 92
imp 4333 922
imp 4334 92
imp 4332 4335
imp 4336 92
imp 4317 4337
imp 4301 4338
imp 4286 4339
all 4340
v n22
* 920 4342
= 696 4343
imp 4344 92
all 4345
imp 4346 92
* 279 2842
s 4348
= 187 4349
imp 4350 92
all 4351
imp 4352 92
* 0 4349
+ 4354 20
= 3236 4355
imp 4356 92
all 4357
imp 4358 92
imp 4359 92
imp 4353 4360
imp 4361 92
* 1339 2842
s 4363
= 10 4364
imp 4365 92
all 4366
imp 4367 92
* 0 4364
+ 4369 8
= 3236 4370
imp 4371 92
all 4372
imp 4373 92
imp 4374 92
imp 4368 4375
imp 4376 92
= 284 4343
imp 4378 92
all 4379
imp 4380 92
imp 4381 1365
imp 4382 92
imp 4383 1369
imp 4383 92
imp 4385 922
imp 4386 92
imp 4384 4387
imp 4388 92
imp 4377 4389
imp 4362 4390
imp 4347 4391
all 4392
all 4393
spec 4394 2454 2244
spec 4341 0 4395
spec 4278 258 4396
* 920 2495
+ 4398 0
= 4399 4176
imp 4400 92
all 4401
imp 4402 92
= 4212 4398
imp 4404 92
all 4405
imp 4406 92
* 920 2876
= 4218 4408
imp 4409 92
all 4410
imp 4411 92
+ 4408 0
= 4413 8
imp 4414 92
all 4415
imp 4416 92
= 4218 8
imp 4418 92
all 4419
imp 4420 92
imp 4417 4421
imp 4412 4422
v n18
* 920 4424
= 4280 20
imp 4426 92
all 4427
imp 4428 92
= 4280 8
imp 4430 92
all 4431
imp 4432 92
imp 126 4433
imp 4429 4434
all 4435
* 920 1791
spec 143 4088 2244
spec 4436 4437 4438
spec 4423 4425 4439
= 4088 4437
= 4140 0
imp 4442 4421
spec 128 4088 2244
spec 4443 4437 4444
+ 1334 1334
+ 54 4446
+ 54 4447
= 0 4398
= 4398 0
+ 54 1334
* 3563 4451
+ 54 1355
* 3563 4453
= 4454 0
+ 4451 4451
+ 4453 4453
= 4457 0
+ 1334 4451
+ 54 4459
+ 1355 4453
+ 54 4461
= 4462 374
+ 1355 374
+ 1355 0
+ 54 4465
= 4464 4466
+ 2269 11
+ 8 3055
= 4468 4469
all 4470
spec 37 1334 2244
spec 4471 54 4472
spec 4467 1334 4473
refl 4460
law 4475
subst 4463 4459 4447 4474 4476
+ 4453 0
= 4478 4466
+ 54 8
+ 4480 0
+ 54 11
= 4481 4482
all 4483
spec 26 54 2244
spec 4484 1334 4485
spec 4479 4451 4486
subst 4458 4460 4448 4477 4487
* 54 4451
+ 4489 4489
* 54 4453
+ 4491 4491
= 4492 0
+ 4451 4489
+ 4453 4491
= 4495 4478
= 4491 0
* 54 54
+ 4498 3641
+ 4498 3768
= 4500 0
+ 54 3641
+ 54 3768
= 4503 374
spec 59 1334 2244
refl 4502
law 4506
subst 4504 3641 1334 4505 4507
+ 0 3768
= 4500 4509
spec 59 54 2244
refl 4499
law 4512
subst 4510 4498 54 4511 4513
subst 4501 4502 4451 4508 4514
* 54 374
+ 4498 58
= 4516 4517
* 54 11
+ 1304 58
= 4519 4520
all 4521
spec 77 54 2244
spec 4522 54 4523
spec 4518 1334 4524
subst 4497 4499 4451 4515 4525
refl 4494
law 4527
subst 4496 4489 4451 4526 4528
+ 0 4491
= 4492 4530
refl 4490
law 4532
subst 4531 4489 4451 4526 4533
subst 4493 4494 4456 4529 4534
* 3563 0
+ 58 58
= 4536 4537
* 4480 0
+ 58 62
= 4539 4540
all 4541
spec 83 54 2244
spec 4542 54 4543
spec 4538 4451 4544
subst 4455 4490 4456 4535 4545
subst 4455 4456 4448 4488 4546
* 3563 1791
* 3563 2495
= 4549 4536
= 2495 0
+ 1334 54
+ 0 1355
= 4465 4553
spec 18 1334 2244
spec 4554 54 4555
+ 1355 54
= 0 4557
= 4557 0
+ 1334 1
s 4560
+ 1355 1
s 4562
= 4563 211
add0 1334
law 4565
refl 4561
law 4567
subst 4564 4560 1334 4566 4568
addS 1334 1
law 4570
subst 4559 4561 1791 4569 4571
refl 4552
law 4573
subst 4558 4552 1791 4572 4574
subst 4551 4552 4451 4556 4575
refl 4548
law 4577
subst 4550 1791 4451 4576 4578
* 0 2495
= 4398 4580
refl 4437
law 4582
subst 4581 920 3563 3584 4583
subst 4450 4548 4452 4579 4584
subst 4450 4452 4448 4547 4585
subst 4449 4437 4448 4586 4583
+ 4447 54
+ 1355 1355
+ 54 4589
+ 4590 54
= 4591 0
+ 4446 54
+ 54 4593
+ 4589 54
+ 54 4595
= 4596 374
= 4595 0
+ 1334 4552
+ 1355 4557
= 4600 4465
refl 4599
law 4602
subst 4601 4552 4451 4556 4603
+ 4589 0
+ 1355 4465
= 4605 4606
+ 2269 8
+ 4608 0
= 4609 4468
all 4610
spec 26 1334 2244
spec 4611 1334 4612
spec 4607 54 4613
subst 4598 4599 4459 4604 4614
subst 4598 4459 4447 4474 4615
refl 4594
law 4617
subst 4597 4593 4447 4616 4618
+ 4590 0
+ 54 4605
= 4620 4621
spec 4484 4446 4485
spec 4622 54 4623
subst 4592 4594 4448 4619 4624
s 4447
= 0 4591
+ 4447 1
s 4628
+ 4590 1
s 4630
= 4631 211
add0 4447
law 4633
refl 4629
law 4635
subst 4632 4628 4447 4634 4636
addS 4447 1
law 4638
subst 4592 4629 4626 4637 4639
refl 4588
law 4641
subst 4627 4588 4626 4640 4642
= 4140 211
= 2546 0
s 4446
= 0 4595
+ 4446 1
s 4648
+ 4589 1
s 4650
= 4651 211
add0 4446
law 4653
refl 4649
law 4655
subst 4652 4648 4446 4654 4656
addS 4446 1
law 4658
subst 4598 4649 4646 4657 4659
refl 4593
law 4661
subst 4647 4593 4646 4660 4662
= 2546 211
= 1356 0
* 3563 1334
* 3563 1355
= 4667 0
+ 3641 3641
+ 3768 3768
= 4670 0
+ 1334 3641
+ 1355 3768
= 4673 4465
refl 4672
law 4675
subst 4674 3641 1334 4505 4676
= 4670 4509
refl 4669
law 4679
subst 4678 3641 1334 4505 4680
subst 4671 4672 4446 4677 4681
spec 4538 1334 4544
subst 4668 4669 4446 4682 4683
* 0 1355
= 1356 4685
refl 1943
law 4687
subst 4686 920 3563 3584 4688
subst 4665 4666 4446 4684 4689
refl 2454
law 4691
subst 4664 1943 4446 4690 4692
subst 4645 4646 4593 4663 4693
subst 4645 4593 4447 4616 4694
refl 4088
law 4696
subst 4644 2454 4447 4695 4697
subst 4442 4626 4588 4643 4698
subst 4442 4588 4448 4625 4699
subst 4442 4448 4437 4587 4700
mp 4441 4445 4701
mp 4407 4440 4702
+ 4176 0
= 4704 4176
imp 4705 92
all 4706
imp 4707 92
= 4413 4220
imp 4709 92
all 4710
imp 4711 92
+ 4220 0
= 4713 8
imp 4714 92
all 4715
imp 4716 92
imp 4717 4417
imp 4712 4718
* 920 3082
+ 4720 0
= 4721 20
imp 4722 92
all 4723
imp 4724 92
= 4721 8
imp 4726 92
all 4727
imp 4728 92
imp 126 4729
imp 4725 4730
all 4731
spec 143 4437 2244
spec 4732 4425 4733
spec 4719 4425 4734
= 3039 4161
imp 4736 92
all 4737
imp 4738 92
+ 920 0
= 4740 920
imp 4741 92
all 4742
imp 4743 92
= 3065 8
imp 4745 92
all 4746
imp 4747 92
= 4413 1220
imp 4749 92
all 4750
imp 4751 92
imp 4748 4752
imp 4744 4753
= 2348 1220
imp 4755 92
all 4756
imp 4757 92
imp 126 4758
imp 4744 4759
all 4760
= 4740 130
imp 4762 92
all 4763
imp 4764 92
= 2348 166
imp 4766 92
all 4767
imp 4768 92
imp 126 4769
imp 4765 4770
all 4771
all 4772
spec 175 920 2244
spec 4773 920 4774
spec 4761 1791 4775
spec 4754 4424 4776
spec 110 920 2244
mp 4744 4777 4778
mp 4739 4779 2244
mp 4403 4735 4780
= 4425 4425
= 4176 0
imp 4783 4717
spec 128 4425 2244
spec 4784 4425 4785
refl 4425
law 4787
mp 4782 4786 4788
mp 4708 4781 4789
mp 4403 4703 4790
mp 4216 4397 4791
mp 4155 4792 2244
mp 4211 4793 2244
mp 4193 2244 2244
intro 4795
intro 4796
mp 4195 4794 4797
intro 4798
dne 4799
= 4140 949
imp 4801 92
all 4802
imp 4803 92
imp 4804 92
imp 4805 4184
imp 4184 4805
imp 4807 92
imp 4806 4808
spec 1244 4088 2244
mp 4807 2244 2244
intro 4811
intro 4812
mp 4809 4810 4813
intro 4814
dne 4815
mp 4184 4816 2244
+ 1791 1791
= 4088 4818
spec 4802 1791 2244
+ 2495 2495
= 0 4821
= 4821 0
+ 4451 1791
+ 4453 2495
= 4825 4478
refl 4824
law 4827
subst 4826 1791 4451 4576 4828
+ 0 2495
= 4821 4830
refl 4818
law 4832
subst 4831 1791 4451 4576 4833
subst 4823 4824 4456 4829 4834
subst 4823 4456 4448 4488 4835
subst 4822 4818 4448 4836 4833
subst 4442 4448 4818 4837 4700
mp 4819 4820 4838
intro 4839
mp 4804 4817 4840
intro 4841
mp 4184 2244 2244
intro 4843
intro 4844
mp 4186 2244 4845
intro 4846
dne 4847
mp 4184 4842 4848
intro 4849
mp 4188 4800 4850
refl 258
law 4852
subst 4174 258 0 4851 4853
refl 4170
law 4855
subst 4173 0 258 4854 4856
= 4168 933
= 0 1594
+ 130 1791
= 832 4860
imp 4165 4861
= 832 130
imp 4166 4863
imp 4864 92
imp 4862 4865
s 2495
* 4867 2511
s 4868
= 2683 4869
imp 4870 92
all 4871
imp 4872 92
* 0 4869
+ 4874 1594
= 2842 4875
imp 4876 92
all 4877
imp 4878 92
imp 4879 92
imp 4873 4880
imp 4881 92
* 2495 2511
s 4883
= 257 4884
imp 4885 92
all 4886
imp 4887 92
* 0 4884
+ 4889 145
= 2842 4890
imp 4891 92
all 4892
imp 4893 92
imp 4894 92
imp 4888 4895
imp 4896 92
= 3065 4219
imp 4898 92
all 4899
imp 4900 92
* 2876 2842
s 4902
= 2085 4903
imp 4904 92
all 4905
imp 4906 92
* 0 4903
+ 4908 258
= 3236 4909
imp 4910 92
all 4911
imp 4912 92
imp 4913 92
imp 4907 4914
imp 4915 92
s 2876
* 4917 2842
s 4918
= 10 4919
imp 4920 92
all 4921
imp 4922 92
* 0 4919
+ 4924 8
= 3236 4925
imp 4926 92
all 4927
imp 4928 92
imp 4929 92
imp 4923 4930
imp 4931 92
* 2876 0
= 4933 4219
imp 4934 92
all 4935
imp 4936 92
+ 145 2495
= 0 4938
imp 4937 4939
imp 4937 92
= 0 145
imp 4941 4942
imp 4943 92
imp 4940 4944
imp 4945 92
imp 4932 4946
imp 4916 4947
imp 4901 4948
= 3124 4281
imp 4950 92
all 4951
imp 4952 92
* 3082 3236
s 4954
= 187 4955
imp 4956 92
all 4957
imp 4958 92
* 0 4955
+ 4960 20
= 4112 4961
imp 4962 92
all 4963
imp 4964 92
imp 4965 92
imp 4959 4966
imp 4967 92
s 3082
* 4969 3236
s 4970
= 10 4971
imp 4972 92
all 4973
imp 4974 92
* 0 4971
+ 4976 8
= 4112 4977
imp 4978 92
all 4979
imp 4980 92
imp 4981 92
imp 4975 4982
imp 4983 92
* 3082 0
= 4985 4281
imp 4986 92
all 4987
imp 4988 92
+ 8 2876
= 0 4990
imp 4989 4991
imp 4989 92
imp 4993 922
imp 4994 92
imp 4992 4995
imp 4996 92
imp 4984 4997
imp 4968 4998
imp 4953 4999
all 5000
= 696 4342
imp 5002 92
all 5003
imp 5004 92
* 279 4112
s 5006
= 187 5007
imp 5008 92
all 5009
imp 5010 92
* 0 5007
+ 5012 20
= 4125 5013
imp 5014 92
all 5015
imp 5016 92
imp 5017 92
imp 5011 5018
imp 5019 92
* 1339 4112
s 5021
= 10 5022
imp 5023 92
all 5024
imp 5025 92
* 0 5022
+ 5027 8
= 4125 5028
imp 5029 92
all 5030
imp 5031 92
imp 5032 92
imp 5026 5033
imp 5034 92
= 284 4342
imp 5036 92
all 5037
imp 5038 92
imp 5039 1369
imp 5039 92
imp 5041 922
imp 5042 92
imp 5040 5043
imp 5044 92
imp 5035 5045
imp 5020 5046
imp 5005 5047
all 5048
all 5049
spec 5050 1334 2244
spec 5001 130 5051
spec 4949 832 5052
mp 4739 5053 2244
mp 4897 5054 2244
mp 4882 5055 2244
mp 4864 2244 2244
intro 5057
intro 5058
mp 4866 5056 5059
intro 5060
dne 5061
mp 4166 5062 2244
refl 832
law 5064
subst 4859 832 130 5063 5065
refl 2350
law 5067
subst 4858 130 832 5066 5068
subst 4169 4170 3020 4857 5069
subst 717 2350 3020 5070 2244
imp 4180 92
+ 8 4088
= 1594 5073
imp 4180 5074
= 1594 8
imp 5072 5076
imp 5077 92
imp 5075 5078
* 4196 3236
s 5080
= 2760 5081
imp 5082 92
all 5083
imp 5084 92
* 0 5081
+ 5086 1334
= 4112 5087
imp 5088 92
all 5089
imp 5090 92
imp 5091 92
imp 5085 5092
imp 5093 92
* 4140 3236
s 5095
= 187 5096
imp 5097 92
all 5098
imp 5099 92
* 0 5096
+ 5101 20
= 4112 5102
imp 5103 92
all 5104
imp 5105 92
imp 5106 92
imp 5100 5107
imp 5108 92
* 4217 4112
s 5110
= 696 5111
imp 5112 92
all 5113
imp 5114 92
* 0 5111
+ 5116 130
= 4125 5117
imp 5118 92
all 5119
imp 5120 92
imp 5121 92
imp 5115 5122
imp 5123 92
* 4240 4112
s 5125
= 10 5126
imp 5127 92
all 5128
imp 5129 92
* 0 5126
+ 5131 8
= 4125 5132
imp 5133 92
all 5134
imp 5135 92
imp 5136 92
imp 5130 5137
imp 5138 92
+ 20 4140
= 0 5140
imp 4260 5141
imp 4260 92
imp 5143 472
imp 5144 92
imp 5142 5145
imp 5146 92
imp 5139 5147
imp 5124 5148
imp 4224 5149
* 4279 4125
s 5151
= 187 5152
imp 5153 92
all 5154
imp 5155 92
v n17
* 0 5152
+ 5158 20
= 5157 5159
imp 5160 92
all 5161
imp 5162 92
imp 5163 92
imp 5156 5164
imp 5165 92
* 4302 4125
s 5167
= 10 5168
imp 5169 92
all 5170
imp 5171 92
* 0 5168
+ 5173 8
= 5157 5174
imp 5175 92
all 5176
imp 5177 92
imp 5178 92
imp 5172 5179
imp 5180 92
imp 4322 4331
imp 4322 92
imp 5183 922
imp 5184 92
imp 5182 5185
imp 5186 92
imp 5181 5187
imp 5166 5188
imp 4286 5189
all 5190
* 279 5157
s 5192
= 187 5193
imp 5194 92
all 5195
imp 5196 92
* 0 5193
+ 5198 20
= 4424 5199
imp 5200 92
all 5201
imp 5202 92
imp 5203 92
imp 5197 5204
imp 5205 92
* 1339 5157
s 5207
= 10 5208
imp 5209 92
all 5210
imp 5211 92
* 0 5208
+ 5213 8
= 4424 5214
imp 5215 92
all 5216
imp 5217 92
imp 5218 92
imp 5212 5219
imp 5220 92
imp 4381 1369
imp 4381 92
imp 5223 922
imp 5224 92
imp 5222 5225
imp 5226 92
imp 5221 5227
imp 5206 5228
imp 4347 5229
all 5230
all 5231
spec 5232 2454 2244
spec 5191 8 5233
spec 5150 1594 5234
mp 4216 5235 4791
mp 5109 5236 2244
mp 5094 5237 2244
mp 5077 2244 2244
intro 5239
intro 5240
mp 5079 5238 5241
intro 5242
dne 5243
* 4398 0
= 5245 4176
imp 5246 92
all 5247
imp 5248 92
imp 921 92
* 4408 0
= 5251 1220
imp 5252 92
all 5253
imp 5254 92
= 4933 8
imp 5256 92
all 5257
imp 5258 92
imp 5255 5259
imp 5250 5260
* 1291 0
= 5262 1220
imp 5263 92
all 5264
imp 5265 92
imp 5266 562
imp 5250 5267
all 5268
spec 822 920 2244
spec 5269 1791 5270
spec 5261 4424 5271
= 1 920
imp 3415 92
imp 425 5274
spec 207 1 2244
spec 5275 920 5276
spec 378 54 2244
mp 927 5277 5278
= 0 920
refl 920
law 5281
subst 5280 920 1 2244 5282
mp 5273 5279 5283
intro 5284
mp 5250 5272 5285
= 62 4220
imp 5287 92
all 5288
imp 5289 92
subst 5290 4088 4437 4701 2244
mp 5249 5286 5291
mp 4165 2244 5292
intro 5293
mp 5072 5244 5294
subst 4167 8 3020 5071 5295
mp 3021 2244 5296
intro 5297
= 5140 0
+ 2350 4088
+ 4168 4140
= 5301 0
* 920 4860
+ 5303 0
* 920 4938
+ 5305 8
= 5306 0
= 5306 933
mp 4862 2244 2244
intro 5309
intro 5310
mp 4866 5056 5311
intro 5312
dne 5313
mp 4165 5314 2244
subst 4859 832 4860 5315 5065
refl 5304
law 5317
subst 5308 4860 832 5316 5318
subst 5307 4170 3020 4857 5319
+ 130 4446
+ 130 5321
+ 0 5322
+ 54 5323
+ 54 5324
= 0 5306
+ 54 5322
+ 54 5327
+ 5328 0
+ 145 4589
+ 145 5330
+ 54 5331
+ 54 5332
+ 5333 8
= 5334 0
+ 5327 0
+ 54 5336
+ 5332 8
+ 54 5338
= 5339 374
= 5338 0
+ 5322 0
+ 54 5342
+ 5331 8
+ 54 5344
= 5345 374
= 5344 0
+ 0 5321
+ 130 5348
+ 145 11
+ 8 146
= 5350 5351
+ 258 11
+ 258 0
+ 8 5354
= 5353 5355
all 5356
spec 37 130 2244
spec 5357 0 5358
spec 5352 5321 5359
+ 5321 0
+ 130 5361
+ 5330 8
+ 145 5363
= 5364 146
= 5363 0
+ 0 4446
+ 130 5367
spec 5352 4446 5359
+ 4446 0
+ 130 5370
+ 4589 8
+ 145 5372
= 5373 146
= 5372 0
+ 0 1334
+ 1334 5376
+ 1355 11
+ 8 4465
= 5378 5379
spec 4471 0 4472
spec 5380 1334 5381
+ 1334 0
+ 1334 5383
+ 1355 8
+ 1355 5385
= 5386 4465
spec 4554 0 4555
refl 5384
law 5389
subst 5387 5383 5376 5388 5390
spec 4607 0 4613
subst 5375 5384 5377 5391 5392
subst 5375 5377 5367 5382 5393
refl 5371
law 5395
subst 5374 5370 5367 5394 5396
+ 5330 0
+ 145 4605
= 5398 5399
+ 1563 0
= 5401 5353
all 5402
spec 26 130 2244
spec 5403 4446 5404
spec 5400 0 5405
subst 5366 5371 5368 5397 5406
subst 5366 5368 5348 5369 5407
refl 5362
law 5409
subst 5365 5361 5348 5408 5410
+ 5331 0
+ 145 5398
= 5412 5413
spec 5403 5321 5404
spec 5414 0 5415
subst 5347 5362 5349 5411 5416
subst 5347 5349 5323 5360 5417
refl 5343
law 5419
subst 5346 5342 5323 5418 5420
+ 5332 0
+ 54 5412
= 5422 5423
spec 4484 5322 4485
spec 5424 0 5425
subst 5341 5343 5324 5421 5426
refl 5337
law 5428
subst 5340 5336 5324 5427 5429
+ 5333 0
+ 54 5422
= 5431 5432
spec 4484 5327 4485
spec 5433 0 5434
subst 5335 5337 5325 5430 5435
= 5306 16
= 5305 0
+ 130 1334
+ 54 5439
* 3563 5440
+ 145 1355
+ 54 5442
* 3563 5443
= 5444 0
+ 5440 5440
+ 5443 5443
= 5447 0
+ 5439 5440
+ 54 5449
+ 5442 5443
+ 54 5451
= 5452 374
= 5451 0
+ 54 5321
+ 130 5455
+ 145 374
+ 54 146
= 5457 5458
spec 5357 54 5358
spec 5459 5321 5460
+ 1334 5440
+ 130 5462
+ 1355 5443
+ 145 5464
= 5465 146
= 5464 0
+ 1334 5439
+ 54 5468
+ 1355 5442
+ 54 5470
= 5471 374
+ 1355 146
+ 145 4465
= 5473 5474
spec 4471 130 4472
spec 5475 1334 5476
refl 5469
law 5478
subst 5472 5468 5321 5477 5479
spec 4467 5439 4473
subst 5467 5469 5455 5480 5481
refl 5463
law 5483
subst 5466 5462 5455 5482 5484
+ 5442 0
= 5486 5474
spec 5403 1334 5404
spec 5487 5440 5488
subst 5454 5463 5456 5485 5489
subst 5454 5456 5327 5461 5490
refl 5450
law 5492
subst 5453 5449 5327 5491 5493
+ 5443 0
+ 54 5486
= 5495 5496
spec 4484 5439 4485
spec 5497 5440 5498
subst 5448 5450 5328 5494 5499
* 54 5440
+ 5501 5501
* 54 5443
+ 5503 5503
= 5504 0
+ 5440 5501
+ 5443 5503
= 5507 5495
= 5503 0
* 54 5439
+ 4498 5510
* 54 5442
+ 4498 5512
= 5513 0
+ 54 5510
+ 54 5512
= 5516 374
= 5512 0
* 54 130
+ 5519 3641
+ 3421 3768
= 5521 0
+ 130 3641
+ 145 3768
= 5524 146
refl 5523
law 5526
subst 5525 3641 1334 4505 5527
= 5521 4509
spec 59 130 2244
refl 5520
law 5531
subst 5529 5519 130 5530 5532
subst 5522 5523 5439 5528 5533
* 54 146
+ 3421 58
= 5535 5536
spec 4522 130 4523
spec 5537 1334 5538
subst 5518 5520 5439 5534 5539
refl 5515
law 5541
subst 5517 5510 5439 5540 5542
+ 0 5512
= 5513 5544
refl 5511
law 5546
subst 5545 4498 54 4511 5547
subst 5514 5515 5440 5543 5548
spec 4518 5439 4524
subst 5509 5511 5440 5549 5550
refl 5506
law 5552
subst 5508 5501 5440 5551 5553
+ 0 5503
= 5504 5555
refl 5502
law 5557
subst 5556 5501 5440 5551 5558
subst 5505 5506 5446 5554 5559
spec 4538 5440 4544
subst 5445 5502 5446 5560 5561
subst 5445 5446 5328 5500 5562
* 3563 4860
* 3563 4938
= 5565 4536
= 4938 0
+ 130 4451
spec 5459 1334 5460
= 4938 146
refl 4860
law 5571
subst 5570 1791 4451 4576 5572
subst 5567 5568 5440 5569 5573
refl 5564
law 5575
subst 5566 4860 5440 5574 5576
* 0 4938
= 5305 5578
refl 5303
law 5580
subst 5579 920 3563 3584 5581
subst 5438 5564 5441 5577 5582
subst 5438 5441 5328 5563 5583
subst 5437 5303 5328 5584 5318
subst 5307 5329 5325 5436 5585
subst 5326 5304 5325 5586 5318
+ 130 130
+ 0 5588
+ 5589 4448
+ 145 145
+ 8 5591
+ 54 4590
+ 5592 5593
= 5594 0
+ 0 5328
+ 8 5333
= 5597 0
+ 0 5327
+ 54 5599
+ 8 5332
+ 54 5601
= 5602 374
+ 8 374
= 5604 4482
spec 37 0 2244
spec 36 54 5606
spec 5605 5322 5607
refl 5600
law 5609
subst 5603 5599 5324 5608 5610
spec 5605 5327 5607
subst 5598 5600 5325 5611 5612
+ 5588 4448
+ 0 5614
+ 5591 5593
+ 8 5616
= 5617 11
= 5616 0
+ 54 5455
+ 130 5620
+ 54 5330
+ 54 5622
+ 145 5623
= 5624 0
+ 54 5456
+ 145 5622
+ 54 5627
= 5628 374
refl 5626
law 5630
subst 5629 5456 5327 5461 5631
spec 5459 5455 5460
subst 5625 5626 5328 5632 5633
+ 130 4448
+ 130 5635
+ 145 5593
+ 145 5637
= 5638 146
= 5637 0
+ 130 4447
+ 54 5641
+ 145 4590
+ 54 5643
= 5644 374
spec 5459 4446 5460
refl 5642
law 5647
subst 5645 5641 5455 5646 5648
spec 5459 4447 5460
subst 5640 5642 5620 5649 5650
refl 5636
law 5652
subst 5639 5635 5620 5651 5653
+ 5591 0
+ 145 146
= 5655 5656
spec 5403 130 5404
spec 5657 4448 5658
subst 5619 5636 5621 5654 5659
subst 5619 5621 5328 5634 5660
refl 5615
law 5662
subst 5618 5614 5328 5661 5663
+ 5592 0
+ 8 5655
= 5665 5666
spec 26 0 2244
spec 25 5588 5668
spec 5667 4448 5669
subst 5595 5615 5596 5664 5670
subst 5595 5596 5325 5613 5671
+ 5589 4088
+ 5592 4140
= 5674 5665
refl 5673
law 5676
subst 5675 4088 4448 4700 5677
+ 0 4140
= 5301 5679
+ 5588 0
+ 5591 8
= 5682 0
+ 0 130
+ 130 5684
spec 5352 130 5359
+ 130 131
+ 145 8
+ 145 5688
= 5689 146
+ 0 145
= 146 5691
spec 18 130 2244
spec 5692 0 5693
refl 5687
law 5695
subst 5690 131 5684 5694 5696
spec 5657 0 5658
subst 5683 5687 5685 5697 5698
subst 5683 5685 5589 5686 5699
= 4168 16
= 2993 0
* 3563 130
* 3563 145
= 5704 0
+ 5519 5519
+ 3421 3421
= 5707 0
+ 130 5519
+ 145 3421
= 5710 146
refl 5709
law 5712
subst 5711 5519 130 5530 5713
+ 0 3421
= 5707 5715
refl 5706
law 5717
subst 5716 5519 130 5530 5718
subst 5708 5709 5588 5714 5719
spec 4538 130 4544
subst 5705 5706 5588 5720 5721
* 0 145
= 2993 5723
refl 2342
law 5725
subst 5724 920 3563 3584 5726
subst 5702 5703 5588 5722 5727
subst 5701 2342 5588 5728 5068
subst 4169 5681 5589 5700 5729
refl 5300
law 5731
subst 5680 2350 5589 5730 5732
subst 5302 5673 5590 5678 5733
subst 5302 5590 5325 5672 5734
subst 5302 5325 5304 5587 5735
subst 5302 5304 3020 5320 5736
= 5140 5679
refl 5073
law 5739
subst 5738 8 2350 2244 5740
subst 5299 5300 3020 5737 5741
mp 5075 2244 2244
intro 5743
intro 5744
mp 5079 5238 5745
intro 5746
dne 5747
= 0 4140
subst 5749 4088 4448 4700 4697
subst 4450 4448 4088 5750 4586
imp 5259 5255
imp 562 5266
all 5753
spec 816 920 2244
spec 5754 1791 5755
spec 5752 4424 5756
mp 4165 5757 2244
subst 5290 4437 4088 5751 5758
mp 4180 5748 5759
subst 4167 5073 3020 5742 5760
mp 3021 2244 5761
intro 5762
mp 4166 5298 5763
intro 5764
dne 5765
intro 5766
* 2546 0
= 5768 4176
imp 5769 92
all 5770
imp 5771 92
imp 5772 92
+ 2993 0
= 2994 5774
= 2546 1235
imp 5776 92
all 5777
imp 5778 92
imp 5779 92
imp 5772 5780
imp 5781 92
imp 5782 92
+ 20 2454
= 0 5784
imp 5782 5785
imp 5783 472
imp 5787 92
imp 5786 5788
* 2546 2269
s 5790
= 696 5791
imp 5792 92
all 5793
imp 5794 92
* 0 5791
+ 5796 130
= 2307 5797
imp 5798 92
all 5799
imp 5800 92
imp 5801 92
imp 5795 5802
imp 5803 92
+ 2546 0
= 5805 4176
imp 5806 92
all 5807
imp 5808 92
+ 2826 0
= 5810 4220
imp 5811 92
all 5812
imp 5813 92
* 2826 2307
s 5815
= 257 5816
imp 5817 92
all 5818
imp 5819 92
* 0 5816
+ 5821 145
= 2511 5822
imp 5823 92
all 5824
imp 5825 92
imp 5826 92
imp 5820 5827
imp 5828 92
= 10 4226
imp 5830 92
all 5831
imp 5832 92
+ 4231 8
= 2511 5834
imp 5835 92
all 5836
imp 5837 92
imp 5838 92
imp 5833 5839
imp 5840 92
* 2826 0
= 5842 4220
imp 5843 92
all 5844
imp 5845 92
= 2826 1235
imp 5847 92
all 5848
imp 5849 92
imp 5850 92
imp 5846 5851
imp 5852 92
+ 130 2546
= 0 5854
imp 5853 5855
imp 5853 92
imp 5857 447
imp 5858 92
imp 5856 5859
imp 5860 92
imp 5841 5861
imp 5829 5862
imp 5814 5863
+ 3066 0
= 5865 4282
imp 5866 92
all 5867
imp 5868 92
* 3066 2511
s 5870
= 187 5871
imp 5872 92
all 5873
imp 5874 92
* 0 5871
+ 5876 20
= 2842 5877
imp 5878 92
all 5879
imp 5880 92
imp 5881 92
imp 5875 5882
imp 5883 92
= 10 4288
imp 5885 92
all 5886
imp 5887 92
+ 4293 8
= 2842 5889
imp 5890 92
all 5891
imp 5892 92
imp 5893 92
imp 5888 5894
imp 5895 92
* 3066 0
= 5897 4282
imp 5898 92
all 5899
imp 5900 92
= 3066 1235
imp 5902 92
all 5903
imp 5904 92
imp 5905 92
imp 5901 5906
imp 5907 92
+ 8 2826
= 0 5909
imp 5908 5910
imp 5908 92
imp 5912 922
imp 5913 92
imp 5911 5914
imp 5915 92
imp 5896 5916
imp 5884 5917
imp 5869 5918
all 5919
spec 4394 1943 2244
spec 5920 20 5921
spec 5864 0 5922
= 5805 4140
imp 5924 92
all 5925
imp 5926 92
= 5810 4217
imp 5928 92
all 5929
imp 5930 92
= 5810 8
imp 5932 92
all 5933
imp 5934 92
imp 4421 5935
imp 5931 5936
= 5865 20
imp 5938 92
all 5939
imp 5940 92
= 5865 8
imp 5942 92
all 5943
imp 5944 92
imp 126 5945
imp 5941 5946
all 5947
spec 143 2454 2244
spec 5948 4088 5949
spec 5937 4425 5950
spec 120 2454 2244
mp 5927 5951 5952
mp 4216 5953 4791
mp 5809 5923 5954
mp 5804 5955 2244
mp 4155 5956 2244
mp 5787 2244 2244
intro 5958
intro 5959
mp 5789 5957 5960
intro 5961
dne 5962
mp 5772 2244 2244
intro 5964
intro 5965
mp 5781 2244 5966
intro 5967
dne 5968
mp 5772 2244 5969
intro 5970
mp 5783 5963 5971
subst 922 0 20 5972 3593
refl 2991
law 5974
subst 5775 20 0 5973 5975
* 2546 3236
s 5977
= 2085 5978
imp 5979 92
all 5980
imp 5981 92
* 0 5978
+ 5983 258
= 4112 5984
imp 5985 92
all 5986
imp 5987 92
imp 5988 92
imp 5982 5989
imp 5990 92
= 4465 4161
imp 5992 92
all 5993
imp 5994 92
= 3055 4219
imp 5996 92
all 5997
imp 5998 92
* 2826 4112
s 6000
= 2646 6001
imp 6002 92
all 6003
imp 6004 92
* 0 6001
+ 6006 832
= 4125 6007
imp 6008 92
all 6009
imp 6010 92
imp 6011 92
imp 6005 6012
imp 6013 92
= 10 5816
imp 6015 92
all 6016
imp 6017 92
+ 5821 8
= 2511 6019
imp 6020 92
all 6021
imp 6022 92
imp 6023 92
imp 6018 6024
imp 6025 92
= 258 5774
imp 6026 6027
imp 4916 6028
imp 6014 6029
imp 5999 6030
= 3060 4281
imp 6032 92
all 6033
imp 6034 92
* 3066 4125
s 6036
= 2683 6037
imp 6038 92
all 6039
imp 6040 92
* 0 6037
+ 6042 1594
= 5157 6043
imp 6044 92
all 6045
imp 6046 92
imp 6047 92
imp 6041 6048
imp 6049 92
= 10 5871
imp 6051 92
all 6052
imp 6053 92
+ 5876 8
= 2842 6055
imp 6056 92
all 6057
imp 6058 92
imp 6059 92
imp 6054 6060
imp 6061 92
= 832 2195
imp 6062 6063
imp 4968 6064
imp 6050 6065
imp 6035 6066
all 6067
= 3119 4342
imp 6069 92
all 6070
imp 6071 92
* 3125 5157
s 6073
= 696 6074
imp 6075 92
all 6076
imp 6077 92
* 0 6074
+ 6079 130
= 4424 6080
imp 6081 92
all 6082
imp 6083 92
imp 6084 92
imp 6078 6085
imp 6086 92
* 3141 4112
s 6088
= 187 6089
imp 6090 92
all 6091
imp 6092 92
* 0 6089
+ 6094 20
= 4125 6095
imp 6096 92
all 6097
imp 6098 92
imp 6099 92
imp 6093 6100
imp 6101 92
* 3125 2842
s 6103
= 10 6104
imp 6105 92
all 6106
imp 6107 92
* 0 6104
+ 6109 8
= 3236 6110
imp 6111 92
all 6112
imp 6113 92
imp 6114 92
imp 6108 6115
imp 6116 92
imp 6117 2196
imp 6102 6118
imp 6087 6119
imp 6072 6120
all 6121
all 6122
spec 6123 145 2244
spec 6068 130 6124
spec 6031 20 6125
= 4465 2495
imp 6127 92
all 6128
imp 6129 92
= 3055 2876
imp 6131 92
all 6132
imp 6133 92
= 3055 8
imp 6135 92
all 6136
imp 6137 92
imp 4748 6138
imp 6134 6139
= 3060 20
imp 6141 92
all 6142
imp 6143 92
= 3060 8
imp 6145 92
all 6146
imp 6147 92
imp 126 6148
imp 6144 6149
all 6150
spec 143 1334 2244
spec 6151 1791 6152
spec 6140 4424 6153
spec 120 1334 2244
mp 6130 6154 6155
mp 4739 6156 2244
mp 5995 6126 6157
mp 5991 6158 2244
mp 4897 6159 2244
mp 5804 6160 2244
subst 4192 2991 2350 5976 6161
+ 145 2454
= 8 6163
imp 5772 6164
= 8 145
imp 5773 6166
imp 6167 92
imp 6165 6168
= 10 5111
imp 6170 92
all 6171
imp 6172 92
+ 5116 8
= 4125 6174
imp 6175 92
all 6176
imp 6177 92
imp 6178 92
imp 6173 6179
imp 6180 92
+ 258 2546
= 0 6182
imp 5846 6183
imp 5846 92
= 0 258
imp 6185 6186
imp 6187 92
imp 6184 6188
imp 6189 92
imp 6181 6190
imp 6014 6191
imp 5814 6192
= 187 6037
imp 6194 92
all 6195
imp 6196 92
+ 6042 20
= 5157 6198
imp 6199 92
all 6200
imp 6201 92
imp 6202 92
imp 6197 6203
imp 6204 92
= 10 5152
imp 6206 92
all 6207
imp 6208 92
+ 5158 8
= 5157 6210
imp 6211 92
all 6212
imp 6213 92
imp 6214 92
imp 6209 6215
imp 6216 92
imp 5901 5910
imp 5901 92
imp 6219 922
imp 6220 92
imp 6218 6221
imp 6222 92
imp 6217 6223
imp 6205 6224
imp 5869 6225
all 6226
spec 5232 1943 2244
spec 6227 145 6228
spec 6193 8 6229
mp 5809 6230 5954
mp 5991 6231 2244
mp 5109 6232 2244
mp 6167 2244 2244
intro 6234
intro 6235
mp 6169 6233 6236
intro 6237
dne 6238
mp 5773 6239 2244
subst 717 145 2350 6162 6240
mp 4159 2244 6241
intro 6242
= 6182 0
+ 2991 2454
+ 2994 2546
= 6246 0
+ 2342 5784
+ 2993 5854
= 6249 5774
mp 5786 2244 2244
intro 6251
intro 6252
mp 5789 5957 6253
intro 6254
dne 6255
+ 1943 54
= 2454 6257
spec 5777 1334 2244
+ 1356 54
= 0 6260
= 6260 0
+ 0 54
= 6260 6263
refl 6257
law 6265
subst 6264 1943 4446 4690 6266
subst 6262 4593 4447 4616 6267
subst 6261 6257 4447 6268 6266
subst 4645 4447 6257 6269 4695
mp 6258 6259 6270
intro 6271
mp 5779 5964 6272
intro 6273
mp 5782 6256 6274
subst 922 0 5784 6275 3593
refl 6248
law 6277
subst 6250 5784 0 6276 6278
+ 20 5322
+ 54 6280
= 0 6249
= 6249 0
+ 20 4446
+ 54 6284
+ 5588 6285
+ 130 4589
+ 54 6287
+ 5591 6288
= 6289 0
+ 20 5321
+ 54 6291
+ 130 6292
+ 130 5330
+ 54 6294
+ 145 6295
= 6296 0
+ 130 6291
+ 54 6298
+ 145 6294
+ 54 6300
= 6301 374
+ 145 131
+ 130 146
= 6303 6304
spec 5357 20 5358
spec 6305 5321 6306
refl 6299
law 6308
subst 6302 6298 6280 6307 6309
spec 5459 6291 5460
subst 6297 6299 6281 6310 6311
+ 130 6285
+ 130 6313
+ 145 6288
+ 145 6315
= 6316 146
= 6315 0
+ 130 6284
+ 54 6319
+ 145 6287
+ 54 6321
= 6322 374
spec 6305 4446 6306
refl 6320
law 6325
subst 6323 6319 6291 6324 6326
spec 5459 6284 5460
subst 6318 6320 6292 6327 6328
refl 6314
law 6330
subst 6317 6313 6292 6329 6331
spec 5657 6285 5658
subst 6290 6314 6293 6332 6333
subst 6290 6293 6281 6312 6334
+ 5588 5784
+ 5591 5854
= 6337 5655
= 5854 0
+ 20 4447
+ 130 374
+ 54 131
= 6341 6342
all 5352
spec 37 20 2244
spec 6344 54 6345
spec 6343 4446 6346
= 5854 131
refl 5784
law 6349
subst 6348 2454 4447 4695 6350
subst 6339 6340 6285 6347 6351
refl 6336
law 6353
subst 6338 5784 6285 6352 6354
+ 0 5854
= 6249 6356
subst 6357 2342 5588 5728 6278
subst 6283 6336 6286 6355 6358
subst 6283 6286 6281 6335 6359
subst 6282 6248 6281 6360 6278
+ 20 5588
+ 6362 4447
+ 130 5591
+ 6364 4590
= 6365 0
+ 20 5327
spec 6343 5322 6346
+ 5588 4447
+ 20 6369
+ 5591 4590
+ 130 6371
= 6372 131
= 6371 0
+ 130 5641
+ 145 5643
= 6376 146
refl 6375
law 6378
subst 6377 5641 5455 5646 6379
spec 5657 4447 5658
subst 6374 6375 5456 6380 6381
subst 6374 5456 5327 5461 6382
refl 6370
law 6384
subst 6373 6369 5327 6383 6385
+ 6364 0
+ 130 5655
= 6387 6388
+ 5688 0
= 6390 5350
all 6391
spec 26 20 2244
spec 6392 5588 6393
spec 6389 4447 6394
subst 6366 6370 6367 6386 6395
subst 6366 6367 6281 6368 6396
+ 6362 2454
+ 6364 2546
= 6399 6387
refl 6398
law 6401
subst 6400 2454 4447 4695 6402
+ 0 2546
= 6246 6404
= 2994 0
+ 5588 20
+ 5591 130
= 6408 0
+ 130 977
spec 6305 130 6306
+ 130 996
+ 145 130
+ 145 6413
= 6414 146
spec 5692 20 5693
refl 6412
law 6417
subst 6415 996 977 6416 6418
spec 5657 20 5658
subst 6409 6412 6410 6419 6420
subst 6409 6410 6362 6411 6421
= 2994 5684
subst 6423 2342 5588 5728 5975
subst 6406 6407 6362 6422 6424
refl 6245
law 6426
subst 6405 2991 6362 6425 6427
subst 6247 6398 6363 6403 6428
subst 6247 6363 6281 6397 6429
subst 6247 6281 6248 6361 6430
subst 6247 6248 2350 6279 6431
= 6182 6404
refl 6163
law 6434
subst 6433 145 2991 6161 6435
subst 6244 6245 2350 6432 6436
mp 6165 2244 2244
intro 6438
intro 6439
mp 6169 6233 6440
intro 6441
dne 6442
mp 5772 6443 2244
subst 717 6163 2350 6437 6444
mp 4159 2244 6445
intro 6446
mp 5773 6243 6447
intro 6448
dne 6449
mp 4159 5767 6450
mp 3021 2244 6451
intro 6452
gen 6453
mp 4157 4158 6454
intro 6455
dne 6456
mp 2997 2244 6457
intro 6458
gen 6459
mp 4105 4139 6460
intro 6461
dne 6462
mp 2995 2244 6463
intro 6464
gen 6465
mp 4055 4087 6466
intro 6467
dne 6468
mp 2992 2244 6469
intro 6470
gen 6471
mp 4006 4038 6472
intro 6473
dne 6474
mp 2346 2244 6475
intro 6476
gen 6477
mp 3957 3989 6478
intro 6479
dne 6480
intro 6481
* 9 832
s 6483
= 187 6484
imp 6485 92
all 6486
imp 6487 92
* 0 6484
+ 6489 20
= 1594 6490
imp 6491 92
all 6492
imp 6493 92
imp 6494 92
imp 6488 6495
imp 6496 92
* 920 279
s 2342
s 6499
= 3298 0
+ 54 5588
+ 54 6502
= 0 3909
= 3909 0
+ 6502 54
+ 54 5591
+ 6507 54
= 6508 0
+ 5588 54
+ 54 6510
+ 5591 54
+ 54 6512
= 6513 374
= 6512 0
+ 54 130
+ 130 6516
spec 5459 130 5460
+ 130 54
+ 130 6519
+ 145 54
+ 145 6521
= 6522 146
spec 5692 54 5693
refl 6520
law 6525
subst 6523 6519 6516 6524 6526
spec 5657 54 5658
subst 6515 6520 6517 6527 6528
subst 6515 6517 6502 6518 6529
refl 6511
law 6531
subst 6514 6510 6502 6530 6532
+ 6507 0
+ 54 5655
= 6534 6535
spec 4484 5588 4485
spec 6536 54 6537
subst 6509 6511 6503 6533 6538
s 6502
= 0 6508
+ 6502 1
s 6542
+ 6507 1
s 6544
= 6545 211
add0 6502
law 6547
refl 6543
law 6549
subst 6546 6542 6502 6548 6550
addS 6502 1
law 6552
subst 6509 6543 6540 6551 6553
refl 6506
law 6555
subst 6541 6506 6540 6554 6556
= 3909 211
= 3241 0
s 5588
= 0 6512
+ 5588 1
s 6562
+ 5591 1
s 6564
= 6565 211
add0 5588
law 6567
refl 6563
law 6569
subst 6566 6562 5588 6568 6570
addS 5588 1
law 6572
subst 6515 6563 6560 6571 6573
refl 6510
law 6575
subst 6561 6510 6560 6574 6576
= 3241 211
refl 6499
law 6579
subst 6578 2342 5588 5728 6580
subst 6559 6560 6510 6577 6581
subst 6559 6510 6502 6530 6582
refl 6500
law 6584
subst 6558 6499 6502 6583 6585
subst 6505 6540 6506 6557 6586
subst 6505 6506 6503 6539 6587
subst 6504 6500 6503 6588 6585
* 3563 6516
+ 54 145
* 3563 6591
= 6592 0
+ 6516 6516
+ 6591 6591
= 6595 0
+ 54 6517
+ 145 6591
+ 54 6598
= 6599 374
refl 6597
law 6601
subst 6600 6517 6502 6518 6602
+ 6591 0
= 6604 5458
spec 4484 130 4485
spec 6605 6516 6606
subst 6596 6597 6503 6603 6607
* 54 6516
+ 6609 6609
* 54 6591
+ 6611 6611
= 6612 0
+ 6516 6609
+ 6591 6611
= 6615 6604
= 6611 0
+ 4498 5519
+ 4498 3421
= 6619 0
+ 54 5519
+ 54 3421
= 6622 374
refl 6621
law 6624
subst 6623 5519 130 5530 6625
= 6619 5715
refl 6618
law 6628
subst 6627 4498 54 4511 6629
subst 6620 6621 6516 6626 6630
spec 4518 130 4524
subst 6617 6618 6516 6631 6632
refl 6614
law 6634
subst 6616 6609 6516 6633 6635
+ 0 6611
= 6612 6637
refl 6610
law 6639
subst 6638 6609 6516 6633 6640
subst 6613 6614 6594 6636 6641
spec 4538 6516 4544
subst 6593 6610 6594 6642 6643
subst 6593 6594 6503 6608 6644
* 3563 279
* 3563 256
= 6647 4536
= 256 0
= 0 6521
= 6521 0
+ 130 1
s 6652
+ 145 1
s 6654
= 6655 211
add0 130
law 6657
refl 6653
law 6659
subst 6656 6652 130 6658 6660
addS 130 1
law 6662
subst 6651 6653 279 6661 6663
refl 6519
law 6665
subst 6650 6519 279 6664 6666
subst 6649 6519 6516 6524 6667
refl 6646
law 6669
subst 6648 279 6516 6668 6670
* 0 256
= 3298 6672
refl 6498
law 6674
subst 6673 920 3563 3584 6675
subst 6501 6646 6590 6671 6676
subst 6501 6590 6503 6645 6677
subst 6501 6503 6500 6589 6678
subst 6497 6498 6500 6679 2244
mp 3940 6482 6680
intro 6681
* 9 2269
s 6683
= 257 6684
imp 6685 92
all 6686
imp 6687 92
* 0 6684
+ 6689 145
= 2307 6690
imp 6691 92
all 6692
imp 6693 92
imp 6694 92
imp 6688 6695
imp 6696 92
subst 6697 6498 6500 6679 2244
mp 3925 6682 6698
intro 6699
intro 6700
intro 6701
intro 6702
gen 6703
gen 6704
gen 6705
intro 6706
gen 6707
mp 3354 3908 6708
spec 3293 1355 6709
spec 3235 1334 6710
spec 3177 1594 6711
spec 3118 832 6712
spec 110 1355 2244
mp 3059 6713 6714
mp 3054 6715 2244
mp 3038 6716 2244
mp 3009 6717 2244
intro 6718
mp 2949 2244 2244
intro 6720
intro 6721
mp 3010 2244 6722
intro 6723
dne 6724
mp 2949 6719 6725
intro 6726
mp 3009 2244 2244
intro 6728
intro 6729
mp 3010 2244 6730
intro 6731
dne 6732
mp 3009 6727 6733
intro 6734
mp 3011 2244 2244
intro 6736
intro 6737
mp 3013 2244 6738
intro 6739
dne 6740
mp 3011 6735 6741
intro 6742
mp 1318 2244 2244
intro 6744
intro 6745
mp 3013 2244 6746
intro 6747
dne 6748
mp 1318 6743 6749
intro 6750
mp 3014 6751 2244
mp 3023 2244 6752
intro 6753
gen 6754
mp 3016 2244 6755
intro 6756
dne 6757
mp 3021 2244 6758
intro 6759
gen 6760
mp 3019 2244 6761
intro 6762
dne 6763
intro 6764
mp 2743 2244 2244
intro 6766
intro 6767
mp 2745 2244 6768
intro 6769
dne 6770
mp 2743 6765 6771
intro 6772
mp 2731 2244 2244
intro 6774
intro 6775
mp 2745 2244 6776
intro 6777
dne 6778
mp 2731 6773 6779
intro 6780
mp 2746 2244 2244
intro 6782
intro 6783
mp 2748 2244 6784
intro 6785
dne 6786
mp 2746 6781 6787
intro 6788
mp 2748 2244 6746
intro 6790
dne 6791
mp 1318 6789 6792
intro 6793
mp 2749 6794 2244
mp 2997 2244 6795
intro 6796
gen 6797
mp 2751 2244 6798
intro 6799
dne 6800
mp 2995 2244 6801
intro 6802
gen 6803
mp 2754 2244 6804
intro 6805
dne 6806
intro 6807
mp 2118 2244 2244
intro 6809
intro 6810
mp 2120 2244 6811
intro 6812
dne 6813
mp 2118 6808 6814
intro 6815
mp 2102 2244 2244
intro 6817
intro 6818
mp 2120 2244 6819
intro 6820
dne 6821
mp 2102 6816 6822
intro 6823
mp 2121 2244 2244
intro 6825
intro 6826
mp 2123 2244 6827
intro 6828
dne 6829
mp 2121 6824 6830
intro 6831
mp 2123 2244 6746
intro 6833
dne 6834
mp 1318 6832 6835
intro 6836
mp 2124 6837 2244
mp 2992 2244 6838
intro 6839
gen 6840
mp 2126 2244 6841
intro 6842
dne 6843
mp 2346 2244 6844
intro 6845
gen 6846
mp 2129 2244 6847
intro 6848
dne 6849
intro 6850
intro 6851
intro 6852
gen 6853
gen 6854
gen 6855
gen 6856
mp 2203 2990 6857
intro 6858
* 3315 8
s 6860
= 696 6861
imp 6862 92
all 6863
imp 6864 92
* 0 6861
+ 6866 130
= 20 6867
imp 6868 92
all 6869
imp 6870 92
imp 6871 92
imp 6865 6872
imp 6873 92
= 696 2352
imp 6875 92
all 6876
imp 6877 92
imp 6878 1888
all 6879
all 6880
all 6881
imp 6882 92
imp 6874 6883
imp 6884 92
imp 6885 92
imp 1318 6886
imp 6887 92
imp 6888 92
all 6889
imp 6890 92
imp 6891 92
all 6892
imp 6893 92
imp 6894 92
all 6895
imp 6896 92
imp 2082 6897
all 6898
= 696 1305
imp 6900 92
all 6901
imp 6902 92
+ 1310 130
= 20 6904
imp 6905 92
all 6906
imp 6907 92
imp 6908 92
imp 6903 6909
imp 6910 92
imp 2032 1836
all 6912
all 6913
all 6914
imp 6915 92
imp 6911 6916
imp 6917 92
imp 6918 92
imp 1318 6919
imp 6920 92
imp 6921 92
all 6922
imp 6923 92
imp 6924 92
all 6925
imp 6926 92
imp 6927 92
all 6928
imp 6929 92
ind 2082
spec 6928 1 2244
spec 2062 0 2244
mp 2062 6932 6933
intro 6934
mp 6930 6931 6935
imp 1811 92
all 6937
imp 6938 92
imp 1774 92
all 6940
* 186 0
= 6942 130
imp 6943 92
all 6944
imp 6945 92
= 186 1235
imp 6947 92
all 6948
imp 6949 92
imp 6950 92
imp 6946 6951
imp 6952 92
imp 6953 92
imp 6941 92
+ 0 9
= 0 6956
imp 6953 6957
= 0 0
imp 6954 6959
imp 6960 92
imp 6958 6961
imp 6962 92
spec 6940 0 2244
mp 6953 2244 2244
intro 6965
dne 6966
intro 6967
mp 6958 2244 6968
intro 3593
mp 6960 6969 6970
intro 6971
mp 6963 6964 6972
intro 6973
mp 6955 2244 6974
intro 6975
= 6956 6956
imp 6953 6977
= 6956 0
imp 6954 6979
imp 6980 92
imp 6978 6981
imp 6982 92
spec 6940 6956 2244
refl 6956
law 6985
intro 6986
mp 6978 2244 6987
mp 6980 6988 6968
intro 6989
mp 6983 6984 6990
intro 6991
mp 6955 2244 6992
intro 6993
mp 6954 6976 6994
intro 6995
dne 6996
s 2131
* 6998 8
s 6999
= 696 7000
imp 7001 92
all 7002
imp 7003 92
* 0 7000
+ 7005 130
= 20 7006
imp 7007 92
all 7008
imp 7009 92
imp 7010 92
imp 7004 7011
imp 7012 92
= 696 2495
imp 7014 92
all 7015
imp 7016 92
imp 7017 2385
all 7018
all 7019
all 7020
imp 7021 92
imp 7013 7022
imp 7023 92
imp 7024 92
imp 1318 7025
imp 7026 92
imp 7027 92
all 7028
imp 7029 92
imp 7030 92
all 7031
imp 7032 92
imp 7033 92
all 7034
imp 7035 92
spec 7034 0 2244
= 2085 2133
imp 7038 92
all 7039
imp 7040 92
+ 2138 258
= 20 7042
imp 7043 92
all 7044
imp 7045 92
imp 7046 92
imp 7041 7047
imp 7048 92
imp 2150 2385
all 7050
all 7051
all 7052
imp 7053 92
imp 7049 7054
imp 7055 92
imp 7056 92
imp 1318 7057
imp 7058 92
imp 7059 92
all 7060
imp 7061 92
imp 7062 92
all 7063
imp 7064 92
= 267 258
imp 7066 92
all 7067
imp 7068 92
= 256 1235
imp 7070 92
all 7071
imp 7072 92
imp 7073 92
imp 7069 7074
imp 7075 92
+ 20 279
= 0 7077
imp 7076 7078
imp 7076 92
imp 7080 472
imp 7081 92
imp 7079 7082
imp 7083 92
imp 7084 7033
imp 7065 7085
imp 2371 2437
all 7087
all 7088
all 7089
imp 7090 92
imp 2367 7091
imp 7092 92
imp 7093 92
imp 1318 7094
imp 7095 92
imp 7096 92
all 7097
imp 7098 92
imp 7099 92
all 7100
imp 7101 92
* 259 0
= 7103 832
imp 7104 92
all 7105
imp 7106 92
= 259 1235
imp 7108 92
all 7109
imp 7110 92
imp 7111 92
imp 7107 7112
imp 7113 92
+ 8 256
= 0 7115
imp 7114 7116
imp 7114 92
imp 7118 922
imp 7119 92
imp 7117 7120
imp 7121 92
s 2352
* 7123 8
s 7124
= 696 7125
imp 7126 92
all 7127
imp 7128 92
* 0 7125
+ 7130 130
= 20 7131
imp 7132 92
all 7133
imp 7134 92
imp 7135 92
imp 7129 7136
imp 7137 92
= 696 2876
imp 7139 92
all 7140
imp 7141 92
imp 7142 2437
all 7143
all 7144
all 7145
imp 7146 92
imp 7138 7147
imp 7148 92
imp 7149 92
imp 1318 7150
imp 7151 92
imp 7152 92
all 7153
imp 7154 92
imp 7155 92
all 7156
imp 7157 92
imp 7122 7158
imp 7102 7159
all 7160
imp 1338 2529
all 7162
all 7163
all 7164
imp 7165 92
imp 1333 7166
imp 7167 92
imp 7168 92
imp 1318 7169
imp 7170 92
imp 7171 92
all 7172
imp 7173 92
imp 7174 92
all 7175
imp 7176 92
imp 1795 2529
all 7178
all 7179
all 7180
imp 7181 92
imp 1790 7182
imp 7183 92
imp 7184 92
imp 1318 7185
imp 7186 92
imp 7187 92
all 7188
imp 7189 92
imp 7190 92
all 7191
imp 7192 92
imp 1834 7193
imp 7177 7194
all 7195
all 7196
spec 1816 130 2244
spec 7197 20 7198
spec 7161 8 7199
spec 7086 0 7200
mp 1762 7201 2244
mp 1774 7202 2244
mp 1811 7037 7203
intro 7204
mp 7036 2244 7205
intro 7206
gen 7207
mp 6941 6997 7208
intro 7209
dne 7210
mp 6939 2244 7211
intro 7212
gen 7213
mp 2081 2244 7214
intro 7215
dne 7216
intro 7217
gen 7218
mp 6899 6936 7219
gen 7220
mp 2084 6859 7221
intro 7222
= 1 1311
imp 7224 92
all 7225
imp 7226 92
imp 7227 92
imp 1309 7228
imp 7229 92
= 1 347
imp 7231 92
all 7232
imp 7233 92
imp 7234 92
imp 345 7235
imp 7236 92
= 1 1347
imp 7238 92
all 7239
imp 7240 92
imp 7241 92
imp 1345 7242
imp 7243 92
= 284 258
imp 7245 92
all 7246
imp 7247 92
imp 7248 1365
imp 7249 92
imp 7250 1369
imp 7250 92
imp 7252 922
imp 7253 92
imp 7251 7254
imp 7255 92
imp 7244 7256
imp 7237 7257
imp 2032 7258
all 7259
all 7260
all 7261
imp 7262 92
imp 7230 7263
imp 7264 92
imp 7265 92
imp 7230 7266
imp 7267 92
imp 7268 92
all 7269
imp 7270 92
spec 2060 1 2244
* 54 1
s 7273
= 374 7274
imp 7275 92
all 7276
imp 7277 92
* 0 7274
+ 7279 1
= 1 7280
imp 7281 92
all 7282
imp 7283 92
imp 7284 92
imp 7278 7285
imp 7286 92
* 279 1
s 7288
= 187 7289
imp 7290 92
all 7291
imp 7292 92
* 0 7289
+ 7294 20
= 1 7295
imp 7296 92
all 7297
imp 7298 92
imp 7299 92
imp 7293 7300
imp 7301 92
* 1339 1
s 7303
= 10 7304
imp 7305 92
all 7306
imp 7307 92
* 0 7304
+ 7309 8
= 1 7310
imp 7311 92
all 7312
imp 7313 92
imp 7314 92
imp 7308 7315
imp 7316 92
imp 7317 1774
imp 7302 7318
imp 2032 7319
all 7320
all 7321
all 7322
imp 7323 92
imp 7287 7324
imp 7325 92
imp 7326 92
imp 7287 7327
imp 7328 92
spec 7269 1 2244
= 3571 7274
spec 7276 1 2244
= 3571 0
= 0 7274
= 7274 211
mul0 54
law 7336
refl 7274
law 7338
subst 7335 7273 1 7337 7339
subst 7334 7274 54 7340 7339
subst 7333 54 7274 7341 3575
mp 7331 7332 7342
intro 7343
mp 7278 2244 7344
* 1 7274
+ 7346 1
= 1 7347
spec 7282 1 2244
= 0 7347
= 7347 0
= 7347 2
= 7346 0
* 1 54
spec 52 54 2244
= 7346 51
refl 7346
law 7357
subst 7356 7274 54 7340 7358
subst 7353 7354 1 7355 7359
refl 7347
law 7361
subst 7352 7346 1 7360 7362
subst 7351 3736 1 3738 7363
subst 7350 7347 1 7364 7362
mp 7348 7349 7365
intro 7366
mp 7284 7345 7367
intro 7368
mp 7287 2244 7369
= 696 130
imp 7371 92
all 7372
imp 7373 92
spec 199 20 2244
= 5 130
imp 7376 92
all 7377
imp 7378 92
= 257 1
imp 7380 92
all 7381
imp 7382 92
= 257 8
imp 7384 92
all 7385
imp 7386 92
imp 115 7387
imp 7383 7388
= 2085 20
imp 7390 92
all 7391
imp 7392 92
= 2085 8
imp 7394 92
all 7395
imp 7396 92
imp 126 7397
imp 7393 7398
all 7399
spec 143 186 2244
spec 7400 1 7401
spec 7389 20 7402
mp 2032 7403 2244
spec 115 20 2244
mp 7379 7404 7405
mp 7374 7375 7406
intro 7407
dne 7408
intro 7409
intro 7410
intro 7411
gen 7412
gen 7413
gen 7414
mp 7323 7370 7415
intro 7416
mp 7326 7370 7417
intro 7418
mp 7329 7330 7419
intro 7420
mp 7271 7272 7421
intro 7422
gen 7423
mp 2063 7223 7424
intro 7425
= 130 20
imp 2621 7091
imp 7428 92
imp 7429 92
imp 1318 7430
imp 7431 92
imp 7432 92
all 7433
imp 7434 92
imp 7435 92
all 7436
= 145 130
= 258 145
* 2352 130
s 7440
= 2646 7441
imp 7442 92
all 7443
imp 7444 92
* 0 7441
+ 7446 832
= 145 7447
imp 7448 92
all 7449
imp 7450 92
imp 7451 92
imp 7445 7452
imp 7453 92
+ 1594 0
= 7455 1594
imp 7456 92
all 7457
imp 7458 92
= 5383 1334
imp 7460 92
all 7461
imp 7462 92
* 1791 145
s 7464
= 2683 7465
imp 7466 92
all 7467
imp 7468 92
* 0 7465
+ 7470 1594
= 258 7471
imp 7472 92
all 7473
imp 7474 92
imp 7475 92
imp 7469 7476
imp 7477 92
* 1791 20
s 7479
= 10 7480
imp 7481 92
all 7482
imp 7483 92
* 0 7480
+ 7485 8
= 130 7486
imp 7487 92
all 7488
imp 7489 92
imp 7490 92
imp 7484 7491
imp 7492 92
= 832 0
imp 7493 7494
imp 7478 7495
imp 7463 7496
= 4465 1355
imp 7498 92
all 7499
imp 7500 92
* 2495 258
s 7502
= 187 7503
imp 7504 92
all 7505
imp 7506 92
* 0 7503
+ 7508 20
= 832 7509
imp 7510 92
all 7511
imp 7512 92
imp 7513 92
imp 7507 7514
imp 7515 92
* 2495 130
s 7517
= 10 7518
imp 7519 92
all 7520
imp 7521 92
* 0 7518
+ 7523 8
= 145 7524
imp 7525 92
all 7526
imp 7527 92
imp 7528 92
imp 7522 7529
imp 7530 92
imp 7531 122
imp 7516 7532
imp 7501 7533
all 7534
= 131 2269
imp 7536 92
all 7537
imp 7538 92
* 279 832
s 7540
= 187 7541
imp 7542 92
all 7543
imp 7544 92
* 0 7541
+ 7546 20
= 1594 7547
imp 7548 92
all 7549
imp 7550 92
imp 7551 92
imp 7545 7552
imp 7553 92
imp 7554 367
imp 7539 7555
all 7556
all 7557
* 1339 832
s 7559
= 187 7560
imp 7561 92
all 7562
imp 7563 92
* 0 7560
+ 7565 20
= 1594 7566
imp 7567 92
all 7568
imp 7569 92
imp 7570 92
imp 7564 7571
imp 7572 92
imp 1354 122
imp 7573 7574
imp 2371 7575
all 7576
all 7577
imp 7558 7578
all 7579
= 5 1355
imp 7581 92
all 7582
imp 7583 92
s 5519
= 10 7585
imp 7586 92
all 7587
imp 7588 92
* 0 7585
+ 7590 8
= 145 7591
imp 7592 92
all 7593
imp 7594 92
imp 7595 92
imp 7589 7596
imp 7597 92
imp 7598 122
imp 3462 7599
imp 7584 7600
all 7601
all 7602
ind 7558
= 374 7585
imp 7605 92
all 7606
imp 7607 92
+ 7590 1
= 145 7609
imp 7610 92
all 7611
imp 7612 92
imp 7613 92
imp 7608 7614
imp 7615 92
= 187 3422
imp 7617 92
all 7618
imp 7619 92
+ 3427 20
= 258 7621
imp 7622 92
all 7623
imp 7624 92
imp 7625 92
imp 7620 7626
imp 7627 92
imp 3447 122
imp 7628 7629
all 3476
= 10 7541
imp 7632 92
all 7633
imp 7634 92
+ 7546 8
= 1594 7636
imp 7637 92
all 7638
imp 7639 92
imp 7640 92
imp 7635 7641
imp 7642 92
imp 7643 122
imp 7554 7644
all 7645
all 7646
= 1334 347
imp 7648 92
all 7649
imp 7650 92
imp 7651 92
imp 345 7652
imp 7653 92
= 1334 359
imp 7655 92
all 7656
imp 7657 92
imp 7658 92
imp 358 7659
imp 7660 92
imp 7661 122
imp 7654 7662
all 7663
all 7664
all 7665
spec 372 130 2244
spec 7666 20 7667
spec 7647 1 7668
spec 7631 0 7669
spec 7630 1 7670
mp 7598 7671 2244
mp 7616 7672 2244
subst 922 0 1 7673 3593
= 374 3449
imp 7675 92
all 7676
imp 7677 92
+ 3454 1
= 832 7679
imp 7680 92
all 7681
imp 7682 92
imp 7683 92
imp 7678 7684
imp 7685 92
= 696 3377
imp 7687 92
all 7688
imp 7689 92
+ 3382 130
= 1594 7691
imp 7692 92
all 7693
imp 7694 92
imp 7695 92
imp 7690 7696
imp 7697 92
imp 3488 717
imp 7698 7699
= 187 3613
imp 7701 92
all 7702
imp 7703 92
+ 3618 20
= 1334 7705
imp 7706 92
all 7707
imp 7708 92
imp 7709 92
imp 7704 7710
imp 7711 92
imp 3638 122
imp 7712 7713
all 7714
* 279 1334
s 7716
= 187 7717
imp 7718 92
all 7719
imp 7720 92
* 0 7717
+ 7722 20
= 1355 7723
imp 7724 92
all 7725
imp 7726 92
imp 7727 92
imp 7721 7728
imp 7729 92
= 10 7717
imp 7731 92
all 7732
imp 7733 92
+ 7722 8
= 1355 7735
imp 7736 92
all 7737
imp 7738 92
imp 7739 92
imp 7734 7740
imp 7741 92
imp 7742 122
imp 7730 7743
all 7744
all 7745
= 2269 347
imp 7747 92
all 7748
imp 7749 92
imp 7750 92
imp 345 7751
imp 7752 92
= 2269 359
imp 7754 92
all 7755
imp 7756 92
imp 7757 92
imp 358 7758
imp 7759 92
imp 7760 122
imp 7753 7761
all 7762
all 7763
all 7764
spec 372 258 2244
spec 7765 145 7766
spec 7746 1 7767
spec 7715 8 7768
spec 7700 1 7769
mp 3462 7770 2244
mp 7686 7771 2244
subst 717 1 0 7674 7772
intro 7773
intro 7774
intro 7775
gen 7776
gen 7777
mp 7603 7604 7778
= 10 3258
imp 7780 92
all 7781
imp 7782 92
+ 3263 8
= 1334 7784
imp 7785 92
all 7786
imp 7787 92
imp 7788 92
imp 7783 7789
imp 7790 92
imp 7791 92
all 7792
imp 1730 92
all 7794
imp 7795 92
= 2269 318
imp 7797 92
all 7798
imp 7799 92
imp 7800 92
imp 316 7801
imp 7802 92
imp 7803 92
all 7804
imp 7805 92
all 7806
spec 401 832 2244
spec 7807 258 7808
spec 7796 20 7809
* 259 832
s 7811
= 10 7812
imp 7813 92
all 7814
imp 7815 92
* 0 7812
+ 7817 8
= 1594 7818
imp 7819 92
all 7820
imp 7821 92
imp 7822 92
imp 7816 7823
imp 7824 92
imp 7825 92
all 7826
imp 1698 92
all 7828
imp 7829 92
= 1355 318
imp 7831 92
all 7832
imp 7833 92
imp 7834 92
imp 316 7835
imp 7836 92
imp 7837 92
all 7838
imp 7839 92
all 7840
spec 401 258 2244
spec 7841 145 7842
spec 7830 130 7843
= 7103 2842
imp 7845 92
all 7846
imp 7847 92
imp 7848 92
imp 7848 7112
imp 7850 92
imp 7851 92
+ 0 256
= 20 7853
imp 7851 7854
imp 7852 717
imp 7856 92
imp 7855 7857
* 1775 832
s 7859
= 696 7860
imp 7861 92
all 7862
imp 7863 92
* 0 7860
+ 7865 130
= 1594 7866
imp 7867 92
all 7868
imp 7869 92
imp 7870 92
imp 7864 7871
imp 7872 92
= 2085 2511
imp 7874 92
all 7875
imp 7876 92
= 2646 2842
imp 7878 92
all 7879
imp 7880 92
* 2131 1594
s 7882
= 187 7883
imp 7884 92
all 7885
imp 7886 92
* 0 7883
+ 7888 20
= 1334 7889
imp 7890 92
all 7891
imp 7892 92
imp 7893 92
imp 7887 7894
imp 7895 92
* 6998 1594
s 7897
= 10 7898
imp 7899 92
all 7900
imp 7901 92
* 0 7898
+ 7903 8
= 1334 7904
imp 7905 92
all 7906
imp 7907 92
imp 7908 92
imp 7902 7909
imp 7910 92
* 2131 0
= 7912 3236
imp 7913 92
all 7914
imp 7915 92
= 2131 1235
imp 7917 92
all 7918
imp 7919 92
imp 7920 92
imp 7916 7921
imp 7922 92
+ 8 259
= 0 7924
imp 7923 7925
imp 7923 92
imp 7927 922
imp 7928 92
imp 7926 7929
imp 7930 92
imp 7911 7931
imp 7896 7932
imp 7881 7933
= 2683 3236
imp 7935 92
all 7936
imp 7937 92
* 2352 1334
s 7939
= 187 7940
imp 7941 92
all 7942
imp 7943 92
* 0 7940
+ 7945 20
= 1355 7946
imp 7947 92
all 7948
imp 7949 92
imp 7950 92
imp 7944 7951
imp 7952 92
* 7123 1334
s 7954
= 10 7955
imp 7956 92
all 7957
imp 7958 92
* 0 7955
+ 7960 8
= 1355 7961
imp 7962 92
all 7963
imp 7964 92
imp 7965 92
imp 7959 7966
imp 7967 92
* 2352 0
= 7969 4112
imp 7970 92
all 7971
imp 7972 92
= 2352 1235
imp 7974 92
all 7975
imp 7976 92
imp 7977 92
imp 7973 7978
imp 7979 92
+ 8 2131
= 0 7981
imp 7980 7982
imp 7980 92
imp 7984 922
imp 7985 92
imp 7983 7986
imp 7987 92
imp 7968 7988
imp 7953 7989
imp 7938 7990
all 7991
= 696 4112
imp 7993 92
all 7994
imp 7995 92
* 1339 1355
s 7997
= 10 7998
imp 7999 92
all 8000
imp 8001 92
* 0 7998
+ 8003 8
= 2269 8004
imp 8005 92
all 8006
imp 8007 92
imp 8008 92
imp 8002 8009
imp 8010 92
= 284 4125
imp 8012 92
all 8013
imp 8014 92
imp 8015 1365
imp 8016 92
imp 8017 1369
imp 8017 92
imp 8019 922
imp 8020 92
imp 8018 8021
imp 8022 92
imp 8011 8023
imp 3685 8024
imp 7996 8025
all 8026
all 8027
spec 8028 145 2244
spec 7992 0 8029
spec 7934 20 8030
mp 7877 8031 2244
mp 7825 8032 2244
mp 7873 8033 2244
mp 7856 2244 2244
intro 8035
intro 8036
mp 7858 8034 8037
intro 8038
dne 8039
mp 7848 2244 2244
intro 8041
intro 8042
mp 7850 2244 8043
intro 8044
dne 8045
mp 7848 2244 8046
intro 8047
mp 7852 8040 8048
refl 20
law 8050
subst 447 20 0 8049 8051
* 259 1334
s 8053
= 187 8054
imp 8055 92
all 8056
imp 8057 92
* 0 8054
+ 8059 20
= 1355 8060
imp 8061 92
all 8062
imp 8063 92
imp 8064 92
imp 8058 8065
imp 8066 92
= 5354 2511
imp 8068 92
all 8069
imp 8070 92
+ 832 0
= 8072 2842
imp 8073 92
all 8074
imp 8075 92
= 696 3991
imp 8077 92
all 8078
imp 8079 92
+ 3996 130
= 2269 8081
imp 8082 92
all 8083
imp 8084 92
imp 8085 92
imp 8080 8086
imp 8087 92
= 10 7883
imp 8089 92
all 8090
imp 8091 92
+ 7888 8
= 1334 8093
imp 8094 92
all 8095
imp 8096 92
imp 8097 92
imp 8092 8098
imp 8099 92
imp 8100 717
imp 8088 8101
imp 8076 8102
= 7455 3236
imp 8104 92
all 8105
imp 8106 92
* 2352 2269
s 8108
= 187 8109
imp 8110 92
all 8111
imp 8112 92
* 0 8109
+ 8114 20
= 2307 8115
imp 8116 92
all 8117
imp 8118 92
imp 8119 92
imp 8113 8120
imp 8121 92
= 10 7940
imp 8123 92
all 8124
imp 8125 92
+ 7945 8
= 1355 8127
imp 8128 92
all 8129
imp 8130 92
imp 8131 92
imp 8126 8132
imp 8133 92
imp 8134 122
imp 8122 8135
imp 8107 8136
all 8137
spec 8138 8 2244
spec 8103 0 8139
= 5354 259
imp 8141 92
all 8142
imp 8143 92
= 8072 2131
imp 8145 92
all 8146
imp 8147 92
= 2646 8
imp 8149 92
all 8150
imp 8151 92
= 8072 8
imp 8153 92
all 8154
imp 8155 92
imp 8152 8156
imp 8148 8157
= 7455 20
imp 8159 92
all 8160
imp 8161 92
= 7455 8
imp 8163 92
all 8164
imp 8165 92
imp 126 8166
imp 8162 8167
all 8168
spec 143 145 2244
spec 8169 256 8170
spec 8158 2307 8171
spec 120 145 2244
mp 8144 8172 8173
mp 7877 8174 2244
mp 8071 8140 8175
mp 8067 8176 2244
mp 7825 8177 2244
subst 717 0 20 8052 8178
= 130 7115
imp 7848 8180
imp 7849 716
imp 8182 92
imp 8181 8183
* 1775 1334
s 8185
= 257 8186
imp 8187 92
all 8188
imp 8189 92
* 0 8186
+ 8191 145
= 1355 8192
imp 8193 92
all 8194
imp 8195 92
imp 8196 92
imp 8190 8197
imp 8198 92
* 6998 1355
s 8200
= 10 8201
imp 8202 92
all 8203
imp 8204 92
* 0 8201
+ 8206 8
= 2269 8207
imp 8208 92
all 8209
imp 8210 92
imp 8211 92
imp 8205 8212
imp 8213 92
+ 20 259
= 0 8215
imp 7916 8216
imp 7916 92
imp 8218 472
imp 8219 92
imp 8217 8220
imp 8221 92
imp 8214 8222
imp 8088 8223
imp 7881 8224
* 7123 2269
s 8226
= 10 8227
imp 8228 92
all 8229
imp 8230 92
* 0 8227
+ 8232 8
= 2307 8233
imp 8234 92
all 8235
imp 8236 92
imp 8237 92
imp 8231 8238
imp 8239 92
imp 7973 7982
imp 7973 92
imp 8242 922
imp 8243 92
imp 8241 8244
imp 8245 92
imp 8240 8246
imp 8122 8247
imp 7938 8248
all 8249
* 1339 2307
s 8251
= 10 8252
imp 8253 92
all 8254
imp 8255 92
* 0 8252
+ 8257 8
= 2511 8258
imp 8259 92
all 8260
imp 8261 92
imp 8262 92
imp 8256 8263
imp 8264 92
imp 8015 1369
imp 8015 92
imp 8267 922
imp 8268 92
imp 8266 8269
imp 8270 92
imp 8265 8271
imp 3841 8272
imp 7996 8273
all 8274
all 8275
spec 8276 145 2244
spec 8250 8 8277
spec 8225 130 8278
mp 7877 8279 2244
mp 8067 8280 2244
mp 8199 8281 2244
mp 8182 2244 2244
intro 8283
intro 8284
mp 8184 8282 8285
intro 8286
dne 8287
mp 7849 8288 2244
subst 2347 8 20 8179 8289
mp 7427 2244 8290
intro 8291
= 8215 0
mp 7855 2244 2244
intro 8294
intro 8295
mp 7858 8034 8296
intro 8297
dne 8298
= 2842 1235
imp 8300 92
all 8301
imp 8302 92
= 7912 8
imp 8304 92
all 8305
imp 8306 92
imp 8307 7920
imp 1239 8308
spec 1993 256 2244
spec 8309 2511 8310
mp 8303 8311 2244
mp 7848 8312 2244
mp 7111 8041 8313
intro 8314
mp 7851 8299 8315
subst 447 20 7853 8316 8051
+ 0 259
= 8215 8318
refl 7115
law 8320
subst 8319 8 0 8178 8321
subst 8293 7853 20 8317 8322
mp 8181 2244 2244
intro 8324
intro 8325
mp 8184 8282 8326
intro 8327
dne 8328
mp 7848 8329 2244
subst 2347 7115 20 8323 8330
mp 7427 2244 8331
intro 8332
mp 7849 8292 8333
intro 8334
dne 8335
mp 7427 2244 8336
intro 8337
gen 8338
mp 7827 7844 8339
intro 8340
dne 8341
mp 40 2244 8342
intro 8343
gen 8344
mp 7793 7810 8345
intro 8346
dne 8347
intro 8348
intro 8349
intro 8350
gen 8351
gen 8352
intro 8353
gen 8354
mp 7580 7779 8355
spec 7558 832 8356
spec 7535 258 8357
spec 7497 145 8358
spec 110 832 2244
mp 7459 8359 8360
mp 7454 8361 2244
mp 2621 8362 2244
intro 8363
mp 7090 2244 2244
intro 8365
intro 8366
mp 7428 2244 8367
intro 8368
dne 8369
mp 7090 8364 8370
intro 8371
mp 2621 2244 2244
intro 8373
intro 8374
mp 7428 2244 8375
intro 8376
dne 8377
mp 2621 8372 8378
intro 8379
mp 7429 2244 2244
intro 8381
intro 8382
mp 7431 2244 8383
intro 8384
dne 8385
mp 7429 8380 8386
intro 8387
mp 7431 2244 6746
intro 8389
dne 8390
mp 1318 8388 8391
intro 8392
mp 7432 8393 2244
mp 7439 2244 8394
intro 8395
gen 8396
mp 7434 2244 8397
intro 8398
dne 8399
mp 7438 2244 8400
intro 8401
gen 8402
mp 7437 2244 8403
intro 8404
dne 8405
intro 8406
mp 2010 2244 2244
intro 8408
intro 8409
mp 2012 2244 8410
intro 8411
dne 8412
mp 2010 8407 8413
intro 8414
mp 1333 2244 2244
intro 8416
intro 8417
mp 2012 2244 8418
intro 8419
dne 8420
mp 1333 8415 8421
intro 8422
mp 2013 2244 2244
intro 8424
intro 8425
mp 2015 2244 8426
intro 8427
dne 8428
mp 2013 8423 8429
intro 8430
mp 2015 2244 6746
intro 8432
dne 8433
mp 1318 8431 8434
intro 8435
mp 2016 8436 2244
mp 7427 2244 8437
intro 8438
gen 8439
mp 2018 2244 8440
intro 8441
dne 8442
mp 40 2244 8443
intro 8444
gen 8445
mp 2021 2244 8446
intro 8447
dne 8448
intro 8449
intro 8450
intro 8451
gen 8452
gen 8453
gen 8454
gen 8455
mp 2028 7426 8456
intro 8457
= 20 949
imp 8459 92
all 8460
imp 8461 92
imp 8462 92
imp 8463 1990
imp 1990 8463
imp 8465 92
imp 8464 8466
spec 1244 8 2244
mp 8464 2244 2244
intro 8469
intro 8470
mp 8467 8468 8471
intro 8472
dne 8473
spec 1985 0 2244
mp 1239 8475 2244
= 932 20
imp 8477 92
all 8478
imp 8479 92
= 932 130
imp 8481 92
all 8482
imp 8483 92
imp 539 957
imp 8484 8485
imp 562 957
imp 8480 8487
all 8488
spec 807 920 2244
spec 8489 8 8490
spec 8486 0 8491
imp 8462 8480
imp 8480 8462
imp 8494 92
imp 8493 8495
spec 962 8 2244
mp 8493 2244 2244
intro 8498
intro 8499
mp 8496 8497 8500
intro 8501
dne 8502
mp 8462 8503 2244
mp 8480 8492 8504
mp 562 8505 2244
mp 957 8476 8506
intro 8507
mp 8463 8474 8508
intro 8509
intro 8510
gen 8511
gen 8512
mp 1994 8458 8513
intro 8514
spec 1244 0 2244
mp 1241 2244 2244
intro 8517
intro 8518
mp 1243 8516 8519
intro 8520
dne 8521
mp 1239 8522 2244
spec 962 0 2244
mp 959 2244 2244
intro 8525
intro 8526
mp 961 8524 8527
intro 8528
dne 8529
mp 957 8530 2244
mp 953 8523 8531
intro 8532
intro 8533
gen 8534
mp 1986 8515 8535
intro 8536
= 257 1929
imp 8538 92
all 8539
imp 8540 92
+ 1934 145
= 20 8542
imp 8543 92
all 8544
imp 8545 92
imp 8546 92
imp 8541 8547
imp 8548 92
imp 1947 1888
all 8550
all 8551
all 8552
imp 8553 92
imp 8549 8554
imp 8555 92
imp 8556 92
imp 1318 8557
imp 8558 92
imp 8559 92
all 8560
imp 8561 92
imp 8562 92
all 8563
imp 8564 92
= 257 2089
imp 8566 92
all 8567
imp 8568 92
+ 2094 145
= 20 8570
imp 8571 92
all 8572
imp 8573 92
imp 8574 92
imp 8569 8575
imp 8576 92
imp 8577 2183
imp 8578 92
imp 8579 92
imp 1318 8580
imp 8581 92
imp 8582 92
all 8583
imp 8584 92
imp 8585 92
all 8586
imp 8587 92
imp 2106 1419
all 8589
all 8590
all 8591
imp 8592 92
imp 2178 8593
imp 8594 92
imp 8595 92
imp 1318 8596
imp 8597 92
imp 8598 92
all 8599
imp 8600 92
imp 8601 92
all 8602
imp 8603 92
imp 8604 122
imp 8588 8605
= 257 2255
imp 8607 92
all 8608
imp 8609 92
+ 2260 145
= 20 8611
imp 8612 92
all 8613
imp 8614 92
imp 8615 92
imp 8610 8616
imp 8617 92
imp 8618 2293
imp 8619 92
imp 8620 92
imp 1318 8621
imp 8622 92
imp 8623 92
all 8624
imp 8625 92
imp 8626 92
all 8627
imp 8628 92
imp 2274 2385
all 8630
all 8631
all 8632
imp 8633 92
imp 2268 8634
imp 8635 92
imp 8636 92
imp 1318 8637
imp 8638 92
imp 8639 92
all 8640
imp 8641 92
imp 8642 92
all 8643
imp 8644 92
imp 8645 122
imp 8629 8646
all 8647
imp 1338 2322
all 8649
all 8650
all 8651
imp 8652 92
imp 1333 8653
imp 8654 92
imp 8655 92
imp 1318 8656
imp 8657 92
imp 8658 92
all 8659
imp 8660 92
imp 8661 92
all 8662
imp 8663 92
imp 1338 2437
all 8665
all 8666
all 8667
imp 8668 92
imp 1405 8669
imp 8670 92
imp 8671 92
imp 1318 8672
imp 8673 92
imp 8674 92
all 8675
imp 8676 92
imp 8677 92
all 8678
imp 8679 92
imp 8680 122
imp 8664 8681
all 8682
all 8683
spec 1440 20 2244
spec 8684 1291 8685
spec 8648 0 8686
spec 8606 8 8687
mp 1977 8688 2244
* 279 8
s 8690
= 2085 8691
imp 8692 92
all 8693
imp 8694 92
* 0 8691
+ 8696 258
= 20 8697
imp 8698 92
all 8699
imp 8700 92
imp 8701 92
imp 8695 8702
imp 8703 92
= 696 832
imp 8705 92
all 8706
imp 8707 92
imp 8708 1419
all 8709
all 8710
all 8711
imp 8712 92
imp 8704 8713
imp 8714 92
imp 8715 92
imp 1318 8716
imp 8717 92
imp 8718 92
all 8719
imp 8720 92
imp 8721 92
all 8722
imp 8723 92
+ 20 20
= 0 2342
= 2342 0
* 3563 20
= 5703 0
* 54 20
+ 8730 8730
= 5706 0
+ 20 8730
= 5709 131
spec 59 20 2244
refl 8733
law 8736
subst 8734 8730 20 8735 8737
+ 0 5519
= 5706 8739
refl 8731
law 8741
subst 8740 8730 20 8735 8742
subst 8732 8733 8725 8738 8743
spec 4538 20 4544
subst 8729 8731 8725 8744 8745
* 0 130
= 2342 8747
refl 1291
law 8749
subst 8748 920 3563 3584 8750
subst 8727 8728 8725 8746 8751
subst 8726 1291 8725 8752 8750
+ 832 130
s 8754
* 8755 8
s 8756
= 2085 8757
imp 8758 92
all 8759
imp 8760 92
* 0 8757
+ 8762 258
= 20 8763
imp 8764 92
all 8765
imp 8766 92
imp 8767 92
imp 8761 8768
imp 8769 92
+ 1355 832
= 696 8771
imp 8772 92
all 8773
imp 8774 92
imp 8775 1419
all 8776
all 8777
all 8778
imp 8779 92
imp 8770 8780
imp 8781 92
imp 8782 92
imp 1318 8783
imp 8784 92
imp 8785 92
all 8786
imp 8787 92
imp 8788 92
all 8789
imp 8790 92
+ 1594 130
s 8792
* 8793 8
s 8794
= 257 8795
imp 8796 92
all 8797
imp 8798 92
* 0 8795
+ 8800 145
= 20 8801
imp 8802 92
all 8803
imp 8804 92
imp 8805 92
imp 8799 8806
imp 8807 92
+ 2269 832
= 696 8809
imp 8810 92
all 8811
imp 8812 92
imp 8813 2385
all 8814
all 8815
all 8816
imp 8817 92
imp 8808 8818
imp 8819 92
imp 8820 92
imp 1318 8821
imp 8822 92
imp 8823 92
all 8824
imp 8825 92
imp 8826 92
all 8827
imp 8828 92
all 8829
imp 2232 8830
imp 2204 8831
spec 1908 20 2244
spec 8832 8 8833
mp 818 8834 2244
mp 1925 8835 2244
spec 8791 20 8836
subst 8724 8725 1291 8753 8837
mp 8565 8689 8838
intro 8839
intro 8840
intro 8841
gen 8842
gen 8843
gen 8844
mp 1983 8537 8845
intro 8846
+ 258 279
s 8848
* 8849 8
s 8850
= 257 8851
imp 8852 92
all 8853
imp 8854 92
* 0 8851
+ 8856 145
= 20 8857
imp 8858 92
all 8859
imp 8860 92
imp 8861 92
imp 8855 8862
imp 8863 92
+ 1334 2131
= 696 8865
imp 8866 92
all 8867
imp 8868 92
imp 8869 1888
all 8870
all 8871
all 8872
imp 8873 92
imp 8864 8874
imp 8875 92
imp 8876 92
imp 1318 8877
imp 8878 92
imp 8879 92
all 8880
imp 8881 92
imp 8882 92
all 8883
imp 8884 92
imp 1904 8885
all 8886
* 6655 8
s 8888
= 696 8889
imp 8890 92
all 8891
imp 8892 92
* 0 8889
+ 8894 130
= 20 8895
imp 8896 92
all 8897
imp 8898 92
imp 8899 92
imp 8893 8900
imp 8901 92
+ 1594 1
= 696 8903
imp 8904 92
all 8905
imp 8906 92
imp 8907 1836
all 8908
all 8909
all 8910
imp 8911 92
imp 8902 8912
imp 8913 92
imp 8914 92
imp 1318 8915
imp 8916 92
imp 8917 92
all 8918
imp 8919 92
imp 8920 92
all 8921
imp 8922 92
ind 1904
= 257 8691
imp 8925 92
all 8926
imp 8927 92
+ 8696 145
= 20 8929
imp 8930 92
all 8931
imp 8932 92
imp 8933 92
imp 8928 8934
imp 8935 92
imp 8708 1888
all 8937
all 8938
all 8939
imp 8940 92
imp 8936 8941
imp 8942 92
imp 8943 92
imp 1318 8944
imp 8945 92
imp 8946 92
all 8947
imp 8948 92
imp 8949 92
all 8950
imp 8951 92
+ 8 1
+ 20 1
= 0 8954
spec 3 8 2244
refl 8953
law 8957
subst 8955 8953 8 8956 8958
subst 8952 8 8953 8959 2244
mp 8923 8924 8960
s 28
+ 20 211
s 153
= 8964 0
+ 54 45
+ 130 9
= 0 8967
= 8967 0
+ 20 374
+ 130 4480
= 8971 0
+ 54 28
+ 54 153
= 8974 374
= 131 5684
spec 18 20 2244
spec 8976 0 8977
refl 8973
law 8979
subst 8975 28 45 8978 8980
spec 6343 0 6346
subst 8972 8973 8966 8981 8982
= 8967 131
= 9 0
spec 18 0 2244
spec 17 54 8986
+ 8 54
= 0 8988
= 8988 0
s 2
s 8953
= 8992 211
add0 0
law 8994
refl 8991
law 8996
subst 8993 2 0 8995 8997
addS 0 1
law 8999
subst 8990 8991 211 8998 9000
refl 6263
law 9002
subst 8989 6263 211 9001 9003
subst 8985 6263 374 8987 9004
refl 8963
law 9006
subst 8984 211 374 9005 9007
subst 8969 8970 8966 8983 9008
subst 8968 8963 8966 9009 9007
+ 45 54
+ 1023 54
= 9012 0
+ 54 20
+ 0 9014
spec 5605 20 5607
+ 20 54
+ 0 9017
+ 8 6519
= 9019 11
spec 8976 54 8977
refl 9018
law 9022
subst 9020 9017 9014 9021 9023
+ 1023 0
+ 8 131
= 9025 9026
spec 25 20 5668
spec 9027 54 9028
subst 9013 9018 9015 9024 9029
subst 9013 9015 8966 9016 9030
s 45
= 0 9012
+ 45 1
s 9034
+ 1023 1
s 9036
= 9037 211
add0 45
law 9039
refl 9035
law 9041
subst 9038 9034 45 9040 9042
addS 45 1
law 9044
subst 9013 9035 9032 9043 9045
refl 9011
law 9047
subst 9033 9011 9032 9046 9048
= 8964 211
refl 8962
law 9051
subst 9050 28 45 8978 9052
subst 8965 9032 9011 9049 9053
subst 8965 9011 8966 9031 9054
subst 8965 8966 8963 9010 9055
* 8964 0
= 9057 130
imp 9058 92
all 9059
imp 9060 92
= 8964 1235
imp 9062 92
all 9063
imp 9064 92
imp 9065 92
imp 9061 9066
imp 9067 92
+ 8 8962
= 8 9069
imp 9068 9070
imp 9068 92
= 8 8
imp 9072 9073
imp 9074 92
imp 9071 9075
imp 9076 92
+ 832 145
s 9078
* 9079 8
s 9080
= 2085 9081
imp 9082 92
all 9083
imp 9084 92
* 0 9081
+ 9086 258
= 20 9087
imp 9088 92
all 9089
imp 9090 92
imp 9091 92
imp 9085 9092
imp 9093 92
+ 1355 1594
= 696 9095
imp 9096 92
all 9097
imp 9098 92
imp 9099 1419
all 9100
all 9101
all 9102
imp 9103 92
imp 9094 9104
imp 9105 92
imp 9106 92
imp 1318 9107
imp 9108 92
imp 9109 92
all 9110
imp 9111 92
imp 9112 92
all 9113
imp 9114 92
s 151
* 9116 0
= 9117 145
imp 9118 92
all 9119
imp 9120 92
= 9116 1235
imp 9122 92
all 9123
imp 9124 92
imp 9125 92
imp 9121 9126
imp 9127 92
+ 20 8964
= 0 9129
imp 9128 9130
imp 9128 92
imp 9132 472
imp 9133 92
imp 9131 9134
imp 9135 92
s 9079
* 9137 8
s 9138
= 696 9139
imp 9140 92
all 9141
imp 9142 92
* 0 9139
+ 9144 130
= 20 9145
imp 9146 92
all 9147
imp 9148 92
imp 9149 92
imp 9143 9150
imp 9151 92
s 9095
= 696 9153
imp 9154 92
all 9155
imp 9156 92
imp 9157 1419
all 9158
all 9159
all 9160
imp 9161 92
imp 9152 9162
imp 9163 92
imp 9164 92
imp 1318 9165
imp 9166 92
imp 9167 92
all 9168
imp 9169 92
imp 9170 92
all 9171
imp 9172 92
imp 9136 9173
imp 9115 9174
+ 1594 258
s 9176
* 9177 8
s 9178
= 257 9179
imp 9180 92
all 9181
imp 9182 92
* 0 9179
+ 9184 145
= 20 9185
imp 9186 92
all 9187
imp 9188 92
imp 9189 92
imp 9183 9190
imp 9191 92
+ 2269 1334
= 696 9193
imp 9194 92
all 9195
imp 9196 92
imp 9197 2385
all 9198
all 9199
all 9200
imp 9201 92
imp 9192 9202
imp 9203 92
imp 9204 92
imp 1318 9205
imp 9206 92
imp 9207 92
all 9208
imp 9209 92
imp 9210 92
all 9211
imp 9212 92
* 1854 0
= 9214 258
imp 9215 92
all 9216
imp 9217 92
= 1854 1235
imp 9219 92
all 9220
imp 9221 92
imp 9222 92
imp 9218 9223
imp 9224 92
+ 8 9116
= 0 9226
imp 9225 9227
imp 9225 92
imp 9229 922
imp 9230 92
imp 9228 9231
imp 9232 92
s 9177
* 9234 8
s 9235
= 696 9236
imp 9237 92
all 9238
imp 9239 92
* 0 9236
+ 9241 130
= 20 9242
imp 9243 92
all 9244
imp 9245 92
imp 9246 92
imp 9240 9247
imp 9248 92
s 9193
= 696 9250
imp 9251 92
all 9252
imp 9253 92
imp 9254 2385
all 9255
all 9256
all 9257
imp 9258 92
imp 9249 9259
imp 9260 92
imp 9261 92
imp 1318 9262
imp 9263 92
imp 9264 92
all 9265
imp 9266 92
imp 9267 92
all 9268
imp 9269 92
imp 9233 9270
imp 9213 9271
all 9272
imp 1333 8669
imp 9274 92
imp 9275 92
imp 1318 9276
imp 9277 92
imp 9278 92
all 9279
imp 9280 92
imp 9281 92
all 9282
imp 9283 92
imp 1795 2437
all 9285
all 9286
all 9287
imp 9288 92
imp 1790 9289
imp 9290 92
imp 9291 92
imp 1318 9292
imp 9293 92
imp 9294 92
all 9295
imp 9296 92
imp 9297 92
all 9298
imp 9299 92
imp 2044 9300
imp 9284 9301
all 9302
all 9303
spec 1816 20 2244
spec 9304 28 9305
spec 9273 8 9306
spec 9175 8 9307
mp 1904 9308 2244
+ 8964 0
= 9310 153
imp 9311 92
all 9312
imp 9313 92
spec 199 28 2244
= 131 153
imp 9316 92
all 9317
imp 9318 92
= 9310 130
imp 9320 92
all 9321
imp 9322 92
+ 9116 0
= 9324 145
imp 9325 92
all 9326
imp 9327 92
= 9324 8
imp 9329 92
all 9330
imp 9331 92
imp 1636 9332
imp 9328 9333
+ 1854 0
= 9335 20
imp 9336 92
all 9337
imp 9338 92
= 9335 8
imp 9340 92
all 9341
imp 9342 92
imp 126 9343
imp 9339 9344
all 9345
spec 143 8962 2244
spec 9346 20 9347
spec 9334 28 9348
= 9117 8
imp 9350 92
all 9351
imp 9352 92
imp 210 9332
imp 9353 9354
spec 973 8962 2244
spec 9355 20 9356
mp 9061 2244 2244
intro 9358
intro 9359
mp 9067 2244 9360
intro 9361
dne 9362
mp 9061 9357 9363
mp 818 9364 2244
mp 9323 9349 9365
= 28 28
spec 9317 0 2244
refl 28
law 9369
mp 9367 9368 9370
intro 9371
mp 9319 9366 9372
mp 9314 9315 9373
intro 9374
mp 9068 9375 2244
intro 9376
dne 9377
intro 9378
mp 9071 2244 9379
intro 3729
mp 9074 9380 9381
intro 9382
mp 9077 9309 9383
subst 8724 8962 8963 9056 9384
intro 9385
gen 9386
mp 8887 8961 9387
intro 9388
intro 9389
gen 9390
gen 9391
mp 1909 8847 9392
intro 9393
= 257 7000
imp 9395 92
all 9396
imp 9397 92
+ 7005 145
= 20 9399
imp 9400 92
all 9401
imp 9402 92
imp 9403 92
imp 9398 9404
imp 9405 92
imp 9406 7022
imp 9407 92
imp 9408 92
imp 1318 9409
imp 9410 92
imp 9411 92
all 9412
imp 9413 92
imp 9414 92
all 9415
imp 9416 92
= 2085 7125
imp 9418 92
all 9419
imp 9420 92
+ 7130 258
= 20 9422
imp 9423 92
all 9424
imp 9425 92
imp 9426 92
imp 9421 9427
imp 9428 92
imp 9429 7147
imp 9430 92
imp 9431 92
imp 1318 9432
imp 9433 92
imp 9434 92
all 9435
imp 9436 92
imp 9437 92
all 9438
imp 9439 92
= 187 2495
imp 9441 92
all 9442
imp 9443 92
= 10 1492
imp 9445 92
all 9446
imp 9447 92
* 0 1492
+ 9449 8
= 832 9450
imp 9451 92
all 9452
imp 9453 92
imp 9454 92
imp 9448 9455
imp 9456 92
imp 9457 325
imp 9444 9458
all 9459
all 9460
imp 9461 92
imp 9429 9462
imp 9463 92
imp 9464 92
all 9465
imp 9466 92
imp 9467 92
all 9468
s 1791
* 9470 8
s 9471
= 696 9472
imp 9473 92
all 9474
imp 9475 92
* 0 9472
+ 9477 130
= 20 9478
imp 9479 92
all 9480
imp 9481 92
imp 9482 92
imp 9476 9483
imp 9484 92
= 187 2876
imp 9486 92
all 9487
imp 9488 92
imp 1603 325
imp 9489 9490
all 9491
all 9492
imp 9493 92
imp 9485 9494
imp 9495 92
imp 9496 92
all 9497
imp 9498 92
imp 9499 92
all 9500
imp 9501 92
= 1355 1691
imp 9503 92
all 9504
imp 9505 92
imp 9506 92
imp 1689 9507
imp 9508 92
imp 9509 325
imp 1683 9510
all 9511
all 9512
imp 9513 92
imp 1679 9514
imp 9515 92
imp 9516 92
all 9517
imp 9518 92
imp 9519 92
all 9520
imp 9521 92
all 9522
all 9523
spec 1714 8 2244
spec 9524 0 9525
spec 1712 256 9526
spec 9502 20 9527
= 2646 9472
imp 9529 92
all 9530
imp 9531 92
+ 9477 832
= 20 9533
imp 9534 92
all 9535
imp 9536 92
imp 9537 92
imp 9532 9538
imp 9539 92
= 696 3082
imp 9541 92
all 9542
imp 9543 92
imp 9544 2529
all 9545
all 9546
all 9547
imp 9548 92
imp 9540 9549
imp 9550 92
imp 9551 92
imp 1318 9552
imp 9553 92
imp 9554 92
all 9555
imp 9556 92
imp 9557 92
all 9558
imp 9559 92
* 4867 8
s 9561
= 2683 9562
imp 9563 92
all 9564
imp 9565 92
* 0 9562
+ 9567 1594
= 20 9568
imp 9569 92
all 9570
imp 9571 92
imp 9572 92
imp 9566 9573
imp 9574 92
= 696 3141
imp 9576 92
all 9577
imp 9578 92
imp 2899 1365
imp 9580 92
imp 9581 1369
imp 9581 92
imp 9583 922
imp 9584 92
imp 9582 9585
imp 9586 92
imp 1354 9587
imp 354 9588
imp 9579 9589
all 9590
all 9591
all 9592
imp 9593 92
imp 9575 9594
imp 9595 92
imp 9596 92
imp 1318 9597
imp 9598 92
imp 9599 92
all 9600
imp 9601 92
imp 9602 92
all 9603
imp 9604 92
= 130 1311
imp 9606 92
all 9607
imp 9608 92
imp 9609 92
imp 1309 9610
imp 9611 92
= 130 9533
imp 9613 92
all 9614
imp 9615 92
imp 9616 92
imp 9532 9617
imp 9618 92
= 832 347
imp 9620 92
all 9621
imp 9622 92
imp 9623 92
imp 345 9624
imp 9625 92
= 832 1347
imp 9627 92
all 9628
imp 9629 92
imp 9630 92
imp 1345 9631
imp 9632 92
imp 9633 2527
imp 9626 9634
imp 9544 9635
all 9636
all 9637
all 9638
imp 9639 92
imp 9619 9640
imp 9641 92
imp 9642 92
imp 9612 9643
imp 9644 92
imp 9645 92
all 9646
imp 9647 92
spec 9603 8 2244
spec 9646 0 2244
= 374 2352
imp 9651 92
all 9652
imp 9653 92
= 374 1791
imp 9655 92
all 9656
imp 9657 92
s 8730
= 10 9659
imp 9660 92
all 9661
imp 9662 92
* 0 9659
+ 9664 8
= 130 9665
imp 9666 92
all 9667
imp 9668 92
imp 9669 92
imp 9663 9670
imp 9671 92
imp 3447 9672
imp 9658 9673
spec 9460 1 2244
spec 9674 1 9675
spec 378 832 2244
mp 9654 9676 9677
mp 7616 9678 2244
mp 1318 2244 9679
mp 9429 2244 2244
= 20 1355
imp 9682 92
= 10 7560
imp 9684 92
all 9685
imp 9686 92
+ 7565 8
= 1594 9688
imp 9689 92
all 9690
imp 9691 92
imp 9692 92
imp 9687 9693
imp 9694 92
= 257 2307
imp 9696 92
all 9697
imp 9698 92
= 696 3258
imp 9700 92
all 9701
imp 9702 92
+ 3263 130
= 1334 9704
imp 9705 92
all 9706
imp 9707 92
imp 9708 92
imp 9703 9709
imp 9710 92
= 10 3317
imp 9712 92
all 9713
imp 9714 92
+ 3322 8
= 1334 9716
imp 9717 92
all 9718
imp 9719 92
imp 9720 92
imp 9715 9721
imp 9722 92
= 267 2511
imp 9724 92
all 9725
imp 9726 92
imp 9727 7074
imp 9728 92
imp 9729 7078
imp 9729 92
imp 9731 472
imp 9732 92
imp 9730 9733
imp 9734 92
imp 9723 9735
imp 9711 9736
imp 9699 9737
= 10 8186
imp 9739 92
all 9740
imp 9741 92
+ 8191 8
= 1355 9743
imp 9744 92
all 9745
imp 9746 92
imp 9747 92
imp 9742 9748
imp 9749 92
imp 7851 7116
imp 7852 922
imp 9752 92
imp 9751 9753
imp 9754 92
imp 9750 9755
imp 8067 9756
imp 7877 9757
all 9758
= 284 3236
imp 9760 92
all 9761
imp 9762 92
imp 9763 1365
imp 9764 92
imp 9765 1369
imp 9765 92
imp 9767 922
imp 9768 92
imp 9766 9769
imp 9770 92
imp 8011 9771
imp 3685 9772
imp 2895 9773
all 9774
all 9775
spec 9776 20 2244
spec 9759 8 9777
spec 9738 0 9778
mp 2371 9779 2244
= 187 3141
imp 9781 92
all 9782
imp 9783 92
imp 9784 1731
all 9785
all 9786
= 187 3199
imp 9788 92
all 9789
imp 9790 92
imp 4070 1698
imp 9791 9792
all 9793
all 9794
= 257 3082
imp 9796 92
all 9797
imp 9798 92
* 256 258
s 9800
= 10 9801
imp 9802 92
all 9803
imp 9804 92
* 0 9801
+ 9806 8
= 832 9807
imp 9808 92
all 9809
imp 9810 92
imp 9811 92
imp 9805 9812
imp 9813 92
imp 9814 7791
imp 9799 9815
imp 9795 9816
s 3236
= 187 9818
imp 9819 92
all 9820
imp 9821 92
imp 4021 1730
imp 9822 9823
all 9824
all 9825
imp 1603 1730
imp 9784 9827
imp 9826 9828
all 9829
imp 3972 4070
imp 1080 9831
all 9832
all 9833
imp 1698 4070
imp 1036 9835
imp 9834 9836
all 9837
all 9838
* 186 2511
s 9840
= 10 9841
imp 9842 92
all 9843
imp 9844 92
* 0 9841
+ 9846 8
= 2842 9847
imp 9848 92
all 9849
imp 9850 92
imp 9851 92
imp 9845 9852
imp 9853 92
= 2307 1596
imp 9855 92
all 9856
imp 9857 92
imp 9858 92
imp 1593 9859
imp 9860 92
imp 9854 9861
imp 1080 9862
all 9863
all 9864
= 1355 1644
imp 9866 92
all 9867
imp 9868 92
imp 9869 92
imp 1642 9870
imp 9871 92
imp 9872 4021
imp 1036 9873
imp 9865 9874
all 9875
all 9876
all 9877
* 186 2842
s 9879
= 10 9880
imp 9881 92
all 9882
imp 9883 92
* 0 9880
+ 9885 8
= 3236 9886
imp 9887 92
all 9888
imp 9889 92
imp 9890 92
imp 9884 9891
imp 9892 92
imp 9893 1603
imp 1080 9894
all 9895
all 9896
imp 1741 3972
imp 1036 9898
imp 9897 9899
all 9900
all 9901
all 9902
all 9903
= 4112 1723
imp 9905 92
all 9906
imp 9907 92
imp 9908 92
imp 1721 9909
imp 9910 92
imp 9911 1603
imp 1080 9912
all 9913
all 9914
= 2842 1596
imp 9916 92
all 9917
imp 9918 92
imp 9919 92
imp 1593 9920
imp 9921 92
imp 1741 9922
imp 1036 9923
imp 9915 9924
all 9925
all 9926
all 9927
all 9928
all 9929
spec 1750 832 2244
spec 9930 258 9931
spec 9904 145 9932
spec 9878 130 9933
spec 9839 2495 9934
spec 9830 20 9935
spec 9817 8 9936
mp 9787 9937 2244
imp 6148 7387
imp 9699 9939
spec 7400 1355 7401
spec 9940 2495 9941
mp 2371 9942 2244
spec 120 1355 2244
mp 6134 9943 9944
mp 7142 9938 9945
mp 354 9946 2244
mp 7554 9780 9947
+ 1339 0
= 9949 2876
imp 9950 92
all 9951
imp 9952 92
+ 3315 0
= 9954 3082
imp 9955 92
all 9956
imp 9957 92
* 3315 258
s 9959
= 10 9960
imp 9961 92
all 9962
imp 9963 92
* 0 9960
+ 9965 8
= 832 9966
imp 9967 92
all 9968
imp 9969 92
imp 9970 92
imp 9964 9971
imp 9972 92
imp 9973 9723
imp 9958 9974
imp 9795 9975
spec 9830 186 9935
spec 9976 0 9977
mp 9787 9978 2244
= 9954 9
imp 9980 92
all 9981
imp 9982 92
imp 7387 9983
spec 193 186 2244
spec 9984 1355 9985
mp 2371 9986 2244
mp 9953 9979 9987
mp 1354 9988 2244
mp 9695 9948 9989
intro 9990
imp 3414 92
imp 9992 7387
imp 1636 9993
spec 228 20 2244
spec 9994 1355 9995
= 257 9
imp 9997 92
all 9998
imp 9999 92
imp 10000 1636
spec 496 20 2244
spec 10001 1355 10002
mp 7142 10003 2244
mp 7539 9996 10004
mp 9683 10005 2244
mp 2371 9991 10006
mp 2435 2244 10007
intro 10008
* 2876 145
s 10010
= 187 10011
imp 10012 92
all 10013
imp 10014 92
* 0 10011
+ 10016 20
= 258 10017
imp 10018 92
all 10019
imp 10020 92
imp 10021 92
imp 10015 10022
imp 10023 92
= 61 2511
imp 10025 92
all 10026
imp 10027 92
= 9 1235
imp 10029 92
all 10030
imp 10031 92
imp 10032 92
imp 10028 10033
imp 10034 92
= 8 8963
imp 10035 10036
imp 10035 92
imp 10038 755
imp 10039 92
imp 10037 10040
imp 10041 92
subst 447 20 1355 2244 8051
= 4985 2511
imp 10044 92
all 10045
imp 10046 92
= 3082 1235
imp 10048 92
all 10049
imp 10050 92
imp 10051 92
imp 10047 10052
imp 10053 92
+ 20 2876
= 0 10055
imp 10054 10056
imp 10054 92
imp 10058 472
imp 10059 92
imp 10057 10060
imp 10061 92
* 4917 145
s 10063
= 10 10064
imp 10065 92
all 10066
imp 10067 92
* 0 10064
+ 10069 8
= 258 10070
imp 10071 92
all 10072
imp 10073 92
imp 10074 92
imp 10068 10075
imp 10076 92
= 2760 10064
imp 10078 92
all 10079
imp 10080 92
+ 10069 1334
= 258 10082
imp 10083 92
all 10084
imp 10085 92
imp 10086 92
imp 10081 10087
imp 10088 92
* 4969 258
s 10090
= 3039 10091
imp 10092 92
all 10093
imp 10094 92
* 0 10091
+ 10096 1355
= 832 10097
imp 10098 92
all 10099
imp 10100 92
imp 10101 92
imp 10095 10102
imp 10103 92
= 10 10091
imp 10105 92
all 10106
imp 10107 92
+ 10096 8
= 832 10109
imp 10110 92
all 10111
imp 10112 92
imp 10113 92
imp 10108 10114
imp 10115 92
imp 10116 4167
imp 10104 10117
s 3141
* 10119 832
s 10120
= 187 10121
imp 10122 92
all 10123
imp 10124 92
* 0 10121
+ 10126 20
= 1594 10127
imp 10128 92
all 10129
imp 10130 92
imp 10131 92
imp 10125 10132
imp 10133 92
= 10 10121
imp 10135 92
all 10136
imp 10137 92
+ 10126 8
= 1594 10139
imp 10140 92
all 10141
imp 10142 92
imp 10143 92
imp 10138 10144
imp 10145 92
imp 10146 122
imp 10134 10147
all 10148
spec 3522 2495 3543
spec 10149 1594 10150
spec 10118 0 10151
mp 10089 10152 2244
s 9
* 10154 258
s 10155
= 187 10156
imp 10157 92
all 10158
imp 10159 92
* 0 10156
+ 10161 20
= 832 10162
imp 10163 92
all 10164
imp 10165 92
imp 10166 92
imp 10160 10167
imp 10168 92
subst 10169 20 1355 2244 2244
mp 10077 10153 10170
+ 0 2876
= 1334 10172
imp 10054 10173
imp 10058 4167
imp 10175 92
imp 10174 10176
imp 10177 92
= 3039 10011
imp 10179 92
all 10180
imp 10181 92
+ 10016 1355
= 258 10183
imp 10184 92
all 10185
imp 10186 92
imp 10187 92
imp 10182 10188
imp 10189 92
* 3082 258
s 10191
= 3065 10192
imp 10193 92
all 10194
imp 10195 92
* 0 10192
+ 10197 2269
= 832 10198
imp 10199 92
all 10200
imp 10201 92
imp 10202 92
imp 10196 10203
imp 10204 92
= 10 10192
imp 10206 92
all 10207
imp 10208 92
+ 10197 8
= 832 10210
imp 10211 92
all 10212
imp 10213 92
imp 10214 92
imp 10209 10215
imp 10216 92
= 1355 0
imp 10217 10218
imp 10205 10219
* 3141 832
s 10221
= 187 10222
imp 10223 92
all 10224
imp 10225 92
* 0 10222
+ 10227 20
= 1594 10228
imp 10229 92
all 10230
imp 10231 92
imp 10232 92
imp 10226 10233
imp 10234 92
= 10 10222
imp 10236 92
all 10237
imp 10238 92
+ 10227 8
= 1594 10240
imp 10241 92
all 10242
imp 10243 92
imp 10244 92
imp 10239 10245
imp 10246 92
imp 10247 122
imp 10235 10248
all 10249
spec 3522 1355 3543
spec 10250 1334 10251
spec 10220 8 10252
* 2876 832
s 10254
= 3039 10255
imp 10256 92
all 10257
imp 10258 92
* 0 10255
+ 10260 1355
= 1594 10261
imp 10262 92
all 10263
imp 10264 92
imp 10265 92
imp 10259 10266
imp 10267 92
= 3065 2876
imp 10269 92
all 10270
imp 10271 92
= 3124 3082
imp 10273 92
all 10274
imp 10275 92
* 3082 1594
s 10277
= 10 10278
imp 10279 92
all 10280
imp 10281 92
* 0 10278
+ 10283 8
= 1334 10284
imp 10285 92
all 10286
imp 10287 92
imp 10288 92
imp 10282 10289
imp 10290 92
imp 10291 10217
imp 10276 10292
spec 9786 1355 2244
spec 10293 1334 10294
spec 110 2495 2244
mp 10272 10295 10296
mp 10268 10297 2244
mp 10190 10253 10298
mp 10024 10299 2244
subst 10178 1334 8 10300 2244
subst 10062 1594 0 10171 10301
subst 10042 1355 20 10043 10302
intro 10303
= 696 3548
imp 10305 92
all 10306
imp 10307 92
+ 3553 130
= 832 10309
imp 10310 92
all 10311
imp 10312 92
imp 10313 92
imp 10308 10314
imp 10315 92
subst 10316 20 1355 2244 2244
mp 10024 10304 10317
mp 2435 2244 10318
intro 10319
mp 9683 10009 10320
intro 10321
dne 10322
intro 10323
intro 10324
intro 10325
gen 10326
gen 10327
gen 10328
mp 7146 9681 10329
intro 10330
mp 9431 9680 10331
intro 10332
mp 9434 9650 10333
intro 10334
mp 9648 9649 10335
intro 10336
intro 10337
mp 9461 2244 2244
intro 10339
intro 10340
mp 9463 2244 10341
intro 10342
dne 10343
mp 9461 10338 10344
intro 10345
intro 9681
intro 10347
mp 9463 2244 10348
intro 10349
dne 10350
mp 9429 10346 10351
intro 10352
mp 9464 10353 2244
mp 9605 2244 10354
intro 10355
gen 10356
mp 9466 2244 10357
intro 10358
dne 10359
mp 9560 2244 10360
intro 10361
gen 10362
mp 9469 9528 10363
intro 10364
dne 10365
intro 10366
mp 1423 2244 2244
intro 10368
intro 10369
mp 1752 2244 10370
intro 10371
dne 10372
mp 1423 10367 10373
intro 10374
mp 1752 2244 8418
intro 10376
dne 10377
mp 1333 10375 10378
intro 10379
mp 1753 2244 2244
intro 10381
intro 10382
mp 1755 2244 10383
intro 10384
dne 10385
mp 1753 10380 10386
intro 10387
mp 1755 2244 6746
intro 10389
dne 10390
mp 1318 10388 10391
intro 10392
mp 1756 10393 2244
mp 9440 2244 10394
intro 10395
gen 10396
mp 1758 2244 10397
intro 10398
dne 10399
mp 9417 2244 10400
intro 10401
gen 10402
mp 1761 2244 10403
intro 10404
dne 10405
intro 10406
intro 10407
gen 10408
gen 10409
gen 10410
gen 10411
mp 1817 9394 10412
intro 10413
imp 3518 92
all 10415
spec 7796 8 7809
* 256 1334
s 10418
= 10 10419
imp 10420 92
all 10421
imp 10422 92
* 0 10419
+ 10424 8
= 1355 10425
imp 10426 92
all 10427
imp 10428 92
imp 10429 92
imp 10423 10430
imp 10431 92
= 187 1495
imp 10433 92
all 10434
imp 10435 92
* 0 1495
+ 10437 20
= 832 10438
imp 10439 92
all 10440
imp 10441 92
imp 10442 92
imp 10436 10443
imp 10444 92
= 10 1495
imp 10446 92
all 10447
imp 10448 92
+ 10437 8
= 832 10450
imp 10451 92
all 10452
imp 10453 92
imp 10454 92
imp 10449 10455
imp 10456 92
* 256 832
s 10458
= 187 10459
imp 10460 92
all 10461
imp 10462 92
* 0 10459
+ 10464 20
= 1594 10465
imp 10466 92
all 10467
imp 10468 92
imp 10469 92
imp 10463 10470
imp 10471 92
= 10 10459
imp 10473 92
all 10474
imp 10475 92
+ 10464 8
= 1594 10477
imp 10478 92
all 10479
imp 10480 92
imp 10481 92
imp 10476 10482
imp 10483 92
imp 10484 122
imp 10472 10485
* 259 1594
s 10487
= 187 10488
imp 10489 92
all 10490
imp 10491 92
* 0 10488
+ 10493 20
= 1334 10494
imp 10495 92
all 10496
imp 10497 92
imp 10498 92
imp 10492 10499
imp 10500 92
= 10 10488
imp 10502 92
all 10503
imp 10504 92
+ 10493 8
= 1334 10506
imp 10507 92
all 10508
imp 10509 92
imp 10510 92
imp 10505 10511
imp 10512 92
imp 10513 122
imp 10501 10514
all 10515
spec 7746 20 7767
spec 10516 0 10517
spec 10486 8 10518
= 696 145
imp 10520 92
all 10521
imp 10522 92
= 257 258
imp 10524 92
all 10525
imp 10526 92
imp 10432 10484
imp 10527 10528
imp 1683 9792
all 10530
spec 10531 20 2244
spec 10529 0 10532
mp 10523 10533 2244
mp 3518 10534 2244
mp 10457 10519 10535
mp 10445 10536 2244
subst 10432 0 8 10537 2244
mp 3506 2244 10538
intro 10539
gen 10540
mp 10416 10417 10541
intro 10542
dne 10543
intro 10544
intro 10545
intro 10546
gen 10547
gen 10548
gen 10549
gen 10550
gen 10551
gen 10552
gen 10553
mp 1751 10414 10554
intro 10555
imp 1487 411
imp 425 10557
all 10558
+ 258 20
+ 10560 0
= 10561 8
imp 10562 92
all 10563
imp 10564 92
imp 10565 92
imp 10559 10566
imp 10567 92
imp 10568 92
imp 425 10569
imp 10570 92
imp 10571 92
all 10572
+ 8754 0
= 10574 8
imp 10575 92
all 10576
imp 10577 92
imp 10578 92
imp 1456 10579
imp 10580 92
imp 10581 92
imp 425 10582
imp 10583 92
imp 10584 92
all 10585
imp 10586 92
spec 1466 131 2244
spec 10587 8 10588
= 187 1594
imp 10590 92
all 10591
imp 10592 92
imp 1730 325
imp 10593 10594
all 10595
all 10596
imp 10597 92
imp 1333 10598
imp 10599 92
imp 10600 92
all 10601
imp 10602 92
imp 10603 92
all 10604
imp 10605 92
imp 1698 1651
imp 1683 10607
all 10608
all 10609
imp 10610 92
all 10611
= 5354 8
imp 10613 92
all 10614
imp 10615 92
= 11 258
imp 10617 92
all 10618
imp 10619 92
imp 10620 411
imp 425 10621
all 10622
imp 1730 1651
imp 10593 10624
all 10625
all 10626
imp 10627 92
all 10628
imp 10629 92
imp 8156 10630
imp 10623 10631
imp 425 10632
imp 4070 1651
imp 1080 10634
all 10635
all 10636
imp 10637 92
all 10638
imp 10639 92
imp 8166 10640
imp 1456 10641
imp 425 10642
all 10643
= 5383 8
imp 10645 92
all 10646
imp 10647 92
imp 9861 1651
imp 1080 10649
all 10650
all 10651
imp 10652 92
all 10653
imp 10654 92
imp 10648 10655
imp 1456 10656
imp 425 10657
all 10658
all 10659
spec 1664 145 2244
spec 10660 130 10661
spec 10644 20 10662
spec 10633 0 10663
mp 425 10664 2244
mp 10559 10665 2244
= 5354 10560
imp 10667 92
all 10668
imp 10669 92
= 8072 8754
imp 10671 92
all 10672
imp 10673 92
imp 10578 8156
imp 10674 10675
spec 8169 5688 8170
spec 10676 0 10677
= 5688 5688
spec 10668 8 2244
refl 5688
law 10681
mp 10679 10680 10682
intro 10683
mp 10670 10678 10684
mp 10565 10685 2244
mp 10616 10666 10686
= 187 1334
imp 10688 92
all 10689
imp 10690 92
imp 4070 325
imp 10691 10692
all 10693
all 10694
imp 10695 92
imp 7049 10696
imp 10697 92
imp 10698 92
all 10699
imp 10700 92
imp 10701 92
all 10702
imp 10703 92
* 259 130
s 10705
= 257 10706
imp 10707 92
all 10708
imp 10709 92
* 0 10706
+ 10711 145
= 8 10712
imp 10713 92
all 10714
imp 10715 92
imp 10716 92
imp 10710 10717
imp 10718 92
= 145 9450
imp 10720 92
all 10721
imp 10722 92
imp 10723 92
imp 9448 10724
imp 10725 92
= 130 9450
imp 10727 92
all 10728
imp 10729 92
imp 10730 92
imp 9448 10731
imp 10732 92
imp 10726 10733
imp 10593 10734
all 10735
all 10736
imp 10737 92
imp 10719 10738
imp 10739 92
imp 10740 92
all 10741
imp 10620 501
imp 425 10743
all 10744
= 11 832
imp 10746 92
all 10747
imp 10748 92
imp 10749 505
imp 425 10750
all 10751
* 2131 145
s 10753
= 187 10754
imp 10755 92
all 10756
imp 10757 92
* 0 10754
+ 10759 20
= 8 10760
imp 10761 92
all 10762
imp 10763 92
imp 10764 92
imp 10758 10765
imp 10766 92
= 258 1596
imp 10768 92
all 10769
imp 10770 92
imp 10771 92
imp 1593 10772
imp 10773 92
imp 10774 1610
imp 10691 10775
all 10776
all 10777
imp 10778 92
imp 10767 10779
imp 10780 92
imp 10781 92
all 10782
imp 10783 92
imp 1453 10784
imp 10752 10785
imp 452 10786
imp 1453 639
imp 425 10788
all 10789
= 8 10438
imp 10791 92
all 10792
imp 10793 92
imp 10794 92
imp 10436 10795
imp 10796 92
= 832 1691
imp 10798 92
all 10799
imp 10800 92
imp 10801 92
imp 1689 10802
imp 10803 92
= 130 1691
imp 10805 92
all 10806
imp 10807 92
imp 10808 92
imp 1689 10809
imp 10810 92
imp 10804 10811
imp 1080 10812
all 10813
all 10814
imp 10815 92
imp 10797 10816
imp 10817 92
imp 10818 92
all 10819
imp 10820 92
imp 1487 10821
imp 10790 10822
imp 760 10823
all 10824
spec 1626 0 2244
spec 1625 8 10826
spec 10825 130 10827
spec 10787 20 10828
mp 477 10829 2244
mp 10745 10830 2244
= 10574 20
imp 10832 92
all 10833
imp 10834 92
= 131 8754
imp 10836 92
all 10837
imp 10838 92
+ 1594 145
= 146 10840
imp 10841 92
all 10842
imp 10843 92
+ 10840 0
= 10845 8
imp 10846 92
all 10847
imp 10848 92
imp 10849 1636
imp 10844 10850
= 5354 20
imp 10852 92
all 10853
imp 10854 92
imp 126 10616
imp 10855 10856
all 10857
spec 143 20 2244
spec 10858 10560 10859
spec 10851 8 10860
+ 20 258
= 10862 10560
spec 10837 258 2244
spec 8976 258 8977
mp 10863 10864 10865
intro 10866
mp 10839 10861 10867
mp 10835 10868 2244
mp 135 10831 10869
= 2646 2354
imp 10871 92
all 10872
imp 10873 92
+ 2359 832
= 20 10875
imp 10876 92
all 10877
imp 10878 92
imp 10879 92
imp 10874 10880
imp 10881 92
= 187 1355
imp 10883 92
all 10884
imp 10885 92
imp 4021 325
imp 10886 10887
all 10888
all 10889
imp 10890 92
imp 10882 10891
imp 10892 92
imp 10893 92
all 10894
imp 10895 92
imp 10896 92
all 10897
imp 10898 92
spec 10897 0 2244
imp 1730 10733
imp 10593 10901
all 10902
all 10903
imp 10904 92
imp 10719 10905
imp 10906 92
spec 10699 20 2244
mp 10719 2244 2244
= 258 7636
imp 10910 92
all 10911
imp 10912 92
imp 10913 92
imp 7635 10914
imp 10915 92
= 145 7636
imp 10917 92
all 10918
imp 10919 92
imp 10920 92
imp 7635 10921
imp 10922 92
imp 10916 10923
imp 1338 10924
= 258 1691
imp 10926 92
all 10927
imp 10928 92
imp 10929 92
imp 1689 10930
imp 10931 92
imp 10804 10932
imp 10886 10933
all 10934
spec 10935 8 2244
spec 10925 0 10936
mp 10593 10937 2244
imp 3697 10916
imp 1338 10939
imp 4021 10804
imp 10886 10941
all 10942
spec 10943 8 2244
spec 10940 0 10944
mp 10593 10945 2244
mp 1730 10946 2244
mp 10726 10938 10947
intro 10948
intro 10949
gen 10950
gen 10951
mp 10904 10909 10952
intro 10953
mp 10907 10908 10954
intro 10955
mp 10701 10900 10956
intro 10957
intro 10958
mp 10737 2244 2244
intro 10960
intro 10961
mp 10739 2244 10962
intro 10963
dne 10964
mp 10737 10959 10965
intro 10966
intro 10909
intro 10968
mp 10739 2244 10969
intro 10970
dne 10971
mp 10719 10967 10972
intro 10973
mp 10740 10974 2244
mp 10899 2244 10975
intro 10976
gen 10977
mp 10742 10870 10978
intro 10979
dne 10980
mp 10704 2244 10981
intro 10982
gen 10983
mp 10612 10687 10984
intro 10985
dne 10986
intro 10987
mp 10565 2244 2244
intro 10989
intro 10990
mp 10567 2244 10991
intro 10992
dne 10993
mp 10565 10988 10994
intro 10995
mp 10559 2244 2244
intro 10997
intro 10998
mp 10567 2244 10999
intro 11000
dne 11001
mp 10559 10996 11002
intro 11003
mp 10568 2244 2244
intro 11005
intro 11006
mp 10570 2244 11007
intro 11008
dne 11009
mp 10568 11004 11010
intro 11011
mp 425 2244 2244
intro 11013
intro 11014
mp 10570 2244 11015
intro 11016
dne 11017
mp 425 11012 11018
intro 11019
mp 10571 11020 2244
mp 10606 2244 11021
intro 11022
gen 11023
mp 10573 10589 11024
intro 11025
dne 11026
gen 11027
gen 11028
gen 11029
gen 11030
mp 1715 10556 11031
intro 11032
imp 1698 10733
imp 764 11034
all 11035
all 11036
imp 11037 92
all 11038
imp 11039 92
imp 1453 11040
all 11041
= 28 20
imp 11043 92
all 11044
imp 11045 92
spec 11041 8 2244
spec 110 8 2244
mp 11046 11047 11048
intro 11049
= 187 256
imp 11051 92
all 11052
imp 11053 92
imp 11054 11034
all 11055
all 11056
imp 11057 92
all 11058
imp 11059 92
imp 431 11060
imp 11041 11061
all 11062
= 5 20
imp 11064 92
all 11065
imp 11066 92
= 187 1
imp 11068 92
all 11069
imp 11070 92
imp 11071 1652
all 11072
all 11073
imp 11074 92
all 11075
imp 11076 92
imp 11067 11077
ind 11041
= 1 318
imp 11080 92
all 11081
imp 11082 92
imp 11083 92
imp 316 11084
imp 11085 92
imp 9457 11086
imp 11071 11087
all 11088
all 11089
spec 11075 1 2244
= 187 20
imp 11092 92
all 11093
imp 11094 92
spec 199 8 2244
= 696 8
imp 11097 92
all 11098
imp 11099 92
imp 115 11100
imp 2032 11101
= 257 20
imp 11103 92
all 11104
imp 11105 92
imp 126 7387
imp 11106 11107
all 11108
spec 143 9 2244
spec 11109 1 11110
spec 11102 8 11111
mp 11071 11112 2244
spec 115 8 2244
mp 11067 11113 11114
mp 11095 11096 11115
intro 11116
dne 11117
intro 11118
intro 11119
gen 11120
gen 11121
mp 11090 11091 11122
intro 11123
intro 11124
mp 11078 11079 11125
mp 1453 2244 2244
= 187 259
imp 11128 92
all 11129
imp 11130 92
imp 1730 1610
imp 11131 11132
all 11133
all 11134
imp 11135 92
all 11136
imp 11137 92
imp 7643 92
all 11139
spec 7830 8 7843
= 187 2131
imp 11142 92
all 11143
imp 11144 92
imp 4070 10811
imp 11145 11146
all 11147
all 11148
imp 11149 92
all 11150
imp 11151 92
= 187 9801
imp 11153 92
all 11154
imp 11155 92
+ 9806 20
= 8 11157
imp 11158 92
all 11159
imp 11160 92
imp 11161 92
imp 11156 11162
imp 11163 92
imp 10932 10811
imp 1683 11165
all 11166
all 11167
imp 11168 92
imp 11164 11169
imp 11170 92
imp 11171 92
all 11172
imp 10620 836
imp 425 11174
all 11175
= 187 7812
imp 11177 92
all 11178
imp 11179 92
+ 7817 20
= 8 11181
imp 11182 92
all 11183
imp 11184 92
imp 11185 92
imp 11180 11186
imp 11187 92
= 832 1723
imp 11189 92
all 11190
imp 11191 92
imp 11192 92
imp 1721 11193
imp 11194 92
= 130 1723
imp 11196 92
all 11197
imp 11198 92
imp 11199 92
imp 1721 11200
imp 11201 92
imp 11195 11202
imp 10593 11203
all 11204
all 11205
imp 11206 92
imp 11188 11207
imp 11208 92
imp 11209 92
all 11210
imp 11211 92
imp 10620 11212
imp 11176 11213
imp 1076 11214
= 374 832
imp 11216 92
all 11217
imp 11218 92
= 62 1594
imp 11220 92
all 11221
imp 11222 92
imp 1453 11223
imp 425 11224
all 11225
= 8 3499
imp 11227 92
all 11228
imp 11229 92
imp 11230 92
imp 3497 11231
imp 11232 92
= 1594 4063
imp 11234 92
all 11235
imp 11236 92
imp 11237 92
imp 4061 11238
imp 11239 92
= 130 4063
imp 11241 92
all 11242
imp 11243 92
imp 11244 92
imp 4061 11245
imp 11246 92
imp 11240 11247
imp 1080 11248
all 11249
all 11250
imp 11251 92
imp 11233 11252
imp 11253 92
imp 11254 92
all 11255
imp 11256 92
imp 10749 11257
imp 11226 11258
imp 11219 11259
all 11260
= 1334 1596
imp 11262 92
all 11263
imp 11264 92
imp 11265 92
imp 1593 11266
imp 11267 92
imp 11268 1610
imp 1080 11269
all 11270
all 11271
imp 11272 92
imp 1587 11273
imp 11274 92
imp 11275 92
all 11276
imp 11277 92
imp 1453 11278
imp 1580 11279
imp 452 11280
all 11281
all 11282
spec 1626 8 2244
spec 11283 130 11284
spec 11261 20 11285
spec 11215 0 11286
mp 760 11287 2244
= 11 1594
imp 11289 92
all 11290
imp 11291 92
imp 11292 836
imp 425 11293
spec 11294 0 2244
mp 425 11295 2244
= 146 832
imp 11297 92
all 11298
imp 11299 92
= 28 258
imp 11301 92
all 11302
imp 11303 92
imp 10616 126
imp 11304 11305
spec 143 0 2244
spec 142 130 11307
spec 11306 258 11308
mp 1487 11309 2244
mp 11300 11310 2244
mp 10749 11296 11311
intro 11312
intro 11313
gen 11314
mp 1490 11288 11315
= 7455 145
imp 11317 92
all 11318
imp 11319 92
= 28 1334
imp 11321 92
all 11322
imp 11323 92
imp 10648 126
imp 11324 11325
spec 142 832 11307
spec 11326 130 11327
= 11 1334
imp 11329 92
all 11330
imp 11331 92
imp 7791 11332
= 11 1355
imp 11334 92
all 11335
imp 11336 92
imp 1730 11337
all 11338
= 11 2269
imp 11340 92
all 11341
imp 11342 92
imp 7803 11343
all 11344
all 11345
spec 1631 832 2244
spec 11346 258 11347
spec 11339 20 11348
spec 11333 0 11349
mp 7643 11350 2244
mp 11292 11328 11351
mp 11320 11352 2244
mp 1487 11316 11353
= 187 2352
imp 11355 92
all 11356
imp 11357 92
imp 4021 11202
imp 11358 11359
all 11360
all 11361
imp 11362 92
all 11363
imp 11364 92
spec 11363 0 2244
= 8 258
imp 11367 92
= 832 7735
imp 11369 92
all 11370
imp 11371 92
imp 11372 92
imp 7734 11373
imp 11374 92
= 145 7735
imp 11376 92
all 11377
imp 11378 92
imp 11379 92
imp 7734 11380
imp 11381 92
imp 11375 11382
imp 1822 11383
= 258 4063
imp 11385 92
all 11386
imp 11387 92
imp 11388 92
imp 4061 11389
imp 11390 92
imp 11240 11391
imp 10691 11392
all 11393
spec 11394 8 2244
spec 11384 0 11395
mp 1683 11396 2244
* 279 2269
s 11398
= 10 11399
imp 11400 92
all 11401
imp 11402 92
* 0 11399
+ 11404 8
= 2307 11405
imp 11406 92
all 11407
imp 11408 92
imp 11409 92
imp 11403 11410
imp 11411 92
imp 11412 11375
imp 1822 11413
imp 3972 11240
imp 10691 11415
all 11416
spec 11417 8 2244
spec 11414 0 11418
mp 1683 11419 2244
mp 4070 11420 2244
mp 10932 11397 11421
intro 11422
= 28 832
imp 11424 92
all 11425
imp 11426 92
imp 718 11100
imp 139 11428
spec 228 8 2244
spec 11429 258 11430
= 696 9
imp 11432 92
all 11433
imp 11434 92
imp 11435 139
spec 496 8 2244
spec 11436 258 11437
mp 11145 11438 2244
mp 11427 11431 11439
mp 11368 11440 2244
mp 1683 11423 11441
mp 10811 2244 11442
intro 11443
* 9 1334
s 11445
= 187 11446
imp 11447 92
all 11448
imp 11449 92
* 0 11446
+ 11451 20
= 145 11452
imp 11453 92
all 11454
imp 11455 92
imp 11456 92
imp 11450 11457
imp 11458 92
subst 472 8 258 2244 3729
= 145 8127
imp 11461 92
all 11462
imp 11463 92
imp 11464 92
imp 8126 11465
imp 11466 92
= 257 3991
imp 11468 92
all 11469
imp 11470 92
+ 3996 145
= 2269 11472
imp 11473 92
all 11474
imp 11475 92
imp 11476 92
imp 11471 11477
imp 11478 92
= 2085 8109
imp 11480 92
all 11481
imp 11482 92
+ 8114 258
= 2307 11484
imp 11485 92
all 11486
imp 11487 92
imp 11488 92
imp 11483 11489
imp 11490 92
= 10 8109
imp 11492 92
all 11493
imp 11494 92
+ 8114 8
= 2307 11496
imp 11497 92
all 11498
imp 11499 92
imp 11500 92
imp 11495 11501
imp 11502 92
imp 11503 2347
imp 11491 11504
* 1791 2307
s 11506
= 187 11507
imp 11508 92
all 11509
imp 11510 92
* 0 11507
+ 11512 20
= 2511 11513
imp 11514 92
all 11515
imp 11516 92
imp 11517 92
imp 11511 11518
imp 11519 92
= 10 11507
imp 11521 92
all 11522
imp 11523 92
+ 11512 8
= 2511 11525
imp 11526 92
all 11527
imp 11528 92
imp 11529 92
imp 11524 11530
imp 11531 92
imp 11532 122
imp 11520 11533
all 11534
* 279 2511
s 11536
= 187 11537
imp 11538 92
all 11539
imp 11540 92
* 0 11537
+ 11542 20
= 2842 11543
imp 11544 92
all 11545
imp 11546 92
imp 11547 92
imp 11541 11548
imp 11549 92
= 10 11537
imp 11551 92
all 11552
imp 11553 92
+ 11542 8
= 2842 11555
imp 11556 92
all 11557
imp 11558 92
imp 11559 92
imp 11554 11560
imp 11561 92
imp 11562 122
imp 11550 11563
all 11564
all 11565
= 3236 347
imp 11567 92
all 11568
imp 11569 92
imp 11570 92
imp 345 11571
imp 11572 92
= 3236 359
imp 11574 92
all 11575
imp 11576 92
imp 11577 92
imp 358 11578
imp 11579 92
imp 11580 122
imp 11573 11581
all 11582
all 11583
all 11584
spec 372 1355 2244
spec 11585 1334 11586
spec 11566 258 11587
spec 11535 130 11588
spec 11505 0 11589
mp 11479 11590 2244
mp 4004 11591 2244
subst 11467 130 0 11592 2244
intro 11593
= 187 6684
imp 11595 92
all 11596
imp 11597 92
+ 6689 20
= 2307 11599
imp 11600 92
all 11601
imp 11602 92
imp 11603 92
imp 11598 11604
imp 11605 92
subst 4174 258 8 11460 4853
subst 11606 8 258 11607 2244
mp 4004 11594 11608
subst 11459 258 8 11460 11609
mp 10811 2244 11610
intro 11611
mp 11368 11444 11612
intro 11613
dne 11614
intro 11615
intro 11616
gen 11617
gen 11618
mp 11149 11366 11619
intro 11620
intro 11621
mp 11168 2244 2244
intro 11623
intro 11624
mp 11170 2244 11625
intro 11626
dne 11627
mp 11168 11622 11628
intro 11629
mp 11164 2244 2244
intro 11631
intro 11632
mp 11170 2244 11633
intro 11634
dne 11635
mp 11164 11630 11636
intro 11637
mp 11171 11638 2244
mp 11365 2244 11639
intro 11640
gen 11641
mp 11173 11354 11642
intro 11643
dne 11644
mp 11152 2244 11645
intro 11646
gen 11647
mp 11140 11141 11648
intro 11649
dne 11650
mp 11138 2244 11651
intro 11652
gen 11653
mp 11039 11127 11654
intro 11655
dne 11656
intro 11657
= 28 186
imp 11659 92
all 11660
imp 11661 92
imp 204 126
imp 11662 11663
spec 142 211 11307
spec 11664 20 11665
spec 120 0 2244
mp 120 11666 11667
mp 431 11668 2244
mp 1453 11658 11669
intro 11670
intro 11671
gen 11672
mp 11063 11126 11673
mp 11042 11050 11674
intro 11675
intro 11676
intro 11677
gen 11678
gen 11679
gen 11680
gen 11681
mp 1665 11033 11682
intro 11683
mp 322 2244 2244
intro 11685
intro 11686
mp 324 2244 11687
intro 11688
dne 11689
+ 8 317
= 11691 145
spec 11302 317 2244
* 8 341
+ 20 11694
= 11695 0
refl 145
law 11697
subst 6186 145 318 2244 11698
= 28 45
spec 18 8 2244
spec 11700 317 11701
subst 11696 318 145 11699 11702
mp 11692 11693 11703
intro 11704
mp 11304 2244 11705
intro 11706
gen 11707
mp 321 11690 11708
intro 11709
dne 11710
intro 11711
gen 11712
gen 11713
gen 11714
gen 11715
mp 1632 11684 11716
intro 11717
* 3548 0
* 9801 20
s 11720
= 11719 11721
imp 11722 92
all 11723
imp 11724 92
imp 667 11725
all 11726
imp 11727 92
all 11728
imp 222 639
imp 425 11730
all 11731
* 6484 0
* 7541 20
s 11734
= 11733 11735
imp 11736 92
all 11737
imp 11738 92
imp 431 11739
all 11740
imp 11741 92
all 11742
imp 11743 92
imp 11732 11744
imp 760 11745
spec 1543 20 2244
spec 11746 8 11747
mp 452 11748 2244
mp 1580 11749 2244
= 696 9801
imp 11751 92
all 11752
imp 11753 92
+ 9806 130
= 8 11755
imp 11756 92
all 11757
imp 11758 92
imp 11759 92
imp 11754 11760
imp 11761 92
imp 1698 10811
imp 1683 11763
all 11764
all 11765
imp 11766 92
imp 11762 11767
imp 11768 92
imp 11769 92
all 11770
imp 11771 92
* 341 8
s 11773
* 340 258
+ 11775 20
* 11774 11776
+ 258 11777
= 11778 347
imp 11779 92
all 11780
imp 11781 92
imp 11782 92
imp 345 11783
imp 11784 92
* 7812 130
s 11786
* 7811 1594
+ 11788 145
* 11787 11789
+ 1594 11790
= 11791 1596
imp 11792 92
all 11793
imp 11794 92
imp 11795 92
imp 1593 11796
imp 11797 92
imp 1603 11798
imp 1080 11799
all 11800
all 11801
imp 11802 92
imp 11785 11803
imp 11804 92
s 326
* 311 145
+ 11807 8
* 11806 11808
+ 145 11809
spec 11770 11810 2244
= 28 340
imp 11812 92
all 11813
imp 11814 92
imp 139 11435
spec 193 8 2244
spec 11816 311 11817
= 146 340
imp 11819 92
all 11820
imp 11821 92
= 28 145
imp 11823 92
all 11824
imp 11825 92
= 131 258
imp 11827 92
all 11828
imp 11829 92
imp 10616 139
imp 11830 11831
= 146 20
imp 11833 92
all 11834
imp 11835 92
imp 126 1636
imp 11836 11837
all 11838
spec 143 8 2244
spec 11839 130 11840
spec 11832 311 11841
mp 11826 11842 2244
+ 3421 0
= 11844 340
imp 11845 92
all 11846
imp 11847 92
= 146 3421
imp 11849 92
all 11850
imp 11851 92
= 5354 3448
imp 11853 92
all 11854
imp 11855 92
+ 3448 0
= 11857 8
imp 11858 92
all 11859
imp 11860 92
imp 11861 10616
imp 11856 11862
= 8072 20
imp 11864 92
all 11865
imp 11866 92
imp 126 8156
imp 11867 11868
all 11869
spec 143 130 2244
spec 11870 5519 11871
spec 11863 311 11872
= 130 5519
imp 2347 10616
spec 128 130 2244
spec 11875 5519 11876
= 0 3421
refl 5519
law 11879
subst 11878 5519 130 5530 11880
mp 11874 11877 11881
mp 11852 11873 11882
= 146 145
imp 11884 92
all 11885
imp 11886 92
= 374 279
imp 11888 92
all 11889
imp 11890 92
= 374 256
imp 11892 92
all 11893
imp 11894 92
= 11857 264
imp 11896 92
all 11897
imp 11898 92
imp 10616 11899
imp 11895 11900
= 374 259
imp 11902 92
all 11903
imp 11904 92
+ 8730 0
= 11906 1319
imp 11907 92
all 11908
imp 11909 92
imp 126 11910
imp 11905 11911
all 11912
= 11906 166
imp 11914 92
all 11915
imp 11916 92
imp 126 11917
imp 452 11918
all 11919
all 11920
spec 175 54 2244
spec 11921 186 11922
spec 11913 130 11923
spec 11901 130 11924
spec 378 20 2244
mp 11891 11925 11926
spec 110 130 2244
mp 11887 11927 11928
mp 11848 11883 11929
mp 11822 11843 11930
mp 11815 11818 11931
mp 345 2244 11932
* 0 11808
+ 11934 145
* 11935 312
+ 11936 8
= 11810 11937
spec 11780 11935 2244
s 1558
* 11940 11776
+ 258 11941
* 0 11776
+ 11943 258
* 11944 341
+ 11945 20
= 11942 11946
* 9801 0
s 11948
* 9800 832
+ 11950 8
* 11949 11951
+ 832 11952
* 0 11951
+ 11954 832
* 11955 9801
+ 11956 8
= 11953 11957
all 11958
* 7812 0
s 11960
* 7811 20
+ 11962 8
* 11961 11963
+ 20 11964
* 0 11963
+ 11966 20
* 11967 7812
+ 11968 8
= 11965 11969
all 11970
all 11971
spec 1556 311 2244
spec 11972 145 11973
spec 11959 8 11974
spec 11947 0 11975
mp 11938 11939 11976
intro 11977
mp 11782 11933 11978
intro 11979
mp 11785 2244 11980
* 1589 0
= 11982 11790
imp 11983 92
all 11984
imp 11985 92
* 3493 0
= 11987 8
imp 11988 92
all 11989
imp 11990 92
+ 1334 8
= 11992 3499
imp 11993 92
all 11994
imp 11995 92
imp 11996 92
imp 3497 11997
imp 11998 92
imp 11991 11999
imp 3506 12000
+ 11950 130
* 11721 12002
= 187 10419
imp 12004 92
all 12005
imp 12006 92
+ 10424 20
= 1355 12008
imp 12009 92
all 12010
imp 12011 92
imp 12012 92
imp 12007 12013
imp 12014 92
* 10419 0
= 12016 8
imp 12017 92
all 12018
imp 12019 92
= 5385 12008
imp 12021 92
all 12022
imp 12023 92
imp 12024 92
imp 12007 12025
imp 12026 92
imp 12020 12027
imp 12015 12028
all 12029
* 3672 0
= 12031 8
imp 12032 92
all 12033
imp 12034 92
= 4608 3678
imp 12036 92
all 12037
imp 12038 92
imp 12039 92
imp 3676 12040
imp 12041 92
imp 12035 12042
imp 3685 12043
all 12044
all 12045
+ 2307 8
= 12047 347
imp 12048 92
all 12049
imp 12050 92
imp 12051 92
imp 345 12052
imp 12053 92
imp 1562 12054
imp 3708 12055
all 12056
all 12057
all 12058
spec 1576 832 2244
spec 12059 258 12060
spec 12046 8 12061
spec 12030 0 12062
spec 12001 12003 12063
mp 1603 12064 2244
= 11982 11787
imp 12066 92
all 12067
imp 12068 92
* 7883 145
s 12070
= 11987 12071
imp 12072 92
all 12073
imp 12074 92
* 12071 8
= 11987 12076
imp 12077 92
all 12078
imp 12079 92
imp 12075 12080
= 12016 20
imp 12082 92
all 12083
imp 12084 92
= 12016 72
imp 12086 92
all 12087
imp 12088 92
imp 12085 12089
all 12090
spec 902 3548 2244
spec 12091 11721 12092
spec 12081 12002 12093
= 10 832
imp 12095 92
all 12096
imp 12097 92
* 9 1594
s 12099
* 12100 0
= 12101 12071
imp 12102 92
all 12103
imp 12104 92
imp 12098 12105
spec 12106 8 2244
mp 1080 12107 2244
mp 12069 12094 12108
mp 11986 12065 12109
intro 12110
intro 12111
gen 12112
gen 12113
mp 11802 11981 12114
intro 12115
mp 11805 11811 12116
intro 12117
mp 11772 2244 12118
intro 12119
gen 12120
mp 11729 11750 12121
intro 12122
dne 12123
intro 12124
intro 12125
intro 12126
gen 12127
gen 12128
gen 12129
gen 12130
mp 1627 11718 12131
intro 12132
mp 345 2244 2244
intro 12134
intro 12135
mp 353 2244 12136
intro 12137
dne 12138
mp 345 2244 12139
mp 351 2244 2244
intro 12141
intro 12142
mp 353 2244 12143
intro 12144
dne 12145
+ 832 20
= 12147 11755
imp 12148 92
all 12149
imp 12150 92
= 11948 20
imp 12152 92
all 12153
+ 7817 145
= 8792 12155
imp 12156 92
all 12157
imp 12158 92
* 11 9801
+ 12160 130
= 12147 12161
spec 12157 11 2244
* 21 7812
+ 12164 145
= 5684 12165
* 8 9801
+ 12167 130
subst 4859 832 12168 2244 5065
* 20 7812
+ 12170 145
+ 12171 0
= 12172 12165
* 7812 8
= 0 12174
refl 11948
law 12176
subst 12175 11948 20 2244 12177
subst 447 20 11948 12178 8051
+ 12171 12174
= 12180 0
* 145 258
* 0 12182
* 0 258
* 8 12182
* 8 258
+ 12186 130
+ 12185 12187
+ 8 12188
+ 12184 12189
+ 12183 12190
+ 0 12191
= 0 12165
= 12165 0
+ 12185 12186
+ 8 12195
+ 12184 12196
+ 12183 12197
+ 0 12198
+ 12199 130
* 258 832
* 8 12201
* 8 832
* 20 12201
* 20 832
+ 12204 12205
+ 20 12206
+ 12203 12207
+ 12202 12208
+ 8 12209
+ 12210 145
= 12211 0
+ 12198 130
+ 0 12213
+ 12209 145
+ 8 12215
= 12216 11
= 12215 0
+ 12197 130
+ 12183 12219
+ 12208 145
+ 12202 12221
+ 12202 0
= 12222 12223
= 12221 0
+ 12196 130
+ 12184 12226
+ 12207 145
+ 12203 12228
+ 12203 0
= 12229 12230
= 12228 0
+ 12195 130
+ 8 12233
+ 12206 145
+ 20 12235
= 12236 28
+ 12206 0
+ 12205 0
+ 12204 12239
= 12238 12240
* 832 1594
* 130 12242
+ 12243 8
+ 12244 0
+ 12243 11
= 12245 12246
all 12247
spec 26 12185 2244
spec 12248 12186 12249
spec 12241 130 12250
refl 12234
law 12252
subst 12237 12233 12188 12251 12253
+ 12207 0
+ 20 12238
= 12255 12256
+ 130 11
= 177 12258
all 12259
spec 26 8 2244
spec 12260 12195 12261
spec 12257 130 12262
subst 12232 12234 12189 12254 12263
refl 12227
law 12265
subst 12231 12226 12189 12264 12266
+ 12208 0
+ 12203 12255
= 12268 12269
* 20 1594
+ 12271 8
+ 12272 0
+ 12271 11
= 12273 12274
all 12275
spec 26 12184 2244
spec 12276 12196 12277
spec 12270 130 12278
subst 12225 12227 12190 12267 12279
refl 12220
law 12281
subst 12224 12219 12190 12280 12282
+ 12209 0
+ 12202 12268
= 12284 12285
* 20 12242
+ 12287 8
+ 12288 0
+ 12287 11
= 12289 12290
all 12291
spec 26 12183 2244
spec 12292 12197 12293
spec 12286 130 12294
subst 12218 12220 12191 12283 12295
refl 12214
law 12297
subst 12217 12213 12191 12296 12298
+ 12210 0
+ 8 12284
= 12300 12301
spec 25 12198 5668
spec 12302 130 12303
subst 12212 12214 12192 12299 12304
= 12165 5691
= 12164 0
+ 12182 258
+ 54 12308
* 16 12309
+ 8 20
+ 12201 832
+ 54 12312
* 12311 12313
= 12314 0
+ 12183 12184
+ 0 12316
+ 12317 12196
+ 12202 12203
+ 8 12319
+ 12320 12207
= 12321 0
+ 12316 12196
+ 0 12323
+ 12319 12207
+ 8 12325
= 12326 11
+ 12319 0
+ 12202 12230
= 12328 12329
spec 12292 12184 12293
spec 12330 12196 12331
refl 12324
law 12333
subst 12327 12323 12198 12332 12334
+ 12320 0
+ 8 12328
= 12336 12337
spec 25 12316 5668
spec 12338 12196 12339
subst 12322 12324 12199 12335 12340
* 0 12309
* 8 12309
+ 12342 12343
* 8 12313
* 20 12313
+ 12345 12346
= 12347 0
+ 12317 12343
+ 12320 12346
= 12350 12336
= 12346 0
* 8 54
* 8 12308
+ 12353 12354
* 20 54
* 20 12312
+ 12356 12357
= 12358 0
+ 8 12354
+ 20 12357
= 12361 28
+ 12201 0
* 20 12363
+ 12204 73
= 12364 12365
* 130 11
+ 166 453
= 12367 12368
all 12369
spec 77 8 2244
spec 12370 12182 12371
spec 12366 258 12372
refl 12360
law 12374
subst 12362 12354 12195 12373 12375
+ 0 12357
= 12358 12377
spec 56 8 2244
refl 12355
law 12380
subst 12378 12353 8 12379 12381
subst 12359 12360 12196 12376 12382
* 20 374
+ 12356 73
= 12384 12385
spec 12370 54 12371
spec 12386 12308 12387
subst 12352 12355 12196 12383 12388
refl 12349
law 12390
subst 12351 12343 12196 12389 12391
+ 0 12346
= 12347 12393
= 12345 0
* 0 12308
+ 55 12396
* 8 12312
+ 12353 12398
= 12399 0
+ 0 12396
+ 8 12398
= 12402 11
* 8 12363
+ 12202 62
= 12404 12405
spec 77 0 2244
spec 76 12182 12407
spec 12406 258 12408
refl 12401
law 12410
subst 12403 12396 12316 12409 12411
+ 0 12398
= 12399 12413
spec 56 0 2244
refl 12397
law 12416
subst 12414 55 0 12415 12417
subst 12400 12401 12317 12412 12418
* 8 374
+ 12353 62
= 12420 12421
spec 76 54 12407
spec 12422 12308 12423
subst 12395 12397 12317 12419 12424
refl 12344
law 12426
subst 12394 12342 12317 12425 12427
subst 12348 12349 12318 12392 12428
* 12311 0
+ 62 73
= 12430 12431
spec 83 0 2244
spec 82 8 12433
spec 12432 12309 12434
subst 12315 12344 12318 12429 12435
subst 12315 12318 12199 12341 12436
* 16 9801
* 12311 7812
= 12439 12430
= 7812 0
+ 12308 54
+ 12312 54
= 12443 0
+ 54 258
+ 12182 12445
+ 12201 374
+ 54 12363
= 12447 12448
+ 12242 11
+ 12242 0
+ 8 12451
= 12450 12452
all 12453
spec 37 12182 2244
spec 12454 54 12455
spec 12449 258 12456
+ 258 54
+ 12182 12458
+ 832 54
+ 12201 12460
= 12461 12363
+ 0 832
= 8072 12463
spec 18 258 2244
spec 12464 54 12465
refl 12459
law 12467
subst 12462 12458 12445 12466 12468
+ 12312 0
+ 12201 8072
= 12470 12471
+ 12242 8
+ 12473 0
= 12474 12450
all 12475
spec 26 12182 2244
spec 12476 258 12477
spec 12472 54 12478
subst 12444 12459 12446 12469 12479
subst 12444 12446 12309 12457 12480
s 12308
= 0 12443
+ 12308 1
s 12484
+ 12312 1
s 12486
= 12487 211
add0 12308
law 12489
refl 12485
law 12491
subst 12488 12484 12308 12490 12492
addS 12308 1
law 12494
subst 12444 12485 12482 12493 12495
refl 12442
law 12497
subst 12483 12442 12482 12496 12498
= 7812 211
= 7811 0
* 6591 258
* 12445 832
= 12503 0
+ 258 12182
spec 12464 12182 12465
+ 3448 12182
+ 3376 12201
+ 0 12201
= 12508 12509
spec 59 258 2244
refl 12507
law 12512
subst 12510 3448 258 12511 12513
* 12445 0
+ 58 568
= 12515 12516
spec 4542 145 4543
spec 12517 258 12518
subst 12504 12507 12505 12514 12519
subst 12504 12505 12308 12506 12520
* 0 832
= 7811 12522
= 259 0
+ 0 258
= 5354 12525
spec 18 145 2244
spec 12526 54 12527
= 0 12458
= 12458 0
+ 258 1
s 12531
= 12532 211
add0 145
law 12534
refl 6655
law 12536
subst 12533 6654 145 12535 12537
addS 145 1
law 12539
subst 12530 6655 256 12538 12540
refl 6521
law 12542
subst 12529 6521 256 12541 12543
subst 12524 6521 6591 12528 12544
refl 9800
law 12546
subst 12523 256 6591 12545 12547
subst 12501 12502 12308 12521 12548
refl 9801
law 12550
subst 12500 9800 12308 12549 12551
subst 12441 12482 12442 12499 12552
subst 12441 12442 12309 12481 12553
refl 12438
law 12555
subst 12440 9801 12309 12554 12556
= 12164 7817
spec 11700 0 11701
refl 12160
law 12560
subst 12558 11 16 12559 12561
subst 12307 12438 12310 12557 12562
subst 12307 12310 12199 12437 12563
refl 12161
law 12565
subst 12306 12160 12199 12564 12566
subst 12194 12200 12192 12305 12567
subst 12193 12161 12192 12568 12566
+ 12189 12317
+ 12205 145
+ 12204 12571
+ 20 12572
+ 12573 12320
= 12574 0
+ 12184 12188
+ 12183 12576
+ 0 12577
+ 8 12578
+ 12203 12572
+ 12202 12580
+ 8 12581
+ 20 12582
= 12583 0
+ 8 12577
+ 0 12585
+ 20 12581
+ 8 12587
= 12588 11
= 12587 0
+ 8 12576
+ 12183 12591
+ 20 12580
+ 12202 12593
= 12594 12223
+ 20 12230
+ 12203 28
= 12596 12597
= 12258 9026
all 12599
spec 37 8 2244
spec 12600 12184 12601
spec 12598 12188 12602
refl 12592
law 12604
subst 12595 12591 12190 12603 12605
+ 20 12223
+ 12202 28
= 12607 12608
spec 12600 12183 12601
spec 12609 12576 12610
subst 12590 12592 12191 12606 12611
refl 12586
law 12613
subst 12589 12585 12191 12612 12614
spec 12600 0 12601
spec 35 12577 12616
subst 12584 12586 12192 12615 12617
+ 12188 12317
+ 8 12619
+ 12572 12320
+ 20 12621
= 12622 28
= 12621 0
+ 12184 12187
+ 12183 12625
+ 0 12626
+ 12185 12627
+ 12203 12571
+ 12202 12629
+ 8 12630
+ 12204 12631
= 12632 0
+ 12185 12626
+ 0 12634
+ 12204 12630
+ 8 12636
= 12637 11
= 12636 0
+ 12185 12625
+ 12183 12640
+ 12204 12629
+ 12202 12642
= 12643 12223
+ 12204 12230
+ 12204 0
+ 12203 12646
= 12645 12647
+ 12243 0
+ 8 12649
= 12246 12650
all 12651
spec 37 12185 2244
spec 12652 12184 12653
spec 12648 12187 12654
refl 12641
law 12656
subst 12644 12640 12576 12655 12657
+ 12204 12223
+ 12202 12646
= 12659 12660
spec 12652 12183 12653
spec 12661 12625 12662
subst 12639 12641 12577 12658 12663
refl 12635
law 12665
subst 12638 12634 12577 12664 12666
+ 12204 11
+ 8 12646
= 12668 12669
spec 12652 0 12653
spec 12670 12626 12671
subst 12633 12635 12578 12667 12672
+ 12187 12317
+ 12185 12674
+ 12571 12320
+ 12204 12676
= 12677 12646
= 12676 0
+ 12184 130
+ 12183 12680
+ 0 12681
+ 12186 12682
+ 12203 145
+ 12202 12684
+ 8 12685
+ 12205 12686
= 12687 0
+ 12186 12681
+ 0 12689
+ 12205 12685
+ 8 12691
= 12692 11
= 12691 0
+ 12186 12680
+ 12183 12695
+ 12205 12684
+ 12202 12697
= 12698 12223
+ 12205 12230
+ 12203 12239
= 12700 12701
* 130 1594
+ 12703 11
+ 12703 0
+ 8 12705
= 12704 12706
all 12707
spec 37 12186 2244
spec 12708 12184 12709
spec 12702 130 12710
refl 12696
law 12712
subst 12699 12695 12625 12711 12713
+ 12205 12223
+ 12202 12239
= 12715 12716
spec 12708 12183 12709
spec 12717 12680 12718
subst 12694 12696 12626 12714 12719
refl 12690
law 12721
subst 12693 12689 12626 12720 12722
+ 12205 11
+ 8 12239
= 12724 12725
spec 12708 0 12709
spec 12726 12681 12727
subst 12688 12690 12627 12723 12728
+ 130 12317
+ 12186 12730
+ 145 12320
+ 12205 12732
= 12733 12239
= 12732 0
+ 130 12316
+ 0 12736
+ 145 12319
+ 8 12738
= 12739 11
= 12738 0
+ 130 12184
+ 12183 12742
+ 145 12203
+ 12202 12744
= 12745 12223
spec 5692 12184 5693
refl 12743
law 12748
subst 12746 12742 12680 12747 12749
+ 145 12223
+ 12202 146
= 12751 12752
spec 5357 12183 5358
spec 12753 12184 12754
subst 12741 12743 12681 12750 12755
refl 12737
law 12757
subst 12740 12736 12681 12756 12758
spec 5352 12316 5359
subst 12735 12737 12682 12759 12760
refl 12731
law 12762
subst 12734 12730 12682 12761 12763
+ 12571 0
+ 12205 146
= 12765 12766
+ 12703 8
+ 12768 0
= 12769 12704
all 12770
spec 26 12186 2244
spec 12771 130 12772
spec 12767 12317 12773
subst 12679 12731 12683 12764 12774
subst 12679 12683 12627 12729 12775
refl 12675
law 12777
subst 12678 12674 12627 12776 12778
+ 12572 0
+ 12204 12765
= 12780 12781
spec 12248 12187 12249
spec 12782 12317 12783
subst 12624 12675 12628 12779 12784
subst 12624 12628 12578 12673 12785
refl 12620
law 12787
subst 12623 12619 12578 12786 12788
+ 12573 0
+ 20 12780
= 12790 12791
spec 12260 12188 12261
spec 12792 12317 12793
subst 12575 12620 12579 12789 12794
subst 12575 12579 12192 12618 12795
+ 12189 11948
+ 12573 12174
= 12798 12790
= 12174 0
* 12309 0
* 12313 8
= 12802 0
* 12308 0
+ 58 12804
* 12312 8
+ 1304 12806
= 12807 0
+ 0 12804
+ 8 12806
= 12810 11
= 12806 0
* 12182 0
+ 12813 568
* 12201 8
+ 12815 1106
= 12816 0
+ 12183 568
+ 12202 1106
= 12819 12223
= 1108 12522
spec 69 258 2244
spec 12821 0 12822
refl 12818
law 12824
subst 12820 568 12184 12823 12825
+ 0 1106
= 12816 12827
= 12815 0
* 145 12184
* 258 12203
= 12831 0
* 5723 258
* 12186 0
* 8 568
= 12834 12835
spec 89 0 2244
spec 88 145 12837
spec 12836 258 12838
* 601 258
* 566 832
= 12841 12522
= 568 12184
spec 69 145 2244
spec 12843 0 12844
refl 12840
law 12846
subst 12842 601 5723 12845 12847
= 0 12841
* 566 0
* 258 62
= 12850 12851
* 1106 0
* 832 62
= 12853 12854
all 12855
spec 89 145 2244
spec 12856 0 12857
spec 12852 258 12858
subst 12849 12840 12830 12859 12847
subst 12832 12840 12833 12848 12860
subst 12832 12833 12183 12839 12861
* 145 568
* 258 1106
= 12864 568
refl 12863
law 12866
subst 12865 568 12184 12823 12867
* 12201 0
* 258 1108
= 12869 12870
spec 12856 258 12857
spec 12871 0 12872
subst 12829 12863 12830 12868 12873
subst 12829 12830 12183 12862 12874
refl 12814
law 12876
subst 12828 12813 12183 12875 12877
subst 12817 12818 12316 12826 12878
* 12312 0
+ 12869 1108
= 12880 12881
* 12473 0
* 12242 0
+ 12884 62
= 12883 12885
all 12886
spec 83 12182 2244
spec 12887 258 12888
spec 12882 0 12889
subst 12812 12814 12316 12879 12890
refl 12809
law 12892
subst 12811 12804 12316 12891 12893
+ 0 12806
= 12807 12895
spec 59 0 2244
refl 12805
law 12898
subst 12896 58 0 12897 12899
subst 12808 12809 12317 12894 12900
* 12313 0
+ 58 12880
= 12902 12903
spec 4542 12308 4543
spec 12904 0 12905
subst 12803 12805 12317 12901 12906
= 12174 67
subst 12908 9801 12309 12554 12177
subst 12800 12801 12317 12907 12909
refl 12797
law 12911
subst 12799 11948 12317 12910 12912
+ 0 12174
= 12180 12914
= 12171 0
= 12171 5691
= 12170 0
= 12170 73
refl 12167
law 12920
subst 12919 9801 12309 12554 12921
subst 12918 12343 12196 12389 12922
refl 12168
law 12924
subst 12917 12167 12196 12923 12925
subst 12916 12226 12189 12264 12926
+ 12168 11948
refl 12928
law 12929
subst 12915 12168 12189 12927 12930
subst 12181 12797 12570 12913 12931
subst 12181 12570 12192 12796 12932
subst 12181 12192 12161 12569 12933
subst 12173 11948 20 12179 12934
subst 12166 12168 832 12169 12935
mp 12162 12163 12936
intro 12937
mp 12159 2244 12938
intro 12939
gen 12940
mp 12154 2244 12941
intro 12942
dne 12943
mp 12151 2244 12944
intro 12945
gen 12946
mp 350 12146 12947
intro 12948
dne 12949
mp 1567 12140 12950
intro 12951
intro 12952
intro 12953
gen 12954
gen 12955
gen 12956
gen 12957
gen 12958
mp 1577 12133 12959
intro 12960
* 1666 702
+ 130 12962
= 12963 0
* 8 130
* 0 12965
* 0 856
* 130 130
* 20 12968
* 0 12969
+ 20 856
+ 8 12971
+ 12970 12972
+ 12967 12973
+ 12966 12974
+ 67 12975
* 8 702
+ 12977 130
* 12978 256
+ 12979 20
= 0 12980
= 12980 0
+ 12970 12971
+ 12967 12983
+ 12966 12984
+ 67 12985
+ 12986 8
* 8 20
* 8 851
* 130 145
* 8 12990
* 145 145
* 130 12992
* 8 12993
+ 130 12990
+ 12994 12995
+ 12991 12996
+ 12989 12997
+ 12988 12998
+ 12999 20
= 13000 0
+ 12985 8
+ 67 13002
+ 12998 20
+ 12988 13004
+ 12988 0
= 13005 13006
= 13004 0
+ 12984 8
+ 12966 13009
+ 12997 20
+ 12989 13011
+ 12989 0
= 13012 13013
= 13011 0
+ 12983 8
+ 12967 13016
+ 12996 20
+ 12991 13018
+ 12991 0
= 13019 13020
= 13018 0
+ 12971 8
+ 12970 13023
+ 12995 20
+ 12994 13025
+ 12994 0
= 13026 13027
= 13025 0
+ 8 856
+ 20 13030
+ 130 28
+ 20 131
= 13032 13033
spec 6344 8 6345
spec 13034 856 13035
+ 856 8
+ 20 13037
+ 12990 20
+ 130 13039
= 13040 131
+ 12990 0
+ 0 12990
= 13042 13043
spec 18 856 2244
spec 13044 8 13045
refl 13038
law 13047
subst 13041 13037 13030 13046 13048
+ 12995 0
+ 130 13042
= 13050 13051
spec 6392 856 6393
spec 13052 8 13053
subst 13029 13038 13031 13049 13054
subst 13029 13031 12972 13036 13055
refl 13024
law 13057
subst 13028 13023 12972 13056 13058
+ 12996 0
+ 12994 13050
= 13060 13061
* 258 258
* 145 13063
* 20 13064
+ 13065 8
+ 13066 0
+ 13065 11
= 13067 13068
all 13069
spec 26 12970 2244
spec 13070 12971 13071
spec 13062 8 13072
subst 13022 13024 12973 13059 13073
refl 13017
law 13075
subst 13021 13016 12973 13074 13076
+ 12997 0
+ 12991 13060
= 13078 13079
* 20 12182
+ 13081 8
+ 13082 0
+ 13081 11
= 13083 13084
all 13085
spec 26 12967 2244
spec 13086 12983 13087
spec 13080 8 13088
subst 13015 13017 12974 13077 13089
refl 13010
law 13091
subst 13014 13009 12974 13090 13092
+ 12998 0
+ 12989 13078
= 13094 13095
* 130 258
* 20 13097
+ 13098 8
+ 13099 0
+ 13098 11
= 13100 13101
all 13102
spec 26 12966 2244
spec 13103 12984 13104
spec 13096 8 13105
subst 13008 13010 12975 13093 13106
refl 13003
law 13108
subst 13007 13002 12975 13107 13109
+ 12999 0
+ 12988 13094
= 13111 13112
+ 13037 0
+ 856 11
= 13114 13115
all 13116
spec 26 67 2244
spec 13117 12985 13118
spec 13113 8 13119
subst 13001 13003 12976 13110 13120
= 12980 45
= 12979 0
+ 12967 20
+ 67 13124
* 13125 6516
+ 12991 130
+ 12988 13127
* 13128 6591
= 13129 0
+ 67 12966
+ 13131 12984
+ 12988 12989
+ 13133 0
+ 12988 13013
= 13134 13135
spec 13117 12966 13118
spec 13136 12984 13137
* 67 6516
* 13124 6516
+ 13139 13140
* 12988 6591
* 13127 6591
+ 13142 13143
= 13144 0
+ 13131 13140
+ 13133 13143
= 13147 13134
= 13143 0
+ 12967 12970
+ 13150 12971
+ 12991 12994
+ 13152 0
+ 12991 13027
= 13153 13154
spec 13086 12970 13087
spec 13155 12971 13156
* 12967 6516
* 20 6516
+ 13158 13159
* 12991 6591
* 130 6591
+ 13161 13162
= 13163 0
+ 13150 13159
+ 13152 13162
= 13166 13153
= 13162 0
+ 12356 856
* 130 54
+ 13170 12990
= 13171 13043
spec 56 20 2244
refl 13169
law 13174
subst 13172 12356 20 13173 13175
* 130 374
+ 13170 453
= 13177 13178
* 145 11
+ 599 601
= 13180 13181
all 13182
spec 77 20 2244
spec 13183 54 13184
spec 13179 130 13185
subst 13168 13169 12971 13176 13186
refl 13165
law 13188
subst 13167 13159 12971 13187 13189
+ 0 13162
= 13163 13191
= 13161 0
* 12967 54
* 12967 130
+ 13194 13195
* 12991 54
* 12991 145
+ 13197 13198
= 13199 0
+ 12967 13195
+ 12991 13198
= 13202 13020
= 13198 0
* 856 130
* 0 13205
* 12990 145
* 8 13207
= 13208 62
* 12990 0
* 130 601
= 13210 13211
* 599 0
* 145 62
= 13213 13214
all 13215
spec 89 20 2244
spec 13216 130 13217
spec 13212 130 13218
refl 13206
law 13220
subst 13209 13205 12969 13219 13221
* 12991 0
* 8 13210
= 13223 13224
spec 88 856 12837
spec 13225 130 13226
subst 13204 13206 12970 13222 13227
refl 13201
law 13229
subst 13203 13195 12970 13228 13230
+ 0 13198
= 13199 13232
spec 56 12967 2244
refl 13196
law 13235
subst 13233 13194 12967 13234 13236
subst 13200 13201 13150 13231 13237
* 12991 374
+ 13197 13223
= 13239 13240
* 13081 11
* 13081 8
* 13081 0
+ 13243 13244
= 13242 13245
all 13246
spec 77 12967 2244
spec 13247 54 13248
spec 13241 130 13249
subst 13193 13196 13150 13238 13250
refl 13160
law 13252
subst 13192 13158 13150 13251 13253
subst 13164 13165 13151 13190 13254
* 13127 0
+ 13223 453
= 13256 13257
* 13082 0
+ 13244 62
= 13259 13260
all 13261
spec 83 12967 2244
spec 13262 20 13263
spec 13258 6516 13264
subst 13149 13160 13151 13255 13265
subst 13149 13151 12984 13157 13266
refl 13146
law 13268
subst 13148 13140 12984 13267 13269
+ 0 13143
= 13144 13271
= 13142 0
* 67 54
* 67 130
+ 13274 13275
* 12988 54
* 12988 145
+ 13277 13278
= 13279 0
+ 67 13275
+ 12988 13278
= 13282 13006
* 12988 0
* 8 73
= 13284 13285
spec 88 8 12837
spec 13286 130 13287
refl 13281
law 13289
subst 13283 13275 12966 13288 13290
+ 0 13278
= 13279 13292
spec 56 67 2244
refl 13276
law 13295
subst 13293 13274 67 13294 13296
subst 13280 13281 13131 13291 13297
* 12988 374
+ 13277 13284
= 13299 13300
* 856 11
* 856 8
* 856 0
+ 13303 13304
= 13302 13305
all 13306
spec 77 67 2244
spec 13307 54 13308
spec 13301 130 13309
subst 13273 13276 13131 13298 13310
refl 13141
law 13312
subst 13272 13139 13131 13311 13313
subst 13145 13146 13132 13270 13314
* 13128 0
+ 13284 13256
= 13316 13317
* 13037 0
+ 13304 62
= 13319 13320
all 13321
spec 83 67 2244
spec 13322 13124 13323
spec 13318 6516 13324
subst 13130 13141 13132 13315 13325
subst 13130 13132 12986 13138 13326
* 13125 279
* 13128 256
= 13329 13316
refl 13328
law 13331
subst 13330 279 6516 6668 13332
= 12979 6672
= 12978 0
+ 67 12967
+ 13336 20
+ 12988 12991
+ 13338 0
+ 12988 13020
= 13339 13340
spec 13117 12967 13118
spec 13341 20 13342
= 12978 5684
= 12977 0
* 0 13030
* 8 28
+ 12988 62
= 13347 13348
spec 76 8 12407
spec 13349 856 13350
= 12977 62
= 702 0
= 702 45
= 601 5723
spec 69 130 2244
spec 13355 20 13356
refl 1546
law 13358
subst 13354 668 856 13357 13359
subst 13353 13037 13030 13046 13360
refl 1549
law 13362
subst 13352 1546 13030 13361 13363
subst 13345 13346 13336 13351 13364
refl 1550
law 13366
subst 13344 1549 13336 13365 13367
subst 13335 13337 13125 13343 13368
refl 1551
law 13370
subst 13334 1550 13125 13369 13371
subst 13123 13328 13126 13333 13372
subst 13123 13126 12986 13327 13373
refl 1552
law 13375
subst 13122 1551 12986 13374 13376
subst 12982 12987 12976 13121 13377
subst 12981 1552 12976 13378 13376
+ 12970 13030
+ 12967 13380
+ 12966 13381
+ 67 13382
+ 20 13383
+ 20 12990
+ 12994 13385
+ 12991 13386
+ 12989 13387
+ 12988 13388
+ 130 13389
= 13390 0
+ 20 13382
+ 67 13392
+ 130 13388
+ 12988 13394
= 13395 13006
= 13394 0
+ 20 13381
+ 12966 13398
+ 130 13387
+ 12989 13400
= 13401 13013
= 13400 0
+ 20 13380
+ 12967 13404
+ 130 13386
+ 12991 13406
= 13407 13020
= 13406 0
+ 12970 13031
+ 130 13385
+ 12994 13411
= 13412 13027
refl 13410
law 13414
subst 13413 13031 12972 13036 13415
+ 130 13027
+ 12994 131
= 13417 13418
spec 6344 12970 6345
spec 13419 13030 13420
subst 13409 13410 12973 13416 13421
refl 13405
law 13423
subst 13408 13404 12973 13422 13424
+ 130 13020
+ 12991 131
= 13426 13427
spec 6344 12967 6345
spec 13428 13380 13429
subst 13403 13405 12974 13425 13430
refl 13399
law 13432
subst 13402 13398 12974 13431 13433
+ 130 13013
+ 12989 131
= 13435 13436
spec 6344 12966 6345
spec 13437 13381 13438
subst 13397 13399 12975 13434 13439
refl 13393
law 13441
subst 13396 13392 12975 13440 13442
+ 130 13006
+ 12988 131
= 13444 13445
spec 6344 67 6345
spec 13446 13382 13447
subst 13391 13393 12976 13443 13448
= 12963 131
= 12962 0
+ 0 8747
+ 54 13452
* 13453 13030
* 8 145
+ 8 13455
+ 54 13456
* 13457 13385
= 13458 0
+ 12966 13150
+ 67 13460
+ 13030 13461
+ 12989 13152
+ 12988 13463
+ 13385 13464
= 13465 0
+ 12970 856
+ 12967 13467
+ 12966 13468
+ 67 13469
+ 8 13470
+ 12994 12990
+ 12991 13472
+ 12989 13473
+ 12988 13474
+ 20 13475
= 13476 0
+ 8 13469
+ 67 13478
+ 20 13474
+ 12988 13480
= 13481 13006
= 13480 0
+ 8 13468
+ 12966 13484
+ 20 13473
+ 12989 13486
= 13487 13013
= 13486 0
+ 8 13467
+ 12967 13490
+ 20 13472
+ 12991 13492
= 13493 13020
+ 20 13027
+ 12994 28
= 13495 13496
spec 12600 12970 12601
spec 13497 856 13498
refl 13491
law 13500
subst 13494 13490 13380 13499 13501
+ 20 13020
+ 12991 28
= 13503 13504
spec 12600 12967 12601
spec 13505 13467 13506
subst 13489 13491 13381 13502 13507
refl 13485
law 13509
subst 13488 13484 13381 13508 13510
+ 20 13013
+ 12989 28
= 13512 13513
spec 12600 12966 12601
spec 13514 13468 13515
subst 13483 13485 13382 13511 13516
refl 13479
law 13518
subst 13482 13478 13382 13517 13519
+ 20 13006
+ 12988 28
= 13521 13522
spec 12600 67 12601
spec 13523 13469 13524
subst 13477 13479 13383 13520 13525
+ 856 13461
+ 8 13527
+ 12990 13464
+ 20 13529
= 13530 28
= 13529 0
+ 856 13460
+ 67 13533
+ 12990 13463
+ 12988 13535
= 13536 13006
= 13535 0
+ 856 13150
+ 12966 13539
+ 12990 13152
+ 12989 13541
= 13542 13013
= 13541 0
+ 856 12970
+ 12967 13545
+ 12990 12994
+ 12991 13547
= 13548 13020
spec 13044 12970 13045
refl 13546
law 13551
subst 13549 13545 13467 13550 13552
+ 12990 13020
+ 12991 13042
= 13554 13555
+ 12182 11
+ 12182 0
+ 8 13558
= 13557 13559
all 13560
spec 37 856 2244
spec 13561 12967 13562
spec 13556 12970 13563
subst 13544 13546 13468 13553 13564
refl 13540
law 13566
subst 13543 13539 13468 13565 13567
+ 12990 13013
+ 12989 13042
= 13569 13570
spec 13561 12966 13562
spec 13571 13150 13572
subst 13538 13540 13469 13568 13573
refl 13534
law 13575
subst 13537 13533 13469 13574 13576
+ 12990 13006
+ 12988 13042
= 13578 13579
spec 13561 67 13562
spec 13580 13460 13581
subst 13532 13534 13470 13577 13582
refl 13528
law 13584
subst 13531 13527 13470 13583 13585
+ 13385 0
+ 20 13042
= 13587 13588
spec 12260 856 12261
spec 13589 13461 13590
subst 13466 13528 13471 13586 13591
subst 13466 13471 13383 13526 13592
* 54 13030
* 13452 13030
+ 13594 13595
* 54 13385
* 13456 13385
+ 13597 13598
= 13599 0
+ 13030 13595
+ 13385 13598
= 13602 13587
= 13598 0
+ 12966 12970
+ 13336 13605
+ 12989 12994
+ 13338 13607
= 13608 0
+ 12967 13605
+ 67 13610
+ 12991 13607
+ 12988 13612
= 13613 13006
+ 12991 13013
+ 12989 13020
= 13615 13616
+ 13081 0
+ 8 13618
= 13084 13619
all 13620
spec 37 12967 2244
spec 13621 12966 13622
spec 13617 12970 13623
refl 13611
law 13625
subst 13614 13610 13460 13624 13626
spec 13341 13605 13342
subst 13609 13611 13461 13627 13628
* 8747 13030
+ 13346 13630
* 8 13385
* 13455 13385
+ 13632 13633
= 13634 0
+ 13336 13630
+ 13338 13633
= 13637 13339
= 13633 0
* 8747 8
* 8747 856
+ 13640 13641
* 13455 20
* 13455 12990
+ 13643 13644
= 13645 0
+ 12966 13641
+ 12989 13644
= 13648 13013
= 13644 0
* 130 856
* 0 13651
* 145 12990
* 8 13653
= 13654 62
= 13653 0
* 668 130
* 701 145
= 13658 5723
refl 13657
law 13660
subst 13659 668 856 13357 13661
= 0 13658
* 701 0
* 145 453
= 13664 13665
all 12852
spec 89 130 2244
spec 13667 20 13668
spec 13666 130 13669
subst 13663 13657 13651 13670 13661
subst 13656 13657 13205 13662 13671
subst 13656 13205 12969 13219 13672
refl 13652
law 13674
subst 13655 13651 12969 13673 13675
* 13455 0
* 8 601
= 13677 13678
spec 88 130 12837
spec 13679 856 13680
subst 13650 13652 12970 13676 13681
refl 13647
law 13683
subst 13649 13641 12970 13682 13684
+ 0 13644
= 13645 13686
= 13643 0
* 0 166
* 8 164
= 13690 62
spec 13355 8 13356
refl 13689
law 13693
subst 13691 166 12965 13692 13694
spec 13679 8 13680
subst 13688 13689 12966 13695 13696
refl 13642
law 13698
subst 13687 13640 12966 13697 13699
subst 13646 13647 13605 13685 13700
* 13455 28
+ 13643 13677
= 13702 13703
* 846 11
* 846 8
* 846 0
+ 13706 13707
= 13705 13708
all 13709
spec 77 8747 2244
spec 13710 8 13711
spec 13704 856 13712
subst 13639 13642 13605 13701 13713
refl 13636
law 13715
subst 13638 13630 13605 13714 13716
+ 0 13633
= 13634 13718
refl 13631
law 13720
subst 13719 13346 13336 13351 13721
subst 13635 13636 13606 13717 13722
* 13456 0
+ 62 13677
= 13724 13725
spec 82 8747 12433
spec 13726 13030 13727
subst 13604 13631 13606 13723 13728
subst 13604 13606 13461 13629 13729
refl 13601
law 13731
subst 13603 13595 13461 13730 13732
+ 0 13598
= 13599 13734
= 13597 0
* 54 856
+ 1304 13737
* 54 12990
+ 8730 13739
= 13740 0
+ 8 13737
+ 20 13739
= 13743 28
spec 59 856 2244
refl 13742
law 13746
subst 13744 13737 856 13745 13747
+ 0 13739
= 13740 13749
spec 59 8 2244
refl 13738
law 13752
subst 13750 1304 8 13751 13753
subst 13741 13742 13030 13748 13754
* 54 28
+ 8730 58
= 13756 13757
spec 4522 8 4523
spec 13758 856 13759
subst 13736 13738 13030 13755 13760
refl 13596
law 13762
subst 13735 13594 13030 13761 13763
subst 13600 13601 13462 13733 13764
* 13457 0
+ 58 13724
= 13766 13767
spec 4542 13452 4543
spec 13768 13030 13769
subst 13459 13596 13462 13765 13770
subst 13459 13462 13383 13593 13771
* 13453 1546
* 13457 702
= 13774 13766
refl 13773
law 13776
subst 13775 1546 13030 13361 13777
* 0 702
= 12962 13779
= 1666 0
+ 13452 54
+ 13456 54
= 13783 0
+ 54 8747
+ 0 13785
spec 5605 8747 5607
+ 8747 54
+ 0 13788
+ 13455 54
+ 8 13790
= 13791 11
+ 13455 0
+ 0 13455
= 13793 13794
spec 18 8747 2244
spec 13795 54 13796
refl 13789
law 13798
subst 13792 13788 13785 13797 13799
+ 13456 0
+ 8 13793
= 13801 13802
spec 25 8747 5668
spec 13803 54 13804
subst 13784 13789 13786 13800 13805
subst 13784 13786 13453 13787 13806
s 13452
= 0 13783
+ 13452 1
s 13810
+ 13456 1
s 13812
= 13813 211
add0 13452
law 13815
refl 13811
law 13817
subst 13814 13810 13452 13816 13818
addS 13452 1
law 13820
subst 13784 13811 13808 13819 13821
refl 13782
law 13823
subst 13809 13782 13808 13822 13824
= 1666 211
= 264 0
* 6516 0
* 6591 8
= 13829 0
+ 58 453
+ 1304 599
= 13832 0
+ 0 453
+ 8 599
= 13835 11
spec 13355 0 13356
refl 13834
law 13838
subst 13836 453 8747 13837 13839
+ 0 599
= 13832 13841
refl 13831
law 13843
subst 13842 58 0 12897 13844
subst 13833 13834 13452 13840 13845
* 6591 0
+ 58 601
= 13847 13848
spec 4542 130 4543
spec 13849 0 13850
subst 13830 13831 13452 13846 13851
= 264 67
refl 284
law 13854
subst 13853 279 6516 6668 13855
subst 13827 13828 13452 13852 13856
refl 1545
law 13858
subst 13826 284 13452 13857 13859
subst 13781 13808 13782 13825 13860
subst 13781 13782 13453 13807 13861
refl 1547
law 13863
subst 13780 1545 13453 13862 13864
subst 13451 13773 13454 13778 13865
subst 13451 13454 13383 13772 13866
refl 1548
law 13868
subst 13450 1547 13383 13867 13869
subst 12964 13384 12976 13449 13870
subst 12964 12976 1552 13379 13871
gen 13872
gen 13873
gen 13874
gen 13875
mp 1557 12961 13876
intro 13877
imp 431 11725
all 13879
imp 13880 92
all 13881
imp 13882 92
imp 222 13883
all 13884
spec 13884 0 2244
spec 110 0 2244
mp 110 13886 13887
intro 13888
imp 296 11725
all 13890
imp 13891 92
all 13892
imp 13893 92
imp 252 13894
imp 13884 13895
all 13896
= 10 1
imp 13898 92
all 13899
imp 13900 92
imp 13901 1535
all 13902
imp 13903 92
all 13904
imp 13905 92
imp 115 13906
ind 13884
* 9 130
s 13909
* 13910 0
* 312 1
s 13912
= 13911 13913
imp 13914 92
all 13915
imp 13916 92
imp 13901 13917
all 13918
spec 13904 1 2244
spec 199 0 2244
imp 115 204
imp 11071 13922
= 696 20
imp 13924 92
all 13925
imp 13926 92
imp 126 11100
imp 13927 13928
all 13929
spec 143 211 2244
spec 13930 1 13931
spec 13923 0 13932
mp 13901 13933 2244
spec 115 0 2244
mp 115 13934 13935
mp 198 13921 13936
intro 13937
dne 13938
intro 13939
gen 13940
mp 13919 13920 13941
intro 13942
intro 13943
mp 13907 13908 13944
spec 11664 8 11665
mp 120 13946 11667
mp 252 13947 2244
mp 222 2244 13948
= 10 256
imp 13950 92
all 13951
imp 13952 92
* 7812 20
s 13954
= 11733 13955
imp 13956 92
all 13957
imp 13958 92
imp 13953 13959
all 13960
imp 13961 92
all 13962
imp 13963 92
* 1495 8
= 13965 11949
imp 13966 92
all 13967
imp 13968 92
imp 13969 92
all 13970
= 131 130
imp 13972 92
all 13973
imp 13974 92
* 1589 8
= 13976 11961
imp 13977 92
all 13978
imp 13979 92
imp 13980 92
all 13981
imp 13982 92
imp 667 13983
imp 11887 13984
imp 11176 13985
imp 1076 13986
imp 10749 11223
imp 425 13988
all 13989
* 1685 8
s 11987
= 13991 13992
imp 13993 92
all 13994
imp 13995 92
imp 13996 92
all 13997
imp 13998 92
imp 252 13999
imp 11304 14000
imp 13990 14001
imp 11219 14002
all 14003
= 374 1594
imp 14005 92
all 14006
imp 14007 92
= 62 1334
imp 14009 92
all 14010
imp 14011 92
imp 1487 14012
imp 425 14013
all 14014
* 1717 8
* 7717 0
s 14017
= 14016 14018
imp 14019 92
all 14020
imp 14021 92
imp 14022 92
all 14023
imp 14024 92
imp 252 14025
imp 794 14026
imp 14015 14027
imp 14008 14028
all 14029
all 14030
spec 1511 130 2244
spec 14031 20 14032
spec 14004 20 14033
spec 13987 8 14034
mp 760 14035 2244
mp 1490 14036 2244
spec 110 20 2244
mp 13975 14037 14038
mp 1036 14039 2244
= 10 259
imp 14041 92
all 14042
imp 14043 92
* 7883 20
s 14045
= 12101 14046
imp 14047 92
all 14048
imp 14049 92
imp 14044 14050
all 14051
imp 14052 92
all 14053
imp 14054 92
= 10 2131
imp 14056 92
all 14057
imp 14058 92
* 11446 0
* 7940 20
s 14061
= 14060 14062
imp 14063 92
all 14064
imp 14065 92
imp 14059 14066
all 14067
imp 14068 92
all 14069
imp 14070 92
* 145 14046
+ 14072 20
* 7883 14073
s 14074
= 12101 14075
imp 14076 92
all 14077
imp 14078 92
imp 14044 14079
all 14080
* 20 11949
+ 14082 0
spec 14069 14083 2244
* 1717 0
= 14085 8
imp 14086 92
all 14087
imp 14088 92
s 12174
* 11787 14090
* 130 14090
+ 14092 8
* 7812 14093
s 14094
= 0 14075
* 7883 0
s 14097
* 145 14098
+ 14099 0
* 7883 14100
s 14101
* 12071 14098
= 14102 14103
* 7940 0
s 14105
* 8 14106
+ 14107 0
* 7940 14108
s 14109
* 7940 8
s 14111
* 14112 14106
= 14110 14113
all 14114
spec 1522 7812 2244
spec 14115 130 14116
spec 14104 8 14117
refl 14095
law 14119
subst 14096 14095 14091 14118 14120
imp 4942 92
* 12071 14046
= 12101 14123
imp 14124 92
all 14125
imp 14126 92
* 7940 258
s 14128
= 14085 14129
imp 14130 92
all 14131
imp 14132 92
* 14129 8
= 14085 14134
imp 14135 92
all 14136
imp 14137 92
imp 14133 14138
= 12031 20
imp 14140 92
all 14141
imp 14142 92
= 12031 72
imp 14144 92
all 14145
imp 14146 92
imp 14143 14147
all 14148
* 211 832
s 14150
spec 902 14151 2244
spec 14149 11787 14152
spec 14139 14090 14153
= 14060 14129
imp 14155 92
all 14156
imp 14157 92
imp 12098 14158
spec 14159 0 2244
spec 228 0 2244
spec 227 145 14161
spec 496 0 2244
spec 495 145 14163
mp 14044 14164 2244
mp 10620 14162 14165
mp 14122 14166 2244
mp 710 14160 14167
mp 12105 14154 14168
mp 14127 2244 14169
intro 14170
* 7940 130
s 14172
* 14129 14173
= 14060 14174
imp 14175 92
all 14176
imp 14177 92
subst 922 0 145 2244 3593
* 2131 1334
s 14180
* 14181 0
= 14182 8
imp 14183 92
all 14184
imp 14185 92
* 14090 11787
= 0 14123
* 12071 0
* 0 12071
= 14189 14190
spec 69 11787 2244
spec 14191 14090 14192
refl 14091
law 14194
subst 14188 14091 14187 14193 14195
* 10488 0
= 14197 14046
imp 14198 92
all 14199
imp 14200 92
= 14182 14173
imp 14202 92
all 14203
imp 14204 92
* 14173 8
= 14182 14206
imp 14207 92
all 14208
imp 14209 92
imp 14205 14210
* 2352 1355
s 14212
* 14213 0
= 14214 20
imp 14215 92
all 14216
imp 14217 92
= 14214 72
imp 14219 92
all 14220
imp 14221 92
imp 14218 14222
all 14223
spec 902 10459 2244
spec 14224 14090 14225
spec 14211 11787 14226
* 10459 20
= 14228 14090
spec 14199 20 2244
mp 14229 14230 2244
intro 14231
mp 14201 14227 14232
subst 14186 14187 14091 14196 14233
subst 14178 145 0 14179 14234
mp 14127 2244 14235
intro 14236
mp 14122 14171 14237
intro 14238
dne 14239
subst 14089 14091 14095 14121 14240
intro 14241
gen 14242
mp 14081 14084 14243
intro 14244
mp 14071 2244 14245
intro 14246
gen 14247
mp 13968 2244 14248
intro 14249
dne 14250
mp 14055 2244 14251
intro 14252
gen 14253
mp 13971 14040 14254
intro 14255
dne 14256
mp 13964 2244 14257
intro 14258
gen 14259
mp 13882 13949 14260
intro 14261
dne 14262
intro 14263
intro 14264
gen 14265
mp 13897 13945 14266
mp 13885 13889 14267
intro 14268
intro 14269
gen 14270
gen 14271
mp 1544 13878 14272
intro 14273
s 166
* 20 14275
+ 14276 8
* 130 14277
s 14278
= 14279 0
* 20 20
* 8 14281
* 0 14282
* 0 20
+ 14284 12988
+ 14283 14285
+ 54 14286
s 668
* 14288 14275
= 0 14289
= 14289 0
+ 54 12988
+ 54 14284
* 14292 14293
+ 54 856
+ 54 12965
* 14295 14296
= 14297 0
+ 14283 12988
+ 14293 14299
* 8 12969
+ 14301 856
+ 14296 14302
= 14303 0
+ 14284 14299
+ 54 14305
+ 12965 14302
+ 54 14307
= 14308 374
+ 14301 0
+ 12965 14310
+ 12965 0
+ 14301 14312
= 14311 14313
+ 851 11
+ 851 0
+ 8 14316
= 14315 14317
all 14318
spec 37 14284 2244
spec 14319 14283 14320
spec 14314 12988 14321
refl 14306
law 14323
subst 14309 14305 14286 14322 14324
+ 14296 0
+ 54 14312
= 14326 14327
spec 4484 14284 4485
spec 14328 14299 14329
subst 14304 14306 14287 14325 14330
* 54 14293
* 12988 14293
+ 14332 14333
* 54 14296
* 856 14296
+ 14335 14336
= 14337 0
+ 14293 14333
+ 14296 14336
= 14340 14326
= 14336 0
+ 12988 14283
+ 856 0
+ 0 856
= 14344 14345
spec 18 12988 2244
spec 14346 14283 14347
* 12988 14284
+ 13277 14349
* 856 54
* 856 12965
+ 14351 14352
= 14353 0
+ 12988 14349
+ 856 14352
= 14356 14344
= 14352 0
* 0 14281
* 8 14359
* 8 12968
* 20 14361
= 14362 0
* 67 14281
spec 13286 14281 13287
* 62 14281
* 72 12968
* 0 12968
= 14367 14368
= 73 14284
spec 69 8 2244
spec 14370 0 14371
refl 14366
law 14373
subst 14369 62 67 14372 14374
= 0 14367
* 166 0
* 130 62
= 14377 14378
all 14379
spec 89 8 2244
spec 14380 0 14381
spec 87 14281 14382
subst 14376 14366 14360 14383 14374
subst 14363 14366 14364 14375 14384
subst 14363 14364 14283 14365 14385
* 20 14284
* 8 14387
* 130 12965
* 20 14389
= 14390 73
= 14389 0
* 14284 20
* 12965 0
* 8 453
= 14394 14395
spec 88 20 12837
spec 14396 20 14397
* 73 20
* 166 130
= 14400 8747
= 453 8747
spec 69 20 2244
spec 14402 0 14403
refl 14399
law 14405
subst 14401 73 14284 14404 14406
= 0 14400
spec 13216 0 13217
spec 14379 20 14409
subst 14408 14399 14387 14410 14406
subst 14392 14399 14393 14407 14411
subst 14392 14393 14359 14398 14412
refl 14388
law 14414
subst 14391 14387 14359 14413 14415
* 20 453
= 13304 14417
spec 14380 20 14381
spec 14418 14284 14419
subst 14358 14388 14360 14416 14420
subst 14358 14360 14283 14386 14421
refl 14355
law 14423
subst 14357 14349 14283 14422 14424
+ 0 14352
= 14353 14426
spec 56 12988 2244
refl 14350
law 14429
subst 14427 13277 12988 14428 14430
subst 14354 14355 14343 14425 14431
* 856 374
+ 14351 13304
= 14433 14434
* 12990 11
* 12990 8
+ 14437 13210
= 14436 14438
all 14439
spec 77 12988 2244
spec 14440 54 14441
spec 14435 14284 14442
subst 14342 14350 14343 14432 14443
subst 14342 14343 14299 14348 14444
refl 14339
law 14446
subst 14341 14333 14299 14445 14447
+ 0 14336
= 14337 14449
= 14335 0
* 54 14284
+ 4498 14452
* 54 12965
+ 4498 14454
= 14455 0
+ 54 14452
+ 54 14454
= 14458 374
spec 59 14284 2244
refl 14457
law 14461
subst 14459 14452 14284 14460 14462
+ 0 14454
= 14455 14464
refl 14453
law 14466
subst 14465 4498 54 4511 14467
subst 14456 14457 14293 14463 14468
spec 4518 14284 4524
subst 14451 14453 14293 14469 14470
refl 14334
law 14472
subst 14450 14332 14293 14471 14473
subst 14338 14339 14300 14448 14474
* 14295 0
+ 58 13304
= 14476 14477
spec 4542 12988 4543
spec 14478 14293 14479
subst 14298 14334 14300 14475 14480
subst 14298 14300 14287 14331 14481
* 14292 1513
* 14295 14275
= 14484 14476
= 14275 0
+ 14284 54
+ 0 12965
= 14312 14488
spec 18 14284 2244
spec 14489 54 14490
s 14284
+ 12965 54
= 0 14493
= 14493 0
+ 14284 1
s 14496
+ 12965 1
s 14498
= 14499 211
add0 14284
law 14501
refl 14497
law 14503
subst 14500 14496 14284 14502 14504
addS 14284 1
law 14506
subst 14495 14497 14492 14505 14507
refl 14487
law 14509
subst 14494 14487 14492 14508 14510
= 14275 211
refl 1513
law 14513
subst 14512 73 14284 14404 14514
subst 14486 14492 14487 14511 14515
subst 14486 14487 14293 14491 14516
refl 14483
law 14518
subst 14485 1513 14293 14517 14519
* 0 14275
= 14289 14521
= 14288 0
+ 12988 54
spec 14346 54 14347
s 12988
+ 856 54
= 0 14527
= 14527 0
+ 12988 1
s 14530
+ 856 1
s 14532
= 14533 211
add0 12988
law 14535
refl 14531
law 14537
subst 14534 14530 12988 14536 14538
addS 12988 1
law 14540
subst 14529 14531 14526 14539 14541
refl 14524
law 14543
subst 14528 14524 14526 14542 14544
= 14288 211
spec 14402 8 14403
refl 1518
law 14548
subst 14546 72 12988 14547 14549
subst 14523 14526 14524 14545 14550
subst 14523 14524 14292 14525 14551
refl 1519
law 14553
subst 14522 1518 14292 14552 14554
subst 14291 14483 14294 14520 14555
subst 14291 14294 14287 14482 14556
subst 14290 1519 14287 14557 14554
+ 14286 54
+ 12965 856
+ 14301 14560
+ 14561 54
= 14562 0
+ 54 14285
+ 14283 14564
+ 14301 374
+ 54 14310
= 14566 14567
* 20 12993
+ 14569 11
+ 14569 0
+ 8 14571
= 14570 14572
all 14573
spec 37 14283 2244
spec 14574 54 14575
spec 14568 14285 14576
+ 14285 54
+ 14283 14578
+ 14560 54
+ 14301 14580
= 14581 14310
= 14580 0
+ 14284 14292
+ 12965 374
= 14585 14327
spec 14319 54 14320
spec 14586 12988 14587
+ 14284 14524
+ 12965 14527
= 14590 14312
refl 14589
law 14592
subst 14591 14524 14292 14525 14593
+ 14560 0
+ 12965 14344
= 14595 14596
+ 851 8
+ 14598 0
= 14599 14315
all 14600
spec 26 14284 2244
spec 14601 12988 14602
spec 14597 54 14603
subst 14583 14589 14584 14594 14604
subst 14583 14584 14564 14588 14605
refl 14579
law 14607
subst 14582 14578 14564 14606 14608
+ 14561 0
+ 14301 14595
= 14610 14611
+ 14569 8
+ 14613 0
= 14614 14570
all 14615
spec 26 14283 2244
spec 14616 14285 14617
spec 14612 54 14618
subst 14563 14579 14565 14609 14619
subst 14563 14565 14287 14577 14620
s 14286
= 0 14562
+ 14286 1
s 14624
+ 14561 1
s 14626
= 14627 211
add0 14286
law 14629
refl 14625
law 14631
subst 14628 14624 14286 14630 14632
addS 14286 1
law 14634
subst 14563 14625 14622 14633 14635
refl 14559
law 14637
subst 14623 14559 14622 14636 14638
= 14279 211
= 14278 0
* 0 12988
+ 14642 8
+ 0 14643
* 20 14644
* 8 856
+ 14646 20
+ 8 14647
* 130 14648
= 14649 0
* 20 14643
+ 73 14651
* 130 14647
+ 166 14653
= 14654 0
+ 14284 14651
+ 12965 14653
= 14657 14312
= 14653 0
* 20 14642
+ 14660 72
* 130 14646
+ 14662 668
= 14663 0
+ 14283 72
+ 14301 668
= 14666 14310
refl 14665
law 14668
subst 14667 72 12988 14547 14669
+ 0 668
= 14663 14671
= 14662 0
* 20 12988
* 0 14674
* 8 13651
= 14676 62
= 13651 0
* 12988 20
spec 14418 20 14419
* 72 20
= 13657 8747
refl 14681
law 14683
subst 14682 72 12988 14547 14684
= 0 13657
* 130 73
= 809 14687
spec 13216 8 13217
spec 14688 20 14689
subst 14686 14681 14674 14690 14684
subst 14678 14681 14679 14685 14691
subst 14678 14679 14282 14680 14692
refl 14675
law 14694
subst 14677 14674 14282 14693 14695
* 14284 12988
spec 14396 12988 14397
* 73 12988
* 166 856
= 14700 12967
refl 14699
law 14702
subst 14701 73 14284 14404 14703
= 0 14700
spec 14379 12988 14409
subst 14705 14699 14660 14706 14703
subst 14673 14699 14697 14704 14707
subst 14673 14697 14675 14698 14708
subst 14673 14675 14283 14696 14709
refl 14661
law 14711
subst 14672 14660 14283 14710 14712
subst 14664 14665 14299 14670 14713
+ 14646 0
* 130 14715
+ 14662 453
= 14716 14717
spec 13183 14642 13184
spec 14718 8 14719
subst 14659 14661 14299 14714 14720
refl 14656
law 14722
subst 14658 14651 14299 14721 14723
+ 0 14653
= 14654 14725
refl 14652
law 14727
subst 14726 73 14284 14404 14728
subst 14655 14656 14305 14724 14729
spec 13183 0 13184
spec 12369 14643 14731
subst 14650 14652 14305 14730 14732
subst 14650 14305 14286 14322 14733
= 14278 453
= 14277 0
+ 14643 0
+ 14647 8
= 14738 0
+ 14642 16
+ 14646 11
+ 8 14715
= 14741 14742
* 20 12990
+ 14744 11
+ 14744 0
+ 8 14746
= 14745 14747
all 14748
spec 37 14642 2244
spec 14749 0 14750
spec 14743 8 14751
+ 14642 11
+ 14646 21
= 14754 14715
refl 14753
law 14756
subst 14755 11 16 12559 14757
+ 14647 0
+ 14646 28
= 14759 14760
+ 14744 8
+ 14762 0
= 14763 14745
all 14764
spec 26 14642 2244
spec 14765 8 14766
spec 14761 0 14767
subst 14739 14753 14740 14758 14768
subst 14739 14740 14644 14752 14769
= 14277 16
= 14276 0
* 8 14293
* 20 14296
= 14774 0
+ 8 14642
spec 11700 14642 11701
* 8 14284
+ 12353 14778
* 20 12965
+ 12356 14780
= 14781 0
+ 8 14778
+ 20 14780
= 14784 28
= 14780 0
* 67 20
spec 13286 20 13287
* 62 20
* 72 130
= 14790 8747
refl 14789
law 14792
subst 14791 62 67 14372 14793
= 0 14790
spec 87 20 14382
subst 14795 14789 14778 14796 14793
subst 14786 14789 14787 14794 14797
subst 14786 14787 14642 14788 14798
refl 14783
law 14800
subst 14785 14778 14642 14799 14801
+ 0 14780
= 14781 14803
refl 14779
law 14805
subst 14804 12353 8 12379 14806
subst 14782 14783 14776 14802 14807
spec 12386 14284 12387
subst 14775 14779 14776 14808 14809
subst 14775 14776 14643 14777 14810
= 14276 73
refl 1514
law 14813
subst 14812 1513 14293 14517 14814
subst 14772 14773 14643 14811 14815
refl 1515
law 14817
subst 14771 1514 14643 14816 14818
subst 14736 14737 14644 14770 14819
refl 1516
law 14821
subst 14735 1515 14644 14820 14822
subst 14641 14645 14286 14734 14823
refl 1517
law 14825
subst 14640 1516 14286 14824 14826
subst 14280 14622 14559 14639 14827
subst 14280 14559 14287 14621 14828
subst 14280 14287 1519 14558 14829
gen 14830
gen 14831
gen 14832
mp 1523 14274 14833
intro 14834
* 7541 8
* 10459 0
s 14837
= 14836 14838
imp 14839 92
all 14840
imp 14841 92
imp 14842 92
all 14843
imp 14844 92
= 61 258
imp 14846 92
all 14847
spec 11175 211 2244
spec 378 0 2244
mp 378 14849 14850
= 131 145
imp 14852 92
all 14853
imp 14854 92
imp 1636 204
imp 764 14856
spec 13930 20 13931
spec 14857 130 14858
+ 211 8
= 14860 20
spec 429 8 2244
+ 9 20
= 14863 0
+ 54 16
+ 186 8
= 0 14866
= 14866 0
+ 9014 8
= 14869 0
+ 54 21
= 14871 374
refl 4482
law 14873
subst 14872 11 16 12559 14874
+ 9014 0
= 14876 8973
spec 4484 8 4485
spec 14877 0 14878
subst 14870 4482 14865 14875 14879
= 14866 16
= 186 0
spec 11700 54 11701
= 0 9017
= 9017 0
s 8954
= 14886 211
add0 8
law 14888
refl 8992
law 14890
subst 14887 8953 8 14889 14891
addS 8 1
law 14893
subst 14885 8992 9 14892 14894
refl 8988
law 14896
subst 14884 8988 9 14895 14897
subst 14882 8988 4480 14883 14898
refl 10
law 14900
subst 14881 9 4480 14899 14901
subst 14868 4481 14865 14880 14902
subst 14867 10 14865 14903 14901
+ 374 8
spec 4484 0 4485
spec 4483 8 14906
= 14863 45
refl 14860
law 14909
subst 14908 211 374 9005 14910
subst 14864 14905 14865 14907 14911
subst 14864 14865 10 14904 14912
subst 14864 10 20 2244 14913
mp 14861 14862 14914
intro 14915
mp 431 14859 14916
mp 14855 14917 2244
mp 667 14851 14918
* 3258 8
s 14197
= 14920 14921
imp 14922 92
all 14923
imp 14924 92
imp 14925 92
all 14926
imp 14927 92
* 7541 0
* 7540 7540
* 7540 14930
s 14931
= 14929 14932
imp 14933 92
all 14934
= 374 7540
imp 14936 92
all 14937
imp 14938 92
spec 1475 1491 2244
= 374 264
imp 14941 92
all 14942
imp 14943 92
imp 425 14944
imp 11895 14945
spec 1448 186 2244
spec 14946 258 14947
mp 11891 14948 11926
mp 11219 14949 2244
mp 14939 14940 14950
* 8054 8
s 14182
= 14952 14953
imp 14954 92
all 14955
imp 14956 92
imp 14957 92
all 14958
imp 14959 92
* 256 20
* 256 3257
* 14961 14962
+ 14963 8
* 3258 14964
= 14965 14921
imp 14966 92
all 14967
imp 14968 92
* 279 7540
* 8690 14970
+ 14971 0
spec 14958 14972 2244
* 7541 14972
* 10459 14971
s 14975
= 14974 14976
spec 14967 14971 2244
= 14965 0
* 7541 14971
+ 14980 14929
* 3258 14963
+ 14982 14920
= 14983 0
+ 14980 14932
* 3257 3257
* 3257 14986
s 14987
+ 14982 14988
= 14989 0
* 1588 14971
s 14991
+ 14980 14992
* 3492 14963
s 14994
+ 14982 14995
= 14996 0
+ 7541 1588
* 14998 14971
s 14999
+ 3258 3492
* 15001 14963
s 15002
* 0 14963
s 15004
= 15003 15005
= 0 10488
= 10488 0
+ 279 186
* 15009 832
s 15010
+ 256 279
* 15012 1594
s 15013
= 15014 0
+ 7540 1588
s 15016
= 0 15001
+ 3258 0
+ 3257 0
s 15020
= 15019 15021
spec 14 7540 2244
spec 15022 1588 15023
refl 14998
law 15025
subst 15018 14998 15017 15024 15026
= 15014 211
* 15012 0
+ 267 284
= 15029 15030
+ 259 8
* 15032 0
+ 7103 62
= 15033 15034
all 15035
spec 83 279 2244
spec 15036 186 15037
spec 15031 832 15038
refl 15011
law 15040
subst 15028 15010 15016 15039 15041
subst 15015 15017 14998 15027 15042
* 0 1594
s 15044
= 10488 15045
+ 279 20
s 15047
= 0 15012
addS 279 20
law 15050
refl 15009
law 15052
subst 15049 15009 15048 15051 15053
= 259 211
+ 256 130
= 0 15056
refl 15047
law 15058
subst 15057 15047 145 2244 15059
refl 256
law 15061
subst 15055 145 15047 15060 15062
subst 12524 15048 15009 15054 15063
refl 10459
law 15065
subst 15046 256 15009 15064 15066
subst 15008 15011 14998 15043 15067
subst 15007 10459 14998 15068 15066
refl 15000
law 15070
subst 15006 14998 10459 15069 15071
+ 14980 14991
s 15073
+ 14982 14994
s 15075
= 15076 211
= 0 15002
* 15001 0
* 3258 0
* 3492 0
+ 15080 15081
= 15079 15082
+ 8054 8
* 15084 0
* 8054 0
+ 15086 62
= 15085 15087
all 15088
spec 83 7541 2244
spec 15089 1588 15090
spec 15083 14971 15091
refl 14999
law 15093
subst 15078 14999 15073 15092 15094
refl 15074
law 15096
subst 15077 15073 14999 15095 15097
addS 14980 14991
law 15099
subst 14997 15074 15000 15098 15100
subst 14997 15000 14976 15072 15101
+ 14982 211
= 14989 15103
= 0 14994
= 14994 0
* 186 8690
* 832 14970
* 15107 15108
* 1594 14962
* 0 15110
= 15111 14987
* 279 14961
= 0 15113
= 15113 0
* 186 8
* 279 15116
* 279 20
* 256 15118
= 15119 267
refl 15117
law 15121
subst 15120 15116 832 2244 15122
+ 14646 12965
+ 12988 15124
+ 8 15125
= 0 15119
= 15119 0
+ 8 12988
* 6516 15129
* 6591 12971
= 15131 0
+ 15129 15124
+ 12971 0
+ 20 14344
= 15134 15135
spec 12260 12988 12261
spec 15136 15124 15137
* 54 15129
* 130 15129
+ 15139 15140
* 54 12971
* 145 12971
+ 15142 15143
= 15144 0
+ 15129 15140
+ 12971 15143
= 15147 15134
= 15143 0
+ 12965 14646
+ 0 851
= 14316 15151
spec 18 12965 2244
spec 15152 14646 15153
* 130 12988
+ 166 15155
* 145 856
+ 164 15157
= 15158 0
+ 12965 15155
+ 851 15157
= 15161 14316
= 15157 0
* 8 668
* 20 701
= 15165 73
refl 15164
law 15167
subst 15166 668 856 13357 15168
* 12965 20
* 851 0
* 20 601
= 15171 15172
spec 14380 130 14381
spec 15173 20 15174
* 166 20
* 164 130
= 15177 8747
refl 15176
law 15179
subst 15178 166 12965 13692 15180
= 0 15177
* 164 0
* 145 73
= 15183 15184
spec 13667 8 13668
spec 15185 20 15186
subst 15182 15176 15155 15187 15180
subst 15163 15176 15170 15181 15188
subst 15163 15170 15164 15175 15189
subst 15163 15164 14646 15169 15190
refl 15160
law 15192
subst 15162 15155 14646 15191 15193
+ 0 15157
= 15158 15195
refl 15156
law 15197
subst 15196 166 12965 13692 15198
subst 15159 15160 15150 15194 15199
* 145 28
+ 164 601
= 15201 15202
* 258 11
+ 566 568
= 15204 15205
all 15206
spec 77 130 2244
spec 15207 8 15208
spec 15203 12988 15209
subst 15149 15156 15150 15200 15210
subst 15149 15150 15124 15154 15211
refl 15146
law 15213
subst 15148 15140 15124 15212 15214
+ 0 15143
= 15144 15216
= 15142 0
* 54 12988
+ 1304 15219
+ 8730 13737
= 15221 0
+ 8 15219
+ 20 13737
= 15224 28
spec 59 12988 2244
refl 15223
law 15227
subst 15225 15219 12988 15226 15228
+ 0 13737
= 15221 15230
refl 15220
law 15232
subst 15231 1304 8 13751 15233
subst 15222 15223 15129 15229 15234
spec 13758 12988 13759
subst 15218 15220 15129 15235 15236
refl 15141
law 15238
subst 15217 15139 15129 15237 15239
subst 15145 15146 15133 15215 15240
spec 13849 15129 13850
subst 15132 15141 15133 15241 15242
subst 15132 15133 15126 15138 15243
* 6516 15116
* 6591 15118
= 15246 13847
= 15118 0
* 9014 8
* 6516 20
= 15250 0
+ 1304 72
+ 8730 668
= 15253 0
+ 8 72
+ 20 668
= 15256 28
refl 15255
law 15258
subst 15257 72 12988 14547 15259
= 15253 14671
refl 15252
law 15262
subst 15261 1304 8 13751 15263
subst 15254 15255 15129 15260 15264
= 13828 13831
spec 4542 20 4543
spec 15266 8 15267
subst 15251 15252 15129 15265 15268
= 15118 14284
= 279 0
= 0 6519
= 6519 0
= 6653 211
add0 20
law 15275
refl 14886
law 15277
subst 15274 8954 20 15276 15278
addS 20 1
law 15280
subst 15273 14886 186 15279 15281
refl 9017
law 15283
subst 15272 9017 186 15282 15284
subst 15271 9017 9014 9021 15285
refl 15116
law 15287
subst 15270 186 9014 15286 15288
subst 15248 15249 15129 15269 15289
refl 15245
law 15291
subst 15247 15116 15129 15290 15292
* 0 15118
= 15119 15294
subst 15295 279 6516 6668 15122
subst 15128 15245 15130 15293 15296
subst 15128 15130 15126 15244 15297
subst 15127 15117 15126 15298 15122
+ 8 12965
* 9014 15300
+ 20 851
* 6516 15302
= 15303 0
+ 12988 14646
+ 15300 15305
+ 856 14744
+ 15302 15307
= 15308 0
+ 12965 15305
+ 8 15310
+ 851 15307
+ 20 15312
= 15313 28
= 15312 0
+ 12988 15150
+ 851 14744
+ 856 15317
= 15318 14344
refl 15316
law 15320
subst 15319 15150 15124 15154 15321
+ 851 14344
+ 856 14316
= 15323 15324
+ 13097 11
+ 13097 0
+ 8 15327
= 15326 15328
all 15329
spec 37 12965 2244
spec 15330 12988 15331
spec 15325 14646 15332
subst 15315 15316 15125 15322 15333
refl 15311
law 15335
subst 15314 15310 15125 15334 15336
+ 15302 0
+ 20 14316
= 15338 15339
spec 12260 12965 12261
spec 15340 15305 15341
subst 15309 15311 15126 15337 15342
* 54 15300
* 20 15300
+ 15344 15345
* 54 15302
* 130 15302
+ 15347 15348
= 15349 0
+ 15300 15345
+ 15302 15348
= 15352 15338
= 15348 0
+ 72 14780
* 130 851
+ 668 15356
= 15357 0
+ 12988 14780
+ 856 15356
= 15360 14344
= 15356 0
* 12988 130
spec 14418 130 14419
* 668 145
= 15365 5723
refl 14790
law 15367
subst 15366 72 12988 14547 15368
= 0 15365
spec 14688 130 14689
subst 15370 14790 14780 15371 15368
subst 15362 14790 15363 15369 15372
subst 15362 15363 14646 15364 15373
refl 15359
law 15375
subst 15361 14780 14646 15374 15376
+ 0 15356
= 15357 15378
refl 15355
law 15380
subst 15379 72 12988 14547 15381
subst 15358 15359 15305 15377 15382
* 130 28
+ 668 453
= 15384 15385
spec 13183 8 13184
spec 15386 12965 15387
subst 15354 15355 15305 15383 15388
refl 15351
law 15390
subst 15353 15345 15305 15389 15391
+ 0 15348
= 15349 15393
= 15347 0
+ 1304 14454
* 54 851
+ 8730 15397
= 15398 0
+ 8 14454
+ 20 15397
= 15401 28
spec 59 12965 2244
refl 15400
law 15404
subst 15402 14454 12965 15403 15405
+ 0 15397
= 15398 15407
refl 15396
law 15409
subst 15408 1304 8 13751 15410
subst 15399 15400 15300 15406 15411
spec 13758 12965 13759
subst 15395 15396 15300 15412 15413
refl 15346
law 15415
subst 15394 15344 15300 15414 15416
subst 15350 15351 15306 15392 15417
spec 15266 15300 15267
subst 15304 15346 15306 15418 15419
subst 15304 15306 15126 15343 15420
* 9014 8690
* 6516 14961
= 15423 13828
= 14961 0
* 6516 8
* 6591 20
= 15427 0
+ 1304 166
+ 8730 164
= 15430 0
+ 8 166
+ 20 164
= 15433 28
refl 15432
law 15435
subst 15434 166 12965 13692 15436
+ 0 164
= 15430 15438
refl 15429
law 15440
subst 15439 1304 8 13751 15441
subst 15431 15432 15300 15437 15442
spec 13849 8 13850
subst 15428 15429 15300 15443 15444
= 14961 14284
refl 8690
law 15447
subst 15446 279 6516 6668 15448
subst 15425 15426 15300 15445 15449
refl 15422
law 15451
subst 15424 8690 15300 15450 15452
* 0 14961
= 15113 15454
refl 15107
law 15456
subst 15455 186 9014 15286 15457
subst 15115 15422 15301 15453 15458
subst 15115 15301 15126 15421 15459
subst 15115 15126 15117 15299 15460
subst 15115 15117 7540 15123 15461
subst 15114 15107 7540 15462 15457
* 3257 0
= 15464 14987
= 0 15110
= 15110 0
* 832 279
* 15468 7540
* 1594 256
* 15470 3257
* 0 3257
= 15471 15472
* 1594 0
= 15474 15044
spec 69 832 2244
spec 15475 279 15476
refl 15469
law 15478
subst 15473 15468 7540 15477 15479
= 0 15471
* 15470 0
* 1594 267
= 15482 15483
* 1334 8
* 15485 0
* 1334 62
= 15486 15487
all 15488
spec 89 832 2244
spec 15489 279 15490
spec 15484 7540 15491
subst 15481 15469 15108 15492 15479
subst 15467 15469 14930 15480 15493
refl 15108
law 15495
subst 15466 15108 14930 15494 15496
refl 14931
law 15498
subst 15465 14930 15108 15497 15499
subst 15112 7540 15107 15463 15500
* 14961 0
* 3492 15502
* 15113 15474
= 15503 15504
* 10418 62
* 1334 0
* 264 15507
= 15506 15508
all 15509
* 259 20
* 15511 62
* 1319 73
= 15512 15513
all 15514
all 15515
spec 1482 186 2244
spec 15516 832 15517
spec 15510 8690 15518
spec 15505 14970 15519
subst 15106 15109 14931 15501 15520
refl 14991
law 15522
subst 15105 14991 14931 15521 15523
refl 14985
law 15525
subst 15104 14931 14991 15524 15526
subst 14990 14993 14976 15102 15527
+ 14982 0
= 14983 15529
refl 14981
law 15531
subst 15530 14929 14932 2244 15532
subst 14984 14985 14976 15528 15533
+ 14963 0
* 3258 15535
+ 14982 15080
= 15536 15537
* 8054 11
+ 14952 15086
= 15539 15540
all 15541
spec 77 7541 2244
spec 15542 14971 15543
spec 15538 0 15544
subst 14979 14981 14976 15534 15545
mp 14977 14978 15546
intro 15547
mp 14969 14973 15548
intro 15549
mp 14960 2244 15550
intro 15551
gen 15552
mp 14935 14951 15553
intro 15554
dne 15555
mp 14928 2244 15556
intro 15557
gen 15558
mp 14848 14919 15559
intro 15560
dne 15561
mp 14845 2244 15562
intro 15563
gen 15564
mp 251 2244 15565
intro 15566
dne 15567
intro 15568
intro 15569
intro 15570
intro 15571
gen 15572
gen 15573
gen 15574
gen 15575
mp 1512 14835 15576
intro 15577
* 701 72
= 15579 0
* 130 86
* 130 72
* 145 15582
= 15583 0
* 130 13285
* 164 166
= 0 15586
spec 15185 73 15186
refl 1478
law 15589
subst 15587 1478 15585 15588 15590
= 15583 601
= 15582 0
* 20 166
= 0 15594
= 15594 0
= 15594 73
refl 13285
law 15598
subst 15597 73 14284 14404 15599
subst 15596 14778 14642 14799 15600
subst 15595 13285 14642 15601 15599
* 20 67
= 15155 0
* 0 72
= 15164 62
refl 15605
law 15607
subst 15606 72 12988 14547 15608
* 14284 8
spec 14396 8 14397
* 73 8
= 15176 14284
refl 15612
law 15614
subst 15613 73 14284 14404 15615
= 0 15176
spec 14379 8 14409
subst 15617 15612 15603 15618 15615
subst 15604 15612 15610 15616 15619
subst 15604 15610 15605 15611 15620
subst 15604 15605 14642 15609 15621
= 15582 453
refl 86
law 15624
subst 15623 62 67 14372 15625
subst 15593 15603 14642 15622 15626
subst 15593 14642 13285 15602 15627
refl 15581
law 15629
subst 15592 86 13285 15628 15630
subst 15584 15585 1478 15591 15631
spec 13666 62 13669
subst 15580 15581 1478 15632 15633
gen 15634
gen 15635
gen 15636
gen 15637
mp 1483 15578 15638
intro 15639
spec 426 0 2244
mp 425 15641 2244
* 20 14281
s 15643
= 6942 15644
imp 15645 92
all 15646
imp 15647 92
s 62
* 9 15649
= 15650 1470
spec 15646 15649 2244
s 67
* 211 15653
* 0 0
* 0 15655
s 15656
= 15654 15657
subst 472 8 211 2244 3729
* 9 8
s 15660
* 10154 15661
= 15662 0
+ 15655 15656
+ 15655 15664
+ 15655 15665
+ 0 15666
+ 0 15667
+ 0 15668
+ 54 15669
+ 54 15670
* 211 211
* 211 15672
s 15673
* 9 9
* 9 15675
s 15676
= 0 15677
= 15677 0
+ 15670 54
+ 1468 1469
+ 1468 15681
+ 1468 15682
+ 8 15683
+ 8 15684
+ 8 15685
+ 54 15686
+ 15687 54
= 15688 0
+ 15669 54
+ 54 15690
+ 15686 54
+ 54 15692
= 15693 374
= 15692 0
+ 54 15668
+ 0 15696
spec 5605 15668 5607
+ 15668 54
+ 0 15699
+ 15685 54
+ 8 15701
= 15702 11
= 15701 0
+ 54 15667
+ 0 15705
spec 5605 15667 5607
+ 15667 54
+ 0 15708
+ 15684 54
+ 8 15710
= 15711 11
= 15710 0
+ 54 15666
+ 0 15714
spec 5605 15666 5607
+ 15666 54
+ 0 15717
+ 15683 54
+ 8 15719
= 15720 11
= 15719 0
+ 54 15665
+ 15655 15723
+ 1468 374
+ 1468 0
+ 54 15726
= 15725 15727
+ 14281 11
+ 14281 0
+ 8 15730
= 15729 15731
all 15732
spec 37 15655 2244
spec 15733 54 15734
spec 15728 15665 15735
+ 15665 54
+ 15655 15737
+ 15682 54
+ 1468 15739
= 15740 15726
= 15739 0
+ 54 15664
+ 15655 15743
spec 15728 15664 15735
+ 15664 54
+ 15655 15746
+ 15681 54
+ 1468 15748
= 15749 15726
= 15748 0
+ 54 15656
+ 15655 15752
spec 15728 15656 15735
+ 15656 54
+ 15655 15755
+ 1469 54
+ 1468 15757
= 15758 15726
+ 1469 0
+ 0 1469
= 15760 15761
spec 18 15656 2244
spec 15762 54 15763
refl 15756
law 15765
subst 15759 15755 15752 15764 15766
+ 15681 0
+ 1468 15760
= 15768 15769
+ 14281 8
+ 15771 0
= 15772 15729
all 15773
spec 26 15655 2244
spec 15774 15656 15775
spec 15770 54 15776
subst 15751 15756 15753 15767 15777
subst 15751 15753 15743 15754 15778
refl 15747
law 15780
subst 15750 15746 15743 15779 15781
+ 15682 0
+ 1468 15768
= 15783 15784
spec 15774 15664 15775
spec 15785 54 15786
subst 15742 15747 15744 15782 15787
subst 15742 15744 15723 15745 15788
refl 15738
law 15790
subst 15741 15737 15723 15789 15791
+ 15683 0
+ 1468 15783
= 15793 15794
spec 15774 15665 15775
spec 15795 54 15796
subst 15722 15738 15724 15792 15797
subst 15722 15724 15714 15736 15798
refl 15718
law 15800
subst 15721 15717 15714 15799 15801
+ 15684 0
+ 8 15793
= 15803 15804
spec 25 15666 5668
spec 15805 54 15806
subst 15713 15718 15715 15802 15807
subst 15713 15715 15705 15716 15808
refl 15709
law 15810
subst 15712 15708 15705 15809 15811
+ 15685 0
+ 8 15803
= 15813 15814
spec 25 15667 5668
spec 15815 54 15816
subst 15704 15709 15706 15812 15817
subst 15704 15706 15696 15707 15818
refl 15700
law 15820
subst 15703 15699 15696 15819 15821
+ 15686 0
+ 8 15813
= 15823 15824
spec 25 15668 5668
spec 15825 54 15826
subst 15695 15700 15697 15822 15827
subst 15695 15697 15670 15698 15828
refl 15691
law 15830
subst 15694 15690 15670 15829 15831
+ 15687 0
+ 54 15823
= 15833 15834
spec 4484 15669 4485
spec 15835 54 15836
subst 15689 15691 15671 15832 15837
s 15670
= 0 15688
+ 15670 1
s 15841
+ 15687 1
s 15843
= 15844 211
add0 15670
law 15846
refl 15842
law 15848
subst 15845 15841 15670 15847 15849
addS 15670 1
law 15851
subst 15689 15842 15839 15850 15852
refl 15680
law 15854
subst 15840 15680 15839 15853 15855
= 15677 211
= 15676 0
+ 0 15655
+ 0 15859
+ 54 15860
* 374 15861
+ 8 1468
+ 8 15863
+ 54 15864
* 4480 15865
= 15866 0
+ 0 15665
+ 15861 15868
+ 8 15682
+ 15865 15870
= 15871 0
+ 15860 15868
+ 54 15873
+ 15864 15870
+ 54 15875
= 15876 374
= 15875 0
+ 15859 15868
+ 0 15879
+ 15863 15870
+ 8 15881
= 15882 11
= 15881 0
+ 15655 15868
+ 0 15885
+ 1468 15870
+ 8 15887
= 15888 11
+ 1468 11
+ 8 15726
= 15890 15891
spec 15733 0 15734
spec 15892 15665 15893
refl 15886
law 15895
subst 15889 15885 15667 15894 15896
+ 15863 0
= 15898 15891
spec 25 15655 5668
spec 15899 15868 15900
subst 15884 15886 15668 15897 15901
refl 15880
law 15903
subst 15883 15879 15668 15902 15904
+ 15864 0
+ 8 15898
= 15906 15907
spec 25 15859 5668
spec 15908 15868 15909
subst 15878 15880 15669 15905 15910
refl 15874
law 15912
subst 15877 15873 15669 15911 15913
+ 15865 0
+ 54 15906
= 15915 15916
spec 4484 15860 4485
spec 15917 15868 15918
subst 15872 15874 15670 15914 15919
* 54 15861
* 0 15861
+ 15921 15922
* 54 15865
* 8 15865
+ 15924 15925
= 15926 0
+ 15861 15922
+ 15865 15925
= 15929 15915
= 15925 0
* 0 15860
+ 55 15932
* 8 15864
+ 12353 15934
= 15935 0
+ 0 15932
+ 8 15934
= 15938 11
= 15934 0
* 0 15859
+ 15655 15941
* 8 15863
+ 1468 15943
= 15944 15726
* 8 11
+ 1468 62
= 15946 15947
spec 76 0 12407
spec 15948 15655 15949
refl 15942
law 15951
subst 15945 15941 15664 15950 15952
spec 15948 15859 15949
subst 15940 15942 15665 15953 15954
refl 15937
law 15956
subst 15939 15932 15665 15955 15957
+ 0 15934
= 15935 15959
refl 15933
law 15961
subst 15960 55 0 12415 15962
subst 15936 15937 15868 15958 15963
spec 12422 15860 12423
subst 15931 15933 15868 15964 15965
refl 15928
law 15967
subst 15930 15922 15868 15966 15968
+ 0 15925
= 15926 15970
= 15924 0
* 54 15860
+ 4498 15973
* 54 15864
+ 4498 15975
= 15976 0
+ 54 15973
+ 54 15975
= 15979 374
= 15975 0
* 54 15859
+ 58 15982
* 54 15863
+ 1304 15984
= 15985 0
+ 0 15982
+ 8 15984
= 15988 11
= 15984 0
* 54 15655
+ 58 15991
* 54 1468
+ 1304 15993
= 15994 0
+ 0 15991
+ 8 15993
= 15997 11
spec 59 15655 2244
refl 15996
law 16000
subst 15998 15991 15655 15999 16001
+ 0 15993
= 15994 16003
refl 15992
law 16005
subst 16004 58 0 12897 16006
subst 15995 15996 15859 16002 16007
spec 4522 0 4523
spec 4521 15655 16009
subst 15990 15992 15859 16008 16010
refl 15987
law 16012
subst 15989 15982 15859 16011 16013
+ 0 15984
= 15985 16015
refl 15983
law 16017
subst 16016 58 0 12897 16018
subst 15986 15987 15860 16014 16019
spec 4521 15859 16009
subst 15981 15983 15860 16020 16021
refl 15978
law 16023
subst 15980 15973 15860 16022 16024
+ 0 15975
= 15976 16026
refl 15974
law 16028
subst 16027 4498 54 4511 16029
subst 15977 15978 15861 16025 16030
spec 4518 15860 4524
subst 15972 15974 15861 16031 16032
refl 15923
law 16034
subst 15971 15921 15861 16033 16035
subst 15927 15928 15869 15969 16036
spec 4542 0 4543
spec 4541 15861 16038
subst 15867 15923 15869 16037 16039
subst 15867 15869 15670 15920 16040
* 374 15672
* 4480 15675
= 16043 4539
= 15675 0
* 374 374
* 4480 4480
= 16047 0
+ 374 15859
spec 4483 15859 14906
* 0 374
+ 4516 16051
* 54 4480
* 8 4480
+ 16053 16054
= 16055 0
+ 374 16051
+ 4480 16054
= 16058 4481
= 16054 0
+ 55 15655
+ 12353 1468
+ 0 1468
= 16062 16063
refl 16061
law 16065
subst 16064 55 0 12415 16066
spec 12422 0 12423
subst 16060 16061 15859 16067 16068
refl 16057
law 16070
subst 16059 16051 15859 16069 16071
+ 0 16054
= 16055 16073
= 16053 0
+ 4498 1304
= 16076 0
+ 54 58
+ 54 1304
= 16079 374
refl 16078
law 16081
subst 16080 58 0 12897 16082
+ 0 1304
= 16076 16084
refl 4517
law 16086
subst 16085 4498 54 4511 16087
subst 16077 16078 374 16083 16088
spec 4518 0 4524
subst 16075 4517 374 16089 16090
refl 16052
law 16092
subst 16074 4516 374 16091 16093
subst 16056 16057 16049 16072 16094
spec 4541 374 16038
subst 16048 16052 16049 16095 16096
subst 16048 16049 15861 16050 16097
* 374 211
* 4480 9
= 16100 4539
refl 16099
law 16102
subst 16101 211 374 9005 16103
* 0 9
= 15675 16105
refl 15672
law 16107
subst 16106 211 374 9005 16108
subst 16045 16099 16046 16104 16109
subst 16045 16046 15861 16098 16110
refl 16042
law 16112
subst 16044 15672 15861 16111 16113
* 0 15675
= 15676 16115
refl 15673
law 16117
subst 16116 211 374 9005 16118
subst 15858 16042 15862 16114 16119
subst 15858 15862 15670 16041 16120
refl 15674
law 16122
subst 15857 15673 15670 16121 16123
subst 15679 15839 15680 15856 16124
subst 15679 15680 15671 15838 16125
subst 15678 15674 15671 16126 16123
+ 54 374
+ 54 15859
* 16128 16129
+ 54 4480
+ 54 15863
* 16131 16132
= 16133 0
+ 0 15868
+ 54 16135
+ 16129 16136
+ 8 15870
+ 54 16138
+ 16132 16139
= 16140 0
+ 15859 16136
+ 54 16142
+ 15863 16139
+ 54 16144
= 16145 374
= 16144 0
+ 15655 16136
+ 0 16148
+ 1468 16139
+ 8 16150
= 16151 11
= 16150 0
+ 15655 16135
+ 54 16154
+ 1468 16138
+ 54 16156
= 16157 374
= 16156 0
spec 15892 15868 15893
subst 16159 15886 15668 15897 16160
refl 16155
law 16162
subst 16158 16154 15668 16161 16163
spec 15728 16135 15735
subst 16153 16155 15696 16164 16165
refl 16149
law 16167
subst 16152 16148 15696 16166 16168
spec 15899 16136 15900
subst 16147 16149 15697 16169 16170
subst 16147 15697 15670 15698 16171
refl 16143
law 16173
subst 16146 16142 15670 16172 16174
+ 16132 0
+ 54 15898
= 16176 16177
spec 4484 15859 4485
spec 16178 16136 16179
subst 16141 16143 15671 16175 16180
* 54 16129
* 374 16129
+ 16182 16183
* 54 16132
* 4480 16132
+ 16185 16186
= 16187 0
+ 16129 16183
+ 16132 16186
= 16190 16176
= 16186 0
+ 0 15664
+ 16129 16193
+ 8 15681
+ 16132 16195
= 16196 0
+ 15859 16193
+ 54 16198
+ 15863 16195
+ 54 16200
= 16201 374
= 16200 0
+ 15655 16193
+ 0 16204
+ 1468 16195
+ 8 16206
= 16207 11
spec 15892 15664 15893
refl 16205
law 16210
subst 16208 16204 15868 16209 16211
spec 15899 16193 15900
subst 16203 16205 16135 16212 16213
refl 16199
law 16215
subst 16202 16198 16135 16214 16216
spec 16178 16193 16179
subst 16197 16199 16136 16217 16218
* 0 16129
+ 16182 16220
* 8 16132
+ 16185 16222
= 16223 0
+ 16129 16220
+ 16132 16222
= 16226 16176
= 16222 0
+ 55 15941
+ 12353 15943
= 16230 0
+ 0 15941
+ 8 15943
= 16233 11
refl 16232
law 16235
subst 16234 15941 15664 15950 16236
+ 0 15943
= 16230 16238
refl 16229
law 16240
subst 16239 55 0 12415 16241
subst 16231 16232 16193 16237 16242
spec 12422 15859 12423
subst 16228 16229 16193 16243 16244
refl 16225
law 16246
subst 16227 16220 16193 16245 16247
+ 0 16222
= 16223 16249
= 16185 0
+ 4498 15982
+ 4498 15984
= 16253 0
+ 54 15982
+ 54 15984
= 16256 374
refl 16255
law 16258
subst 16257 15982 15859 16011 16259
= 16253 16015
refl 16252
law 16262
subst 16261 4498 54 4511 16263
subst 16254 16255 16129 16260 16264
spec 4518 15859 4524
subst 16251 16252 16129 16265 16266
refl 16221
law 16268
subst 16250 16182 16129 16267 16269
subst 16224 16225 16194 16248 16270
spec 4541 16129 16038
subst 16192 16221 16194 16271 16272
subst 16192 16194 16136 16219 16273
refl 16189
law 16275
subst 16191 16183 16136 16274 16276
+ 0 16186
= 16187 16278
refl 16184
law 16280
subst 16279 16182 16129 16267 16281
subst 16188 16189 16137 16277 16282
* 16131 0
+ 58 4539
= 16284 16285
spec 4542 374 4543
spec 16286 16129 16287
subst 16134 16184 16137 16283 16288
subst 16134 16137 15671 16181 16289
* 211 0
s 16291
* 16128 16292
* 16131 15661
= 16294 16284
= 15661 0
+ 15859 54
+ 15863 54
= 16298 0
+ 54 15655
+ 0 16300
spec 5605 15655 5607
+ 15655 54
+ 0 16303
+ 1468 54
+ 8 16305
= 16306 11
= 15726 16063
spec 18 15655 2244
spec 16308 54 16309
refl 16304
law 16311
subst 16307 16303 16300 16310 16312
spec 15899 54 15900
subst 16299 16304 16301 16313 16314
subst 16299 16301 16129 16302 16315
s 15859
= 0 16298
+ 15859 1
s 16319
+ 15863 1
s 16321
= 16322 211
add0 15859
law 16324
refl 16320
law 16326
subst 16323 16319 15859 16325 16327
addS 15859 1
law 16329
subst 16299 16320 16317 16328 16330
refl 16297
law 16332
subst 16318 16297 16317 16331 16333
= 15661 211
= 15660 0
* 374 0
* 4480 8
= 16338 0
+ 58 15655
+ 1304 1468
= 16341 16063
refl 16340
law 16343
subst 16342 58 0 12897 16344
spec 4541 0 16038
subst 16339 16340 15859 16345 16346
= 15660 67
refl 16291
law 16349
subst 16348 211 374 9005 16350
subst 16336 16337 15859 16347 16351
refl 16292
law 16353
subst 16335 16291 15859 16352 16354
subst 16296 16317 16297 16334 16355
subst 16296 16297 16129 16316 16356
refl 16293
law 16358
subst 16295 16292 16129 16357 16359
* 0 15661
= 15662 16361
s 211
= 10154 0
+ 374 54
+ 4480 54
= 16366 0
+ 54 6263
+ 54 8988
= 16369 374
refl 16368
law 16371
subst 16370 6263 374 8987 16372
spec 4483 54 14906
subst 16367 16368 16128 16373 16374
s 374
= 0 16366
+ 374 1
s 16378
+ 4480 1
s 16380
= 16381 211
add0 374
law 16383
refl 16379
law 16385
subst 16382 16378 374 16384 16386
addS 374 1
law 16388
subst 16367 16379 16376 16387 16389
refl 16365
law 16391
subst 16377 16365 16376 16390 16392
= 10154 211
refl 16363
law 16395
subst 16394 211 374 9005 16396
subst 16364 16376 16365 16393 16397
subst 16364 16365 16128 16375 16398
* 16363 16292
refl 16400
law 16401
subst 16362 16363 16128 16399 16402
subst 15663 16293 16130 16360 16403
subst 15663 16130 15671 16290 16404
subst 15663 15671 15674 16127 16405
subst 15658 211 8 15659 16406
mp 15651 15652 16407
intro 16408
mp 15648 2244 16409
intro 16410
gen 16411
mp 214 15642 16412
intro 16413
dne 16414
intro 16415
gen 16416
mp 1476 15640 16417
intro 16418
= 11 279
imp 16420 92
all 16421
imp 16422 92
imp 16423 411
imp 425 16424
all 16425
imp 16426 1457
imp 16427 92
imp 16428 92
imp 425 16429
imp 16430 92
imp 16431 92
all 16432
imp 16433 92
imp 1465 16434
all 16435
imp 405 411
imp 425 16437
all 16438
imp 16439 218
imp 16440 92
imp 16441 92
imp 425 16442
imp 16443 92
imp 16444 92
all 16445
imp 16446 92
ind 1465
= 62 186
imp 16449 92
all 16450
imp 16451 92
imp 405 16452
imp 425 16453
all 16454
imp 120 92
imp 16455 16456
imp 16457 92
imp 16458 92
imp 378 16459
imp 16460 92
spec 16445 211 2244
mp 378 2244 14850
= 374 1
imp 16464 92
all 16465
imp 16466 92
spec 199 1 2244
imp 126 425
imp 477 16469
all 16470
spec 143 54 2244
spec 16471 0 16472
spec 16470 1 16473
mp 425 16474 2244
mp 405 16475 2244
mp 16467 16468 16476
intro 16477
dne 16478
intro 16479
intro 16480
gen 16481
mp 16455 2244 16482
mp 120 16483 11667
intro 16484
mp 16458 16463 16485
intro 16486
mp 16461 16462 16487
intro 16488
mp 16447 16448 16489
= 11 256
imp 16491 92
all 16492
imp 16493 92
imp 16494 411
imp 425 16495
all 16496
imp 1636 92
imp 16497 16498
imp 16499 92
imp 16500 92
imp 425 16501
imp 16502 92
imp 16503 92
all 16504
imp 16505 92
* 8 186
= 374 16507
imp 16508 92
all 16509
imp 16510 92
* 20 279
= 62 16512
imp 16513 92
all 16514
imp 16515 92
imp 16423 16516
imp 425 16517
all 16518
= 131 16507
imp 16520 92
all 16521
imp 16522 92
imp 16523 92
imp 16519 16524
imp 16525 92
imp 16526 92
imp 16511 16527
imp 16528 92
spec 16504 16105 2244
= 374 186
imp 16531 92
all 16532
imp 16533 92
spec 1448 0 2244
spec 1447 9 16535
mp 425 16536 2244
spec 378 8 2244
mp 16534 16537 16538
mp 16511 2244 16539
= 0 186
imp 16541 92
= 73 166
imp 16543 92
all 16544
imp 16545 92
imp 1165 16546
spec 902 0 2244
spec 901 8 16548
spec 16547 186 16549
imp 1487 501
imp 425 16551
spec 16552 0 2244
mp 425 16553 2244
spec 495 20 14163
spec 227 186 14161
mp 16423 16556 2244
mp 16542 16557 2244
mp 296 16555 16558
mp 1453 16554 16559
mp 411 16550 16560
mp 16516 2244 16561
intro 16562
= 67 16507
spec 16514 8 2244
= 14284 16512
subst 922 0 186 2244 3593
* 0 279
= 284 16568
spec 69 186 2244
spec 16569 8 16570
subst 16566 186 0 16567 16571
mp 16564 16565 16572
intro 16573
mp 16516 2244 16574
intro 16575
mp 16542 16563 16576
intro 16577
dne 16578
intro 16579
intro 16580
gen 16581
mp 16519 2244 16582
= 11 16507
imp 16584 92
all 16585
imp 16586 92
spec 10858 0 10859
spec 11838 16105 16588
mp 139 16589 2244
spec 969 0 2244
spec 968 9 16591
mp 16534 16592 16538
mp 16587 16590 16593
mp 16523 16583 16594
intro 16595
mp 16526 16540 16596
intro 16597
mp 16529 16530 16598
intro 16599
intro 16600
mp 139 2244 2244
intro 16602
intro 16603
mp 1458 2244 16604
intro 16605
dne 16606
mp 139 16601 16607
intro 16608
mp 1456 2244 2244
intro 16610
intro 16611
mp 1458 2244 16612
intro 16613
dne 16614
mp 1456 16609 16615
intro 16616
mp 1459 2244 2244
intro 16618
intro 16619
mp 1461 2244 16620
intro 16621
dne 16622
mp 1459 16617 16623
intro 16624
mp 1461 2244 11015
intro 16626
dne 16627
mp 425 16625 16628
intro 16629
mp 1462 16630 2244
mp 16506 2244 16631
intro 16632
gen 16633
mp 1464 2244 16634
intro 16635
dne 16636
intro 16637
gen 16638
mp 16436 16490 16639
gen 16640
mp 1467 16419 16641
intro 16642
+ 4498 0
= 16644 72
imp 16645 92
all 16646
imp 16647 92
= 374 4498
imp 16649 92
all 16650
imp 16651 92
= 16644 8
imp 16653 92
all 16654
imp 16655 92
imp 16656 425
imp 16652 16657
spec 16471 4498 16472
spec 16658 62 16659
= 54 4498
= 54 0
imp 16662 425
spec 128 54 2244
spec 16663 4498 16664
= 0 4498
refl 4498
law 16667
subst 16666 4498 54 4511 16668
mp 16661 16665 16669
mp 16652 16660 16670
= 16644 166
imp 16672 92
all 16673
imp 16674 92
imp 425 16675
imp 452 16676
= 11906 599
imp 16678 92
all 16679
imp 16680 92
imp 126 16681
imp 760 16682
all 16683
spec 11921 8 11922
spec 16684 54 16685
spec 16677 0 16686
mp 477 16687 2244
mp 425 16688 2244
mp 16648 16671 16689
intro 16690
intro 16691
gen 16692
gen 16693
mp 1449 16643 16694
intro 16695
= 7103 2843
imp 16697 92
all 16698
imp 16699 92
imp 16700 7112
imp 16701 92
imp 16702 92
imp 16700 7848
imp 7848 16700
imp 16705 92
imp 16704 16706
* 920 3236
= 62 16708
imp 16709 92
all 16710
imp 16711 92
= 62 3236
imp 16713 92
all 16714
imp 16715 92
imp 16712 16716
imp 16716 16712
imp 16718 92
imp 16717 16719
imp 16720 92
imp 1239 16721
spec 1302 2511 2244
spec 16722 256 16723
mp 7111 2244 2244
intro 16725
intro 16726
mp 7850 2244 16727
intro 16728
dne 16729
mp 7111 16724 16730
mp 16705 2244 2244
intro 16732
intro 16733
mp 16707 16731 16734
intro 16735
dne 16736
mp 7848 16737 8046
mp 16700 2244 16738
mp 7111 16739 16730
intro 16740
mp 16702 2244 16741
intro 16742
mp 7852 8040 16743
subst 447 20 0 16744 8051
subst 717 0 20 16745 8178
imp 16702 8180
imp 16703 716
imp 16748 92
imp 16747 16749
= 7912 16708
imp 16751 92
all 16752
imp 16753 92
imp 16754 7921
imp 16755 92
imp 16756 8216
imp 16756 92
imp 16758 472
imp 16759 92
imp 16757 16760
imp 16761 92
imp 8214 16762
imp 8088 16763
imp 7881 16764
* 920 4112
= 7969 16766
imp 16767 92
all 16768
imp 16769 92
imp 16770 7978
imp 16771 92
imp 16772 7982
imp 16772 92
imp 16774 922
imp 16775 92
imp 16773 16776
imp 16777 92
imp 8240 16778
imp 8122 16779
imp 7938 16780
all 16781
* 920 4125
= 284 16783
imp 16784 92
all 16785
imp 16786 92
imp 16787 1365
imp 16788 92
imp 16789 1369
imp 16789 92
imp 16791 922
imp 16792 92
imp 16790 16793
imp 16794 92
imp 8265 16795
imp 3841 16796
imp 7996 16797
all 16798
all 16799
spec 16800 145 2244
spec 16782 8 16801
spec 16765 130 16802
mp 7877 16803 2244
mp 8067 16804 2244
mp 8199 16805 2244
mp 16748 2244 2244
intro 16807
intro 16808
mp 16750 16806 16809
intro 16810
dne 16811
mp 16703 16812 2244
subst 2347 8 20 16746 16813
mp 7427 2244 16814
intro 16815
mp 16701 2244 16727
intro 16817
dne 16818
mp 7111 16724 16819
mp 16704 2244 2244
intro 16821
intro 16822
mp 16707 16820 16823
intro 16824
dne 16825
mp 16700 2244 2244
intro 16827
intro 16828
mp 16701 2244 16829
intro 16830
dne 16831
mp 16700 16826 16832
mp 7848 2244 16833
mp 7111 16834 16819
intro 16835
mp 7851 8299 16836
subst 447 20 7853 16837 8051
subst 8293 7853 20 16838 8322
mp 16747 2244 2244
intro 16840
intro 16841
mp 16750 16806 16842
intro 16843
dne 16844
mp 16702 16845 2244
subst 2347 7115 20 16839 16846
mp 7427 2244 16847
intro 16848
mp 16703 16816 16849
intro 16850
dne 16851
mp 7427 2244 16852
intro 16853
gen 16854
mp 7827 7844 16855
intro 16856
dne 16857
mp 40 2244 16858
intro 16859
gen 16860
mp 7793 7810 16861
intro 16862
dne 16863
intro 16864
intro 16865
intro 16866
gen 16867
gen 16868
intro 16869
gen 16870
mp 7580 7779 16871
spec 7558 832 16872
spec 7535 258 16873
spec 7497 145 16874
mp 7459 16875 8360
mp 7454 16876 2244
mp 2621 16877 2244
intro 16878
mp 7090 16879 8370
intro 16880
mp 2621 16881 8378
intro 16882
mp 7429 16883 8386
intro 16884
mp 1318 16885 8391
intro 16886
mp 7432 16887 2244
mp 7439 2244 16888
intro 16889
gen 16890
mp 7434 2244 16891
intro 16892
dne 16893
mp 7438 2244 16894
intro 16895
gen 16896
mp 7437 2244 16897
intro 16898
dne 16899
intro 16900
mp 1381 2244 2244
intro 16902
intro 16903
mp 1383 2244 16904
intro 16905
dne 16906
mp 1381 16901 16907
intro 16908
mp 1383 2244 8418
intro 16910
dne 16911
mp 1333 16909 16912
intro 16913
mp 1384 2244 2244
intro 16915
intro 16916
mp 1386 2244 16917
intro 16918
dne 16919
mp 1384 16914 16920
intro 16921
mp 1386 2244 6746
intro 16923
dne 16924
mp 1318 16922 16925
intro 16926
mp 1387 16927 2244
mp 7427 2244 16928
intro 16929
gen 16930
mp 1389 2244 16931
intro 16932
dne 16933
mp 40 2244 16934
intro 16935
gen 16936
mp 1392 2244 16937
intro 16938
dne 16939
intro 16940
intro 16941
gen 16942
gen 16943
gen 16944
gen 16945
mp 1441 16696 16946
intro 16947
* 20 920
= 62 16949
imp 16950 92
all 16951
imp 16952 92
imp 16953 411
imp 411 16953
imp 16955 92
imp 16954 16956
* 130 920
= 62 16958
imp 16959 92
all 16960
imp 16961 92
imp 16962 501
imp 501 16962
imp 16964 92
imp 16963 16965
imp 16966 92
imp 1284 16967
= 62 164
imp 16969 92
all 16970
imp 16971 92
imp 16972 505
imp 505 16972
imp 16974 92
imp 16973 16975
imp 16976 92
imp 906 16977
all 16978
spec 918 8 2244
spec 16979 920 16980
spec 16968 0 16981
spec 1289 0 2244
mp 1286 2244 2244
intro 16984
intro 16985
mp 1288 16983 16986
intro 16987
dne 16988
mp 1239 16989 2244
mp 1284 16982 16990
mp 16954 2244 2244
intro 16992
intro 16993
mp 16957 16991 16994
intro 16995
dne 16996
* 8 920
= 1291 0
+ 8 8
= 0 16949
= 16949 0
* 8 3563
* 20 3563
= 17004 0
+ 12353 12353
+ 12356 12356
= 17007 0
+ 8 12353
+ 20 12356
= 17010 28
refl 17009
law 17012
subst 17011 12353 8 12379 17013
+ 0 12356
= 17007 17015
refl 17006
law 17017
subst 17016 12353 8 12379 17018
subst 17008 17009 17000 17014 17019
spec 12386 54 12387
subst 17005 17006 17000 17020 17021
= 16949 73
refl 16998
law 17024
subst 17023 920 3563 3584 17025
subst 17002 17003 17000 17022 17026
subst 17001 16998 17000 17027 17025
* 3563 8
= 8728 0
+ 1304 1304
= 8731 0
+ 8 1304
= 8733 28
refl 17033
law 17035
subst 17034 1304 8 13751 17036
+ 0 8730
= 8731 17038
refl 17031
law 17040
subst 17039 1304 8 13751 17041
subst 17032 17033 17000 17037 17042
spec 4538 8 4544
subst 17030 17031 17000 17043 17044
= 1291 14284
refl 1220
law 17047
subst 17046 920 3563 3584 17048
subst 16999 17029 17000 17045 17049
subst 16999 17000 16998 17028 17050
subst 562 1220 16998 17051 2244
mp 16953 16997 17052
intro 17053
mp 1296 2244 17054
= 0 1291
subst 17056 1220 17000 17050 17048
subst 17002 17000 1220 17057 17027
spec 16547 920 16549
mp 411 17059 2244
subst 562 16998 1220 17058 17060
intro 17061
mp 1297 17055 17062
intro 17063
intro 17064
gen 17065
gen 17066
mp 1303 16948 17067
intro 17068
spec 1280 0 2244
mp 1276 2244 2244
intro 17071
intro 17072
mp 1279 17070 17073
intro 17074
dne 17075
spec 1247 0 2244
spec 1246 920 17077
mp 1284 17078 2244
mp 1275 17076 17079
intro 17080
mp 1285 2244 17081
imp 1275 1284
spec 1247 920 2244
spec 17083 0 17084
mp 1277 2244 2244
intro 17086
intro 17087
mp 1279 17070 17088
intro 17089
dne 17090
mp 1239 17091 2244
mp 1275 17085 17092
intro 17093
mp 1286 17082 17094
intro 17095
gen 17096
mp 1290 17069 17097
intro 17098
mp 1240 2244 2244
intro 17100
intro 17101
mp 1243 8516 17102
intro 17103
dne 17104
= 54 920
= 4740 8
imp 17107 92
all 17108
imp 17109 92
imp 16662 92
imp 17110 17111
spec 207 54 2244
spec 17112 920 17113
+ 920 1
= 17115 920
spec 4742 1 2244
= 17115 0
subst 5280 920 3563 3584 5282
+ 3563 1
add0 3563
law 17121
= 17115 2
refl 17115
law 17124
subst 17123 920 3563 3584 17125
subst 17118 17120 3563 17122 17126
subst 17118 3563 920 17119 17127
mp 17116 17117 17128
intro 17129
mp 4744 17114 17130
= 932 920
imp 17132 92
all 17133
imp 17134 92
spec 1274 920 2244
spec 95 920 2244
mp 17135 17136 17137
mp 958 2244 2244
intro 17139
intro 17140
mp 961 8524 17141
intro 17142
dne 17143
mp 953 17144 2244
mp 957 17138 17145
subst 5280 920 54 17146 5282
mp 17106 17131 17147
intro 17148
mp 1211 17105 17149
intro 17150
mp 1276 2244 17151
imp 1273 904
all 17153
* 0 920
+ 17155 54
+ 16998 54
= 17157 0
subst 472 8 1235 2244 3729
+ 54 949
= 0 1221
= 1221 0
+ 949 54
+ 17000 54
= 17164 0
+ 0 374
spec 5605 0 5607
+ 0 6263
+ 8 8988
= 17169 11
refl 17168
law 17171
subst 17170 6263 374 8987 17172
+ 17000 0
+ 8 11
= 17174 17175
spec 25 0 5668
spec 17176 54 17177
subst 17165 17168 17166 17173 17178
subst 17165 17166 17160 17167 17179
= 1221 6263
= 1220 0
= 17029 0
= 17031 0
+ 0 58
= 17033 11
refl 17185
law 17187
subst 17186 58 0 12897 17188
= 17031 16084
refl 4537
law 17191
subst 17190 58 0 12897 17192
subst 17184 17185 949 17189 17193
spec 4538 0 4544
subst 17183 4537 949 17194 17195
= 1220 67
refl 932
law 17198
subst 17197 920 3563 3584 17199
subst 17182 4536 949 17196 17200
refl 1235
law 17202
subst 17181 932 949 17201 17203
subst 17162 17163 17160 17180 17204
subst 17161 1235 17160 17205 17203
= 17157 6263
= 16998 0
* 0 3563
= 17003 0
+ 55 55
= 17006 0
+ 0 55
= 17009 11
refl 17213
law 17215
subst 17214 55 0 12415 17216
+ 0 12353
= 17006 17218
refl 17211
law 17220
subst 17219 55 0 12415 17221
subst 17212 17213 949 17217 17222
spec 12422 54 12423
subst 17210 17211 949 17223 17224
= 16998 62
refl 17155
law 17227
subst 17226 920 3563 3584 17228
subst 17208 17209 949 17225 17229
refl 17156
law 17231
subst 17207 17155 949 17230 17232
subst 17158 17163 17160 17180 17233
subst 17158 17160 1235 17206 17234
subst 17158 1235 8 17159 17235
+ 16949 54
= 62 17237
imp 17238 92
all 17239
imp 17240 92
imp 17241 1282
all 17242
+ 16958 54
= 62 17244
imp 17245 92
all 17246
imp 17247 92
imp 17248 873
all 17249
imp 17248 872
imp 411 17251
all 17252
imp 17250 17253
spec 1247 17156 2244
spec 17254 920 17255
spec 1268 0 2244
spec 1267 920 17257
mp 17243 17256 17258
subst 1275 17156 8 17236 17259
mp 17154 2244 17260
intro 17261
gen 17262
mp 1238 2244 17263
intro 17264
dne 17265
intro 17266
mp 1277 17152 17267
intro 17268
gen 17269
mp 1281 17099 17270
intro 17271
spec 1259 0 2244
= 73 701
imp 17274 92
all 17275
imp 17276 92
+ 701 8
= 73 17278
imp 17279 92
all 17280
imp 17281 92
imp 17282 562
imp 17277 17283
spec 543 0 2244
spec 542 72 17285
spec 17284 54 17286
= 0 668
refl 72
law 17289
subst 17288 72 12988 14547 17290
spec 16547 20 16549
mp 411 17292 2244
subst 562 12988 72 17291 17293
mp 910 17287 17294
mp 1265 17295 2244
mp 883 17273 17296
intro 17297
intro 17298
gen 17299
gen 17300
gen 17301
mp 1269 17272 17302
intro 17303
spec 1257 0 2244
spec 1256 54 17305
mp 883 17306 2244
spec 100 0 2244
mp 100 17307 17308
intro 17309
gen 17310
mp 1260 17304 17311
intro 17312
imp 1453 717
imp 139 17314
spec 232 8 2244
spec 17315 0 17316
imp 210 139
imp 539 17318
spec 973 8 2244
spec 17319 0 17320
mp 562 17321 2244
mp 210 17322 2244
mp 126 17317 17323
spec 973 0 2244
spec 972 8 17325
mp 411 17326 2244
mp 1818 17327 2244
mp 222 17324 17328
mp 122 2244 17329
intro 17330
subst 472 8 1 2244 3729
subst 122 1 8 17332 2244
intro 17333
= 51 20
imp 17335 92
all 17336
imp 17337 92
spec 1253 8 2244
subst 501 0 1 2244 2244
mp 17338 17339 17340
mp 471 17334 17341
subst 922 0 8 17342 3593
mp 122 2244 17343
intro 17344
mp 210 17331 17345
intro 17346
dne 17347
mp 122 2244 17348
intro 17349
subst 922 0 1 2244 3593
subst 717 1 0 17351 2244
intro 17352
spec 1253 0 2244
subst 411 8 1 2244 2244
mp 1252 17354 17355
mp 209 17353 17356
mp 122 2244 17357
intro 17358
mp 1818 17350 17359
intro 17360
dne 17361
intro 17362
intro 17363
gen 17364
gen 17365
mp 1258 17313 17366
intro 17367
spec 52 0 2244
= 0 1053
refl 51
law 17371
subst 17370 51 8 2244 17372
subst 717 51 1 17369 17373
mp 471 2244 17374
intro 17375
gen 17376
mp 1251 2244 17377
intro 17378
dne 17379
intro 17380
gen 17381
mp 1254 17368 17382
intro 17383
imp 505 904
spec 17385 0 2244
mp 501 17386 2244
mp 411 17387 2244
intro 17388
intro 17389
gen 17390
intro 17391
gen 17392
gen 17393
mp 1248 17384 17394
intro 17395
imp 921 209
= 2195 20
imp 17398 92
imp 931 17399
imp 17400 92
imp 17401 92
all 17402
imp 17403 92
imp 927 17404
imp 17405 92
imp 17397 17406
imp 17407 92
imp 17408 92
all 17409
spec 694 0 2244
spec 693 920 17411
imp 921 472
= 933 130
imp 17414 92
all 17415
imp 17416 92
imp 17417 92
imp 931 17418
imp 17419 92
imp 927 17420
imp 17421 92
imp 17413 17422
imp 17423 92
imp 17424 92
all 17425
imp 1195 92
all 17427
imp 17428 92
spec 493 8 2244
spec 17429 920 17430
= 130 1235
imp 17432 92
all 17433
imp 17434 92
= 20 1221
spec 17433 8 2244
+ 1291 54
= 0 17438
= 17438 0
imp 921 471
= 2348 130
imp 17442 92
imp 931 17443
imp 17444 92
imp 17445 92
all 17446
imp 17447 92
imp 927 17448
imp 17449 92
imp 17441 17450
imp 17451 92
imp 921 446
= 2350 145
imp 17454 92
imp 931 17455
imp 17456 92
imp 17457 92
all 17458
imp 17459 92
imp 927 17460
imp 17461 92
imp 17453 17462
imp 17463 92
imp 921 447
= 933 145
imp 17466 92
all 17467
imp 17468 92
imp 17469 92
imp 931 17470
imp 17471 92
imp 927 17472
imp 17473 92
imp 17465 17474
imp 17475 92
imp 17476 17442
imp 17464 17477
= 2348 258
imp 17479 92
imp 931 17480
imp 17481 92
imp 17482 92
all 17483
imp 17484 92
imp 927 17485
imp 17486 92
imp 17441 17487
imp 17488 92
imp 921 4942
= 933 258
imp 17491 92
all 17492
imp 17493 92
imp 17494 92
imp 931 17495
imp 17496 92
imp 927 17497
imp 17498 92
imp 17490 17499
imp 17500 92
= 2195 145
imp 17501 17502
imp 17489 17503
all 17504
= 669 832
imp 17506 92
imp 667 17507
imp 17508 92
imp 17509 92
all 17510
imp 17511 92
imp 452 17512
imp 17513 92
imp 663 17514
imp 17515 92
imp 446 6186
= 454 832
imp 17518 92
all 17519
imp 17520 92
imp 17521 92
imp 431 17522
imp 17523 92
imp 452 17524
imp 17525 92
imp 17517 17526
imp 17527 92
= 432 258
imp 17528 17529
imp 17516 17530
all 17531
all 17532
spec 740 20 2244
spec 17533 920 17534
spec 17505 8 17535
spec 17478 0 17536
mp 17452 17537 2244
mp 17424 17538 2244
= 17438 2348
imp 17476 872
= 130 949
imp 17542 92
all 17543
imp 17544 92
imp 17545 92
all 17541
imp 17546 17547
imp 17547 17546
imp 17549 92
imp 17548 17550
spec 1218 20 2244
mp 17548 2244 2244
intro 17553
intro 17554
mp 17551 17552 17555
intro 17556
dne 17557
mp 17546 17558 2244
spec 17541 0 17559
mp 17424 17560 2244
subst 922 0 54 17561 3593
refl 1221
law 17563
subst 17540 54 0 17562 17564
subst 17440 2195 20 17539 17565
subst 17439 1221 20 17566 17564
mp 17436 17437 17567
intro 17568
mp 17435 2244 17569
intro 17570
gen 17571
mp 17426 17431 17572
intro 17573
dne 17574
mp 1990 2244 17575
intro 17576
gen 17577
mp 17410 17412 17578
intro 17579
dne 17580
intro 17581
mp 1240 2244 17582
spec 1233 0 2244
subst 1211 1235 8 17159 17584
mp 8463 2244 17585
intro 17586
gen 17587
mp 1238 2244 17588
intro 17589
dne 17590
intro 17591
mp 1241 17583 17592
intro 17593
gen 17594
mp 1245 17396 17595
intro 17596
spec 1227 0 2244
imp 1232 1226
imp 1226 1232
imp 17600 92
imp 17599 17601
spec 962 1235 2244
mp 17599 2244 2244
intro 17604
intro 17605
mp 17602 17603 17606
intro 17607
dne 17608
mp 1232 17609 2244
mp 1226 17598 17610
intro 17611
gen 17612
mp 1234 17597 17613
intro 17614
= 932 17438
imp 17616 92
spec 1224 8 2244
spec 17617 0 17618
mp 1222 17619 2244
mp 92 2244 17620
intro 17621
gen 17622
mp 1224 2244 17623
intro 17624
dne 17625
intro 17626
gen 17627
mp 1228 17615 17628
intro 17629
imp 222 92
s 17438
+ 17632 0
= 17633 17438
imp 17634 92
all 17635
imp 17636 92
spec 199 1221 2244
+ 17438 0
= 17639 17438
imp 17640 92
all 17641
imp 17642 92
+ 2342 54
s 17644
+ 17645 0
= 17646 17644
imp 17647 92
all 17648
imp 17649 92
+ 17644 0
= 17651 8
imp 17652 92
all 17653
imp 17654 92
= 17646 8
imp 17656 92
all 17657
imp 17658 92
imp 17655 17659
imp 17650 17660
+ 2993 54
s 17662
+ 17663 0
= 17664 20
imp 17665 92
all 17666
imp 17667 92
= 17664 8
imp 17669 92
all 17670
imp 17671 92
imp 126 17672
imp 17668 17673
all 17674
s 1221
spec 143 17676 2244
spec 17675 1221 17677
spec 17661 1221 17678
* 920 186
+ 17680 0
= 17681 17438
imp 17682 92
all 17683
imp 17684 92
= 17633 17680
imp 17686 92
all 17687
imp 17688 92
= 17646 6498
imp 17690 92
all 17691
imp 17692 92
+ 6498 0
= 17694 8
imp 17695 92
all 17696
imp 17697 92
imp 17698 17659
imp 17693 17699
* 920 9
spec 17675 17701 17677
spec 17700 1221 17702
= 17676 17701
= 17632 0
imp 17705 17659
spec 128 17676 2244
spec 17706 17701 17707
+ 54 17000
+ 54 17709
= 0 17680
= 17680 0
* 3563 4480
* 3563 9014
= 17714 0
+ 4480 4480
+ 9014 9014
= 17717 0
+ 8 4480
+ 54 17719
+ 20 9014
+ 54 17721
= 17722 374
= 8970 8973
spec 12600 54 12601
spec 17724 8 17725
refl 17720
law 17727
subst 17723 17719 17709 17726 17728
spec 14877 4480 14878
subst 17718 17720 17710 17729 17730
+ 16053 16053
* 54 9014
+ 17733 17733
= 17734 0
+ 4480 16053
+ 9014 17733
= 17737 14876
= 17733 0
+ 4498 8730
= 17740 0
+ 54 8730
= 17742 374
refl 16079
law 17744
subst 17743 1304 8 13751 17745
= 17740 17038
refl 16076
law 17748
subst 17747 4498 54 4511 17749
subst 17741 16079 4480 17746 17750
spec 4518 8 4524
subst 17739 16076 4480 17751 17752
refl 17736
law 17754
subst 17738 16053 4480 17753 17755
+ 0 17733
= 17734 17757
refl 17732
law 17759
subst 17758 16053 4480 17753 17760
subst 17735 17736 17716 17756 17761
spec 4538 4480 4544
subst 17715 17732 17716 17762 17763
subst 17715 17716 17710 17731 17764
* 3563 9
* 3563 186
= 17767 4536
refl 17766
law 17769
subst 17768 9 4480 14899 17770
* 0 186
= 17680 17772
refl 17701
law 17774
subst 17773 920 3563 3584 17775
subst 17712 17766 17713 17771 17776
subst 17712 17713 17710 17765 17777
subst 17711 17701 17710 17778 17775
+ 17709 54
+ 54 8725
+ 17781 54
= 17782 0
+ 54 17164
+ 8725 54
+ 54 17785
= 17786 374
= 17785 0
+ 20 9017
= 17789 28
refl 17169
law 17791
subst 17790 8988 4480 14883 17792
+ 8725 0
+ 20 28
= 17794 17795
spec 12260 8 12261
spec 17796 54 17797
subst 17788 17169 17719 17793 17798
subst 17788 17719 17709 17726 17799
refl 17784
law 17801
subst 17787 17164 17709 17800 17802
+ 17781 0
+ 54 17794
= 17804 17805
spec 4484 17000 4485
spec 17806 54 17807
subst 17783 17784 17710 17803 17808
s 17709
= 0 17782
+ 17709 1
s 17812
+ 17781 1
s 17814
= 17815 211
add0 17709
law 17817
refl 17813
law 17819
subst 17816 17812 17709 17818 17820
addS 17709 1
law 17822
subst 17783 17813 17810 17821 17823
refl 17780
law 17825
subst 17811 17780 17810 17824 17826
= 17632 211
= 17438 6263
subst 17829 1220 17000 17050 17564
subst 17440 17164 17709 17800 17830
refl 17676
law 17832
subst 17828 1221 17709 17831 17833
subst 17705 17810 17780 17827 17834
subst 17705 17780 17710 17809 17835
subst 17705 17710 17701 17779 17836
mp 17704 17708 17837
mp 17689 17703 17838
= 2195 17438
imp 17840 92
all 17841
imp 17842 92
= 17681 1220
imp 17844 92
all 17845
imp 17846 92
= 17694 1291
imp 17848 92
all 17849
imp 17850 92
= 2348 8
imp 17852 92
all 17853
imp 17854 92
imp 17855 17698
imp 17851 17856
+ 3298 0
= 17858 20
imp 17859 92
all 17860
imp 17861 92
= 17858 8
imp 17863 92
all 17864
imp 17865 92
imp 126 17866
imp 17862 17867
all 17868
spec 143 17701 2244
spec 17869 932 17870
spec 17857 1221 17871
= 17694 1220
imp 17873 92
all 17874
imp 17875 92
imp 11100 17876
imp 4744 17877
spec 4761 9 4775
spec 17878 0 17879
mp 4744 17880 4778
spec 254 0 2244
spec 253 8 17882
mp 17631 17883 2244
mp 204 17881 17884
mp 17847 17872 17885
imp 17182 17855
spec 128 932 2244
spec 17887 1221 17888
mp 1222 17889 2244
mp 17843 17886 17890
mp 17685 17839 17891
mp 17637 17679 17892
spec 110 1221 2244
mp 17643 17893 17894
mp 17637 17638 17895
mp 92 2244 17896
intro 17897
s 1291
+ 17899 0
= 17900 1291
imp 17901 92
all 17902
imp 17903 92
spec 199 1220 2244
= 2348 1291
imp 17906 92
all 17907
imp 17908 92
+ 6499 0
= 17910 2342
imp 17911 92
all 17912
imp 17913 92
= 2350 8
imp 17915 92
all 17916
imp 17917 92
= 17910 8
imp 17919 92
all 17920
imp 17921 92
imp 17918 17922
imp 17914 17923
+ 3241 0
= 17925 20
imp 17926 92
all 17927
imp 17928 92
= 17925 8
imp 17930 92
all 17931
imp 17932 92
imp 126 17933
imp 17929 17934
all 17935
s 1220
spec 143 17937 2244
spec 17936 1220 17938
spec 17924 1220 17939
= 2195 1291
imp 17941 92
all 17942
imp 17943 92
= 17900 1220
imp 17945 92
all 17946
imp 17947 92
= 17910 1291
imp 17949 92
all 17950
imp 17951 92
imp 17855 17922
imp 17952 17953
spec 17936 932 17938
spec 17954 1220 17955
= 17937 932
= 17899 0
imp 17958 17922
spec 128 17937 2244
spec 17959 932 17960
= 0 1220
subst 17962 932 1221 2244 17199
subst 17439 1221 17709 17831 17564
s 17000
= 0 17785
+ 17000 1
s 17967
+ 8725 1
s 17969
= 17970 211
add0 17000
law 17972
refl 17968
law 17974
subst 17971 17967 17000 17973 17975
addS 17000 1
law 17977
subst 17788 17968 17965 17976 17978
refl 17164
law 17980
subst 17966 17164 17965 17979 17981
= 17899 211
refl 17937
law 17984
subst 17983 1220 17000 17050 17985
subst 17958 17965 17164 17982 17986
subst 17958 17164 17709 17800 17987
subst 17958 17709 1221 17964 17988
subst 17958 1221 932 17963 17989
mp 17957 17961 17990
mp 17948 17956 17991
spec 4761 0 4775
spec 4760 8 17993
mp 4744 17994 4778
mp 222 17995 2244
mp 17944 17992 17996
mp 17904 17940 17997
spec 110 1220 2244
mp 17909 17998 17999
mp 17904 17905 18000
mp 92 2244 18001
intro 18002
mp 17631 17898 18003
intro 18004
dne 18005
intro 18006
gen 18007
gen 18008
mp 1225 17630 18009
intro 18010
imp 17424 945
spec 947 8 2244
spec 18012 0 18013
mp 944 18014 2244
mp 8494 2244 2244
intro 18016
intro 18017
mp 8496 8497 18018
intro 18019
dne 18020
imp 209 8480
imp 8480 209
imp 18023 92
imp 18022 18024
imp 209 8484
imp 8484 209
imp 18027 92
imp 18026 18028
imp 18029 92
imp 17424 18030
= 73 145
imp 18032 92
all 18033
imp 18034 92
imp 209 18035
imp 18035 209
imp 18037 92
imp 18036 18038
imp 18039 92
imp 1195 18040
all 18041
spec 1173 8 2244
spec 18042 920 18043
spec 18031 0 18044
mp 944 18045 2244
mp 18022 2244 2244
intro 18047
intro 18048
mp 18025 18046 18049
intro 18050
dne 18051
mp 209 18052 2244
mp 8480 18021 18053
mp 8462 2244 18054
intro 18055
mp 210 18015 18056
intro 18057
gen 18058
intro 18059
mp 1214 2244 18060
imp 944 92
all 18062
spec 493 0 2244
spec 492 920 18064
= 1 54
= 374 54
imp 18067 92
all 18068
imp 18069 92
spec 5275 54 5276
spec 378 1 2244
mp 18070 18071 18072
imp 17424 872
spec 18074 0 2244
mp 944 18075 2244
imp 17424 209
all 18077
imp 8462 18078
imp 18078 8462
imp 18080 92
imp 18079 18081
spec 1209 8 2244
mp 18079 2244 2244
intro 18084
intro 18085
mp 18082 18083 18086
intro 18087
dne 18088
mp 8462 18089 2244
spec 18077 0 18090
mp 944 18091 2244
subst 922 0 1 18092 3593
subst 3415 0 54 18076 18093
mp 18066 18073 18094
mp 92 2244 18095
intro 18096
gen 18097
mp 18063 18065 18098
intro 18099
dne 18100
intro 18101
intro 18102
mp 1215 18061 18103
intro 18104
gen 18105
mp 1219 18011 18106
intro 18107
+ 20 1220
+ 1 932
= 18109 18110
imp 18111 92
all 18112
imp 18113 92
imp 18114 92
all 18115
imp 18116 92
+ 130 72
+ 1 73
= 18118 18119
imp 18120 92
all 18121
imp 18122 92
imp 18123 92
all 18124
imp 18125 92
imp 489 209
all 18127
imp 425 18128
imp 18126 18129
spec 1201 0 2244
spec 1200 1 18131
spec 18130 920 18132
imp 957 18117
spec 634 920 2244
spec 18134 0 18135
mp 957 18136 17145
mp 18117 18133 18137
= 3563 920
spec 925 54 2244
mp 18139 18140 17119
intro 18141
mp 927 18138 18142
intro 18143
mp 1205 2244 18144
imp 18117 957
spec 564 920 2244
spec 18146 0 18147
+ 130 1220
= 18149 18110
imp 18150 92
all 18151
imp 18152 92
imp 18153 92
all 18154
imp 18155 92
+ 145 1220
+ 20 932
= 18157 18158
imp 18159 92
all 18160
imp 18161 92
imp 18162 92
all 18163
imp 18164 92
spec 18077 0 2244
mp 944 18166 2244
+ 130 932
= 18109 18168
imp 18169 92
all 18170
imp 18171 92
imp 18172 92
all 18173
imp 18174 92
= 18149 18158
imp 18176 92
all 18177
imp 18178 92
imp 18179 92
all 18180
imp 18181 92
imp 18182 18175
all 18183
spec 621 920 2244
spec 18184 0 18185
spec 18183 8 18186
+ 145 932
= 18109 18188
imp 18189 92
all 18190
imp 18191 92
imp 18192 92
all 18193
imp 18194 92
imp 17424 18195
+ 258 453
= 550 18197
imp 18198 92
all 18199
imp 18200 92
imp 18201 92
all 18202
imp 18203 92
imp 1195 18204
all 18205
spec 752 8 2244
spec 18206 920 18207
spec 18196 0 18208
mp 944 18209 2244
mp 18175 18187 18210
subst 18165 0 1 18167 18211
mp 18156 2244 18212
intro 18213
gen 18214
mp 18063 18065 18215
intro 18216
dne 18217
mp 18117 18148 18218
mp 957 8530 18219
intro 18220
mp 1206 18145 18221
intro 18222
gen 18223
mp 1210 18108 18224
intro 18225
imp 667 122
imp 764 18227
imp 585 18228
all 18229
spec 1041 8 2244
spec 18230 0 18231
spec 1039 20 18232
+ 258 166
= 18234 742
imp 18235 92
all 18236
imp 18237 92
imp 18238 92
all 18239
imp 18240 92
+ 832 601
= 600 18242
imp 18243 92
all 18244
imp 18245 92
imp 18246 92
all 18247
imp 18248 92
+ 832 599
= 18250 602
imp 18251 92
all 18252
imp 18253 92
imp 18254 92
all 18255
imp 18256 92
imp 18257 609
imp 18249 18258
+ 145 1106
+ 130 1108
= 18260 18261
imp 18262 92
all 18263
imp 18264 92
imp 18265 92
all 18266
imp 18267 92
+ 130 1106
+ 20 1108
= 18269 18270
imp 18271 92
all 18272
imp 18273 92
imp 18274 92
all 18275
imp 18276 92
= 18260 18270
imp 18278 92
all 18279
imp 18280 92
imp 18281 92
all 18282
imp 18283 92
imp 18277 18284
imp 18268 18285
all 18286
all 18287
spec 597 8 2244
spec 18288 0 18289
spec 595 130 18290
spec 18259 20 18291
imp 446 4942
= 454 258
imp 18294 92
all 18295
imp 18296 92
imp 18297 92
imp 431 18298
imp 18299 92
imp 452 18300
imp 18301 92
imp 18293 18302
imp 18303 92
= 610 18242
imp 18305 92
all 18306
imp 18307 92
imp 18308 92
all 18309
imp 18310 92
imp 18304 18311
imp 471 6186
= 478 832
imp 18314 92
all 18315
imp 18316 92
imp 18317 92
imp 252 18318
imp 18319 92
imp 477 18320
imp 18321 92
imp 18313 18322
imp 18323 92
+ 1594 453
= 550 18325
imp 18326 92
all 18327
imp 18328 92
imp 18329 92
all 18330
imp 18331 92
imp 18324 18332
all 18333
spec 752 130 2244
spec 18334 8 18335
spec 18312 0 18336
mp 1195 18337 2244
mp 18204 18292 18338
mp 18241 18339 2244
mp 749 18233 18340
mp 1192 2244 2244
intro 18342
intro 18343
mp 1194 2244 18344
intro 18345
dne 18346
imp 7387 425
imp 11895 18348
spec 16471 186 16472
spec 18349 8 18350
imp 115 378
spec 193 1 2244
spec 18352 20 18353
mp 7379 18354 7405
mp 11891 18351 18355
mp 13927 18356 2244
mp 477 18347 18357
mp 252 2244 2244
intro 18359
intro 18360
mp 1190 18358 18361
intro 18362
dne 18363
mp 252 18341 18364
mp 13927 18365 2244
intro 18366
gen 18367
intro 18368
intro 18369
gen 18370
gen 18371
gen 18372
mp 1202 18226 18373
intro 18374
+ 145 166
= 18376 551
imp 18377 92
all 18378
imp 18379 92
imp 18380 92
all 18381
imp 18382 92
+ 1 601
= 610 18384
imp 18385 92
all 18386
imp 18387 92
imp 18388 92
all 18389
imp 18390 92
imp 18391 539
spec 564 8 2244
spec 18392 20 18393
+ 258 599
= 18395 602
imp 18396 92
all 18397
imp 18398 92
imp 18399 92
all 18400
imp 18401 92
+ 20 566
= 18403 569
imp 18404 92
all 18405
imp 18406 92
imp 18407 92
all 18408
imp 18409 92
imp 585 18410
all 18411
spec 621 8 2244
spec 18412 0 18413
spec 619 20 18414
+ 258 601
= 610 18416
imp 18417 92
all 18418
imp 18419 92
imp 18420 92
all 18421
imp 18422 92
imp 465 18423
imp 471 4942
= 478 258
imp 18426 92
all 18427
imp 18428 92
imp 18429 92
imp 252 18430
imp 18431 92
imp 477 18432
imp 18433 92
imp 18425 18434
imp 18435 92
+ 832 453
= 550 18437
imp 18438 92
all 18439
imp 18440 92
imp 18441 92
all 18442
imp 18443 92
imp 18436 18444
all 18445
spec 752 20 2244
spec 18446 8 18447
spec 18424 0 18448
mp 489 18449 2244
mp 749 18415 18450
subst 18402 0 1 2244 18451
mp 18383 18394 18452
intro 18453
mp 1166 2244 18454
imp 446 209
= 454 1
imp 18457 92
all 18458
imp 18459 92
imp 18460 92
imp 431 18461
imp 18462 92
imp 452 18463
imp 18464 92
imp 18456 18465
imp 18466 92
imp 18467 92
all 18468
imp 1158 92
all 18470
imp 18471 92
spec 493 1 2244
spec 18472 8 18473
imp 754 209
+ 601 8
= 18476 1
imp 18477 92
all 18478
imp 18479 92
imp 18480 92
imp 667 18481
imp 18482 92
imp 760 18483
imp 18484 92
imp 18475 18485
imp 18486 92
imp 18487 209
spec 1160 20 2244
spec 18488 0 18489
mp 18467 18490 2244
= 18395 18384
imp 18492 92
all 18493
imp 18494 92
imp 18495 92
all 18496
imp 18497 92
imp 18498 122
imp 122 18498
imp 18500 92
imp 18499 18501
= 20 145
imp 754 18503
+ 601 130
= 18505 258
imp 18506 92
all 18507
imp 18508 92
imp 18509 92
imp 10523 18510
imp 18511 92
imp 760 18512
imp 18513 92
imp 18504 18514
imp 18515 92
+ 832 566
+ 1 568
= 18517 18518
imp 18519 92
all 18520
imp 18521 92
imp 18522 92
all 18523
imp 18524 92
imp 18525 717
imp 717 18525
imp 18527 92
imp 18526 18528
imp 18529 92
imp 18487 18530
imp 18516 18531
imp 1070 11367
= 1081 832
imp 18534 92
all 18535
imp 18536 92
imp 18537 92
imp 1080 18538
imp 18539 92
imp 1076 18540
imp 18541 92
imp 18533 18542
imp 18543 92
imp 1070 209
= 1094 1
imp 18546 92
all 18547
imp 18548 92
imp 18549 92
imp 710 18550
imp 18551 92
imp 1076 18552
imp 18553 92
imp 18545 18554
imp 18555 92
+ 1594 1106
+ 1 1108
= 18557 18558
imp 18559 92
all 18560
imp 18561 92
imp 18562 92
all 18563
imp 18564 92
imp 18565 122
imp 122 18565
imp 18567 92
imp 18566 18568
imp 18569 92
imp 18556 18570
imp 18544 18571
all 18572
= 8 832
imp 2403 18574
+ 1108 20
= 18576 1594
imp 18577 92
all 18578
imp 18579 92
imp 18580 92
imp 1683 18581
imp 18582 92
imp 11219 18583
imp 18584 92
imp 18575 18585
imp 18586 92
imp 2403 472
+ 1108 8
= 18589 130
imp 18590 92
all 18591
imp 18592 92
imp 18593 92
imp 12098 18594
imp 18595 92
imp 11219 18596
imp 18597 92
imp 18588 18598
imp 18599 92
* 1594 8
+ 1334 18601
+ 145 15474
= 18602 18603
imp 18604 92
all 18605
imp 18606 92
imp 18607 92
all 18608
imp 18609 92
imp 18610 122
imp 122 18610
imp 18612 92
imp 18611 18613
imp 18614 92
imp 18600 18615
imp 18587 18616
all 18617
all 18618
imp 2493 1071
+ 15474 20
= 18621 145
imp 18622 92
all 18623
imp 18624 92
imp 18625 92
imp 10593 18626
imp 18627 92
imp 14008 18628
imp 18629 92
imp 18620 18630
imp 18631 92
imp 2493 472
= 10 1594
imp 18634 92
all 18635
imp 18636 92
+ 15474 8
= 18638 130
imp 18639 92
all 18640
imp 18641 92
imp 18642 92
imp 18637 18643
imp 18644 92
imp 14008 18645
imp 18646 92
imp 18633 18647
imp 18648 92
+ 258 15485
+ 145 15507
= 18650 18651
imp 18652 92
all 18653
imp 18654 92
imp 18655 92
all 18656
imp 18657 92
imp 18658 122
imp 122 18658
imp 18660 92
imp 18659 18661
imp 18662 92
imp 18649 18663
imp 18632 18664
all 18665
all 18666
all 18667
spec 1127 20 2244
spec 18668 130 18669
spec 18619 1 18670
spec 18573 8 18671
spec 18532 0 18672
mp 1141 18673 2244
mp 18467 18674 2244
mp 18499 2244 2244
intro 18676
intro 18677
mp 18502 18675 18678
intro 18679
dne 18680
= 601 8
imp 18682 92
all 18683
imp 18684 92
= 18403 18518
imp 18686 92
all 18687
imp 18688 92
imp 18689 92
all 18690
imp 18691 92
imp 18685 18692
spec 634 20 2244
spec 18693 130 18694
mp 831 18695 2244
mp 18498 18681 18696
subst 717 0 1 18491 18697
mp 471 2244 18698
intro 18699
gen 18700
mp 18469 18474 18701
intro 18702
dne 18703
intro 18704
mp 1167 18455 18705
intro 18706
intro 18707
gen 18708
gen 18709
gen 18710
mp 1174 18375 18711
intro 18712
= 1 1
imp 471 18714
+ 73 1
= 18716 1
imp 18717 92
all 18718
imp 18719 92
imp 18720 92
imp 477 18721
imp 18722 92
imp 477 18723
imp 18724 92
imp 18715 18725
imp 18726 92
= 1130 1
imp 18728 92
all 18729
imp 18730 92
imp 18731 92
imp 1036 18732
imp 18733 92
imp 452 18734
imp 18735 92
imp 663 18736
imp 18737 92
imp 18467 122
imp 18738 18739
imp 754 471
= 765 1
imp 18742 92
all 18743
imp 18744 92
imp 18745 92
imp 764 18746
imp 18747 92
imp 760 18748
imp 18749 92
imp 18741 18750
imp 18751 92
imp 18487 122
imp 18752 18753
all 18754
all 18740
all 18756
spec 1146 1 2244
spec 18757 8 18758
spec 18755 0 18759
spec 18740 1 18760
mp 1158 18761 2244
refl 1
law 18763
intro 18764
mp 18715 2244 18765
mp 477 2244 2244
* 8 1
+ 18768 1
= 18769 1
spec 18718 1 2244
* 20 1
+ 18772 1
= 18773 0
= 18773 2
mul0 8
law 18776
refl 18769
law 18778
subst 18775 18768 1 18777 18779
subst 18774 3736 1 3738 18780
mp 18770 18771 18781
intro 18782
mp 18720 18767 18783
intro 18784
intro 18785
mp 18724 18766 18786
intro 18787
mp 18727 18762 18788
intro 18789
gen 18790
gen 18791
mp 1161 18713 18792
intro 18793
imp 10523 1132
imp 18795 92
= 765 258
imp 18797 92
all 18798
imp 18799 92
imp 18800 92
imp 764 18801
imp 18802 92
imp 700 18798
imp 18804 92
imp 7427 92
imp 122 18806
+ 599 130
= 18808 258
imp 18809 92
imp 10527 18810
imp 18811 92
= 2085 832
imp 18813 92
all 18814
imp 18815 92
* 258 20
+ 18817 145
= 18818 832
imp 18819 92
imp 18816 18820
imp 18821 92
+ 566 0
= 18823 832
imp 18824 92
imp 12098 18825
imp 18826 92
imp 2347 92
imp 40 18828
imp 18829 92
imp 18827 18830
imp 18822 18831
= 2646 1594
imp 18833 92
all 18834
imp 18835 92
* 832 130
+ 18837 258
= 18838 1594
imp 18839 92
imp 18836 18840
imp 18841 92
+ 1106 0
= 18843 1594
imp 18844 92
imp 18637 18845
imp 18846 92
imp 4192 92
imp 716 18848
imp 18849 92
imp 18847 18850
imp 18842 18851
all 18852
* 1594 145
+ 18854 20
= 18855 1334
imp 18856 92
imp 1338 18857
imp 18858 92
= 10 1334
imp 18860 92
all 18861
imp 18862 92
+ 18601 0
= 18864 1334
imp 18865 92
imp 18863 18866
imp 18867 92
= 145 8
imp 18869 718
imp 18870 92
imp 18868 18871
imp 18859 18872
all 18873
all 18874
* 1334 130
+ 18876 20
= 18877 1355
imp 18878 92
imp 2150 18879
imp 18880 92
= 10 1355
imp 18882 92
all 18883
imp 18884 92
+ 15485 0
= 18886 1355
imp 18887 92
imp 18885 18888
imp 18889 92
imp 18890 720
imp 18881 18891
all 18892
all 18893
all 18894
= 702 2269
imp 18896 92
imp 700 18897
imp 18898 92
= 711 2269
imp 18900 92
imp 710 18901
imp 18902 92
imp 18903 720
imp 18899 18904
all 18905
all 18906
all 18907
all 18908
spec 727 258 2244
spec 18909 145 18910
spec 18895 8 18911
spec 18875 130 18912
spec 18853 0 18913
spec 18832 20 18914
mp 18812 18915 2244
mp 18805 18916 2244
mp 7427 2244 2244
intro 18918
intro 18919
mp 18807 18917 18920
intro 18921
dne 18922
intro 18923
mp 700 2244 2244
mp 18797 18925 2244
intro 18926
mp 18805 18924 18927
mp 7427 2244 18928
intro 18929
gen 18930
mp 18799 2244 18931
intro 18932
dne 18933
intro 18934
mp 18800 2244 2244
intro 18936
intro 18937
mp 18802 2244 18938
intro 18939
dne 18940
mp 18800 18935 18941
intro 18942
mp 764 2244 2244
intro 18944
intro 18945
mp 18802 2244 18946
intro 18947
dne 18948
mp 764 18943 18949
intro 18950
imp 754 6166
imp 760 18803
imp 18953 92
imp 18952 18954
mp 18953 2244 2244
intro 18956
intro 18957
mp 18955 2244 18958
intro 18959
dne 18960
= 1 130
imp 18962 92
= 5 145
imp 18964 92
all 18965
imp 18966 92
imp 5274 425
imp 115 18968
spec 228 1 2244
spec 18969 130 18970
spec 115 130 2244
mp 18967 18971 18972
subst 209 1 130 2244 18764
mp 754 2244 18974
intro 18975
mp 18963 18973 18976
mp 760 18961 18977
mp 18803 18951 18978
intro 18979
mp 10523 2244 2244
mp 1131 18981 2244
intro 18982
mp 18796 18980 18983
mp 40 2244 18984
intro 18985
gen 18986
mp 1133 2244 18987
intro 18988
dne 18989
intro 18990
mp 1134 2244 2244
intro 18992
intro 18993
mp 1136 2244 18994
intro 18995
dne 18996
mp 1134 18991 18997
intro 18998
mp 1036 2244 2244
intro 19000
intro 19001
mp 1136 2244 19002
intro 19003
dne 19004
mp 1036 18999 19005
intro 19006
mp 1138 2244 2244
intro 19008
intro 19009
mp 1140 2244 19010
intro 19011
dne 19012
= 1 20
imp 19014 92
spec 18969 20 18970
mp 7379 19016 7405
subst 209 1 20 2244 18764
mp 446 2244 19018
intro 19019
mp 19015 19017 19020
mp 452 19013 19021
mp 1137 19007 19022
mp 122 2244 19023
intro 19024
mp 448 2244 2244
intro 19026
intro 19027
mp 464 2244 19028
intro 19029
dne 19030
mp 446 19031 2244
subst 922 0 130 19032 3593
mp 1129 2244 2244
intro 19034
intro 19035
mp 1140 2244 19036
intro 19037
dne 19038
mp 446 19039 2244
subst 717 130 0 19033 19040
mp 122 2244 19041
intro 19042
mp 818 19025 19043
intro 19044
dne 19045
intro 19046
intro 19047
gen 19048
gen 19049
gen 19050
gen 19051
mp 1147 18794 19052
intro 19053
+ 145 18601
+ 20 15474
= 19055 19056
imp 19057 92
all 19058
imp 19059 92
imp 19060 92
all 19061
imp 19062 92
imp 12098 717
imp 8708 19064
imp 19063 19065
+ 130 15485
+ 20 15507
= 19067 19068
imp 19069 92
all 19070
imp 19071 92
imp 19072 92
all 19073
imp 19074 92
imp 18637 122
imp 10593 19076
imp 19075 19077
all 19078
spec 1041 145 2244
spec 19079 8 19080
spec 19066 0 19081
= 1107 18270
imp 19083 92
all 19084
imp 19085 92
imp 19086 92
all 19087
imp 19088 92
+ 258 1108
= 18269 19090
imp 19091 92
all 19092
imp 19093 92
imp 19094 92
all 19095
imp 19096 92
+ 832 15474
= 19055 19098
imp 19099 92
all 19100
imp 19101 92
imp 19102 92
all 19103
imp 19104 92
+ 832 18601
= 19106 19056
imp 19107 92
all 19108
imp 19109 92
imp 19110 92
all 19111
imp 19112 92
imp 19113 19063
imp 19105 19114
+ 130 15507
= 18650 19116
imp 19117 92
all 19118
imp 19119 92
imp 19120 92
all 19121
imp 19122 92
= 18650 19068
imp 19124 92
all 19125
imp 19126 92
imp 19127 92
all 19128
imp 19129 92
imp 19075 19130
imp 19123 19131
all 19132
* 1355 8
+ 145 19134
* 1355 0
+ 130 19136
= 19135 19137
imp 19138 92
all 19139
imp 19140 92
imp 19141 92
all 19142
imp 19143 92
+ 130 19134
+ 20 19136
= 19145 19146
imp 19147 92
all 19148
imp 19149 92
imp 19150 92
all 19151
imp 19152 92
= 19135 19146
imp 19154 92
all 19155
imp 19156 92
imp 19157 92
all 19158
imp 19159 92
imp 19153 19160
imp 19144 19161
all 19162
all 19163
spec 597 145 2244
spec 19164 8 19165
spec 19133 130 19166
spec 19115 0 19167
imp 2403 4942
= 18589 258
imp 19170 92
all 19171
imp 19172 92
imp 19173 92
imp 12098 19174
imp 19175 92
imp 11219 19176
imp 19177 92
imp 19169 19178
imp 19179 92
+ 20 18601
= 19181 19098
imp 19182 92
all 19183
imp 19184 92
imp 19185 92
all 19186
imp 19187 92
imp 19180 19188
spec 18334 145 18335
spec 19189 8 19190
mp 1092 19191 2244
mp 19097 19168 19192
+ 258 15474
= 19106 19194
imp 19195 92
all 19196
imp 19197 92
imp 19198 92
all 19199
imp 19200 92
+ 258 18601
= 19202 19056
imp 19203 92
all 19204
imp 19205 92
imp 19206 92
all 19207
imp 19208 92
imp 19209 19113
imp 19201 19210
+ 1594 15485
= 19212 19116
imp 19213 92
all 19214
imp 19215 92
imp 19216 92
all 19217
imp 19218 92
= 19212 19068
imp 19220 92
all 19221
imp 19222 92
imp 19223 92
all 19224
imp 19225 92
imp 19075 19226
imp 19219 19227
all 19228
spec 19164 130 19165
spec 19229 20 19230
spec 19211 0 19231
mp 1116 19232 2244
+ 20 1106
= 19234 1109
imp 19235 92
all 19236
imp 19237 92
imp 19238 92
all 19239
imp 19240 92
+ 130 18601
= 19242 19056
imp 19243 92
all 19244
imp 19245 92
imp 19246 92
all 19247
imp 19248 92
+ 130 15474
= 19181 19250
imp 19251 92
all 19252
imp 19253 92
imp 19254 92
all 19255
imp 19256 92
imp 19249 19257
+ 20 15485
= 19259 19116
imp 19260 92
all 19261
imp 19262 92
imp 19263 92
all 19264
imp 19265 92
imp 19075 19266
all 19267
spec 621 145 2244
spec 19268 0 19269
spec 19258 20 19270
imp 2403 447
= 18589 145
imp 19273 92
all 19274
imp 19275 92
imp 19276 92
imp 12098 19277
imp 19278 92
imp 11219 19279
imp 19280 92
imp 19272 19281
imp 19282 92
= 19181 19194
imp 19284 92
all 19285
imp 19286 92
imp 19287 92
all 19288
imp 19289 92
imp 19283 19290
spec 18446 145 18447
spec 19291 0 19292
mp 1105 19293 2244
mp 19241 19271 19294
mp 18284 19233 19295
mp 19089 19193 19296
mp 18277 19082 19297
mp 1089 2244 2244
intro 19299
intro 19300
mp 1091 2244 19301
intro 19302
dne 19303
= 1 145
imp 19305 92
= 5 258
imp 19307 92
all 19308
imp 19309 92
spec 18969 145 18970
spec 115 145 2244
mp 19310 19311 19312
subst 209 1 145 2244 18764
mp 1070 2244 19314
intro 19315
mp 19306 19313 19316
mp 1076 19304 19317
mp 1080 2244 2244
intro 19319
intro 19320
mp 1087 19318 19321
intro 19322
dne 19323
mp 1080 19298 19324
mp 1102 2244 2244
intro 19326
intro 19327
mp 1104 2244 19328
intro 19329
dne 19330
mp 1076 19331 19317
mp 710 2244 2244
intro 19333
intro 19334
mp 1100 19332 19335
intro 19336
dne 19337
mp 710 19325 19338
mp 122 2244 19339
intro 19340
mp 1093 2244 2244
intro 19342
intro 19343
mp 1104 2244 19344
intro 19345
dne 19346
mp 1070 19347 2244
subst 922 0 20 19348 3593
+ 258 1053
+ 145 51
= 19350 19351
imp 19352 92
all 19353
imp 19354 92
imp 19355 92
all 19356
imp 19357 92
imp 19358 7427
imp 7427 19358
imp 19360 92
imp 19359 19361
+ 832 1053
= 19363 1055
imp 19364 92
all 19365
imp 19366 92
imp 19367 92
all 19368
imp 19369 92
imp 19370 2347
imp 2347 19370
imp 19372 92
imp 19371 19373
imp 19374 92
spec 1068 130 2244
spec 19375 20 19376
mp 19359 2244 2244
intro 19378
intro 19379
mp 19362 19377 19380
intro 19381
dne 19382
+ 832 72
+ 258 73
= 19384 19385
imp 19386 92
all 19387
imp 19388 92
imp 19389 92
all 19390
imp 19391 92
subst 19392 145 1 2244 2244
mp 19358 19383 19393
subst 2347 20 0 19349 19394
mp 1072 2244 2244
intro 19396
intro 19397
mp 1091 2244 19398
intro 19399
dne 19400
mp 1070 19401 2244
subst 717 130 0 19395 19402
mp 122 2244 19403
intro 19404
mp 2402 19341 19405
intro 19406
dne 19407
intro 19408
mp 1117 2244 19409
= 18269 1109
imp 19411 92
all 19412
imp 19413 92
imp 19414 92
all 19415
imp 19416 92
= 1107 18261
imp 19418 92
all 19419
imp 19420 92
imp 19421 92
all 19422
imp 19423 92
= 19106 18603
imp 19425 92
all 19426
imp 19427 92
imp 19428 92
all 19429
imp 19430 92
imp 19063 19113
imp 19431 19432
spec 19229 8 19230
spec 19433 20 19434
= 19181 18603
imp 19436 92
all 19437
imp 19438 92
imp 19439 92
all 19440
imp 19441 92
imp 19063 19442
spec 19268 8 19269
spec 19443 130 19444
mp 19097 19445 19192
mp 19424 19435 19446
subst 472 8 0 2244 3729
subst 19290 0 8 19448 19294
mp 19417 19447 19449
intro 19450
mp 1118 19410 19451
intro 19452
intro 19453
intro 19454
gen 19455
gen 19456
gen 19457
gen 19458
gen 19459
mp 1128 19054 19460
intro 19461
* 1 20
+ 145 19463
= 19464 0
= 1054 0
= 1054 131
refl 1055
law 19468
subst 19467 51 1 17369 19469
subst 19466 8954 20 15276 19470
subst 19465 1055 20 19471 2244
= 0 19464
= 19464 146
spec 52 8 2244
refl 1054
law 19476
subst 19474 1053 1 19475 19477
subst 19465 6652 130 6658 19478
subst 19473 1054 130 19479 19477
subst 2347 1054 20 19472 19480
mp 7427 2244 19481
intro 19482
gen 19483
mp 1058 2244 19484
intro 19485
dne 19486
mp 40 2244 19487
intro 19488
gen 19489
mp 1061 2244 19490
intro 19491
dne 19492
intro 19493
mp 1063 2244 19494
+ 145 1053
= 19496 1055
imp 19497 92
all 19498
imp 19499 92
imp 19500 92
all 19501
imp 19502 92
+ 20 1053
= 19504 1055
imp 19505 92
all 19506
imp 19507 92
imp 19508 92
all 19509
imp 19510 92
spec 1051 1 2244
spec 19511 8 19512
subst 19503 8 0 2244 19513
intro 19514
mp 1064 19495 19515
intro 19516
gen 19517
gen 19518
mp 1069 19462 19519
intro 19520
+ 8 18772
+ 8 73
= 19522 19523
imp 19524 92
all 19525
imp 19526 92
spec 1048 1 2244
+ 0 18768
= 19529 19529
spec 19525 1 2244
refl 19529
law 19532
mp 19530 19531 19533
intro 19534
mp 19527 19528 19535
intro 19536
gen 19537
gen 19538
mp 1052 19521 19539
intro 19540
+ 8 145
= 696 19542
imp 19543 92
all 19544
imp 19545 92
imp 19546 139
imp 592 19547
+ 8 258
= 187 19549
imp 19550 92
all 19551
imp 19552 92
imp 19553 126
imp 18277 19554
all 19555
spec 1031 20 2244
spec 19556 8 19557
spec 19548 0 19558
mp 609 19559 2244
= 131 1023
imp 19561 92
all 19562
imp 19563 92
imp 1636 11100
imp 10523 19565
spec 11109 20 11110
spec 19566 45 19567
mp 1036 19568 2244
spec 19562 0 2244
mp 11700 19570 8978
intro 19571
mp 19564 19569 19572
mp 1027 19560 19573
mp 126 17317 19574
= 10 977
imp 19576 92
all 19577
imp 19578 92
= 187 19542
imp 19580 92
all 19581
imp 19582 92
imp 19583 126
imp 585 19584
spec 19556 0 19557
spec 19585 8 19586
+ 145 568
= 18403 19588
imp 19589 92
all 19590
imp 19591 92
imp 19592 92
all 19593
imp 19594 92
imp 592 19595
= 19234 18261
imp 19597 92
all 19598
imp 19599 92
imp 19600 92
all 19601
imp 19602 92
imp 18277 19603
all 19604
spec 621 20 2244
spec 19605 8 19606
spec 19596 0 19607
mp 609 19608 2244
mp 618 19587 19609
= 131 977
imp 19611 92
all 19612
imp 19613 92
spec 14857 12311 14858
mp 431 19615 2244
= 21 12311
spec 19612 8 2244
spec 8976 8 8977
mp 19617 19618 19619
intro 19620
mp 19614 19616 19621
mp 19579 19610 19622
mp 222 19575 19623
intro 19624
intro 19625
intro 19626
gen 19627
gen 19628
gen 19629
mp 1042 19541 19630
intro 19631
= 9025 20
imp 19633 92
all 19634
imp 19635 92
= 696 975
imp 19637 92
all 19638
imp 19639 92
+ 975 0
= 19641 8
imp 19642 92
all 19643
imp 19644 92
imp 19645 11100
imp 19640 19646
spec 11109 45 11110
spec 19647 8 19648
mp 1027 19649 2244
imp 204 19645
imp 585 19651
+ 10862 0
= 19653 8
imp 19654 92
all 19655
imp 19656 92
imp 204 19657
imp 18277 19658
all 19659
spec 1021 20 2244
spec 19660 0 19661
spec 19652 8 19662
mp 618 19663 19609
imp 1457 431
spec 254 8 2244
spec 19665 0 19666
mp 218 19667 2244
mp 252 19664 19668
mp 19636 19650 19669
mp 11095 11096 19670
intro 19671
dne 19672
intro 19673
intro 19674
gen 19675
gen 19676
gen 19677
mp 1032 19632 19678
intro 19679
= 131 279
imp 19681 92
all 19682
imp 19683 92
imp 11100 139
imp 19684 19685
spec 11839 9 11840
spec 19686 0 19687
spec 120 8 2244
mp 11662 19688 19689
mp 204 19690 2244
+ 130 145
+ 19692 0
= 19693 20
imp 19694 92
all 19695
imp 19696 92
= 177 20
imp 19698 92
all 19699
imp 19700 92
= 19693 153
imp 19702 92
all 19703
imp 19704 92
+ 145 258
+ 19706 0
= 19707 151
imp 19708 92
all 19709
imp 19710 92
= 152 8
imp 19712 92
all 19713
imp 19714 92
= 19707 8
imp 19716 92
all 19717
imp 19718 92
imp 19715 19719
imp 19711 19720
+ 258 832
+ 19722 0
= 19723 20
imp 19724 92
all 19725
imp 19726 92
= 19723 8
imp 19728 92
all 19729
imp 19730 92
imp 126 19731
imp 19727 19732
all 19733
spec 143 977 2244
spec 19734 28 19735
spec 19721 8 19736
= 19707 5688
imp 19738 92
all 19739
imp 19740 92
imp 10616 19741
imp 11887 19742
= 5354 258
imp 19744 92
all 19745
imp 19746 92
= 10561 1563
imp 19748 92
all 19749
imp 19750 92
imp 126 19751
imp 19747 19752
all 19753
= 8072 130
imp 19755 92
all 19756
imp 19757 92
+ 12147 0
= 19759 153
imp 19760 92
all 19761
imp 19762 92
imp 126 19763
imp 19758 19764
all 19765
all 19766
spec 162 20 2244
spec 19767 20 19768
spec 19754 130 19769
spec 19743 0 19770
mp 13975 19771 14038
= 568 8
imp 19773 92
all 19774
imp 19775 92
imp 210 10616
imp 19776 19777
spec 973 130 2244
spec 19778 0 19779
+ 151 568
= 567 19781
imp 19782 92
all 19783
imp 19784 92
imp 19785 92
all 19786
imp 19787 92
imp 19788 18685
imp 18685 19788
imp 19790 92
imp 19789 19791
+ 10560 1108
= 1107 19793
imp 19794 92
all 19795
imp 19796 92
imp 19797 92
all 19798
imp 19799 92
imp 19800 19776
imp 19776 19800
imp 19802 92
imp 19801 19803
imp 19804 92
+ 996 15474
= 19242 19806
imp 19807 92
all 19808
imp 19809 92
imp 19810 92
all 19811
imp 19812 92
= 1108 8
imp 19814 92
all 19815
imp 19816 92
imp 19813 19817
imp 19817 19813
imp 19819 92
imp 19818 19820
imp 19821 92
all 19822
spec 1011 130 2244
spec 19823 20 19824
spec 19805 0 19825
mp 19789 2244 2244
intro 19827
intro 19828
mp 19792 19826 19829
intro 19830
dne 19831
= 0 153
subst 19833 28 8 2244 9370
subst 19089 8 28 19834 2244
mp 19788 19832 19835
mp 18685 19780 19836
mp 210 19837 2244
mp 1636 19772 19838
mp 19705 19737 19839
= 153 0
imp 19841 19715
spec 128 28 2244
spec 19842 8 19843
mp 123 19844 2244
mp 19701 19840 19845
intro 19846
imp 7387 9992
spec 207 20 2244
spec 19848 8 19849
mp 13927 19850 2244
= 6652 0
= 6652 131
refl 8954
law 19854
subst 19853 1 0 17351 19855
subst 19852 28 8 2244 19856
= 0 6652
subst 19858 8954 20 15276 19855
subst 3414 8954 8 19857 19859
mp 40 19851 19860
intro 19861
mp 210 19847 19862
mp 19697 2244 19863
intro 19864
gen 19865
mp 125 19691 19866
intro 19867
dne 19868
intro 19869
intro 19870
gen 19871
gen 19872
gen 19873
mp 1022 19680 19874
intro 19875
imp 18692 18685
spec 564 20 2244
spec 19877 0 19878
+ 996 599
+ 6652 601
= 19880 19881
imp 19882 92
all 19883
imp 19884 92
imp 19885 92
all 19886
imp 19887 92
+ 977 566
+ 8954 568
= 19889 19890
imp 19891 92
all 19892
imp 19893 92
imp 19894 92
all 19895
imp 19896 92
= 577 18518
imp 19898 92
all 19899
imp 19900 92
imp 19901 92
all 19902
imp 19903 92
imp 19897 19904
+ 975 1106
+ 977 1108
= 19906 19907
imp 19908 92
all 19909
imp 19910 92
imp 19911 92
all 19912
imp 19913 92
imp 19914 18268
all 19915
+ 975 18601
+ 977 15474
= 19917 19918
imp 19919 92
all 19920
imp 19921 92
imp 19922 92
all 19923
imp 19924 92
= 19055 19250
imp 19926 92
all 19927
imp 19928 92
imp 19929 92
all 19930
imp 19931 92
imp 19925 19932
all 19933
all 19934
spec 989 20 2244
spec 19935 0 19936
spec 19916 1 19937
spec 19905 8 19938
+ 6413 566
= 19940 578
imp 19941 92
all 19942
imp 19943 92
imp 19944 92
all 19945
imp 19946 92
subst 8955 8953 8 14889 8958
refl 11
law 19949
spec 19596 11 19607
mp 1004 19951 2244
subst 19595 11 11 19950 19952
subst 19947 8 8953 19948 19953
mp 19888 19939 19954
mp 18391 19879 19955
intro 19956
mp 1005 2244 19957
= 19880 611
imp 19959 92
all 19960
imp 19961 92
imp 19962 92
all 19963
imp 19964 92
+ 6413 568
= 18403 19966
imp 19967 92
all 19968
imp 19969 92
imp 19970 92
all 19971
imp 19972 92
imp 19947 19973
spec 19605 11 19606
spec 19974 8 19975
+ 6654 568
= 18403 19977
imp 19978 92
all 19979
imp 19980 92
imp 19981 92
all 19982
imp 19983 92
imp 19904 19897
imp 18268 19914
all 19986
imp 19932 19925
all 19988
all 19989
spec 994 20 2244
spec 19990 0 19991
spec 19987 1 19992
spec 19985 8 19993
spec 18693 0 18694
mp 539 19995 2244
mp 18391 19994 19996
subst 19984 11 11 19950 19997
subst 19947 8953 8 14889 19998
mp 19965 19976 19999
intro 20000
mp 1006 19958 20001
intro 20002
gen 20003
gen 20004
gen 20005
mp 1012 19876 20006
intro 20007
+ 130 258
+ 20009 1106
+ 19692 1108
= 20010 20011
imp 20012 92
all 20013
imp 20014 92
imp 20015 92
all 20016
imp 20017 92
+ 145 832
+ 20019 18601
+ 19706 15474
= 20020 20021
imp 20022 92
all 20023
imp 20024 92
imp 20025 92
all 20026
imp 20027 92
* 832 20
+ 20009 20029
= 20030 20011
imp 20031 92
all 20032
imp 20033 92
spec 20026 8 2244
spec 20032 0 2244
= 20030 0
+ 20 567
+ 258 20029
+ 130 20039
= 20040 0
+ 20 569
+ 130 18260
= 20043 0
+ 12184 977
+ 19692 1106
= 0 20046
= 20046 0
+ 977 12184
+ 19692 12203
= 20050 0
+ 20 12680
+ 130 12230
+ 12203 131
= 20053 20054
spec 6344 12184 6345
spec 20055 130 20056
+ 20 12742
+ 130 12744
= 20059 131
refl 20058
law 20061
subst 20060 12742 12680 12747 20062
= 19693 6304
spec 6392 130 6393
spec 20064 12184 20065
subst 20051 20058 20052 20063 20066
subst 20051 20052 20045 20057 20067
= 20046 19693
refl 978
law 20070
subst 20069 568 12184 12823 20071
subst 20048 20049 20045 20068 20072
subst 20047 978 20045 20073 20071
= 20043 131
= 18260 0
= 18260 146
refl 569
law 20078
subst 20077 568 12184 12823 20079
subst 20076 12742 12680 12747 20080
refl 20042
law 20082
subst 20075 569 12680 20081 20083
subst 20044 20052 20045 20057 20084
subst 20044 20045 978 20074 20085
= 20040 131
refl 20038
law 20088
subst 20087 567 569 2244 20089
subst 20041 20042 978 20086 20090
+ 12186 975
= 0 20040
+ 12186 145
+ 20 20094
+ 130 12239
+ 12205 131
= 20096 20097
spec 6344 12186 6345
spec 20098 145 20099
= 20039 0
+ 145 12186
spec 12526 12186 12527
= 20039 5354
spec 12821 8 12822
refl 567
law 20106
subst 20104 566 12186 20105 20107
subst 20101 20102 20094 20103 20108
subst 20087 567 20094 20109 20089
subst 20041 20095 20092 20100 20110
subst 20093 20038 20092 20111 20089
+ 975 12186
+ 20009 12205
= 20114 0
+ 20 20102
+ 258 12205
+ 130 20117
= 20118 131
refl 20116
law 20120
subst 20119 20102 20094 20103 20121
+ 20009 0
+ 130 5354
= 20123 20124
spec 6392 145 6393
spec 20125 12186 20126
subst 20115 20116 20095 20122 20127
subst 20115 20095 20092 20100 20128
= 20030 20123
refl 976
law 20131
subst 20130 566 12186 20105 20132
subst 20037 20113 20092 20129 20133
subst 20037 20092 20038 20112 20134
subst 20037 20038 978 20091 20135
mp 979 20036 20136
intro 20137
mp 20034 20035 20138
intro 20139
mp 20028 2244 20140
intro 20141
gen 20142
mp 572 2244 20143
intro 20144
dne 20145
mp 20018 2244 20146
intro 20147
gen 20148
mp 575 2244 20149
intro 20150
dne 20151
intro 20152
gen 20153
gen 20154
gen 20155
gen 20156
mp 995 20008 20157
intro 20158
= 20039 1109
imp 20160 92
all 20161
imp 20162 92
spec 19199 8 2244
spec 20161 0 2244
= 20038 20042
+ 0 20039
+ 0 18260
= 20167 20168
= 20039 18260
imp 20169 20170
* 1594 130
+ 832 20172
+ 0 20173
= 20174 16
= 20173 8
imp 20175 20176
all 20177
spec 49 567 2244
spec 20178 569 20179
spec 20171 20 20180
= 0 20043
subst 20182 20042 20045 20085 20083
subst 20048 20045 20042 20183 20073
subst 20037 978 20042 20184 2244
= 0 20030
subst 20186 976 20092 20134 20132
subst 20041 20092 976 20187 20111
subst 20041 976 20042 20185 20188
mp 20166 20181 20189
mp 570 20165 20190
intro 20191
mp 20163 20164 20192
intro 20193
mp 19201 2244 20194
intro 20195
gen 20196
mp 981 2244 20197
intro 20198
dne 20199
mp 1116 2244 20200
intro 20201
gen 20202
mp 984 2244 20203
intro 20204
dne 20205
intro 20206
gen 20207
gen 20208
gen 20209
gen 20210
mp 990 20159 20211
intro 20212
+ 166 0
= 20214 20
imp 20215 92
all 20216
imp 20217 92
= 131 166
imp 20219 92
all 20220
imp 20221 92
= 146 164
imp 20223 92
all 20224
imp 20225 92
= 165 8
imp 20227 92
all 20228
imp 20229 92
imp 20230 1636
imp 20226 20231
spec 10858 73 10859
spec 20232 8 20233
= 146 599
imp 20235 92
all 20236
imp 20237 92
imp 425 20238
spec 969 20 2244
spec 20239 0 20240
spec 18969 0 18970
mp 115 20242 13935
subst 209 1 0 2244 18764
mp 209 2244 20244
intro 20245
mp 5274 20243 20246
mp 425 20241 20247
mp 20222 20234 20248
= 166 0
imp 20250 20230
spec 128 73 2244
spec 20251 8 20252
mp 559 20253 2244
mp 20218 20249 20254
intro 20255
mul0 20
law 20257
= 166 453
refl 73
law 20260
subst 20259 0 1 2244 20261
subst 20250 18772 1 20258 20262
= 0 166
subst 20264 73 8 2244 20261
subst 717 73 1 20263 20265
mp 471 2244 20266
intro 20267
mp 210 20256 20268
mp 135 2244 20269
intro 20270
gen 20271
mp 561 2244 20272
intro 20273
dne 20274
intro 20275
intro 20276
gen 20277
gen 20278
mp 974 20213 20279
intro 20280
+ 12356 0
= 20282 72
imp 20283 92
all 20284
imp 20285 92
= 28 12356
imp 20287 92
all 20288
imp 20289 92
= 131 13170
imp 20291 92
all 20292
imp 20293 92
+ 13170 0
= 20295 8
imp 20296 92
all 20297
imp 20298 92
imp 20299 139
imp 20294 20300
spec 11839 12353 11840
spec 20301 62 20302
= 8 12353
imp 717 139
spec 128 8 2244
spec 20305 12353 20306
= 0 12356
refl 12353
law 20309
subst 20308 12353 8 12379 20310
mp 20304 20307 20311
mp 20290 20303 20312
= 20295 166
imp 20314 92
all 20315
imp 20316 92
imp 425 20317
imp 13975 20318
= 165 599
imp 20320 92
all 20321
imp 20322 92
imp 126 20323
imp 11887 20324
all 20325
= 5354 130
imp 20327 92
all 20328
imp 20329 92
+ 18817 0
= 20331 166
imp 20332 92
all 20333
imp 20334 92
imp 126 20335
imp 20330 20336
all 20337
all 20338
spec 175 8 2244
spec 20339 8 20340
spec 20326 54 20341
spec 20319 0 20342
mp 11046 20343 11048
mp 425 20344 2244
mp 20286 20313 20345
intro 20346
gen 20347
gen 20348
mp 970 20281 20349
intro 20350
spec 8478 0 2244
subst 472 8 949 2244 3729
subst 17182 949 8 20353 17201
mp 954 20352 20354
intro 20355
mp 8480 2244 20356
intro 20357
gen 20358
mp 952 2244 20359
intro 20360
dne 20361
intro 20362
mp 958 2244 20363
spec 8460 0 2244
subst 17962 932 8 2244 17199
subst 717 932 949 17201 20366
mp 950 20365 20367
intro 20368
mp 8462 2244 20369
intro 20370
gen 20371
mp 956 2244 20372
intro 20373
dne 20374
intro 20375
mp 959 20364 20376
intro 20377
gen 20378
mp 963 20351 20379
intro 20380
= 11 54
imp 20382 92
all 20383
imp 20384 92
spec 232 0 2244
spec 231 54 20386
spec 495 54 14163
mp 941 2244 2244
intro 20389
intro 20390
mp 943 2244 20391
intro 20392
dne 20393
mp 927 20394 5278
mp 931 2244 2244
intro 20396
intro 20397
mp 939 20395 20398
intro 20399
dne 20400
mp 931 20388 20401
mp 20385 20387 20402
mp 425 20403 20247
intro 20404
intro 20405
gen 20406
gen 20407
mp 948 20381 20408
intro 20409
= 62 166
imp 20411 92
all 20412
imp 20413 92
imp 501 883
imp 411 20415
all 20416
imp 20417 92
imp 879 20418
imp 20419 92
imp 20420 92
imp 100 20421
imp 20422 92
= 58 130
imp 20424 92
all 20425
imp 20426 92
imp 505 883
imp 501 20428
all 20429
imp 20430 92
imp 20427 20431
imp 20432 92
imp 20433 92
imp 879 20434
imp 20435 92
= 62 701
imp 20437 92
all 20438
imp 20439 92
* 145 54
= 62 20441
imp 20442 92
all 20443
imp 20444 92
imp 20440 20445
imp 16972 20446
imp 20436 20447
= 58 145
imp 20449 92
all 20450
imp 20451 92
imp 639 883
imp 505 20453
all 20454
imp 20455 92
imp 20452 20456
imp 20457 92
imp 20458 92
imp 20427 20459
imp 20460 92
= 62 12356
imp 20462 92
all 20463
imp 20464 92
imp 855 20465
imp 860 20466
imp 20461 20467
all 20468
imp 836 505
imp 639 20470
all 20471
imp 20472 92
imp 827 20473
imp 20474 92
imp 20475 92
imp 831 20476
imp 20477 92
imp 850 860
imp 855 20479
imp 20478 20480
all 20481
all 20482
spec 867 0 2244
spec 866 8 20484
spec 20483 54 20485
spec 20469 20 20486
spec 20448 0 20487
spec 894 0 2244
spec 893 8 20489
mp 906 20490 2244
mp 20423 20488 20491
= 14284 73
spec 20412 20 2244
subst 20264 73 14284 14404 20261
mp 20493 20494 20495
intro 20496
mp 20414 20492 20497
mp 910 20498 2244
subst 562 12356 20 13173 20499
intro 20500
mp 911 2244 20501
= 73 599
imp 20503 92
all 20504
imp 20505 92
imp 18035 20506
spec 901 20 16548
spec 20507 8 20508
mp 501 20509 2244
intro 20510
mp 912 20502 20511
intro 20512
intro 20513
gen 20514
gen 20515
gen 20516
mp 919 20410 20517
intro 20518
= 601 668
imp 20520 92
all 20521
imp 20522 92
* 130 67
= 20524 72
spec 20521 67 2244
* 145 12988
= 20527 0
* 453 8
* 599 20
= 20530 14284
refl 20529
law 20532
subst 20531 453 20 2244 20533
= 0 20530
spec 13667 0 13668
spec 13215 8 20536
subst 20535 20529 20524 20537 20533
subst 20528 20529 72 20534 20538
mp 20525 20526 20539
intro 20540
mp 20523 2244 20541
intro 20542
gen 20543
mp 530 2244 20544
intro 20545
dne 20546
intro 20547
gen 20548
gen 20549
gen 20550
mp 903 20519 20551
intro 20552
spec 100 8 2244
mp 879 2244 20554
mp 100 2244 17308
spec 870 0 2244
spec 869 54 20557
mp 872 20558 17388
intro 20559
intro 20560
gen 20561
mp 886 20556 20562
intro 20563
mp 889 20555 20564
intro 20565
intro 20566
gen 20567
gen 20568
mp 895 20553 20569
intro 20570
spec 95 8 2244
subst 539 8 0 2244 20572
intro 20573
gen 20574
gen 20575
mp 871 20571 20576
intro 20577
* 130 832
= 62 20579
imp 20580 92
all 20581
imp 20582 92
= 62 13097
imp 20584 92
all 20585
imp 20586 92
* 145 1594
= 62 20588
imp 20589 92
all 20590
imp 20591 92
* 145 832
= 62 20593
imp 20594 92
all 20595
imp 20596 92
imp 20597 411
imp 20592 20598
all 20599
imp 20600 92
imp 20587 20601
imp 20602 92
imp 20603 92
imp 20583 20604
imp 20605 92
imp 20606 92
all 20607
* 258 1334
= 62 20609
imp 20610 92
all 20611
imp 20612 92
imp 20613 506
all 20614
imp 20615 92
imp 411 20616
imp 20617 92
imp 20618 92
imp 20592 20619
imp 20620 92
imp 20621 92
all 20622
imp 20623 92
spec 802 13455 2244
spec 20624 12965 20625
= 73 12990
imp 20627 92
all 20628
imp 20629 92
= 453 13097
imp 20631 92
all 20632
imp 20633 92
= 453 20579
imp 20635 92
all 20636
imp 20637 92
mp 20603 2244 2244
intro 20639
intro 20640
mp 20605 2244 20641
intro 20642
dne 20643
mp 20600 2244 2244
intro 20645
intro 20646
mp 20602 20644 20647
intro 20648
dne 20649
spec 20599 20 20650
= 846 846
spec 20636 258 2244
refl 846
law 20654
mp 20652 20653 20655
intro 20656
mp 20638 20651 20657
= 851 851
spec 20632 145 2244
refl 851
law 20661
mp 20659 20660 20662
intro 20663
mp 20634 20658 20664
= 453 12182
imp 20666 92
all 20667
imp 20668 92
= 73 12182
imp 20670 92
all 20671
imp 20672 92
imp 539 18685
imp 626 20674
= 568 20
imp 20676 92
all 20677
imp 20678 92
imp 562 19776
imp 20679 20680
all 20681
spec 807 20 2244
spec 20682 8 20683
spec 20675 12990 20684
= 453 20593
imp 20686 92
all 20687
imp 20688 92
= 453 20588
imp 20690 92
all 20691
imp 20692 92
* 258 1594
= 62 20694
imp 20695 92
all 20696
imp 20697 92
imp 20698 501
imp 20613 20699
= 73 20593
imp 20701 92
all 20702
imp 20703 92
all 20700
imp 20705 92
imp 20704 20706
= 73 20588
imp 20708 92
all 20709
imp 20710 92
imp 20707 92
imp 20712 92
imp 20711 20713
mp 20712 2244 2244
intro 20715
intro 20716
mp 20714 2244 20717
intro 20718
dne 20719
mp 20705 2244 2244
intro 20721
intro 20722
mp 20707 20720 20723
intro 20724
dne 20725
spec 20700 20 20726
mp 20693 20727 2244
mp 20689 20728 2244
mp 531 20685 20729
= 62 12201
imp 20731 92
all 20732
imp 20733 92
* 18817 0
= 20735 566
imp 20736 92
all 20737
imp 20738 92
imp 562 20739
* 20029 0
= 20741 1106
imp 20742 92
all 20743
imp 20744 92
imp 562 20745
all 20746
spec 816 130 2244
spec 20747 0 20748
spec 20740 145 20749
imp 11223 836
imp 14012 20751
= 568 832
imp 20753 92
all 20754
imp 20755 92
all 20752
imp 20757 92
imp 20756 20758
= 568 1594
imp 20760 92
all 20761
imp 20762 92
imp 20759 92
imp 20764 92
imp 20763 20765
mp 20764 2244 2244
intro 20767
intro 20768
mp 20766 2244 20769
intro 20770
dne 20771
mp 20757 2244 2244
intro 20773
intro 20774
mp 20759 20772 20775
intro 20776
dne 20777
spec 20752 0 20778
= 13213 20588
imp 20780 92
all 20781
imp 20782 92
imp 20739 562
imp 2402 20784
imp 20745 562
imp 2404 20786
all 20787
spec 822 130 2244
spec 20788 0 20789
spec 20785 832 20790
mp 2204 20791 2244
= 0 599
refl 453
law 20794
subst 20793 453 8 2244 20795
mp 20711 2244 2244
intro 20797
intro 20798
mp 20714 2244 20799
intro 20800
dne 20801
subst 20613 8 453 20796 20802
mp 20783 20792 20803
mp 11223 20779 20804
= 13213 20593
imp 20806 92
all 20807
imp 20808 92
spec 20785 258 20790
mp 2204 20810 2244
mp 20704 2244 2244
intro 20812
intro 20813
mp 20707 20720 20814
intro 20815
dne 20816
subst 20698 8 453 20796 20817
mp 20809 20811 20818
mp 836 20805 20819
mp 639 20750 20820
subst 20734 453 8 2244 20821
mp 20673 20730 20822
mp 20669 2244 20823
intro 20824
gen 20825
mp 538 20665 20826
intro 20827
dne 20828
mp 20630 2244 20829
intro 20830
gen 20831
mp 20608 20626 20832
intro 20833
dne 20834
mp 860 2244 20835
intro 20836
= 0 856
= 8747 1
spec 52 20 2244
subst 20839 1 8 17332 20840
refl 12988
law 20842
subst 20838 12988 1 20841 20843
spec 105 0 2244
subst 562 1 12988 20844 20845
mp 860 2244 20846
intro 20847
mp 1818 20837 20848
intro 20849
dne 20850
intro 20851
intro 20852
intro 20853
gen 20854
gen 20855
gen 20856
gen 20857
gen 20858
mp 868 20578 20859
intro 20860
spec 529 0 2244
= 145 211
imp 20863 92
all 20864
spec 216 130 2244
mp 2204 20866 2244
= 166 20
* 166 211
= 20869 238
* 164 211
* 130 211
= 20871 20872
= 164 130
imp 20873 20874
* 258 130
* 20876 211
= 20877 239
= 20876 8
imp 20878 20879
all 20880
spec 247 166 2244
spec 20881 20 20882
spec 20875 0 20883
= 15183 453
* 164 258
= 20886 0
* 701 8
* 258 145
* 20889 20
= 20890 0
spec 12843 20 12844
subst 20891 164 851 20892 2244
= 0 20890
* 12182 20
= 20895 0
* 130 13455
* 145 846
= 20898 0
* 12965 145
spec 15173 145 15174
* 166 145
= 20886 12184
refl 20902
law 20904
subst 20903 166 12965 13692 20905
= 0 20886
spec 15185 145 15186
subst 20907 20902 20897 20908 20905
subst 20899 20902 20900 20906 20909
subst 20899 20900 12991 20901 20910
* 130 599
* 145 18817
= 20913 601
spec 12843 8 12844
refl 20912
law 20916
subst 20914 599 13455 20915 20917
= 12813 12863
spec 13667 145 13668
spec 20919 8 20920
subst 20896 20912 20897 20918 20921
subst 20896 20897 12991 20911 20922
= 20890 14284
spec 12843 130 12844
refl 20888
law 20926
subst 20924 701 12990 20925 20927
subst 20891 14437 12991 20923 20928
subst 20894 20888 12991 20929 20927
subst 20887 20900 12991 20901 20906
subst 20887 12991 20888 20930 20931
subst 20887 20888 851 20893 20932
subst 20885 145 211 2244 20933
mp 20870 20884 20934
mp 20868 2244 20935
intro 20936
gen 20937
mp 20865 20867 20938
intro 20939
dne 20940
mp 559 20862 20941
intro 20942
mp 531 2244 20943
intro 20944
gen 20945
mp 812 2244 20946
intro 20947
dne 20948
intro 20949
intro 20950
gen 20951
gen 20952
gen 20953
mp 823 20861 20954
intro 20955
= 13664 164
imp 20957 92
all 20958
imp 20959 92
spec 20958 0 2244
= 20888 0
* 145 166
= 20963 601
refl 14687
law 20965
subst 20964 73 8 2244 20966
= 0 20963
= 20963 0
* 130 14284
* 145 12965
= 20971 0
* 0 668
* 8 701
= 20974 62
refl 20973
law 20976
subst 20975 668 856 13357 20977
* 8747 20
spec 13679 20 13680
* 453 20
* 599 130
= 20982 8747
refl 20981
law 20984
subst 20983 453 8747 13837 20985
= 0 20982
spec 13215 20 20536
subst 20987 20981 20970 20988 20985
subst 20972 20981 20979 20986 20989
subst 20972 20979 20973 20980 20990
subst 20972 20973 12967 20978 20991
subst 20964 73 14284 14404 20966
subst 20969 20970 12967 20992 20993
subst 20968 14687 12967 20994 20966
= 14437 0
* 20 8747
= 20897 0
* 14284 130
spec 14396 130 14397
* 73 130
= 20902 5723
refl 21001
law 21003
subst 21002 73 14284 14404 21004
= 0 20902
spec 14379 130 14409
subst 21006 21001 20997 21007 21004
subst 20998 21001 20999 21005 21008
subst 20998 20999 12967 21000 21009
= 20912 453
refl 14417
law 21012
subst 21011 453 8747 13837 21013
spec 13212 0 13218
subst 20996 14417 20997 21014 21015
subst 20996 20997 12967 21010 21016
= 20888 67
refl 809
law 21019
subst 21018 668 856 13357 21020
subst 20962 13304 12967 21017 21021
subst 20962 12967 14687 20995 21022
subst 20962 14687 166 20967 21023
mp 810 20961 21024
intro 21025
mp 20960 2244 21026
intro 21027
gen 21028
mp 561 2244 21029
intro 21030
dne 21031
intro 21032
gen 21033
gen 21034
gen 21035
mp 817 20956 21036
intro 21037
= 601 20
imp 21039 92
all 21040
imp 21041 92
= 568 130
imp 21043 92
all 21044
imp 21045 92
= 13214 20
spec 21044 62 2244
* 258 72
= 21049 0
* 18817 8
= 21051 0
= 21051 67
refl 13213
law 21054
subst 21053 599 130 2244 21055
subst 21052 453 20 2244 21056
= 0 21051
* 258 73
= 20735 21059
spec 12856 8 12857
spec 21060 0 21061
subst 21058 13213 13214 21062 21055
subst 21050 13213 20 21057 21063
mp 21047 21048 21064
intro 21065
mp 21046 2244 21066
intro 21067
gen 21068
mp 530 2244 21069
intro 21070
dne 21071
mp 21042 2244 21072
intro 21073
gen 21074
mp 530 2244 21075
intro 21076
dne 21077
intro 21078
intro 21079
gen 21080
gen 21081
gen 21082
mp 808 21038 21083
intro 21084
imp 639 506
all 21086
imp 21087 92
imp 411 21088
imp 21089 92
imp 21090 92
imp 505 21091
imp 21092 92
imp 21093 92
all 21094
imp 21095 92
imp 13975 21096
imp 11826 797
all 21098
spec 800 8 2244
spec 21099 8 21100
spec 21097 0 21101
mp 11046 21102 11048
gen 21103
gen 21104
mp 803 21085 21105
intro 21106
= 28 279
imp 21108 92
all 21109
imp 21110 92
imp 21111 797
all 21112
all 21113
imp 800 21114
all 21115
= 28 1
imp 21117 92
all 21118
imp 21119 92
imp 21120 797
all 21121
all 21122
ind 800
imp 501 412
all 21125
imp 21126 92
imp 95 21127
imp 21128 92
imp 21129 92
imp 411 21130
imp 21131 92
spec 795 0 2244
= 73 20
imp 21134 92
all 21135
imp 21136 92
imp 501 501
imp 411 21138
all 21139
imp 21140 92
imp 21137 21141
imp 21142 92
imp 21143 92
imp 562 21144
imp 21145 92
spec 406 8 2244
mp 21120 21147 2244
subst 472 8 1 21148 3729
spec 420 0 2244
subst 21146 1 8 21149 21150
mp 21132 21133 21151
intro 21152
intro 21153
gen 21154
gen 21155
mp 21123 21124 21156
imp 446 922
= 454 20
imp 21159 92
all 21160
imp 21161 92
imp 21162 92
imp 431 21163
imp 21164 92
imp 452 21165
imp 21166 92
imp 21158 21167
imp 21168 92
imp 21169 92
all 21170
spec 492 8 18064
imp 784 92
all 21173
imp 21174 92
imp 656 92
all 21176
imp 11304 797
imp 11427 797
all 21179
spec 21180 0 2244
spec 21178 20 21181
spec 495 130 14163
= 131 256
imp 21184 92
all 21185
imp 21186 92
spec 14857 279 14858
mp 21166 2244 2244
intro 21189
intro 21190
mp 21168 2244 21191
intro 21192
dne 21193
mp 452 21194 19021
mp 431 2244 2244
intro 21196
intro 21197
mp 21164 21195 21198
intro 21199
dne 21200
mp 431 21188 21201
mp 21187 21202 2244
mp 13953 21183 21203
mp 1487 21182 21204
imp 836 640
all 21206
imp 21207 92
imp 505 21208
imp 21209 92
imp 21210 92
imp 639 21211
imp 21212 92
imp 21213 92
all 21214
imp 21215 92
spec 21214 0 2244
= 20 130
imp 1070 21218
+ 568 130
= 21220 145
imp 21221 92
all 21222
imp 21223 92
imp 21224 92
imp 700 21225
imp 21226 92
imp 1076 21227
imp 21228 92
imp 21219 21229
imp 21230 92
imp 836 411
imp 505 21232
all 21233
imp 21234 92
imp 639 21235
imp 21236 92
imp 21237 92
imp 501 21238
imp 21239 92
imp 21240 21213
imp 21231 21241
imp 2403 6166
= 18576 258
imp 21244 92
all 21245
imp 21246 92
imp 21247 92
imp 1683 21248
imp 21249 92
imp 11219 21250
imp 21251 92
imp 21243 21252
imp 21253 92
imp 11223 411
imp 501 21255
all 21256
imp 21257 92
imp 836 21258
imp 21259 92
imp 21260 92
imp 411 21261
imp 21262 92
imp 11223 21232
all 21264
imp 21265 92
imp 639 21266
imp 21267 92
imp 21268 92
imp 836 21269
imp 21270 92
imp 21263 21271
imp 21254 21272
all 21273
imp 2493 755
= 18621 130
imp 21276 92
all 21277
imp 21278 92
imp 21279 92
imp 10593 21280
imp 21281 92
imp 14008 21282
imp 21283 92
imp 21275 21284
imp 21285 92
imp 14012 411
imp 501 21287
all 21288
imp 21289 92
imp 11223 21290
imp 21291 92
imp 21292 92
imp 411 21293
imp 21294 92
imp 14012 515
all 21296
imp 21297 92
imp 501 21298
imp 21299 92
imp 21300 92
imp 11223 21301
imp 21302 92
imp 21295 21303
imp 21286 21304
all 21305
all 21306
spec 789 130 2244
spec 21307 20 21308
spec 21274 8 21309
spec 21242 0 21310
mp 776 21311 2244
mp 656 21312 2244
mp 784 21217 21313
intro 21314
mp 21216 2244 21315
intro 21316
gen 21317
mp 21177 21205 21318
intro 21319
dne 21320
mp 21175 2244 21321
intro 21322
gen 21323
mp 21171 21172 21324
intro 21325
dne 21326
mp 797 2244 21327
intro 21328
subst 21146 1 8 17332 21150
mp 21132 21133 21330
intro 21331
mp 797 2244 21332
intro 21333
mp 1818 21329 21334
intro 21335
dne 21336
intro 21337
gen 21338
gen 21339
intro 21340
gen 21341
mp 21116 21157 21342
mp 801 21107 21343
intro 21344
imp 639 21232
all 21346
imp 21347 92
imp 639 21348
imp 21349 92
imp 21350 92
imp 505 21351
imp 21352 92
imp 21353 21213
imp 836 506
all 21355
imp 21356 92
imp 411 21357
imp 21358 92
imp 21359 92
imp 639 21360
imp 21361 92
imp 501 21232
all 21363
imp 21364 92
imp 639 21365
imp 21366 92
imp 21367 92
imp 411 21368
imp 21369 92
imp 21362 21370
all 21371
spec 526 20 2244
spec 21372 130 21373
spec 21354 0 21374
= 577 19588
imp 21376 92
all 21377
imp 21378 92
imp 21379 92
all 21380
imp 21381 92
= 18260 19090
imp 21383 92
all 21384
imp 21385 92
imp 21386 92
all 21387
imp 21388 92
imp 21240 21353
imp 21389 21390
= 19202 19250
imp 21392 92
all 21393
imp 21394 92
imp 21395 92
all 21396
imp 21397 92
imp 639 21255
all 21399
imp 21400 92
imp 836 21401
imp 21402 92
imp 21403 92
imp 505 21404
imp 21405 92
imp 21406 21263
imp 21398 21407
all 21408
+ 145 15485
= 21410 19116
imp 21411 92
all 21412
imp 21413 92
imp 21414 92
all 21415
imp 21416 92
imp 505 21287
all 21418
imp 21419 92
imp 11223 21420
imp 21421 92
imp 21422 92
imp 501 21423
imp 21424 92
imp 21425 21295
imp 21417 21426
all 21427
all 21428
spec 661 130 2244
spec 21429 8 21430
spec 21409 20 21431
spec 21391 0 21432
imp 1070 447
= 1094 145
imp 21435 92
all 21436
imp 21437 92
imp 21438 92
imp 710 21439
imp 21440 92
imp 1076 21441
imp 21442 92
imp 21434 21443
imp 21444 92
= 19234 19090
imp 21446 92
all 21447
imp 21448 92
imp 21449 92
all 21450
imp 21451 92
imp 21445 21452
spec 18446 130 18447
spec 21453 8 21454
mp 776 21455 2244
mp 21382 21433 21456
mp 656 21457 2244
mp 648 21375 21458
intro 21459
intro 21460
gen 21461
gen 21462
gen 21463
gen 21464
mp 790 21345 21465
intro 21466
= 20214 145
imp 21468 92
imp 667 21469
imp 21470 92
imp 21471 92
all 21472
imp 21473 92
imp 452 21474
imp 21475 92
imp 18456 21476
imp 21477 92
imp 21478 92
all 21479
imp 17529 92
imp 431 21481
imp 21482 92
imp 21483 92
all 21484
imp 21485 92
imp 477 21486
imp 21487 92
imp 686 21488
imp 21489 92
imp 21490 92
all 21491
imp 21492 92
spec 694 20 2244
spec 21493 8 21494
= 600 18416
imp 21496 92
all 21497
imp 21498 92
imp 21499 92
all 21500
imp 21501 92
spec 21500 0 2244
+ 130 18772
= 19523 21504
spec 744 1 2244
= 550 0
+ 166 20
= 21508 0
* 130 1
+ 145 21510
= 0 21511
= 21511 0
= 21511 146
refl 21504
law 21515
subst 21514 18772 1 20258 21516
subst 21513 6652 130 6658 21517
subst 21512 21504 130 21518 21516
= 165 258
imp 21520 92
imp 710 21521
imp 21522 92
imp 21523 92
all 21524
imp 21525 92
imp 760 21526
imp 21527 92
imp 18741 21528
imp 21529 92
imp 754 4942
= 18476 258
imp 21532 92
all 21533
imp 21534 92
imp 21535 92
imp 667 21536
imp 21537 92
imp 760 21538
imp 21539 92
imp 21531 21540
imp 21541 92
imp 21542 21468
imp 21530 21543
imp 1070 471
= 20331 832
imp 21546 92
imp 12098 21547
imp 21548 92
imp 21549 92
all 21550
imp 21551 92
imp 1076 21552
imp 21553 92
imp 21545 21554
imp 21555 92
imp 1070 6186
= 1094 832
imp 21558 92
all 21559
imp 21560 92
imp 21561 92
imp 710 21562
imp 21563 92
imp 1076 21564
imp 21565 92
imp 21557 21566
imp 21567 92
imp 21568 712
imp 21556 21569
all 21570
= 669 1594
imp 21572 92
imp 667 21573
imp 21574 92
imp 21575 92
all 21576
imp 21577 92
imp 452 21578
imp 21579 92
imp 663 21580
imp 21581 92
imp 446 4174
= 454 1594
imp 21584 92
all 21585
imp 21586 92
imp 21587 92
imp 431 21588
imp 21589 92
imp 452 21590
imp 21591 92
imp 21583 21592
imp 21593 92
= 432 832
imp 21594 21595
imp 21582 21596
all 21597
all 21598
spec 740 130 2244
spec 21599 20 21600
spec 21571 0 21601
spec 21544 8 21602
mp 21478 21603 2244
mp 1141 21604 2244
subst 21509 130 21504 21519 21605
+ 14284 8
= 0 21508
= 21508 45
refl 478
law 21610
subst 21609 73 14284 14404 21611
subst 21608 478 21607 21612 21611
+ 8 14284
spec 11700 14284 11701
= 550 28
refl 19523
law 21617
subst 21616 73 14284 14404 21618
subst 21507 21614 21607 21615 21619
subst 21507 21607 478 21613 21620
subst 21507 478 21504 21606 21621
mp 21505 21506 21622
intro 21623
mp 746 21503 21624
intro 21625
mp 21502 2244 21626
intro 21627
gen 21628
mp 21480 21495 21629
intro 21630
dne 21631
intro 21632
gen 21633
gen 21634
gen 21635
mp 753 21467 21636
intro 21637
imp 754 446
+ 701 0
= 21640 258
imp 21641 92
imp 710 21642
imp 21643 92
imp 21644 92
all 21645
imp 21646 92
imp 760 21647
imp 21648 92
imp 21639 21649
imp 21650 92
imp 21542 673
imp 21651 21652
imp 760 21653
imp 21568 715
imp 21556 21655
imp 1076 21656
all 21657
imp 21595 92
imp 431 21659
imp 21660 92
imp 21594 21661
imp 21582 21662
imp 452 21663
all 21664
all 21665
spec 734 130 2244
spec 21666 20 21667
spec 21658 8 21668
spec 21654 0 21669
mp 452 21670 19021
mp 680 21671 2244
mp 465 21672 2244
mp 433 2244 2244
intro 21674
intro 21675
mp 435 21673 21676
intro 21677
dne 21678
mp 433 2244 21679
intro 21680
= 1546 0
spec 6 0 2244
= 1546 16
= 668 0
= 668 14284
subst 21686 20 1 2244 17290
subst 21685 1053 1 19475 21687
refl 432
law 21689
subst 21684 72 1 21688 21690
subst 21682 5 0 21683 21691
subst 21682 0 130 19032 21692
mp 433 2244 21693
intro 21694
mp 818 21681 21695
intro 21696
dne 21697
intro 21698
intro 21699
gen 21700
gen 21701
gen 21702
gen 21703
mp 741 21638 21704
intro 21705
mp 677 2244 2244
intro 21707
intro 21708
mp 679 2244 21709
intro 21710
dne 21711
mp 452 21712 2244
= 1546 145
imp 21714 92
imp 764 21715
imp 21716 92
+ 20889 0
= 21718 832
imp 21719 92
imp 12098 21720
imp 21721 92
imp 755 92
imp 3414 21723
= 17278 258
imp 21725 92
imp 1080 21726
imp 21727 92
+ 20889 20
= 21729 832
imp 21730 92
imp 8708 21731
imp 21732 92
imp 18827 18871
imp 21733 21734
= 257 1594
imp 21736 92
all 21737
imp 21738 92
* 832 258
+ 21740 130
= 21741 1594
imp 21742 92
imp 21739 21743
imp 21744 92
= 258 8
imp 21746 9992
imp 21747 92
imp 18847 21748
imp 21745 21749
all 21750
* 1594 832
+ 21752 20
= 21753 1334
imp 21754 92
imp 1338 21755
imp 21756 92
= 832 8
imp 21758 718
imp 21759 92
imp 18868 21760
imp 21757 21761
all 21762
all 21763
spec 18895 130 18911
spec 21764 8 21765
spec 21751 0 21766
spec 21735 20 21767
mp 21728 21768 2244
mp 18805 21769 2244
mp 755 2244 2244
intro 21771
intro 21772
mp 21724 21770 21773
intro 21774
dne 21775
subst 21722 8 20 21776 2244
intro 21777
mp 18805 21778 18927
mp 706 2244 21779
intro 21780
gen 21781
mp 18799 2244 21782
intro 21783
dne 21784
intro 21785
mp 18800 21786 18941
intro 21787
mp 764 21788 18949
intro 21789
mp 760 18961 2244
mp 18803 21790 21791
intro 21792
mp 670 2244 2244
intro 21794
intro 21795
mp 672 2244 21796
intro 21797
dne 21798
mp 670 21793 21799
intro 21800
mp 667 2244 2244
intro 21802
intro 21803
mp 672 2244 21804
intro 21805
dne 21806
mp 667 21801 21807
intro 21808
mp 673 21809 2244
mp 21717 2244 21810
intro 21811
gen 21812
mp 675 21713 21813
intro 21814
dne 21815
intro 21816
intro 21817
intro 21818
gen 21819
gen 21820
gen 21821
gen 21822
mp 735 21706 21823
intro 21824
= 258 211
imp 21826 92
all 21827
spec 426 145 2244
spec 18349 145 18350
mp 11891 21830 18355
intro 18925
intro 21832
mp 705 2244 21833
intro 21834
dne 21835
mp 700 21831 21836
mp 1076 21829 21837
= 145 20
imp 716 92
imp 21839 21840
imp 21841 92
* 211 145
+ 21843 130
= 21844 832
imp 21845 92
imp 10000 21846
imp 21847 92
* 211 20
+ 21849 8
= 21850 832
imp 21851 92
imp 191 21852
imp 21853 92
imp 10749 4192
imp 8156 21855
spec 232 145 2244
spec 21856 20 21857
= 696 186
imp 21859 92
all 21860
imp 21861 92
+ 13909 20
= 21863 1594
+ 61 145
= 21865 1594
imp 21866 1487
imp 21864 21867
imp 21862 21868
= 257 279
imp 21870 92
all 21871
imp 21872 92
+ 15116 130
= 21874 1334
+ 6942 258
= 21876 1334
imp 21877 222
imp 21875 21878
imp 21873 21879
all 21880
= 2085 256
imp 21882 92
all 21883
imp 21884 92
+ 8690 145
= 21886 1355
= 285 1355
imp 21888 222
imp 21887 21889
imp 21885 21890
all 21891
all 21892
= 265 2269
= 268 2269
imp 21895 222
imp 21894 21896
imp 263 21897
all 21898
all 21899
all 21900
= 265 2307
= 268 2307
imp 21903 222
imp 21902 21904
imp 263 21905
all 21906
all 21907
all 21908
all 21909
spec 277 832 2244
spec 21910 0 21911
spec 21901 8 21912
spec 21893 130 21913
spec 21881 20 21914
spec 21869 145 21915
mp 191 21916 2244
mp 21851 21917 2244
mp 21845 21918 2244
mp 20330 21858 21919
= 2085 186
imp 21921 92
all 21922
imp 21923 92
+ 3547 145
= 21925 1594
+ 61 20
= 21927 1594
imp 21928 10749
imp 21926 21929
imp 21924 21930
= 2646 279
imp 21932 92
all 21933
imp 21934 92
+ 15116 258
= 21936 1334
+ 6942 130
= 21938 1334
imp 21939 222
imp 21937 21940
imp 21935 21941
all 21942
= 2683 256
imp 21944 92
all 21945
imp 21946 92
+ 8690 832
= 21948 1355
imp 21949 21889
imp 21947 21950
all 21951
all 21952
spec 21901 130 21912
spec 21953 8 21954
spec 21943 145 21955
spec 21931 20 21956
mp 10000 21957 2244
mp 21845 21958 2244
mp 21851 21959 2244
mp 11830 21920 21960
mp 21839 2244 21961
+ 21843 8
= 21844 21963
= 5691 45
imp 21965 21839
= 12525 16
imp 21967 21746
all 21968
spec 49 130 2244
spec 21969 8 21970
spec 21966 21843 21971
= 21925 0
= 1594 0
= 21863 21927
subst 6186 145 20 21961 11698
refl 21850
law 21977
subst 21975 20 145 21976 21978
= 0 21863
subst 21980 21850 832 2244 21978
subst 21974 21850 21963 21979 21981
subst 21973 832 21963 21982 2244
mp 21964 21972 21983
mp 716 21962 21984
intro 21985
intro 21986
mp 21851 2244 2244
intro 21988
intro 21989
mp 21853 2244 21990
intro 21991
dne 21992
mp 21851 21987 21993
intro 21994
mp 191 2244 2244
intro 21996
intro 21997
mp 21853 2244 21998
intro 21999
dne 22000
mp 191 21995 22001
intro 22002
+ 8747 20
= 22004 1594
imp 22005 92
imp 11100 22006
imp 22007 92
subst 22008 258 211 2244 2244
mp 21854 22003 22009
intro 22010
mp 21845 2244 2244
intro 22012
intro 22013
mp 21847 2244 22014
intro 22015
dne 22016
mp 21845 22011 22017
intro 22018
mp 10000 2244 2244
intro 22020
intro 22021
mp 21847 2244 22022
intro 22023
dne 22024
mp 10000 22019 22025
intro 22026
+ 12184 145
= 22028 1594
imp 22029 92
imp 7397 22030
imp 22031 92
subst 22032 258 211 2244 2244
mp 21848 22027 22033
mp 21842 2244 22034
intro 22035
gen 22036
mp 21828 21838 22037
intro 22038
dne 22039
intro 22040
intro 22041
gen 22042
gen 22043
gen 22044
gen 22045
gen 22046
gen 22047
mp 728 21825 22048
intro 22049
= 432 145
imp 22051 92
imp 431 22052
imp 22053 92
imp 22054 92
all 22055
imp 22056 92
imp 22057 92
all 22058
imp 22059 92
imp 425 22060
spec 444 8 2244
spec 22061 0 22062
mp 425 22063 20247
imp 21480 92
imp 715 92
all 22066
imp 22067 92
imp 760 22068
imp 22069 92
imp 18475 22070
imp 22071 92
imp 22072 92
all 22073
imp 22074 92
spec 22073 8 2244
imp 673 21651
imp 715 21556
all 22078
imp 21661 21582
all 22080
all 22081
spec 684 130 2244
spec 22082 20 22083
spec 22079 8 22084
spec 22077 0 22085
mp 436 22086 2244
mp 680 22076 22087
intro 22088
mp 22075 2244 22089
intro 22090
gen 22091
mp 438 2244 22092
intro 22093
dne 22094
mp 22065 2244 22095
intro 22096
gen 22097
mp 441 22064 22098
intro 22099
dne 22100
mp 693 2244 22101
intro 22102
imp 209 18714
+ 18768 0
= 22105 20
imp 22106 92
imp 252 22107
imp 22108 92
imp 22109 92
all 22110
imp 22111 92
imp 425 22112
imp 22113 92
imp 22104 22114
imp 22115 92
spec 691 1 2244
mp 22104 2244 18765
spec 5275 0 5276
mp 425 22119 2244
mp 3415 22120 17351
intro 22121
dne 22122
intro 22123
mp 22113 22118 22124
intro 22125
mp 22116 22117 22126
intro 22127
mp 693 2244 22128
intro 22129
mp 210 22103 22130
intro 22131
dne 22132
gen 22133
gen 22134
mp 695 22050 22135
intro 22136
spec 5275 20 5276
imp 204 425
imp 16534 22139
spec 16471 211 16472
spec 22140 20 22141
spec 18352 0 18353
mp 115 22143 13935
mp 378 22142 22144
mp 435 2244 21198
intro 22146
dne 22147
mp 431 22145 22148
mp 452 22138 22149
subst 447 20 1 2244 8051
mp 19014 22150 22151
intro 22152
dne 22153
intro 22154
mp 663 2244 22155
spec 674 0 2244
mp 436 22157 2244
intro 22158
intro 22159
mp 677 22156 22160
intro 22161
intro 22162
gen 22163
gen 22164
gen 22165
gen 22166
mp 685 22137 22167
intro 22168
spec 564 0 2244
spec 563 8 22170
= 1175 18119
imp 22172 92
all 22173
imp 22174 92
imp 22175 92
all 22176
imp 22177 92
+ 145 73
= 18118 22179
imp 22180 92
all 22181
imp 22182 92
imp 22183 92
all 22184
imp 22185 92
= 18376 18197
imp 22187 92
all 22188
imp 22189 92
imp 22190 92
all 22191
imp 22192 92
= 18234 1043
imp 22194 92
all 22195
imp 22196 92
imp 22197 92
all 22198
imp 22199 92
= 18376 1043
imp 22201 92
all 22202
imp 22203 92
imp 22204 92
all 22205
imp 22206 92
imp 22200 22207
imp 22193 22208
= 18395 611
imp 22210 92
all 22211
imp 22212 92
imp 22213 92
all 22214
imp 22215 92
imp 609 18402
imp 22216 22217
all 22218
spec 597 0 2244
spec 596 8 22220
spec 22219 20 22221
spec 22209 1 22222
imp 22200 18204
spec 621 0 2244
spec 620 20 22225
spec 22224 8 22226
= 73 258
imp 22228 92
all 22229
imp 22230 92
imp 19089 22200
imp 22231 22232
= 453 832
imp 22234 92
all 22235
imp 22236 92
imp 19249 609
imp 22237 22238
all 22239
spec 631 0 2244
spec 630 130 22241
spec 22240 20 22242
spec 22233 8 22243
mp 645 2244 2244
intro 22245
intro 22246
mp 647 2244 22247
intro 22248
dne 22249
mp 505 2244 2244
intro 22251
intro 22252
mp 644 22250 22253
intro 22254
dne 22255
mp 505 22244 22256
mp 576 22257 2244
mp 1183 22227 22258
mp 22186 22223 22259
spec 634 0 2244
spec 633 20 22261
mp 501 2244 2244
intro 22263
intro 22264
mp 647 2244 22265
intro 22266
dne 22267
mp 501 22262 22268
mp 22178 22260 22269
mp 18126 22171 22270
mp 411 2244 22271
mp 505 2244 22256
imp 836 501
imp 639 22274
all 22275
imp 22276 92
imp 22231 22277
imp 22278 92
imp 22279 92
imp 18035 22280
mp 22279 2244 2244
intro 22282
intro 22283
mp 22281 2244 22284
intro 22285
dne 22286
mp 22276 2244 2244
intro 22288
intro 22289
mp 22278 22287 22290
intro 22291
dne 22292
spec 22275 0 22293
+ 258 72
= 22295 18119
imp 22296 92
all 22297
imp 22298 92
imp 22299 92
all 22300
imp 22301 92
spec 563 130 22170
= 22295 22179
imp 22304 92
all 22305
imp 22306 92
imp 22307 92
all 22308
imp 22309 92
+ 832 166
= 22311 18197
imp 22312 92
all 22313
imp 22314 92
imp 22315 92
all 22316
imp 22317 92
= 22311 1043
imp 22319 92
all 22320
imp 22321 92
imp 22322 92
all 22323
imp 22324 92
imp 22200 22325
imp 22318 22326
+ 1594 599
= 22328 611
imp 22329 92
all 22330
imp 22331 92
imp 22332 92
all 22333
imp 22334 92
= 22328 602
imp 22336 92
all 22337
imp 22338 92
imp 22339 92
all 22340
imp 22341 92
imp 609 22342
imp 22335 22343
all 22344
spec 596 130 22220
spec 22345 20 22346
spec 22327 1 22347
= 1175 19385
imp 22349 92
all 22350
imp 22351 92
imp 22352 92
all 22353
imp 22354 92
spec 22224 130 22226
= 73 832
imp 22357 92
all 22358
imp 22359 92
imp 19209 22200
imp 22360 22361
= 453 1594
imp 22363 92
all 22364
imp 22365 92
imp 19075 609
imp 22366 22367
all 22368
spec 630 145 22241
spec 22369 20 22370
spec 22362 130 22371
mp 639 22372 2244
imp 19113 19188
spec 19268 130 19269
spec 22374 20 22375
mp 1116 22376 2244
mp 21389 22373 22377
mp 22355 22356 22378
mp 22310 22348 22379
mp 501 22262 2244
mp 22178 22380 22381
mp 22302 22303 22382
mp 505 22294 22383
mp 639 22384 2244
intro 22385
intro 22386
gen 22387
mp 650 22273 22388
intro 22389
mp 653 22272 22390
intro 22391
intro 22392
intro 22393
gen 22394
gen 22395
gen 22396
gen 22397
mp 662 22169 22398
intro 22399
= 600 18384
imp 22401 92
all 22402
imp 22403 92
imp 22404 92
all 22405
imp 22406 92
+ 20 21510
= 22408 551
imp 22409 92
all 22410
imp 22411 92
spec 22405 1 2244
= 19522 18119
spec 22410 0 2244
= 22408 0
+ 1 166
= 0 22417
= 22417 0
+ 1 14284
spec 6 14284 2244
= 22417 5
refl 18119
law 22423
subst 22422 73 14284 14404 22424
subst 22419 22420 14284 22421 22425
subst 22418 18119 14284 22426 22424
subst 20250 14284 18119 22427 14404
subst 717 73 18119 22428 20265
= 22408 28
refl 19522
law 22431
subst 22430 18772 1 20258 22432
subst 22416 8953 8 14889 22433
subst 22416 8 18119 22429 22434
mp 22414 22415 22435
intro 22436
mp 22412 22413 22437
intro 22438
mp 22407 2244 22439
intro 22440
gen 22441
mp 561 2244 22442
intro 22443
dne 22444
intro 22445
gen 22446
gen 22447
mp 635 22400 22448
intro 22449
= 19202 18603
imp 22451 92
all 22452
imp 22453 92
imp 22454 92
all 22455
imp 22456 92
+ 832 15485
+ 258 15507
= 22458 22459
imp 22460 92
all 22461
imp 22462 92
imp 22463 92
all 22464
imp 22465 92
* 1594 668
+ 258 22467
= 22468 18603
imp 22469 92
all 22470
imp 22471 92
spec 22464 72 2244
* 832 72
+ 145 22474
* 832 73
+ 130 22476
= 22475 22477
spec 22470 73 2244
= 22468 0
* 20029 8
+ 145 22481
* 20172 20
+ 258 22483
= 22484 0
+ 130 20741
* 20172 8
+ 145 22487
= 22488 0
* 0 12205
+ 22490 130
* 1594 166
+ 145 22492
= 0 22493
= 22493 0
+ 130 22490
spec 5692 22490 5693
= 22493 146
= 22492 0
* 832 14284
* 1594 12965
= 22501 0
* 0 20029
* 8 20172
= 22504 62
spec 15475 20 15476
refl 22503
law 22507
subst 22505 20029 12205 22506 22508
* 12522 20
* 8 1594
* 22511 0
* 8 15474
= 22512 22513
spec 88 832 12837
spec 22514 20 22515
* 1108 20
* 18601 130
= 22518 8747
spec 15475 0 15476
refl 22517
law 22521
subst 22519 1108 12522 22520 22522
= 0 22518
* 18601 0
* 1594 62
= 22525 22526
spec 15489 0 15490
spec 22527 20 22528
subst 22524 22517 22500 22529 22522
subst 22502 22517 22510 22523 22530
subst 22502 22510 22503 22516 22531
subst 22502 22503 22490 22509 22532
= 22492 15474
refl 22476
law 22535
subst 22534 73 14284 14404 22536
subst 22499 22500 22490 22533 22537
refl 22477
law 22539
subst 22498 22476 22490 22538 22540
subst 22495 22496 22491 22497 22541
subst 22494 22477 22491 22542 22540
= 22488 146
= 22487 0
* 12205 0
* 12703 8
= 22547 0
* 20 12522
* 130 22511
= 22550 0
* 14284 832
spec 14396 832 14397
* 73 832
* 166 1594
= 22555 15044
refl 22554
law 22557
subst 22556 73 14284 14404 22558
= 0 22555
spec 14379 832 14409
subst 22560 22554 22549 22561 22558
subst 22551 22554 22552 22559 22562
subst 22551 22552 22490 22553 22563
* 20 1108
* 130 18601
= 22566 453
refl 22565
law 22568
subst 22567 1108 12522 22520 22569
* 12703 0
* 130 15474
= 22571 22572
spec 13216 832 13217
spec 22573 0 22574
subst 22548 22565 22549 22570 22575
subst 22548 22549 22490 22564 22576
= 22487 67
refl 20741
law 22579
subst 22578 20029 12205 22506 22580
subst 22545 22546 22490 22577 22581
refl 22486
law 22583
subst 22544 20741 22490 22582 22584
subst 22489 22496 22491 22497 22585
subst 22489 22491 22477 22543 22586
+ 145 67
= 18260 22588
= 0 20172
refl 20029
law 22591
subst 22590 20029 258 2244 22592
subst 22589 258 20029 22593 20079
subst 20076 22486 22477 22587 22594
subst 20101 569 22477 22595 2244
+ 258 14284
= 22484 22597
refl 22482
law 22599
subst 22598 20029 258 2244 22600
subst 22485 567 22477 22596 22601
* 8 12205
+ 22603 145
= 0 22484
+ 145 22603
spec 12526 22603 12527
= 22484 5354
= 22483 0
* 12205 8
* 12703 20
= 22611 0
* 20 12203
* 130 12271
= 22614 0
* 12988 832
spec 14418 832 14419
* 72 832
* 668 1594
= 22619 15044
refl 22618
law 22621
subst 22620 72 12988 14547 22622
= 0 22619
spec 14688 832 14689
subst 22624 22618 22613 22625 22622
subst 22615 22618 22616 22623 22626
subst 22615 22616 22603 22617 22627
* 20 1106
* 1594 20
* 130 22630
= 22631 453
spec 15475 8 15476
refl 22629
law 22634
subst 22632 1106 12203 22633 22635
spec 22573 8 22574
subst 22612 22629 22613 22636 22637
subst 22612 22613 22603 22628 22638
= 22483 14284
refl 22481
law 22641
subst 22640 20029 12205 22506 22642
subst 22609 22610 22603 22639 22643
subst 22608 22481 22603 22644 22600
subst 22485 22606 22604 22607 22645
subst 22605 22482 22604 22646 22600
= 22468 5354
= 22467 0
* 832 12988
* 1594 856
= 22651 0
* 8 20029
* 20 20172
= 22654 73
refl 22653
law 22656
subst 22655 20029 12205 22506 22657
* 12203 20
* 12271 0
* 20 15474
= 22660 22661
spec 14380 832 14381
spec 22662 20 22663
* 1106 20
* 22630 130
= 22666 8747
refl 22665
law 22668
subst 22667 1106 12203 22633 22669
= 0 22666
* 22630 0
* 1594 73
= 22672 22673
spec 15489 8 15490
spec 22674 20 22675
subst 22671 22665 22650 22676 22669
subst 22652 22665 22659 22670 22677
subst 22652 22659 22653 22664 22678
subst 22652 22653 22603 22658 22679
= 22467 15474
refl 22474
law 22682
subst 22681 72 12988 14547 22683
subst 22649 22650 22603 22680 22684
refl 22475
law 22686
subst 22648 22474 22603 22685 22687
subst 22480 22606 22604 22607 22688
subst 22480 22604 22482 22647 22689
subst 22480 22482 22477 22602 22690
mp 22478 22479 22691
intro 22692
mp 22472 22473 22693
intro 22694
mp 22466 2244 22695
intro 22696
gen 22697
mp 572 2244 22698
intro 22699
dne 22700
mp 22457 2244 22701
intro 22702
gen 22703
mp 575 2244 22704
intro 22705
dne 22706
mp 18268 2244 22707
intro 22708
gen 22709
mp 625 2244 22710
intro 22711
dne 22712
intro 22713
intro 22714
gen 22715
gen 22716
gen 22717
gen 22718
mp 632 22450 22719
intro 22720
spec 21387 0 2244
= 602 600
spec 21377 8 2244
+ 145 18817
= 0 22725
refl 600
law 22727
subst 22726 600 602 2244 22728
mp 22723 22724 22729
intro 22730
mp 21379 22722 22731
intro 22732
mp 21389 2244 22733
intro 22734
gen 22735
mp 605 2244 22736
intro 22737
dne 22738
mp 21382 2244 22739
intro 22740
gen 22741
mp 608 2244 22742
intro 22743
dne 22744
intro 22745
gen 22746
gen 22747
gen 22748
mp 622 22721 22749
intro 22750
= 19212 22459
imp 22752 92
all 22753
imp 22754 92
imp 22755 92
all 22756
imp 22757 92
+ 1334 19134
+ 832 19136
= 22759 22760
imp 22761 92
all 22762
imp 22763 92
imp 22764 92
all 22765
imp 22766 92
* 1334 151
+ 1594 22768
= 22769 22459
imp 22770 92
all 22771
imp 22772 92
spec 22765 153 2244
* 1594 153
+ 832 22775
* 1594 28
+ 145 22777
= 22776 22778
spec 22771 28 2244
= 22769 0
+ 20173 18601
* 1334 145
+ 1594 22783
* 1334 20
+ 22784 22785
= 22786 0
+ 258 22630
+ 22788 18601
+ 832 18876
+ 22790 22785
= 22791 0
+ 19202 22630
+ 832 22785
+ 22794 18876
= 22795 0
+ 18603 22630
+ 18650 18876
= 22798 0
+ 12271 145
+ 15044 22800
* 1334 153
+ 258 22802
= 0 22803
= 22803 0
+ 15044 12271
+ 145 22806
* 8 1334
* 130 1334
+ 22808 22809
+ 258 22810
= 22811 0
+ 145 12271
+ 15044 22813
+ 258 22809
+ 22808 22815
+ 22808 0
= 22816 22817
spec 12526 12271 12527
refl 22814
law 22820
subst 22818 22813 22800 22819 22821
+ 258 22817
+ 22808 5354
= 22823 22824
+ 832 11
+ 8 8072
= 22826 22827
all 22828
spec 37 145 2244
spec 22829 15044 22830
spec 22825 12271 22831
subst 22812 22814 22801 22822 22832
= 22803 5354
= 22802 0
* 1594 45
* 1334 1023
= 22837 0
+ 15474 22630
+ 15485 18876
= 22840 0
+ 15044 22630
+ 22808 18876
= 22843 22817
* 0 1334
= 15507 22845
spec 69 1594 2244
spec 22846 20 22847
refl 22842
law 22849
subst 22844 22630 12271 22848 22850
+ 0 18876
= 22840 22852
spec 22846 0 22847
refl 22839
law 22855
subst 22853 15474 15044 22854 22856
subst 22841 22842 22806 22851 22857
* 1334 11
+ 15485 15507
= 22859 22860
* 1355 11
+ 19134 19136
= 22862 22863
all 22864
spec 77 1594 2244
spec 22865 0 22866
spec 22861 20 22867
subst 22838 22839 22806 22858 22868
= 22802 15507
refl 22777
law 22871
subst 22870 28 45 8978 22872
subst 22835 22836 22806 22869 22873
refl 22778
law 22875
subst 22834 22777 22806 22874 22876
subst 22805 22807 22801 22833 22877
subst 22804 22778 22801 22878 22876
+ 15044 145
+ 22880 12271
+ 22808 258
+ 22882 22809
= 22883 0
+ 22882 0
= 22885 22824
* 20 1355
+ 22887 8
+ 22888 0
+ 22887 11
= 22889 22890
all 22891
spec 26 15044 2244
spec 22892 145 22893
spec 22886 12271 22894
subst 22884 22814 22801 22822 22895
+ 22880 22630
+ 22882 18876
= 22898 22885
refl 22897
law 22900
subst 22899 22630 12271 22848 22901
= 22798 22852
= 18650 0
+ 145 15044
spec 12526 15044 12527
= 18650 5354
refl 18603
law 22908
subst 22907 15474 15044 22854 22909
subst 22904 22905 22880 22906 22910
refl 22797
law 22912
subst 22903 18603 22880 22911 22913
subst 22799 22897 22881 22902 22914
subst 22799 22881 22801 22896 22915
subst 22799 22801 22778 22879 22916
= 22795 22852
refl 22793
law 22919
subst 22918 19202 18603 2244 22920
subst 22796 22797 22778 22917 22921
+ 12271 258
+ 22511 22923
= 0 22795
+ 22511 258
+ 22926 12271
* 20 1334
+ 22928 832
+ 22929 22809
= 22930 0
+ 258 12271
+ 22511 22932
+ 832 22809
+ 22928 22934
+ 22928 0
= 22935 22936
spec 12464 12271 12465
refl 22933
law 22939
subst 22937 22932 22923 22938 22940
+ 22929 0
+ 22928 8072
= 22942 22943
* 130 1355
+ 22945 8
+ 22946 0
+ 22945 11
= 22947 22948
all 22949
spec 26 22511 2244
spec 22950 258 22951
spec 22944 12271 22952
subst 22931 22933 22924 22941 22953
+ 22926 22630
+ 22929 18876
= 22956 22942
refl 22955
law 22958
subst 22957 22630 12271 22848 22959
= 22794 0
+ 258 22511
spec 12464 22511 12465
= 22794 8072
spec 22846 8 22847
refl 19202
law 22966
subst 22964 18601 22511 22965 22967
subst 22961 22962 22926 22963 22968
subst 22918 19202 22926 22969 22920
subst 22796 22955 22927 22960 22970
subst 22796 22927 22924 22954 22971
subst 22925 22793 22924 22972 22920
+ 22923 22511
+ 22809 832
+ 22975 22928
= 22976 0
+ 12271 22926
+ 22809 22936
+ 22809 0
+ 22928 22980
= 22979 22981
* 145 1355
+ 22983 11
+ 22983 0
+ 8 22985
= 22984 22986
all 22987
spec 37 12271 2244
spec 22988 22511 22989
spec 22982 258 22990
+ 12271 22962
+ 832 22928
+ 22809 22993
= 22994 22980
refl 22992
law 22996
subst 22995 22962 22926 22963 22997
+ 22975 0
+ 22809 8072
= 22999 23000
+ 22983 8
+ 23002 0
= 23003 22984
all 23004
spec 26 12271 2244
spec 23005 258 23006
spec 23001 22511 23007
subst 22977 22992 22978 22998 23008
subst 22977 22978 22924 22991 23009
+ 22923 18601
+ 22975 22785
= 23012 22999
refl 23011
law 23014
subst 23013 18601 22511 22965 23015
+ 0 22785
= 22791 23017
= 22790 0
= 22790 8072
refl 22788
law 23021
subst 23020 22630 12271 22848 23022
subst 23019 22932 22923 22938 23023
refl 22789
law 23025
subst 23018 22788 22923 23024 23026
subst 22792 23011 22974 23016 23027
subst 22792 22974 22924 23010 23028
subst 22792 22924 22793 22973 23029
subst 22792 22793 22778 22922 23030
= 22786 23017
refl 22782
law 23033
subst 23032 20173 22788 2244 23034
subst 22787 22789 22778 23031 23035
+ 12703 832
+ 22511 23037
= 0 22786
+ 23037 22511
* 145 1334
+ 23041 1594
+ 23042 22928
= 23043 0
+ 22511 832
+ 12703 23045
+ 23041 22936
+ 23041 0
+ 22928 23048
= 23047 23049
* 258 1355
+ 23051 11
+ 23051 0
+ 8 23053
= 23052 23054
all 23055
spec 37 12703 2244
spec 23056 22511 23057
spec 23050 832 23058
+ 832 22511
+ 12703 23060
+ 1594 22928
+ 23041 23062
= 23063 23048
+ 0 1594
= 7455 23065
spec 18 832 2244
spec 23066 22511 23067
refl 23061
law 23069
subst 23064 23060 23045 23068 23070
+ 23042 0
+ 23041 7455
= 23072 23073
+ 23051 8
+ 23075 0
= 23076 23052
all 23077
spec 26 12703 2244
spec 23078 832 23079
spec 23074 22511 23080
subst 23044 23061 23046 23071 23081
subst 23044 23046 23038 23059 23082
+ 23037 18601
+ 23042 22785
= 23085 23072
refl 23084
law 23087
subst 23086 18601 22511 22965 23088
= 22784 0
+ 832 12703
spec 23066 12703 23067
= 22784 7455
spec 22846 130 22847
refl 20173
law 23095
subst 23093 20172 12703 23094 23096
subst 23090 23091 23037 23092 23097
subst 23032 20173 23037 23098 23034
subst 22787 23084 23040 23089 23099
subst 22787 23040 23038 23083 23100
subst 23039 22782 23038 23101 23034
+ 22511 12703
+ 832 23103
+ 22928 23041
+ 1594 23105
= 23106 0
+ 22511 23091
+ 1594 23041
+ 22928 23109
= 23110 22936
refl 23108
law 23112
subst 23111 23091 23037 23092 23113
+ 1594 22936
+ 22928 7455
= 23115 23116
+ 1334 11
+ 8 5383
= 23118 23119
all 23120
spec 37 832 2244
spec 23121 22511 23122
spec 23117 12703 23123
subst 23107 23108 23038 23114 23124
= 22769 7455
= 22768 0
* 1594 1023
* 1334 975
= 23129 0
+ 18601 20172
+ 22785 22783
= 23132 0
+ 22511 20172
+ 22928 22783
= 23135 22936
refl 23134
law 23137
subst 23136 20172 12703 23094 23138
+ 0 22783
= 23132 23140
refl 23131
law 23142
subst 23141 18601 22511 22965 23143
subst 23133 23134 23103 23139 23144
* 1334 28
+ 22785 15507
= 23146 23147
spec 22865 8 22866
spec 23148 130 23149
subst 23130 23131 23103 23145 23150
= 22768 15507
spec 5692 8 5693
refl 22775
law 23154
subst 23152 153 1023 23153 23155
subst 23127 23128 23103 23151 23156
refl 22776
law 23158
subst 23126 22775 23103 23157 23159
subst 22781 23104 23038 23125 23160
subst 22781 23038 22782 23102 23161
subst 22781 22782 22778 23036 23162
mp 22779 22780 23163
intro 23164
mp 22773 22774 23165
intro 23166
mp 22767 2244 23167
intro 23168
gen 23169
mp 22453 2244 23170
intro 23171
dne 23172
mp 22758 2244 23173
intro 23174
gen 23175
mp 22456 2244 23176
intro 23177
dne 23178
mp 19431 2244 23179
intro 23180
gen 23181
mp 572 2244 23182
intro 23183
dne 23184
mp 19424 2244 23185
intro 23186
gen 23187
mp 575 2244 23188
intro 23189
dne 23190
intro 23191
intro 23192
gen 23193
gen 23194
gen 23195
gen 23196
mp 598 22751 23197
intro 23198
+ 130 164
= 601 23200
imp 23201 92
all 23202
imp 23203 92
= 601 164
imp 23205 92
all 23206
imp 23207 92
= 568 5688
imp 23209 92
all 23210
imp 23211 92
= 568 145
imp 23213 92
all 23214
imp 23215 92
imp 23212 23216
imp 19776 23217
= 1108 21
imp 23219 92
all 23220
imp 23221 92
= 1108 20
imp 23223 92
all 23224
imp 23225 92
imp 23222 23226
imp 19817 23227
all 23228
spec 548 130 2244
spec 23229 20 23230
spec 23218 166 23231
= 166 166
spec 23206 8 2244
refl 166
law 23235
mp 23233 23234 23236
intro 23237
mp 23208 23232 23238
= 453 550
spec 23202 0 2244
= 599 0
= 0 23200
refl 550
law 23244
subst 23243 550 551 2244 23245
+ 1 599
= 0 23247
= 23247 0
+ 1 8747
spec 6 8747 2244
= 23247 5
refl 551
law 23253
subst 23252 453 8747 13837 23254
subst 23249 23250 8747 23251 23255
subst 23248 551 8747 23256 23254
subst 23242 8747 551 23257 13837
subst 23242 551 550 23246 23258
mp 23240 23241 23259
intro 23260
mp 23204 23239 23261
mp 626 2244 23262
intro 23263
gen 23264
mp 554 2244 23265
intro 23266
dne 23267
mp 531 2244 23268
intro 23269
gen 23270
mp 557 2244 23271
intro 23272
dne 23273
intro 23274
gen 23275
gen 23276
mp 565 23199 23277
intro 23278
= 453 12311
imp 23280 92
all 23281
imp 23282 92
= 601 21
imp 23284 92
all 23285
imp 23286 92
imp 23287 18685
imp 21042 23288
= 568 21
imp 23290 92
all 23291
imp 23292 92
imp 23293 19776
imp 20679 23294
all 23295
spec 543 20 2244
spec 23296 0 23297
spec 23289 8 23298
mp 539 23299 2244
subst 18685 11 16 12559 2244
mp 23283 23300 23301
intro 23302
intro 23303
gen 23304
gen 23305
gen 23306
mp 549 23279 23307
intro 23308
= 601 996
imp 23310 92
all 23311
+ 6413 0
= 23313 145
imp 23314 92
all 23315
imp 23316 92
spec 105 145 2244
subst 19817 1 20 22151 23318
intro 23319
= 131 1
imp 23321 92
all 23322
imp 23323 92
spec 406 20 2244
+ 1 145
= 19693 23326
imp 23327 92
all 23328
imp 23329 92
+ 1 8
= 6390 23331
imp 23332 92
all 23333
imp 23334 92
= 146 1
imp 23336 92
all 23337
imp 23338 92
imp 23335 23339
= 5401 21
imp 23341 92
all 23342
imp 23343 92
imp 23344 10855
all 23345
spec 184 20 2244
spec 23346 1 23347
spec 23340 130 23348
= 23313 23326
imp 23350 92
all 23351
imp 23352 92
= 19693 6413
imp 23354 92
all 23355
imp 23356 92
+ 258 145
= 19707 23358
imp 23359 92
all 23360
imp 23361 92
+ 23358 0
= 23363 8
imp 23364 92
all 23365
imp 23366 92
imp 23367 19719
imp 23362 23368
+ 1 130
spec 19734 996 19735
spec 23369 23370 23371
= 977 996
= 19692 0
imp 23374 19719
spec 128 977 2244
spec 23375 996 23376
= 0 6413
refl 996
law 23379
subst 23378 996 977 6416 23380
mp 23373 23377 23381
mp 23357 23372 23382
= 146 23326
imp 23384 92
all 23385
imp 23386 92
= 23363 258
imp 23388 92
all 23389
imp 23390 92
imp 10616 23367
imp 23391 23392
+ 832 258
+ 23394 0
= 23395 20
imp 23396 92
all 23397
imp 23398 92
= 23395 8
imp 23400 92
all 23401
imp 23402 92
imp 126 23403
imp 23399 23404
all 23405
spec 143 996 2244
spec 23406 130 23407
spec 23393 23370 23408
mp 23317 23409 2244
= 130 23370
spec 11875 23370 11876
= 0 23326
spec 6 130 2244
refl 23370
law 23415
subst 23413 23370 130 23414 23416
mp 23411 23412 23417
mp 23387 23410 23418
mp 23353 23383 23419
mp 23330 23349 23420
mp 23324 23325 23421
mp 446 23320 23422
intro 23423
= 18823 145
imp 23425 92
all 23426
imp 23427 92
= 23313 566
imp 23429 92
all 23430
imp 23431 92
= 23363 20029
imp 23433 92
all 23434
imp 23435 92
+ 20029 0
= 23437 8
imp 23438 92
all 23439
imp 23440 92
imp 23441 23367
imp 23436 23442
spec 23406 601 23407
spec 23443 130 23444
= 996 601
= 6413 0
imp 23447 23367
spec 128 996 2244
spec 23448 601 23449
= 0 566
refl 601
law 23452
subst 23451 601 996 2244 23453
mp 23446 23450 23454
mp 23432 23445 23455
= 20331 145
imp 23457 92
all 23458
imp 23459 92
= 18823 18817
imp 23461 92
all 23462
imp 23463 92
= 23437 18837
imp 23465 92
all 23466
imp 23467 92
+ 18837 0
= 23469 8
imp 23470 92
all 23471
imp 23472 92
imp 23473 23441
imp 23468 23474
+ 20172 0
= 23476 20
imp 23477 92
all 23478
imp 23479 92
= 23476 8
imp 23481 92
all 23482
imp 23483 92
imp 126 23484
imp 23480 23485
all 23486
spec 143 601 2244
spec 23487 599 23488
spec 23475 130 23489
= 8072 832
imp 23491 92
all 23492
imp 23493 92
= 23437 1106
imp 23495 92
all 23496
imp 23497 92
imp 126 23498
imp 23494 23499
+ 22630 0
= 23501 18601
imp 23502 92
all 23503
imp 23504 92
imp 126 23505
imp 7459 23506
all 23507
= 5383 130
imp 23509 92
all 23510
imp 23511 92
+ 22785 0
= 23513 166
imp 23514 92
all 23515
imp 23516 92
imp 126 23517
imp 23512 23518
all 23519
all 23520
spec 175 145 2244
spec 23521 145 23522
spec 23508 0 23523
spec 23500 8 23524
spec 110 145 2244
mp 19747 23525 23526
imp 1457 1453
spec 224 8 2244
spec 23528 0 23529
mp 218 23530 2244
mp 222 23527 23531
mp 23464 23490 23532
= 599 130
= 18817 0
imp 23535 23473
spec 128 599 2244
spec 23536 130 23537
mp 23534 23538 2244
mp 23460 23533 23539
mp 23428 23456 23540
mp 23317 23424 23541
mp 21046 2244 23542
intro 23543
= 1108 145
imp 23545 92
all 23546
imp 23547 92
spec 23546 0 2244
= 19588 6413
= 12827 5691
= 1106 145
imp 23551 23552
+ 0 22630
= 23554 16
= 22630 8
imp 23555 23556
all 23557
spec 49 568 2244
spec 23558 130 23559
spec 23553 145 23560
= 1107 0
+ 18817 568
+ 18837 1106
= 23564 0
* 258 28
* 832 153
= 23567 0
= 23567 1108
refl 23566
law 23570
subst 23569 28 8 2244 23571
subst 23568 566 6413 2244 23572
= 0 23567
* 832 131
+ 18837 1108
= 23575 23576
* 1594 11
+ 18601 15474
= 23578 23579
all 23580
spec 77 258 2244
spec 23581 20 23582
spec 23577 0 23583
subst 23574 23566 23563 23584 23571
subst 23565 23566 6413 23573 23585
= 1107 12827
= 0 18837
refl 18817
law 23589
subst 23588 18817 145 2244 23590
refl 19588
law 23592
subst 23587 145 18817 23591 23593
subst 23562 23563 6413 23586 23594
mp 23550 23561 23595
mp 21043 23549 23596
intro 23597
mp 23548 2244 23598
intro 23599
gen 23600
mp 125 2244 23601
intro 23602
dne 23603
mp 21046 2244 23604
intro 23605
mp 218 23544 23606
intro 23607
dne 23608
mp 21046 2244 23609
intro 23610
gen 23611
mp 23312 2244 23612
intro 23613
dne 23614
mp 21042 2244 23615
intro 23616
gen 23617
mp 530 2244 23618
intro 23619
dne 23620
intro 23621
intro 23622
gen 23623
gen 23624
gen 23625
mp 544 23309 23626
intro 23627
mp 511 2244 2244
intro 23629
intro 23630
mp 513 2244 23631
intro 23632
dne 23633
mp 411 2244 2244
intro 23635
intro 23636
mp 510 23634 23637
intro 23638
dne 23639
mp 411 2244 23640
mp 513 2244 22265
intro 23642
dne 23643
mp 501 2244 23644
imp 505 501
imp 639 23646
all 23647
imp 23648 92
imp 1165 23649
imp 23650 92
imp 23651 92
imp 18035 23652
mp 23651 2244 2244
intro 23654
intro 23655
mp 23653 2244 23656
intro 23657
dne 23658
mp 23648 2244 2244
intro 23660
intro 23661
mp 23650 23659 23662
intro 23663
dne 23664
spec 23647 0 23665
mp 505 23666 2244
mp 501 23667 2244
intro 23668
intro 23669
gen 23670
mp 517 23645 23671
intro 23672
mp 520 23641 23673
intro 23674
intro 23675
gen 23676
gen 23677
gen 23678
mp 527 23628 23679
intro 23680
+ 9017 0
= 23682 8988
imp 23683 92
all 23684
imp 23685 92
= 6390 21
imp 23687 92
all 23688
imp 23689 92
imp 23690 11836
all 23691
spec 184 8 2244
spec 23692 0 23693
spec 182 54 23694
= 187 8988
imp 23696 92
all 23697
imp 23698 92
= 23682 186
imp 23700 92
all 23701
imp 23702 92
+ 6519 0
= 23704 279
imp 23705 92
all 23706
imp 23707 92
= 23704 8
imp 23709 92
all 23710
imp 23711 92
imp 11100 23712
imp 23708 23713
+ 6521 0
= 23715 20
imp 23716 92
all 23717
imp 23718 92
= 23715 8
imp 23720 92
all 23721
imp 23722 92
imp 126 23723
imp 23719 23724
all 23725
spec 143 8988 2244
spec 23726 9 23727
spec 23714 6263 23728
= 8988 9
imp 14885 23712
spec 128 8988 2244
spec 23731 9 23732
refl 9
law 23734
subst 16541 9 4480 14899 23735
subst 14885 4480 9 23736 14883
mp 23730 23733 23737
mp 23703 23729 23738
= 10 8988
imp 23740 92
all 23741
imp 23742 92
imp 204 11100
imp 21862 23744
spec 11109 211 11110
spec 23745 6263 23746
mp 191 23747 2244
= 211 6263
imp 8985 204
spec 128 211 2244
spec 23750 6263 23751
subst 8989 6263 374 8987 9003
subst 8985 374 6263 23753 9005
mp 23749 23752 23754
mp 23743 23748 23755
mp 23699 23739 23756
mp 23686 23695 23757
intro 23758
gen 23759
gen 23760
mp 497 23681 23761
intro 23762
imp 465 92
all 23764
imp 23765 92
imp 21542 92
all 23767
imp 23768 92
spec 23767 0 2244
imp 673 21542
imp 715 21568
all 23772
imp 21661 21594
all 23774
all 23775
spec 469 130 2244
spec 23776 20 23777
spec 23773 8 23778
spec 23771 0 23779
mp 436 23780 2244
mp 465 23770 23781
intro 23782
mp 23769 2244 23783
intro 23784
gen 23785
mp 438 2244 23786
intro 23787
dne 23788
mp 23766 2244 23789
intro 23790
gen 23791
mp 441 22064 23792
intro 23793
dne 23794
mp 492 2244 23795
intro 23796
imp 209 9073
+ 62 20
= 23799 20
imp 23800 92
all 23801
imp 23802 92
imp 23803 92
imp 204 23804
imp 23805 92
imp 425 23806
imp 23807 92
imp 23798 23808
imp 23809 92
spec 490 8 2244
mp 23798 2244 9381
mp 23807 23812 22124
intro 23813
mp 23810 23811 23814
intro 23815
mp 492 2244 23816
intro 23817
mp 210 23797 23818
intro 23819
dne 23820
gen 23821
gen 23822
mp 494 23763 23823
intro 23824
mp 448 2244 22155
mp 431 2244 22148
spec 456 8 2244
mp 435 2244 21676
intro 23829
dne 23830
mp 433 23828 23831
intro 23832
mp 458 23827 23833
intro 23834
intro 23835
mp 462 23826 23836
intro 23837
intro 23838
gen 23839
gen 23840
gen 23841
gen 23842
mp 470 23825 23843
intro 23844
imp 21474 92
all 23846
imp 23847 92
imp 21486 92
all 23849
imp 23850 92
= 10 186
imp 23852 92
all 23853
imp 23854 92
+ 6942 8
= 23856 145
imp 23857 92
all 23858
imp 23859 92
imp 23860 92
imp 23855 23861
imp 23862 92
imp 23863 92
all 23864
spec 390 0 2244
spec 389 20 23866
+ 8690 0
= 23868 258
imp 23869 92
imp 13953 23870
imp 23871 92
imp 23872 92
all 23873
imp 23874 92
imp 23875 92
all 23876
imp 23877 92
+ 264 0
= 23879 832
imp 23880 92
imp 14044 23881
imp 23882 92
imp 23883 92
all 23884
imp 23885 92
imp 23886 92
all 23887
imp 23888 92
spec 23887 0 2244
imp 283 23858
imp 23891 92
spec 23873 8 2244
mp 283 2244 2244
mp 23857 23894 2244
intro 23895
mp 23892 23893 23896
intro 23897
mp 23875 23890 23898
intro 23899
mp 23889 2244 23900
intro 23901
gen 23902
mp 23859 2244 23903
intro 23904
dne 23905
intro 23906
mp 23860 2244 2244
intro 23908
intro 23909
mp 23862 2244 23910
intro 23911
dne 23912
mp 23860 23907 23913
intro 23914
mp 23855 2244 2244
intro 23916
intro 23917
mp 23862 2244 23918
intro 23919
dne 23920
mp 23855 23915 23921
intro 23922
mp 23863 23923 2244
mp 23878 2244 23924
intro 23925
gen 23926
mp 23865 23867 23927
intro 23928
dne 23929
subst 23851 211 8 15659 23930
mp 23848 2244 23931
intro 23932
gen 23933
mp 214 15642 23934
intro 23935
dne 23936
intro 23937
gen 23938
gen 23939
mp 445 23845 23940
intro 23941
spec 216 0 2244
mp 210 23943 22122
intro 23944
gen 23945
mp 427 23942 23946
intro 23947
mp 105 2244 20845
spec 95 0 2244
mp 95 2244 23950
intro 2244
intro 23952
gen 23953
mp 414 23951 23954
intro 23955
mp 417 23949 23956
intro 23957
gen 23958
mp 421 23948 23959
intro 23960
spec 231 1 20386
mp 405 23962 2244
mp 115 23963 13935
intro 23964
gen 23965
mp 407 23961 23966
intro 23967
imp 334 92
all 23969
+ 1558 8
= 23971 20
imp 23972 92
all 23973
imp 23974 92
imp 23975 92
imp 358 23976
imp 23977 92
imp 23978 92
all 23979
imp 23980 92
* 211 8
spec 390 23982 2244
spec 23981 20 23983
imp 366 92
all 23985
imp 23986 92
spec 23985 0 2244
= 23971 258
imp 23989 92
all 23990
imp 23991 92
imp 23992 92
imp 358 23993
imp 23994 92
imp 23995 366
* 1492 0
+ 23997 8
= 23998 832
imp 23999 92
all 24000
imp 24001 92
imp 24002 92
imp 9448 24003
imp 24004 92
imp 24005 9457
all 24006
= 327 1594
imp 24008 92
all 24009
imp 24010 92
imp 24011 92
imp 316 24012
imp 24013 92
= 1594 318
imp 24015 92
all 24016
imp 24017 92
imp 24018 92
imp 316 24019
imp 24020 92
imp 24014 24021
all 24022
all 24023
spec 395 130 2244
spec 24024 20 24025
spec 24007 8 24026
spec 23996 0 24027
mp 334 24028 2244
mp 325 23988 24029
intro 24030
mp 23987 2244 24031
intro 24032
gen 24033
mp 23970 23984 24034
intro 24035
dne 24036
gen 24037
gen 24038
gen 24039
mp 402 23968 24040
intro 24041
mp 316 2244 2244
intro 24043
intro 24044
mp 333 2244 24045
intro 24046
dne 24047
mp 316 2244 24048
mp 331 2244 2244
intro 24050
intro 24051
mp 333 2244 24052
intro 24053
dne 24054
spec 349 0 2244
+ 11773 20
= 24057 45
= 1558 346
spec 69 312 2244
spec 24059 0 24060
refl 327
law 24062
subst 24058 326 317 24061 24063
= 0 24057
subst 24065 327 145 2244 24063
subst 4192 327 318 24064 24066
mp 319 24056 24067
intro 24068
mp 351 2244 24069
intro 24070
gen 24071
mp 330 24055 24072
intro 24073
dne 24074
mp 322 24049 24075
intro 24076
intro 24077
gen 24078
gen 24079
gen 24080
gen 24081
mp 396 24042 24082
intro 24083
= 297 186
imp 24085 92
all 24086
imp 24087 92
imp 24088 92
imp 296 24089
imp 24090 92
imp 24091 92
all 24092
imp 24093 92
imp 389 24094
all 24095
= 23856 1
imp 24097 92
all 24098
imp 24099 92
imp 24100 92
imp 23855 24101
imp 24102 92
imp 24103 92
all 24104
imp 24105 92
ind 389
+ 61 1
= 24108 1
imp 24109 92
all 24110
imp 24111 92
imp 24112 92
imp 378 24113
imp 24114 92
spec 24104 1 2244
* 211 1
+ 24117 1
= 24118 1
spec 24110 1 2244
* 9 1
+ 24121 1
= 24122 0
mul0 211
law 24124
add0 24117
law 24126
subst 24123 24117 1 24125 24127
mp 24119 24120 24128
intro 24129
mp 24112 16463 24130
intro 24131
mp 24115 24116 24132
intro 24133
mp 24106 24107 24134
+ 267 8
= 24136 279
imp 24137 92
all 24138
imp 24139 92
imp 24140 92
imp 13953 24141
imp 24142 92
imp 24143 92
all 24144
imp 24145 92
mp 383 2244 2244
intro 24147
intro 24148
mp 385 2244 24149
intro 24150
dne 24151
+ 7103 8
= 24153 256
imp 24154 92
all 24155
imp 24156 92
imp 24157 92
imp 14044 24158
imp 24159 92
imp 24160 92
all 24161
imp 24162 92
= 9 279
imp 24164 92
s 186
+ 24166 0
= 24167 256
imp 24168 92
all 24169
imp 24170 92
+ 267 186
= 24172 279
imp 24173 92
all 24174
imp 24175 92
imp 24176 92
imp 24171 24177
imp 24178 92
spec 24161 9 2244
imp 14882 92
= 9949 8
imp 24182 92
all 24183
imp 24184 92
imp 24181 24185
imp 11100 24186
spec 228 9 2244
spec 24187 279 24188
mp 11054 24189 2244
mp 24165 24190 2244
mp 24171 2244 24191
+ 284 9
= 24193 186
spec 24174 0 2244
+ 264 186
= 24196 0
s 297
+ 264 20
s 24199
= 24200 211
refl 24198
law 24202
subst 24201 297 20 2244 24203
addS 284 8
law 24205
subst 24197 24198 186 24204 24206
mp 24194 24195 24207
intro 24208
mp 24176 24192 24209
intro 24210
mp 24179 24180 24211
intro 24212
mp 24163 2244 24213
intro 24214
+ 267 1
= 24216 279
imp 24217 92
all 24218
imp 24219 92
imp 24220 92
imp 11895 24221
imp 24222 92
spec 24161 1 2244
spec 378 130 2244
mp 11895 2244 24225
* 279 211
+ 24227 1
= 24228 186
spec 24218 211 2244
* 256 9
+ 24231 1
= 24232 0
+ 284 279
+ 264 256
= 24235 0
+ 67 0
+ 67 186
= 24237 24238
= 0 256
subst 16541 9 279 2244 23735
refl 279
law 24242
subst 24240 279 9 24241 24243
+ 61 9
refl 24245
law 24246
subst 24239 9 279 24244 24247
subst 24236 24193 186 24207 24248
mulS 279 0
law 24250
add0 24227
law 24252
subst 24233 24227 24234 24251 24253
subst 24233 24234 186 24249 24254
mp 24229 24230 24255
intro 24256
mp 24220 24226 24257
intro 24258
mp 24223 24224 24259
intro 24260
mp 24163 2244 24261
intro 24262
mp 24165 24215 24263
intro 24264
dne 24265
mp 24163 2244 24266
intro 24267
gen 24268
mp 382 24152 24269
intro 24270
dne 24271
intro 24272
mp 296 2244 2244
intro 24274
intro 24275
mp 385 2244 24276
intro 24277
dne 24278
mp 296 24273 24279
mp 24146 2244 24280
intro 24281
gen 24282
mp 388 2244 24283
intro 24284
dne 24285
intro 24286
gen 24287
mp 24096 24135 24288
gen 24289
mp 391 24084 24290
intro 24291
gen 22144
mp 379 24292 24293
intro 24294
+ 1558 20
= 24296 258
imp 24297 92
all 24298
imp 24299 92
imp 24300 92
imp 345 24301
imp 24302 92
+ 11948 130
= 24304 832
imp 24305 92
all 24306
imp 24307 92
imp 24308 92
imp 11754 24309
imp 24310 92
+ 11948 8
= 24312 832
imp 24313 92
all 24314
imp 24315 92
imp 24316 92
imp 9805 24317
imp 24318 92
imp 24319 717
imp 24311 24320
+ 11960 20
= 24322 1594
imp 24323 92
all 24324
imp 24325 92
imp 24326 92
imp 11180 24327
imp 24328 92
+ 11960 8
= 24330 1594
imp 24331 92
all 24332
imp 24333 92
imp 24334 92
imp 7816 24335
imp 24336 92
imp 24337 122
imp 24329 24338
all 24339
= 285 1334
imp 24341 92
all 24342
imp 24343 92
imp 24344 92
imp 283 24345
imp 24346 92
= 297 1334
imp 24348 92
all 24349
imp 24350 92
imp 24351 92
imp 296 24352
imp 24353 92
imp 24354 122
imp 24347 24355
all 24356
all 24357
spec 309 145 2244
spec 24358 311 24359
spec 24340 8 24360
spec 24321 0 24361
imp 9814 24319
+ 11982 8
= 24364 1594
imp 24365 92
all 24366
imp 24367 92
imp 24368 92
imp 1593 24369
imp 24370 92
imp 1603 24371
all 24372
= 1334 318
imp 24374 92
all 24375
imp 24376 92
imp 24377 92
imp 316 24378
imp 24379 92
= 327 1334
imp 24381 92
all 24382
imp 24383 92
imp 24384 92
imp 316 24385
imp 24386 92
imp 24380 24387
all 24388
all 24389
spec 338 145 2244
spec 24390 130 24391
spec 24373 20 24392
spec 24363 8 24393
mp 354 24394 2244
mp 24303 24362 24395
spec 24363 0 24393
mp 366 24397 2244
mp 23995 24396 24398
intro 24399
intro 24400
gen 24401
gen 24402
gen 24403
gen 24404
gen 24405
mp 373 24295 24406
intro 24407
mp 324 2244 24045
intro 24409
dne 24410
mp 316 2244 24411
spec 24298 0 2244
= 24057 0
subst 24414 318 145 11699 24064
mp 328 24413 24415
intro 24416
mp 24300 2244 24417
intro 24418
gen 24419
mp 321 11690 24420
intro 24421
dne 24422
mp 331 24412 24423
intro 24424
intro 24425
gen 24426
gen 24427
gen 24428
gen 24429
mp 339 24408 24430
intro 24431
imp 269 92
all 24433
= 265 24199
= 5691 5684
imp 24436 7438
spec 21969 20 21970
spec 24437 264 24438
+ 15511 145
= 24440 0
+ 7103 130
+ 15511 130
= 24442 24443
= 696 259
imp 24445 92
all 24446
imp 24447 92
= 257 2131
imp 24449 92
all 24450
imp 24451 92
+ 1319 130
= 24453 832
+ 7103 145
= 24455 832
imp 24456 222
imp 24454 24457
imp 24452 24458
= 2085 2352
imp 24460 92
all 24461
imp 24462 92
+ 2132 145
= 24464 1594
+ 7912 258
= 24466 1594
imp 24467 222
imp 24465 24468
imp 24463 24469
all 24470
= 2646 1791
imp 24472 92
all 24473
imp 24474 92
+ 2353 258
= 24476 1334
+ 7969 20
= 24478 1334
imp 24479 222
imp 24477 24480
imp 24475 24481
all 24482
all 24483
= 257 2495
imp 24485 92
all 24486
imp 24487 92
+ 2405 130
= 24489 1355
* 1791 0
+ 24491 20
= 24492 1355
imp 24493 222
imp 24490 24494
imp 24488 24495
all 24496
all 24497
all 24498
all 21901
spec 277 258 2244
spec 24500 145 24501
spec 24499 20 24502
spec 24484 130 24503
spec 24471 0 24504
spec 24459 8 24505
mp 24448 24506 2244
mp 269 24507 2244
mp 266 24508 2244
mp 126 17317 24509
= 2085 2131
imp 24511 92
all 24512
imp 24513 92
= 24440 832
= 24442 832
imp 24516 1453
imp 24515 24517
imp 24514 24518
= 2646 2352
imp 24520 92
all 24521
imp 24522 92
+ 2132 258
= 24524 1594
+ 7912 145
= 24526 1594
imp 24527 222
imp 24525 24528
imp 24523 24529
all 24530
= 2683 1791
imp 24532 92
all 24533
imp 24534 92
+ 2353 832
= 24536 1334
imp 24537 24480
imp 24535 24538
all 24539
all 24540
spec 24499 130 24502
spec 24541 20 24542
spec 24531 8 24543
spec 24519 0 24544
mp 263 24545 2244
mp 266 24546 2244
mp 269 24547 2244
mp 222 24510 24548
subst 472 8 0 24549 3729
subst 922 0 8 24550 3593
refl 24199
law 24552
subst 24444 8 0 24551 24553
= 0 24453
refl 268
law 24556
subst 24555 268 258 2244 24557
subst 7494 268 24199 24554 24558
subst 24441 258 24199 24559 2244
mp 24435 24439 24560
mp 7427 2244 24561
intro 24562
gen 24563
mp 24434 2244 24564
intro 24565
dne 24566
mp 40 2244 24567
intro 24568
gen 24569
mp 288 2244 24570
intro 24571
dne 24572
intro 24573
mp 301 2244 2244
intro 24575
intro 24576
mp 303 2244 24577
intro 24578
dne 24579
mp 301 24574 24580
intro 24581
mp 303 2244 24276
intro 24583
dne 24584
mp 296 24582 24585
intro 24586
mp 304 24587 2244
intro 24588
mp 289 2244 2244
intro 24590
intro 24591
mp 291 2244 24592
intro 24593
dne 24594
mp 289 24589 24595
intro 24596
intro 23894
intro 24598
mp 291 2244 24599
intro 24600
dne 24601
mp 283 24597 24602
intro 24603
mp 292 24604 2244
intro 24605
intro 24606
gen 24607
gen 24608
gen 24609
gen 24610
mp 310 24432 24611
intro 24612
s 24440
+ 24614 0
= 24615 24440
imp 24616 92
all 24617
imp 24618 92
spec 199 265 2244
+ 24453 0
= 24621 24440
imp 24622 92
all 24623
imp 24624 92
= 24615 24453
imp 24626 92
all 24627
imp 24628 92
* 2131 130
+ 24630 258
s 24631
+ 24632 0
* 2131 20
+ 24634 145
= 24633 24635
imp 24636 92
all 24637
imp 24638 92
+ 24635 0
= 24640 8
imp 24641 92
all 24642
imp 24643 92
= 24633 8
imp 24645 92
all 24646
imp 24647 92
imp 24644 24648
imp 24639 24649
* 2352 145
+ 24651 832
s 24652
+ 24653 0
= 24654 20
imp 24655 92
all 24656
imp 24657 92
= 24654 8
imp 24659 92
all 24660
imp 24661 92
imp 126 24662
imp 24658 24663
all 24664
s 265
spec 143 24666 2244
spec 24665 268 24667
spec 24650 265 24668
+ 15511 259
+ 24670 0
= 24671 24453
imp 24672 92
all 24673
imp 24674 92
= 24615 24670
imp 24676 92
all 24677
imp 24678 92
+ 24630 2131
= 24633 24680
imp 24681 92
all 24682
imp 24683 92
+ 24680 0
= 24685 8
imp 24686 92
all 24687
imp 24688 92
imp 24689 24648
imp 24684 24690
spec 24665 24235 24667
spec 24691 268 24692
+ 15511 256
+ 24694 0
= 24695 24670
imp 24696 92
all 24697
imp 24698 92
= 24615 24694
imp 24700 92
all 24701
imp 24702 92
+ 24630 259
= 24633 24704
imp 24705 92
all 24706
imp 24707 92
+ 24704 0
= 24709 8
imp 24710 92
all 24711
imp 24712 92
imp 24713 24648
imp 24708 24714
+ 264 279
spec 24665 24716 24667
spec 24715 24235 24717
= 24666 24716
= 24614 0
imp 24720 24648
spec 128 24666 2244
spec 24721 24716 24722
= 0 24694
addS 264 130
law 24725
refl 24716
law 24727
subst 24724 24716 24666 24726 24728
mp 24719 24723 24729
mp 24703 24718 24730
+ 15511 0
= 24732 15511
imp 24733 92
all 24734
imp 24735 92
+ 24630 0
= 24737 24630
imp 24738 92
all 24739
imp 24740 92
+ 24630 8
= 24709 24742
imp 24743 92
all 24744
imp 24745 92
imp 7397 24746
imp 24741 24747
+ 24651 0
= 24749 24651
imp 24750 92
all 24751
imp 24752 92
+ 24651 20
+ 24754 0
+ 24651 8
= 24755 24756
imp 24757 92
all 24758
imp 24759 92
imp 126 24760
imp 24753 24761
all 24762
* 1791 258
+ 24764 0
= 24765 130
imp 24766 92
all 24767
imp 24768 92
+ 24764 20
+ 24770 0
= 24771 153
imp 24772 92
all 24773
imp 24774 92
imp 126 24775
imp 24769 24776
all 24777
all 24778
spec 162 264 2244
spec 24779 264 24780
spec 24763 279 24781
spec 24748 256 24782
spec 110 264 2244
mp 24736 24783 24784
mp 263 24785 2244
mp 24699 24731 24786
mp 24679 24693 24787
+ 1319 0
= 24789 24453
imp 24790 92
all 24791
imp 24792 92
= 24671 1319
imp 24794 92
all 24795
imp 24796 92
= 24685 24634
imp 24798 92
all 24799
imp 24800 92
+ 24634 0
= 24802 8
imp 24803 92
all 24804
imp 24805 92
imp 24806 24689
imp 24801 24807
+ 24651 2352
+ 24809 0
= 24810 20
imp 24811 92
all 24812
imp 24813 92
= 24810 8
imp 24815 92
all 24816
imp 24817 92
imp 126 24818
imp 24814 24819
all 24820
spec 143 24235 2244
spec 24821 267 24822
spec 24808 268 24823
* 259 186
+ 24825 0
= 24826 1319
imp 24827 92
all 24828
imp 24829 92
= 24671 24825
imp 24831 92
all 24832
imp 24833 92
* 2131 279
= 24685 24835
imp 24836 92
all 24837
imp 24838 92
+ 24835 0
= 24840 8
imp 24841 92
all 24842
imp 24843 92
imp 24844 24689
imp 24839 24845
spec 24821 24231 24822
spec 24846 267 24847
= 24235 24231
= 24670 0
imp 24850 24689
spec 128 24235 2244
spec 24851 24231 24852
= 0 24825
mulS 256 8
law 24855
refl 24231
law 24857
subst 24854 24231 24235 24856 24858
mp 24849 24853 24859
mp 24834 24848 24860
= 2085 259
imp 24862 92
all 24863
imp 24864 92
= 2646 2131
imp 24866 92
all 24867
imp 24868 92
= 24840 2132
imp 24870 92
all 24871
imp 24872 92
imp 11100 24873
imp 24869 24874
= 2683 2352
imp 24876 92
all 24877
imp 24878 92
* 2352 20
+ 24880 0
= 24881 2353
imp 24882 92
all 24883
imp 24884 92
imp 126 24885
imp 24879 24886
all 24887
= 2760 130
imp 24889 92
all 24890
imp 24891 92
+ 7479 0
= 24893 166
imp 24894 92
all 24895
imp 24896 92
imp 126 24897
imp 24892 24898
all 24899
all 24900
spec 175 256 2244
spec 24901 256 24902
spec 24888 9 24903
spec 24875 0 24904
spec 110 256 2244
mp 24865 24905 24906
mp 204 24907 2244
mp 24830 24861 24908
mp 24797 24824 24909
= 268 268
spec 24791 20 2244
mp 24911 24912 24557
intro 24913
mp 24793 24910 24914
mp 24675 24788 24915
mp 24629 24669 24916
= 268 265
= 24453 0
imp 24919 24644
spec 128 268 2244
spec 24920 265 24921
= 0 24440
refl 265
law 24924
subst 24923 265 258 2244 24925
subst 24919 258 265 24926 2244
mp 24918 24922 24927
mp 24625 24917 24928
mp 24619 24620 24929
intro 24930
mp 204 24931 17884
intro 24932
dne 24933
intro 24934
intro 24935
intro 24936
gen 24937
gen 24938
gen 24939
gen 24940
gen 24941
gen 24942
mp 278 24613 24943
intro 24944
imp 922 92
spec 227 8 14161
mp 222 24947 23531
spec 20305 0 20306
subst 922 0 8 2244 3593
mp 122 24949 24950
mp 126 2244 24951
intro 24952
mp 24946 24948 24953
intro 24954
gen 24955
gen 24956
mp 255 24945 24957
intro 24958
imp 135 92
= 239 238
= 238 20872
imp 24962 21218
imp 14855 24963
= 20872 239
imp 24965 716
imp 11836 24966
all 24967
spec 244 8 2244
spec 24968 20 24969
spec 24964 0 24970
imp 16498 1487
spec 224 20 2244
spec 24972 8 24973
mp 24960 24974 2244
mp 794 24971 24975
* 130 9
= 0 24977
refl 238
law 24979
subst 24978 238 239 2244 24980
mp 24961 24976 24981
subst 472 8 20 24982 3729
mp 40 2244 24983
intro 24984
= 20872 238
imp 24986 7427
imp 150 24987
* 145 211
= 24989 239
imp 24990 18869
imp 10855 24991
all 24992
spec 244 20 2244
spec 24993 8 24994
spec 24988 0 24995
mp 135 24996 2244
mp 240 24997 2244
mp 40 2244 24998
intro 24999
mp 24960 24985 25000
intro 25001
dne 25002
intro 25003
gen 25004
gen 25005
gen 25006
mp 248 24959 25007
intro 25008
= 16105 1
= 145 146
= 0 6654
refl 6652
law 25013
subst 25012 6652 130 6658 25014
subst 25011 1 0 17351 25015
subst 2347 131 20 2244 25016
intro 25017
= 24237 1
= 13006 1
imp 25020 209
spec 236 67 2244
spec 25021 0 25022
+ 12988 8
= 25024 0
= 0 16507
mulS 0 8
law 25027
refl 16105
law 25029
subst 25026 16105 24237 25028 25030
subst 25025 16105 1 2244 25031
mp 25019 25023 25032
mp 209 25018 25033
intro 25034
+ 24977 16105
+ 24977 1
= 25036 25037
+ 0 16507
= 25039 2
= 16507 1
imp 25040 25041
+ 0 16512
= 25043 16
= 16512 8
imp 25044 25045
all 25046
spec 49 16105 2244
spec 25047 1 25048
spec 25042 24977 25049
* 145 186
+ 25051 16507
= 25052 0
* 131 9
* 5688 186
= 25055 0
* 20 9
* 130 186
= 25058 0
+ 25051 1
= 0 25060
add0 24977
law 25062
refl 25037
law 25064
subst 25061 25037 24977 25063 25065
= 0 25051
refl 24977
law 25068
subst 25067 24977 25057 2244 25069
subst 25059 24977 25037 25066 25070
= 25055 17772
refl 25054
law 25073
subst 25072 131 20 2244 25074
subst 25056 25057 25037 25071 25075
+ 12965 130
+ 67 25077
+ 0 25078
= 0 25055
* 5684 4480
* 19542 9014
= 25082 0
+ 0 67
+ 25084 25077
+ 15129 0
+ 8 13006
= 25086 25087
spec 25 67 5668
spec 25088 25077 25089
* 0 4480
* 130 4480
+ 25091 25092
* 8 9014
* 145 9014
+ 25094 25095
= 25096 0
+ 25084 25092
+ 15129 25095
= 25099 25086
= 25095 0
+ 130 12965
spec 5692 12965 5693
+ 13170 166
+ 20441 164
= 25105 0
+ 130 166
+ 145 164
= 25108 146
refl 25107
law 25110
subst 25109 166 12965 13692 25111
= 25105 15438
spec 56 130 2244
refl 25104
law 25115
subst 25113 13170 130 25114 25116
subst 25106 25107 25102 25112 25117
* 145 374
+ 20441 601
= 25119 25120
spec 15207 54 15208
spec 25121 8 25122
subst 25101 25104 25102 25118 25123
subst 25101 25102 25077 25103 25124
refl 25098
law 25126
subst 25100 25092 25077 25125 25127
+ 0 25095
= 25096 25129
= 25094 0
+ 55 67
+ 12353 12988
+ 0 12988
= 25133 25134
refl 25132
law 25136
subst 25135 55 0 12415 25137
spec 12422 8 12423
subst 25131 25132 25084 25138 25139
refl 25093
law 25141
subst 25130 25091 25084 25140 25142
subst 25097 25098 25085 25128 25143
* 19542 0
+ 62 601
= 25145 25146
spec 82 130 12433
spec 25147 4480 25148
subst 25083 25093 25085 25144 25149
subst 25083 25085 25079 25090 25150
* 5684 9
* 19542 186
= 25153 25145
refl 25152
law 25155
subst 25154 9 4480 14899 25156
subst 25072 131 5684 5694 25074
subst 25056 25152 25081 25157 25158
subst 25056 25081 25079 25151 25159
subst 25080 25054 25079 25160 25074
+ 25077 25084
+ 851 145
+ 25163 15129
= 25164 0
+ 67 130
+ 0 25166
+ 12965 25167
+ 12988 145
+ 8 25169
+ 851 25170
= 25171 0
+ 12965 25166
+ 0 25173
+ 851 25169
+ 8 25175
= 25176 11
+ 851 13006
+ 12988 14316
= 25178 25179
spec 15330 67 15331
spec 25180 130 25181
refl 25174
law 25183
subst 25177 25173 25078 25182 25184
spec 15330 0 15331
spec 14318 25166 25186
subst 25172 25174 25079 25185 25187
+ 130 25084
+ 12965 25189
+ 145 15129
+ 851 25191
= 25192 14316
= 25191 0
+ 130 67
+ 0 25195
+ 145 12988
+ 8 25197
= 25198 11
spec 5692 67 5693
refl 25196
law 25201
subst 25199 25195 25166 25200 25202
spec 5352 67 5359
subst 25194 25196 25167 25203 25204
refl 25190
law 25206
subst 25193 25189 25167 25205 25207
+ 25163 0
+ 851 146
= 25209 25210
+ 13097 8
+ 25212 0
= 25213 15326
all 25214
spec 26 12965 2244
spec 25215 130 25216
spec 25211 25084 25217
subst 25165 25190 25168 25208 25218
subst 25165 25168 25079 25188 25219
+ 25077 16105
+ 25163 16507
= 25222 25209
= 16507 0
= 16507 62
subst 25225 9 4480 14899 25030
subst 25224 25091 25084 25140 25226
refl 25221
law 25228
subst 25223 16105 25084 25227 25229
= 25052 25039
= 25051 0
= 25051 601
subst 25233 9 4480 14899 25069
subst 25232 25092 25077 25125 25234
refl 25036
law 25236
subst 25231 24977 25077 25235 25237
subst 25053 25221 25162 25230 25238
subst 25053 25162 25079 25220 25239
subst 25053 25079 25054 25161 25240
subst 25053 25054 25037 25076 25241
mp 25038 25050 25242
mp 25010 25035 25243
mp 7427 2244 25244
intro 25245
gen 25246
mp 134 2244 25247
intro 25248
dne 25249
intro 25250
intro 25251
gen 25252
gen 25253
gen 25254
mp 245 25009 25255
intro 25256
+ 8 211
= 25258 1
= 211 1
imp 25259 25260
imp 235 25261
all 25262
= 2 1
imp 25264 18714
ind 235
mp 25265 25266 18765
= 12 1
nz 11
law 25269
s 21
= 25271 0
+ 20 9
= 0 25273
addS 8 0
law 25275
refl 25258
law 25277
subst 25274 25258 12 25276 25278
subst 25272 25258 1 2244 25279
mp 25268 25270 25280
intro 25281
dne 25282
intro 25283
intro 25284
gen 25285
mp 25263 25267 25286
gen 25287
mp 237 25257 25288
intro 25289
spec 11109 0 11110
spec 13929 8 25291
spec 11429 0 11430
mp 126 25293 2244
mp 205 25294 2244
mp 204 25292 25295
mp 222 25296 2244
mp 11095 11096 25297
intro 25298
dne 25299
intro 25300
intro 25301
gen 25302
gen 25303
mp 233 25290 25304
intro 25305
mp 210 23943 2244
= 257 130
imp 25308 92
all 25309
imp 25310 92
spec 25309 0 2244
+ 256 8
= 25313 0
= 0 151
refl 153
law 25316
subst 25315 153 20 2244 25317
subst 447 20 153 25318 8051
= 25313 146
+ 54 5684
+ 130 211
+ 145 9
= 0 25323
= 25323 0
+ 145 4480
= 25326 0
+ 54 5688
= 25328 374
refl 6342
law 25330
subst 25329 131 5684 5694 25331
spec 5459 0 5460
subst 25327 6342 25321 25332 25333
= 25323 146
refl 25322
law 25336
subst 25335 211 374 9005 25337
subst 25325 6341 25321 25334 25338
subst 25324 25322 25321 25339 25337
+ 6516 0
+ 6591 8
= 25342 0
spec 6605 0 6606
subst 25343 6342 25321 25332 25344
= 25313 16
refl 696
law 25347
subst 25346 279 6516 6668 25348
subst 25314 25341 25321 25345 25349
subst 25314 25321 25322 25340 25350
subst 25320 211 8 15659 25351
subst 25314 153 20 25319 25352
mp 13924 25312 25353
intro 25354
mp 25311 2244 25355
intro 25356
gen 25357
mp 214 25307 25358
intro 25359
dne 25360
mp 13927 2244 25361
intro 25362
= 130 131
subst 25364 1 0 17351 19859
subst 3414 28 8 2244 25365
mp 40 2244 25366
intro 25367
dne 25368
mp 13927 2244 25369
intro 25370
mp 210 25363 25371
intro 25372
dne 25373
mp 13927 2244 25374
intro 25375
gen 25376
mp 125 2244 25377
intro 25378
dne 25379
intro 25380
intro 25381
gen 25382
gen 25383
mp 229 25306 25384
intro 25385
imp 204 92
= 11 186
imp 25388 92
all 25389
imp 25390 92
imp 25387 25391
all 25392
imp 224 25393
all 25394
imp 115 92
imp 25396 405
all 25397
ind 224
mp 115 2244 13935
intro 25400
dne 25401
intro 25402
gen 25403
mp 25398 25399 25404
spec 193 0 2244
spec 192 20 25406
spec 24972 0 2244
imp 1636 10000
spec 193 20 2244
spec 25409 0 25410
mp 139 25411 2244
subst 7387 211 8 15659 25412
mp 13927 2244 25413
intro 25414
mp 1457 25408 25415
mp 1453 25407 25416
subst 16494 211 8 15659 25417
mp 21111 2244 25418
intro 25419
gen 25420
mp 214 25307 25421
intro 25422
dne 25423
mp 25391 2244 25424
intro 25425
spec 115 9 2244
subst 16423 1 0 17351 25427
mp 25391 2244 25428
intro 25429
mp 210 25426 25430
intro 25431
dne 25432
intro 25433
gen 25434
intro 25435
gen 25436
mp 25395 25405 25437
mp 225 25386 25438
intro 25439
imp 25260 92
= 9 211
imp 25442 92
all 25443
imp 25444 92
imp 25441 25445
imp 216 25446
all 25447
imp 18714 92
= 1 211
imp 25450 92
all 25451
imp 25452 92
imp 25449 25453
ind 216
mp 18714 2244 18764
intro 25456
dne 25457
intro 25458
mp 25454 25455 25459
= 211 211
spec 25443 0 2244
refl 211
law 25463
mp 25461 25462 25464
intro 25465
intro 25466
intro 25467
gen 25468
mp 25448 25460 25469
mp 217 25440 25470
intro 25471
mp 204 25292 2244
spec 128 0 2244
spec 127 8 25474
mp 922 25475 19448
mp 222 25473 25476
mp 11095 11096 25477
intro 25478
intro 25479
gen 25480
gen 25481
mp 208 25472 25482
intro 25483
nz 0
law 25485
= 25258 8953
= 6956 2
= 9 1
imp 25488 25489
+ 0 186
= 25491 16
= 186 8
imp 25492 25493
all 25494
spec 49 211 2244
spec 25495 1 25496
spec 25490 8 25497
= 25273 0
subst 14868 8 8953 19948 2244
+ 20 4480
= 25501 0
spec 17724 0 17725
subst 25502 4482 14865 14875 25503
= 25273 28
subst 25505 211 374 9005 25278
subst 25499 5604 14865 25504 25506
subst 25499 14865 10 14904 25507
subst 25499 10 8953 25500 25508
mp 25487 25498 25509
mp 25260 25486 25510
mp 92 2244 25511
intro 25512
gen 25513
mp 197 2244 25514
intro 25515
dne 25516
intro 25517
gen 25518
mp 200 25484 25519
intro 25520
spec 21860 0 2244
+ 279 8
= 25523 211
subst 472 8 28 19834 3729
= 25523 0
= 0 8964
subst 25527 8962 8966 9055 9052
+ 6516 8
= 25529 0
= 25341 6342
spec 4484 20 4485
spec 25531 0 25532
subst 25530 8973 8966 8981 25533
= 25523 16
refl 187
law 25536
subst 25535 186 9014 15286 25537
subst 25526 14876 8966 25534 25538
subst 25526 8966 8962 25528 25539
subst 25524 28 8 25525 25540
mp 188 25522 25541
intro 25542
mp 21862 2244 25543
intro 25544
gen 25545
mp 125 2244 25546
intro 25547
dne 25548
intro 25549
gen 25550
gen 25551
mp 194 25521 25552
intro 25553
spec 148 0 2244
+ 131 8
= 25556 21
= 6390 131
= 5688 130
imp 25558 25559
= 10561 11
= 10560 8
imp 25561 25562
all 25563
spec 43 131 2244
spec 25564 20 25565
spec 25560 8 25566
+ 5688 20
= 25568 0
+ 0 1023
+ 151 8
= 0 25571
= 25571 0
+ 975 8
= 25574 0
+ 8 5684
spec 35 130 12616
+ 20 5688
= 25578 28
refl 9026
law 25580
subst 25579 131 5684 5694 25581
+ 20 146
= 19641 25583
spec 12260 130 12261
spec 25584 0 25585
subst 25575 9026 25576 25582 25586
subst 25575 25576 25570 25577 25587
= 25571 16
refl 177
law 25590
subst 25589 153 1023 23153 25591
subst 25573 9025 25570 25588 25592
subst 25572 177 25570 25593 25591
+ 5684 8
+ 19542 20
= 25596 0
+ 0 153
+ 8 151
= 25599 11
refl 25598
law 25601
subst 25600 153 1023 23153 25602
+ 19542 0
= 25604 5351
spec 25 130 5668
spec 25605 8 25606
subst 25597 25598 25570 25603 25607
= 25568 45
refl 25556
law 25610
subst 25609 131 5684 5694 25611
subst 25569 25595 25570 25608 25612
subst 25569 25570 177 25594 25613
subst 25569 177 21 2244 25614
mp 25557 25567 25615
mp 132 25555 25616
intro 25617
mp 150 2244 25618
intro 25619
gen 25620
mp 180 2244 25621
intro 25622
dne 25623
intro 25624
gen 25625
gen 25626
gen 25627
mp 185 25554 25628
intro 25629
+ 20876 0
= 25631 164
imp 25632 92
all 25633
imp 25634 92
* 832 145
+ 25636 0
= 25637 20876
imp 25638 92
all 25639
imp 25640 92
+ 12965 601
+ 20876 25642
= 25643 164
spec 25639 25642 2244
+ 851 67
+ 25636 25646
= 25647 8747
= 0 12147
refl 1563
law 25650
subst 25649 1563 145 2244 25651
subst 6186 145 1563 25652 11698
* 12147 8
+ 851 25654
+ 25636 25655
* 12147 0
= 25656 25657
= 0 5688
refl 131
law 25660
subst 25659 131 20 2244 25661
subst 447 20 131 25662 8051
= 25656 0
+ 12965 13097
+ 12184 25665
+ 67 25666
* 1563 131
* 12147 5688
= 0 25669
= 25669 0
* 19549 5684
+ 20 832
* 25673 19542
= 25674 0
+ 67 12965
+ 12184 13097
+ 25676 25677
+ 12988 851
+ 12203 20593
+ 25679 25680
= 25681 0
+ 12965 25677
+ 67 25683
+ 851 25680
+ 12988 25685
= 25686 13006
+ 851 12230
+ 12203 14316
= 25688 25689
spec 15330 12184 15331
spec 25690 13097 25691
refl 25684
law 25693
subst 25687 25683 25666 25692 25694
+ 25679 0
= 25696 25179
spec 13117 12965 13118
spec 25697 25677 25698
subst 25682 25684 25667 25695 25699
* 8 5684
* 258 5684
+ 25701 25702
* 20 19542
* 832 19542
+ 25704 25705
= 25706 0
+ 25676 25702
+ 25679 25705
= 25709 25696
= 25705 0
+ 568 20876
+ 1106 25636
= 25713 0
+ 12184 20876
+ 12203 25636
= 25716 12230
spec 12821 130 12822
refl 25715
law 25719
subst 25717 20876 13097 25718 25720
+ 0 25636
= 25713 25722
refl 25712
law 25724
subst 25723 568 12184 12823 25725
subst 25714 25715 25677 25721 25726
* 832 11
+ 1106 1108
= 25728 25729
spec 23581 0 23582
spec 25730 130 25731
subst 25711 25712 25677 25727 25732
refl 25708
law 25734
subst 25710 25702 25677 25733 25735
+ 0 25705
= 25706 25737
= 25704 0
+ 62 12965
+ 72 851
= 25741 15151
refl 25740
law 25743
subst 25742 62 67 14372 25744
spec 12370 0 12371
spec 75 130 25746
subst 25739 25740 25676 25745 25747
refl 25703
law 25749
subst 25738 25701 25676 25748 25750
subst 25707 25708 25678 25736 25751
* 25673 0
+ 73 1108
= 25753 25754
* 153 0
+ 453 62
= 25756 25757
all 25758
spec 83 8 2244
spec 25759 258 25760
spec 25755 5684 25761
subst 25675 25703 25678 25752 25762
subst 25675 25678 25667 25700 25763
* 19549 131
* 25673 5688
= 25766 25753
refl 25765
law 25768
subst 25767 131 5684 5694 25769
* 0 5688
= 25669 25771
spec 12464 8 12465
refl 25668
law 25774
subst 25772 1563 19549 25773 25775
subst 25671 25765 25672 25770 25776
subst 25671 25672 25667 25764 25777
subst 25670 25668 25667 25778 25775
+ 12184 12965
+ 67 25780
+ 13097 25781
+ 12203 851
+ 12988 25783
+ 20593 25784
= 25785 0
+ 13097 25780
+ 67 25787
+ 20593 25783
+ 12988 25789
= 25790 13006
= 25789 0
+ 13097 12965
+ 12184 25793
+ 20593 851
+ 12203 25795
= 25796 12230
+ 20593 0
+ 0 20593
= 25798 25799
spec 18 13097 2244
spec 25800 12965 25801
refl 25794
law 25803
subst 25797 25793 25665 25802 25804
+ 20593 12230
+ 12203 25798
= 25806 25807
+ 20694 11
+ 20694 0
+ 8 25810
= 25809 25811
all 25812
spec 37 13097 2244
spec 25813 12184 25814
spec 25808 12965 25815
subst 25792 25794 25666 25805 25816
refl 25788
law 25818
subst 25791 25787 25666 25817 25819
+ 20593 13006
+ 12988 25798
= 25821 25822
spec 25813 67 25814
spec 25823 25780 25824
subst 25786 25788 25667 25820 25825
* 1563 0
+ 12965 25827
+ 13097 25828
+ 20593 25655
= 25830 25798
= 25655 0
+ 67 12184
+ 12965 25833
+ 12988 12203
+ 851 25835
= 25836 0
+ 12965 12184
+ 67 25838
+ 851 12203
+ 12988 25840
= 25841 13006
spec 15152 12184 15153
refl 25839
law 25844
subst 25842 25838 25780 25843 25845
spec 25180 12184 25181
subst 25837 25839 25781 25846 25847
= 25655 14316
= 25654 0
* 19549 0
* 25673 8
= 25852 0
+ 62 568
+ 72 1106
= 25855 0
+ 67 568
+ 12988 1106
= 25858 13006
refl 25857
law 25860
subst 25859 568 12184 12823 25861
= 25855 12827
refl 25854
law 25864
subst 25863 62 67 14372 25865
subst 25856 25857 25833 25862 25866
spec 25755 0 25761
subst 25853 25854 25833 25867 25868
= 25654 67
refl 25827
law 25871
subst 25870 1563 19549 25773 25872
subst 25850 25851 25833 25869 25873
refl 25828
law 25875
subst 25849 25827 25833 25874 25876
subst 25832 25834 25781 25848 25877
refl 25829
law 25879
subst 25831 25828 25781 25878 25880
+ 0 25655
= 25656 25882
+ 20876 25828
refl 25884
law 25885
subst 25883 20876 13097 25718 25886
subst 25664 25829 25782 25881 25887
subst 25664 25782 25667 25826 25888
subst 25664 25667 25668 25779 25889
subst 25658 131 20 25663 25890
subst 25648 1563 145 25653 25891
mp 25644 25645 25892
intro 25893
mp 25641 2244 25894
intro 25895
gen 25896
mp 134 2244 25897
intro 25898
dne 25899
mp 25635 2244 25900
intro 25901
gen 25902
mp 149 2244 25903
intro 25904
dne 25905
intro 25906
intro 25907
gen 25908
gen 25909
gen 25910
gen 25911
mp 176 25630 25912
intro 25913
+ 1853 0
= 25915 151
imp 25916 92
all 25917
imp 25918 92
+ 9078 0
= 25920 1853
imp 25921 92
all 25922
imp 25923 92
+ 1853 11
= 25925 151
spec 25922 11 2244
+ 9078 21
= 25928 5684
= 25928 19759
= 25928 0
+ 8 20009
+ 0 25932
+ 1563 131
+ 12147 5688
= 0 25935
= 25935 0
+ 19549 5684
+ 25673 19542
= 25939 0
+ 0 20009
+ 8 25941
spec 35 20009 12616
+ 258 5684
+ 8 25944
+ 832 19542
+ 20 25946
= 25947 28
= 25946 0
+ 0 1853
+ 8 9078
= 25951 11
spec 12464 130 12465
refl 25950
law 25954
subst 25952 1853 20009 25953 25955
+ 1594 11
+ 8 7455
= 25957 25958
all 25959
spec 37 258 2244
spec 25960 0 25961
spec 22828 130 25962
subst 25949 25950 25941 25956 25963
refl 25945
law 25965
subst 25948 25944 25941 25964 25966
+ 25673 0
+ 20 8072
= 25968 25969
spec 12260 258 12261
spec 25970 5684 25971
subst 25940 25945 25942 25967 25972
subst 25940 25942 25933 25943 25973
+ 19549 131
+ 25673 5688
= 25976 25968
refl 25975
law 25978
subst 25977 131 5684 5694 25979
+ 0 5688
= 25935 25981
refl 25934
law 25983
subst 25982 1563 19549 25773 25984
subst 25937 25975 25938 25980 25985
subst 25937 25938 25933 25974 25986
subst 25936 25934 25933 25987 25984
+ 20009 16
+ 20019 12311
= 25990 0
+ 0 19549
+ 130 25992
+ 8 25673
+ 145 25994
= 25995 0
+ 130 19549
+ 0 25997
+ 145 25673
+ 8 25999
= 26000 11
+ 145 28
= 26002 25583
spec 5357 8 5358
spec 26003 258 26004
refl 25998
law 26006
subst 26001 25997 25932 26005 26007
spec 5352 19549 5359
subst 25996 25998 25933 26008 26009
+ 258 16
+ 130 26011
+ 832 12311
+ 145 26013
= 26014 146
= 26013 0
+ 0 1563
+ 8 12147
= 26018 11
refl 26017
law 26020
subst 26019 1563 19549 25773 26021
spec 22828 8 25962
subst 26016 26017 25992 26022 26023
refl 26012
law 26025
subst 26015 26011 25992 26024 26026
+ 20019 0
+ 145 8072
= 26028 26029
spec 5403 258 5404
spec 26030 16 26031
subst 25991 26012 25993 26027 26032
subst 25991 25993 25933 26010 26033
+ 20009 11
+ 20019 21
= 26036 26028
refl 26035
law 26038
subst 26037 11 16 12559 26039
+ 0 21
= 25928 26041
refl 25925
law 26043
subst 26042 1853 20009 25953 26044
subst 25931 26035 25989 26040 26045
subst 25931 25989 25933 26034 26046
subst 25931 25933 25934 25988 26047
subst 25930 131 20 25663 26048
subst 25929 1563 145 25653 26049
mp 25926 25927 26050
intro 26051
mp 25924 2244 26052
intro 26053
gen 26054
mp 134 2244 26055
intro 26056
dne 26057
mp 25919 2244 26058
intro 26059
gen 26060
mp 149 2244 26061
intro 26062
dne 26063
intro 26064
intro 26065
gen 26066
gen 26067
gen 26068
gen 26069
mp 163 25914 26070
intro 26071
= 5350 20
spec 20328 11 2244
+ 258 21
= 26075 0
= 26075 16
= 0 10560
subst 26078 5688 130 2244 10682
refl 130
law 26080
subst 4942 130 5688 26079 26081
+ 0 19542
+ 10560 8
= 0 26084
= 26084 0
+ 10862 8
= 26087 0
+ 8 5691
spec 35 145 12616
+ 20 1563
= 26091 28
spec 12526 0 12527
refl 5351
law 26094
subst 26092 146 5691 26093 26095
+ 20 5354
= 19653 26097
spec 12260 145 12261
spec 26098 0 26099
subst 26088 5351 26089 26096 26100
subst 26088 26089 26083 26090 26101
= 26084 16
spec 12526 8 12527
refl 6390
law 26105
subst 26103 5688 19542 26104 26106
subst 26086 25604 26083 26102 26107
subst 26085 6390 26083 26108 26106
+ 145 16
+ 258 12311
= 26111 0
+ 8 10560
= 26113 11
refl 25981
law 26115
subst 26114 5688 19542 26104 26116
spec 22829 0 22830
spec 5356 8 26118
subst 26112 25981 26083 26117 26119
= 26075 5354
refl 5350
law 26122
subst 26121 11 16 12559 26123
subst 26076 26110 26083 26120 26124
subst 26076 26083 6390 26109 26125
subst 26077 5688 130 26082 26126
subst 26076 131 20 25663 26127
mp 26073 26074 26128
intro 26129
mp 20330 2244 26130
intro 26131
gen 26132
mp 134 2244 26133
intro 26134
dne 26135
mp 11836 2244 26136
intro 26137
gen 26138
mp 134 2244 26139
intro 26140
dne 26141
intro 26142
intro 26143
gen 26144
gen 26145
gen 26146
mp 144 26072 26147
intro 26148
= 8953 0
spec 124 1 2244
= 8954 0
subst 26152 8 0 2244 14889
mp 26150 26151 26153
intro 26154
intro 26155
gen 26156
gen 26157
mp 129 26149 26158
intro 26159
= 6263 211
spec 118 54 2244
= 0 9
subst 26163 211 374 9005 25464
subst 8990 374 211 26164 8987
mp 26161 26162 26165
intro 26166
gen 26167
mp 121 26160 26168
intro 26169
spec 113 0 2244
mp 6 26171 21683
intro 26172
gen 26173
mp 116 26170 26174
intro 26175
spec 108 1 2244
mp 3 26177 8995
intro 26178
gen 26179
mp 111 26176 26180
intro 26181
= 3567 1
spec 103 1 2244
mul0 0
law 26185
mp 26183 26184 26186
intro 26187
gen 26188
mp 106 26182 26189
intro 26190
spec 98 0 2244
mp 59 26192 12897
intro 26193
gen 26194
mp 101 26191 26195
intro 26196
spec 93 54 2244
mp 56 26198 12415
intro 26199
gen 26200
mp 96 26197 26201
intro 26202
* 72 211
* 20 239
= 26204 26205
imp 87 26206
all 26207
* 62 1
* 8 3567
= 26209 26210
ind 87
* 72 1
= 26213 0
= 18772 73
= 0 18768
refl 3567
law 26217
subst 26216 3567 1 26186 26218
refl 18768
law 26220
subst 26215 1 3567 26219 26221
= 0 18772
subst 26223 18768 1 18777 26221
subst 3415 18768 26210 26222 26224
mul0 62
law 26226
subst 26214 1 26210 26225 26227
mp 26211 26212 26228
* 668 9
= 26230 0
+ 85 72
* 668 8
+ 26233 668
= 26234 0
+ 86 72
+ 15582 668
= 26237 0
+ 62 8
* 20 26239
+ 72 20
* 130 26241
= 26242 453
= 0 25057
mulS 8 0
law 26245
refl 239
law 26247
subst 26244 239 26239 26246 26248
refl 26240
law 26250
subst 26243 26239 239 26249 26251
= 0 26242
* 130 432
+ 15582 453
= 26254 26255
spec 13183 62 13184
spec 26256 8 26257
subst 26253 26240 26236 26258 26251
subst 26238 26240 26205 26252 26259
= 26234 14671
refl 26232
law 26262
subst 26261 85 86 2244 26263
subst 26235 26236 26205 26260 26264
mulS 72 0
law 26266
subst 26231 26232 26205 26265 26267
intro 26268
gen 26269
mp 26208 26229 26270
gen 26271
gen 26272
mp 90 26203 26273
intro 26274
* 996 8
= 26276 0
* 0 21
* 8 996
= 26279 0
+ 14284 67
+ 12965 12988
= 26282 0
+ 73 67
+ 166 12988
= 26285 20214
spec 69 0 2244
spec 68 8 26287
refl 26284
law 26289
subst 26286 67 62 26288 26290
= 26282 25134
spec 68 20 26287
refl 26281
law 26294
subst 26292 14284 73 26293 26295
subst 26283 26284 80 26291 26296
* 8 131
+ 12965 62
= 26298 26299
spec 76 20 12407
spec 26300 8 26301
subst 26280 26281 80 26297 26302
* 996 0
* 0 996
= 26304 26305
spec 69 21 2244
spec 26306 0 26307
subst 26277 26278 80 26303 26308
gen 26309
gen 26310
gen 26311
mp 84 26275 26312
intro 26313
* 20 25258
+ 72 238
= 26315 26316
imp 75 26317
all 26318
* 8 2
+ 62 18768
= 26320 26321
ind 75
* 20 8953
= 26324 0
= 72 0
+ 62 1
+ 72 1
= 26328 432
refl 26327
law 26330
subst 26329 1 18768 26224 26331
= 0 26328
add0 62
law 26334
subst 26333 26327 62 26335 26331
subst 26326 26327 26321 26332 26336
= 26324 73
refl 26320
law 26339
subst 26338 2 0 8995 26340
subst 26325 62 26321 26337 26341
mp 26322 26323 26342
* 130 25273
= 26344 0
* 20 12
* 130 25271
= 26347 0
+ 71 20
* 130 21
+ 26350 130
= 26351 0
+ 74 20
+ 668 166
+ 26354 130
= 26355 0
+ 73 20
+ 72 26357
+ 166 130
+ 668 26359
= 26360 669
mulS 20 0
law 26362
subst 24978 238 26357 26363 24980
refl 26358
law 26365
subst 26361 26357 238 26364 26366
+ 26354 0
+ 668 20214
= 26368 26369
+ 17278 0
+ 701 11
= 26371 26372
all 26373
spec 26 72 2244
spec 26374 73 26375
spec 26370 20 26376
subst 26356 26358 26316 26367 26377
= 26351 5684
refl 26349
law 26380
subst 26379 71 74 2244 26381
subst 26352 26353 26316 26378 26382
mulS 20 11
law 26384
subst 26348 26349 26316 26383 26385
= 26344 453
refl 26315
law 26388
subst 26387 25258 12 25276 26389
subst 26345 26346 26316 26386 26390
intro 26391
gen 26392
mp 26319 26343 26393
gen 26394
gen 26395
mp 78 26314 26396
intro 26397
= 239 23982
imp 68 26399
all 26400
= 3567 51
ind 68
= 18768 0
subst 17370 51 1 17369 17372
subst 26404 1 51 26405 26186
mp 26402 26403 26406
= 25057 0
= 26241 0
+ 67 8
* 9 20
= 0 26411
spec 65 0 2244
spec 64 8 26413
refl 23982
law 26415
subst 26412 23982 26410 26414 26416
= 26241 45
refl 26239
law 26419
subst 26418 62 67 2244 26420
subst 26409 26410 23982 26417 26421
subst 26408 26239 23982 26422 26246
intro 26423
gen 26424
mp 26401 26407 26425
gen 26426
mp 70 26398 26427
intro 26428
* 9 211
+ 239 211
= 26430 26431
imp 64 26432
all 26433
+ 3567 1
= 24117 26435
ind 64
= 24121 0
= 0 18769
add0 3567
law 26440
refl 26435
law 26442
subst 26439 26435 3567 26441 26443
subst 3415 3567 26435 26444 26219
subst 26438 1 26435 26445 24125
mp 26436 26437 26446
* 186 9
= 26448 0
+ 15116 186
= 26450 0
+ 63 9
+ 72 8
+ 26453 186
= 26454 0
+ 63 8
s 26456
+ 26453 20
s 26458
= 26459 0
+ 26239 0
s 26461
+ 26241 8
s 26463
= 26464 0
+ 26239 211
+ 26241 9
= 26467 6956
refl 26466
law 26469
subst 26468 26239 239 26249 26470
= 0 26467
addS 26239 0
law 26473
subst 26472 26466 26462 26474 26470
subst 26465 26466 26431 26471 26475
= 26459 211
+ 26453 0
+ 432 8
= 26478 26479
+ 1546 0
+ 669 8
= 26481 26482
all 26483
spec 32 62 2244
spec 26484 0 26485
spec 26480 8 26486
refl 26457
law 26488
subst 26477 26456 26461 26487 26489
subst 26460 26462 26431 26476 26490
addS 63 8
law 26492
subst 26455 26457 26431 26491 26493
= 26450 25491
subst 26495 61 63 2244 24247
subst 26451 26452 26431 26494 26496
mulS 9 0
law 26498
subst 26449 24245 26431 26497 26499
intro 26500
gen 26501
mp 26434 26447 26502
gen 26503
mp 66 26429 26504
intro 26505
* 54 211
= 26507 211
imp 59 26508
all 26509
= 7273 1
ind 59
mp 26511 26512 7337
* 54 9
= 26514 0
+ 58 54
+ 1304 54
= 26517 0
+ 58 1
s 26519
+ 1304 1
s 26521
= 26522 0
s 58
= 1305 211
refl 26524
law 26526
subst 26525 58 0 2244 26527
= 26522 211
add0 58
law 26530
refl 26520
law 26532
subst 26529 26519 58 26531 26533
subst 26523 26524 211 26528 26534
addS 58 1
law 26536
subst 26518 26520 211 26535 26537
mulS 54 0
law 26539
subst 26515 26516 211 26538 26540
intro 26541
gen 26542
mp 26510 26513 26543
mp 60 26506 26544
intro 26545
= 12353 0
+ 3567 0
+ 18768 8
= 26549 0
= 26549 16
refl 26548
law 26552
subst 26551 3567 1 26186 26553
subst 26550 5 0 21683 26554
mulS 0 1
law 26556
subst 26547 26548 0 26555 26557
gen 26558
mp 57 26546 26559
intro 26560
* 1 211
= 26562 1
imp 52 26563
all 26564
* 1 1
= 26566 1
ind 52
mul0 1
law 26569
mp 26567 26568 26570
* 1 9
= 26572 0
+ 51 1
+ 1053 1
= 26575 0
add0 51
law 26577
subst 26576 51 1 2244 26578
mulS 1 0
law 26580
subst 26573 26574 1 26579 26581
intro 26582
gen 26583
mp 26565 26571 26584
mp 53 26561 26585
intro 26586
= 131 28
imp 26588 7427
= 146 11
imp 26590 18869
all 26591
spec 43 20 2244
spec 26592 8 26593
spec 26589 0 26594
= 1023 0
spec 17 8 8986
subst 26596 16 11 26597 2244
subst 19841 45 11 26598 8978
mp 39 26595 26599
intro 26600
gen 26601
gen 26602
gen 26603
mp 50 26587 26604
intro 26605
= 8963 25258
imp 26607 40
imp 41 26608
all 26609
= 8953 2
imp 26611 122
ind 41
subst 26152 2 0 8995 2244
subst 717 8953 0 26614 19948
intro 26615
mp 26612 26613 26616
= 8962 12
inj 28 11
law 26619
subst 8969 25258 12 25276 2244
addS 20 0
law 26622
subst 8968 8963 8962 26623 9007
subst 8965 8963 12 26621 26624
mp 26618 26620 26625
mp 39 2244 26626
intro 26627
intro 26628
gen 26629
mp 26610 26617 26630
gen 26631
gen 26632
mp 44 26606 26633
intro 26634
+ 130 21
= 26636 0
+ 996 8
= 26638 0
+ 12311 0
= 1013 13033
spec 12260 20 12261
spec 26641 0 26642
= 26638 16
refl 22
law 26645
subst 26644 21 12311 19619 26646
subst 26639 26640 34 26643 26647
= 0 26638
+ 996 0
= 26650 13032
spec 6392 8 6393
spec 26651 0 26652
subst 26649 22 23 26653 26646
subst 26637 22 34 26648 26654
gen 26655
gen 26656
gen 26657
mp 38 26635 26658
intro 26659
+ 20 16
+ 153 20
= 0 26662
spec 6392 0 6393
spec 12259 8 26664
refl 29
law 26666
subst 26663 29 26661 26665 26667
= 26636 131
refl 23
law 26670
subst 26669 11 16 12559 26671
subst 26637 26661 29 26668 26672
subst 26639 23 29 26673 26653
gen 26674
gen 26675
gen 26676
mp 33 26660 26677
intro 26678
+ 21 211
+ 20 25258
= 26680 26681
imp 24 26682
all 26683
+ 11 1
+ 8 2
= 26685 26686
ind 24
+ 21 1
= 26689 0
= 21 28
= 0 8953
refl 2
law 26693
subst 26692 2 0 8995 26694
subst 26691 0 2 26695 19950
add0 11
law 26697
subst 26690 11 26686 26696 26698
mp 26687 26688 26699
+ 996 9
= 26701 0
s 22
s 26638
= 26704 0
s 23
s 26636
= 26707 0
+ 20 12
+ 130 25271
= 26710 131
refl 26709
law 26712
subst 26711 12 25258 25279 26713
= 0 26710
addS 20 11
law 26716
subst 26715 26709 26706 26717 26713
subst 26708 26709 26681 26714 26718
= 26704 211
refl 26703
law 26721
subst 26720 22 23 2244 26722
subst 26705 26706 26681 26719 26723
addS 21 0
law 26725
subst 26702 26703 26681 26724 26726
intro 26727
gen 26728
mp 26684 26700 26729
gen 26730
gen 26731
mp 27 26679 26732
intro 26733
= 25258 14860
imp 17 26735
all 26736
= 2 5
ind 17
= 0 23331
refl 5
law 26741
subst 26740 5 0 21683 26742
subst 26150 0 5 26743 8995
mp 26738 26739 26744
s 16
= 0 14863
spec 14 0 2244
spec 13 8 26748
subst 26747 14860 26746 26749 14910
= 25271 211
refl 12
law 26752
subst 26751 11 16 2244 26753
subst 25272 26746 14860 26750 26754
subst 25499 12 14860 26755 25276
intro 26756
gen 26757
mp 26737 26745 26758
gen 26759
mp 19 26734 26760
intro 26761
+ 9 211
s 25258
= 26763 26764
imp 13 26765
all 26766
+ 211 1
= 26768 8991
ind 13
+ 9 1
= 26771 0
subst 25442 0 2 26695 25464
add0 211
law 26774
subst 26772 211 8991 26773 26775
mp 26769 26770 26776
+ 186 9
= 26778 0
s 10
s 14866
= 26781 0
s 12
s 25271
= 26784 211
refl 26783
law 26786
subst 26785 12 25258 25279 26787
= 26781 211
refl 26780
law 26790
subst 26789 10 12 2244 26791
subst 26782 26783 26764 26788 26792
addS 9 0
law 26794
subst 26779 26780 26764 26793 26795
intro 26796
gen 26797
mp 26767 26777 26798
gen 26799
mp 15 26762 26800
intro 26801
+ 1 211
= 26803 211
imp 6 26804
all 26805
= 3736 1
ind 6
mp 26807 26808 3738
+ 1 9
= 26810 0
s 5
s 23331
= 26813 211
refl 26812
law 26815
subst 26814 5 0 2244 26816
addS 1 0
law 26818
subst 26811 26812 211 26817 26819
intro 26820
gen 26821
mp 26806 26809 26822
mp 7 26802 26823
intro 26824
gen 8995
mp 4 26825 26826"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n8 : Nat, (((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n8 : Nat, (((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n1)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (((Nat.succ (Nat.succ 0)) * n2) + n3)))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) ∧ (∃ n8 : Nat, ((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))))) → (n7 = (n6 + (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) ∧ (∃ n8 : Nat, ((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))))) → False) → (n7 = n6))))))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ n5) * n8) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n8 : Nat, ((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))))) → (n7 = (n6 + (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ n5) * n8) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n8 : Nat, ((Nat.succ n5) = (((Nat.succ (Nat.succ 0)) * n8) + (Nat.succ 0))))) → False) → (n7 = n6))))))))))))) → (n2 = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → False) → (n8 = n7))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → (n8 = (n7 + (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → False) → (n8 = n7))))))))))))) → (n2 = n3)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n1)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = ((Nat.succ (Nat.succ 0)) * n0))) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = ((Nat.succ (Nat.succ 0)) * n0))) → False) → (n8 = n7))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → False) → (n8 = n7))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → (n8 = (n7 + (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) ∧ (∃ n9 : Nat, ((Nat.succ n6) = (((Nat.succ (Nat.succ 0)) * n9) + (Nat.succ 0))))) → False) → (n8 = n7))))))))))))) → (n1 = (((Nat.succ (Nat.succ 0)) * n2) + n3)))))))))))) :=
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
