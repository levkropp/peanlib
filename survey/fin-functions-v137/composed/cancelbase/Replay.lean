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
  peanis_table% "v n6
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n13
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
v n3
* 8 19
s 20
= 18 21
imp 22 13
all 23
imp 24 13
v n4
* 2 21
+ 27 1
= 26 28
imp 29 13
all 30
imp 31 13
imp 32 13
imp 25 33
imp 34 13
z
s 36
s 37
+ 38 2
* 37 1
s 40
= 39 41
imp 42 13
all 43
imp 44 13
* 2 41
+ 46 37
= 7 47
imp 48 13
all 49
imp 50 13
imp 51 13
imp 45 52
imp 53 13
v n8
= 9 55
imp 56 13
all 57
imp 58 13
v n20
* 1 60
s 61
+ 62 2
s 8
* 64 19
s 65
= 63 66
imp 67 13
all 68
imp 69 13
* 2 66
+ 71 61
= 26 72
imp 73 13
all 74
imp 75 13
imp 76 13
imp 70 77
imp 78 13
imp 35 79
imp 59 80
all 81
all 82
s 26
+ 84 2
s 0
* 86 1
s 87
= 85 88
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 26
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 83 102
imp 103 13
imp 104 13
imp 54 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 37 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 37
imp 122 13
all 123
imp 124 13
= 2 36
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 37 36
* 131 131
+ 132 37
+ 36 133
* 134 134
+ 135 36
+ 19 136
* 137 137
+ 138 19
+ 37 139
* 140 140
+ 141 37
+ 2 142
* 143 143
+ 144 2
= 7 145
imp 146 13
imp 130 147
imp 148 13
imp 149 13
imp 113 150
imp 151 13
imp 152 13
all 153
imp 154 13
imp 155 13
all 156
imp 157 13
imp 35 158
imp 16 159
all 160
all 161
imp 162 13
imp 6 163
imp 164 13
imp 165 13
all 166
imp 167 13
imp 168 13
all 169
imp 170 13
v n5
s 172
+ 173 2
* 37 0
s 175
= 174 176
imp 177 13
all 178
imp 179 13
v n7
* 2 176
+ 182 172
= 181 183
imp 184 13
all 185
imp 186 13
imp 187 13
imp 180 188
imp 189 13
s 19
+ 191 2
v n11
= 192 193
imp 194 13
all 195
imp 196 13
v n9
* 191 198
s 199
= 9 200
imp 201 13
all 202
imp 203 13
v n10
* 2 200
+ 206 7
= 205 207
imp 208 13
all 209
imp 210 13
imp 211 13
imp 204 212
imp 213 13
s 191
* 215 198
s 216
= 18 217
imp 218 13
all 219
imp 220 13
* 2 217
+ 222 1
= 205 223
imp 224 13
all 225
imp 226 13
imp 227 13
imp 221 228
imp 229 13
+ 19 7
* 231 231
+ 232 19
= 172 233
= 26 5
v n18
s 236
= 9 237
imp 238 13
all 239
imp 240 13
s 198
= 39 242
imp 243 13
all 244
imp 245 13
* 1 2
s 205
= 247 248
imp 249 13
all 250
imp 251 13
= 2 37
imp 253 13
= 2 242
imp 254 255
imp 252 256
all 257
imp 258 13
imp 246 259
imp 260 13
* 242 2
= 262 236
imp 263 13
all 264
imp 265 13
= 262 7
imp 267 13
all 268
imp 269 13
imp 270 13
imp 266 271
imp 272 13
imp 273 13
imp 261 274
imp 275 13
v n21
s 277
v n12
* 278 279
v n14
= 280 281
+ 55 181
* 283 283
+ 284 55
+ 198 285
* 286 286
+ 287 198
+ 205 288
* 289 289
+ 290 205
+ 193 291
* 292 292
+ 293 193
+ 279 294
* 295 295
+ 296 279
s 297
+ 298 2
v n15
s 300
* 301 236
s 302
= 299 303
imp 304 13
all 305
imp 306 13
v n19
* 2 303
+ 309 297
= 308 310
imp 311 13
all 312
imp 313 13
imp 314 13
imp 307 315
imp 316 13
+ 7 1
* 318 318
+ 319 7
+ 19 320
* 321 321
+ 322 19
+ 26 323
* 324 324
+ 325 26
+ 172 326
* 327 327
+ 328 172
+ 0 329
* 330 330
+ 331 0
s 332
+ 333 2
* 11 236
s 335
= 334 336
imp 337 13
all 338
imp 339 13
* 2 336
+ 341 332
= 308 342
imp 343 13
all 344
imp 345 13
imp 346 13
imp 340 347
imp 348 13
* 193 26
* 205 172
+ 198 7
+ 55 19
+ 181 2
+ 0 1
+ 354 355
* 356 356
+ 357 354
+ 353 358
* 359 359
+ 360 353
+ 352 361
* 362 362
+ 363 352
+ 351 364
* 365 365
+ 366 351
+ 350 367
* 368 368
+ 369 350
= 10 370
imp 371 13
imp 349 372
imp 373 13
imp 374 13
imp 317 375
imp 376 13
imp 377 13
imp 282 378
imp 379 13
imp 380 13
all 381
imp 382 13
imp 383 13
all 384
imp 385 13
imp 386 13
all 387
imp 388 13
imp 389 13
all 390
imp 391 13
imp 392 13
all 393
imp 394 13
imp 395 13
all 396
imp 397 13
imp 398 13
all 399
imp 400 13
imp 401 13
all 402
imp 403 13
imp 404 13
all 405
imp 406 13
imp 407 13
all 408
imp 409 13
imp 410 13
all 411
imp 412 13
imp 413 13
all 414
imp 415 13
imp 416 13
all 417
imp 418 13
imp 276 419
imp 276 13
* 8 172
s 422
= 18 423
imp 424 13
all 425
imp 426 13
* 2 423
+ 428 1
= 0 429
imp 430 13
all 431
imp 432 13
imp 433 13
imp 427 434
imp 435 13
+ 7 5
* 437 437
+ 438 7
+ 19 439
* 440 440
+ 441 19
+ 26 442
* 443 443
+ 444 26
+ 172 445
* 446 446
+ 447 172
= 0 448
imp 449 13
all 450
imp 451 13
imp 452 13
all 453
imp 454 13
imp 455 13
all 456
imp 457 13
imp 458 13
all 459
imp 460 13
imp 461 13
all 462
imp 463 13
imp 464 13
all 465
imp 466 13
imp 467 13
imp 436 468
imp 469 13
imp 421 470
imp 471 13
imp 420 472
imp 473 13
imp 35 474
imp 241 475
all 476
all 477
imp 478 13
imp 235 479
imp 480 13
imp 481 13
imp 234 482
imp 483 13
imp 484 13
all 485
imp 486 13
imp 487 13
all 488
imp 489 13
imp 490 13
all 491
imp 492 13
imp 493 13
all 494
imp 495 13
imp 230 496
imp 214 497
imp 197 498
all 499
all 500
all 501
s 55
* 503 0
s 504
= 85 505
imp 506 13
all 507
imp 508 13
* 2 505
+ 510 26
= 181 511
imp 512 13
all 513
imp 514 13
imp 515 13
imp 509 516
imp 517 13
= 172 5
imp 35 467
imp 16 520
all 521
all 522
imp 523 13
imp 519 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
all 530
imp 531 13
imp 532 13
imp 518 533
imp 534 13
imp 535 13
imp 502 536
imp 537 13
imp 538 13
imp 190 539
imp 540 13
imp 541 13
imp 171 542
imp 543 13
= 39 205
imp 545 13
all 546
imp 547 13
= 39 19
imp 549 13
all 550
imp 551 13
= 247 26
imp 553 13
all 554
imp 555 13
= 2 19
imp 254 557
imp 556 558
all 559
imp 560 13
imp 552 561
imp 562 13
= 9 181
imp 564 13
all 565
imp 566 13
* 1 300
s 568
+ 569 2
= 570 66
imp 571 13
all 572
imp 573 13
+ 71 568
= 26 575
imp 576 13
all 577
imp 578 13
imp 579 13
imp 574 580
imp 581 13
imp 35 582
imp 567 583
all 584
all 585
* 173 1
s 587
= 192 588
imp 589 13
all 590
imp 591 13
* 2 588
+ 593 19
= 7 594
imp 595 13
all 596
imp 597 13
imp 598 13
imp 592 599
imp 600 13
imp 601 13
imp 586 602
imp 603 13
imp 604 13
imp 54 605
imp 606 13
imp 607 13
all 608
imp 609 13
imp 610 13
all 611
imp 612 13
* 172 1
+ 7 614
* 172 2
+ 37 616
= 615 617
imp 618 13
all 619
imp 620 13
imp 621 13
all 622
imp 623 13
imp 624 13
imp 613 625
imp 626 13
imp 627 13
all 628
imp 629 13
imp 119 13
all 631
imp 632 13
= 18 19
imp 634 13
all 635
imp 636 13
= 9 0
imp 638 13
all 639
imp 640 13
v n16
* 1 642
s 643
+ 644 2
= 645 66
imp 646 13
all 647
imp 648 13
+ 71 643
= 26 650
imp 651 13
all 652
imp 653 13
imp 654 13
imp 649 655
imp 656 13
imp 35 657
imp 641 658
all 659
all 660
* 84 1
s 662
= 192 663
imp 664 13
all 665
imp 666 13
* 2 663
+ 668 19
= 7 669
imp 670 13
all 671
imp 672 13
imp 673 13
imp 667 674
imp 675 13
imp 676 13
imp 661 677
imp 678 13
imp 679 13
imp 54 680
imp 681 13
imp 682 13
all 683
imp 684 13
imp 685 13
all 686
imp 687 13
* 0 1
+ 7 689
* 0 2
+ 37 691
= 690 692
imp 693 13
all 694
imp 695 13
imp 696 13
all 697
imp 698 13
imp 699 13
imp 688 700
imp 701 13
imp 702 13
all 703
imp 704 13
imp 705 13
imp 637 706
imp 633 707
all 708
= 39 1
imp 710 13
all 711
imp 712 13
= 247 7
imp 714 13
all 715
imp 716 13
= 2 1
imp 254 718
imp 717 719
all 720
imp 721 13
imp 713 722
imp 723 13
= 247 198
imp 725 13
all 726
imp 727 13
* 19 2
= 729 1
imp 730 13
all 731
imp 732 13
imp 733 13
= 114 301
imp 735 13
all 736
imp 737 13
+ 55 2
= 739 36
imp 740 13
all 741
imp 742 13
= 114 181
imp 744 13
all 745
imp 746 13
s 181
+ 748 2
s 642
= 749 750
imp 751 13
all 752
imp 753 13
= 3 36
imp 755 13
all 756
imp 757 13
v n17
= 247 759
imp 760 13
all 761
imp 762 13
= 247 55
imp 764 13
all 765
imp 766 13
imp 763 767
imp 724 768
imp 758 769
all 770
* 55 2
= 772 181
imp 773 13
all 774
imp 775 13
* 198 2
= 777 181
imp 778 13
all 779
imp 780 13
* 198 55
* 782 2
= 783 181
imp 784 13
all 785
imp 786 13
imp 781 787
s 320
+ 789 2
* 37 300
s 791
= 790 792
imp 793 13
all 794
imp 795 13
* 2 792
+ 797 320
= 642 798
imp 799 13
all 800
imp 801 13
imp 802 13
imp 796 803
imp 804 13
+ 26 19
* 806 806
+ 807 26
+ 172 808
* 809 809
+ 810 172
+ 0 811
* 812 812
+ 813 0
+ 181 814
* 815 815
+ 816 181
+ 55 817
* 818 818
+ 819 55
s 820
+ 821 2
* 242 1
s 823
= 822 824
imp 825 13
all 826
imp 827 13
* 2 824
+ 829 820
= 7 830
imp 831 13
all 832
imp 833 13
imp 834 13
imp 828 835
imp 836 13
imp 837 13
imp 805 838
imp 839 13
imp 840 13
all 841
imp 842 13
imp 843 13
all 844
imp 845 13
+ 10 2
= 847 37
imp 848 13
all 849
imp 850 13
= 7 36
imp 851 852
= 55 36
imp 854 852
* 1 236
s 856
+ 857 2
= 858 66
imp 859 13
all 860
imp 861 13
+ 71 856
= 26 863
imp 864 13
all 865
imp 866 13
imp 867 13
imp 862 868
imp 869 13
imp 35 870
imp 59 871
all 872
all 873
= 192 88
imp 875 13
all 876
imp 877 13
+ 93 19
= 7 879
imp 880 13
all 881
imp 882 13
imp 883 13
imp 878 884
imp 885 13
imp 886 13
imp 874 887
imp 888 13
imp 889 13
imp 54 890
imp 891 13
imp 892 13
all 893
imp 894 13
imp 895 13
all 896
imp 897 13
* 2 1
= 899 198
imp 900 13
imp 898 901
imp 902 13
imp 903 13
all 904
imp 905 13
= 39 10
imp 907 13
all 908
imp 909 13
imp 854 13
* 10 2
= 912 1
imp 913 13
all 914
imp 915 13
imp 916 13
imp 911 917
imp 910 918
imp 919 13
imp 906 920
imp 921 13
imp 922 13
imp 855 923
imp 924 13
imp 925 13
imp 853 926
imp 927 13
imp 928 13
all 929
imp 930 13
= 1 36
imp 851 932
= 181 36
imp 934 932
imp 567 871
all 936
all 937
imp 938 602
imp 939 13
imp 940 13
imp 54 941
imp 942 13
imp 943 13
all 944
imp 945 13
imp 946 13
all 947
imp 948 13
= 899 55
imp 950 13
imp 949 951
imp 952 13
imp 953 13
all 954
imp 955 13
imp 934 13
imp 957 917
imp 910 958
imp 959 13
imp 956 960
imp 961 13
imp 962 13
imp 935 963
imp 964 13
imp 965 13
imp 933 966
imp 967 13
imp 968 13
all 969
imp 970 13
= 1 2
imp 971 972
imp 931 973
all 974
all 975
imp 846 976
imp 788 977
imp 776 978
imp 771 979
imp 754 980
imp 747 981
imp 743 982
imp 738 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
imp 734 991
imp 728 992
imp 724 993
imp 709 994
imp 630 995
imp 118 996
imp 563 997
imp 548 998
imp 544 999
all 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009"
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
= 8 6
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
= 7 5
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
v n6
* 8 8
+ 120 5
= 119 121
s 17
+ 123 1
v n13
s 125
= 124 126
imp 127 89
all 128
imp 129 89
* 123 94
s 131
= 7 132
imp 133 89
all 134
imp 135 89
v n4
* 1 132
+ 138 5
= 137 139
imp 140 89
all 141
imp 142 89
imp 143 89
imp 136 144
imp 145 89
s 51
+ 147 1
* 51 5
s 149
= 148 150
imp 151 89
all 152
imp 153 89
* 1 150
+ 155 51
= 17 156
imp 157 89
all 158
imp 159 89
imp 160 89
imp 154 161
imp 162 89
v n8
= 124 164
imp 165 89
all 166
imp 167 89
v n20
* 5 169
s 170
+ 171 1
s 123
* 173 94
s 174
= 172 175
imp 176 89
all 177
imp 178 89
* 1 175
+ 180 170
= 137 181
imp 182 89
all 183
imp 184 89
imp 185 89
imp 179 186
imp 187 89
imp 146 188
imp 168 189
all 190
all 191
s 137
+ 193 1
s 119
* 195 5
s 196
= 194 197
imp 198 89
all 199
imp 200 89
* 1 197
+ 202 137
= 17 203
imp 204 89
all 205
imp 206 89
imp 207 89
imp 201 208
imp 209 89
imp 210 89
imp 192 211
imp 212 89
imp 213 89
imp 163 214
imp 215 89
imp 216 89
all 217
imp 218 89
imp 219 89
all 220
imp 221 89
+ 51 1
= 223 17
imp 224 89
all 225
imp 226 89
= 223 5
imp 227 228
= 25 51
imp 230 89
all 231
imp 232 89
= 1 0
imp 233 234
imp 235 89
imp 229 236
imp 237 89
+ 51 0
* 239 239
+ 240 51
+ 0 241
* 242 242
+ 243 0
+ 94 244
* 245 245
+ 246 94
+ 51 247
* 248 248
+ 249 51
+ 1 250
* 251 251
+ 252 1
= 17 253
imp 254 89
imp 238 255
imp 256 89
imp 257 89
imp 222 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 146 266
imp 130 267
all 268
all 269
imp 270 89
imp 122 271
imp 272 89
imp 273 89
all 274
imp 275 89
imp 276 89
all 277
imp 278 89
v n5
s 280
+ 281 1
* 51 119
s 283
= 282 284
imp 285 89
all 286
imp 287 89
v n7
* 1 284
+ 290 280
= 289 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 288 296
imp 297 89
s 94
+ 299 1
v n11
= 300 301
imp 302 89
all 303
imp 304 89
v n9
* 299 306
s 307
= 124 308
imp 309 89
all 310
imp 311 89
v n10
* 1 308
+ 314 17
= 313 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 312 320
imp 321 89
s 299
* 323 306
s 324
= 7 325
imp 326 89
all 327
imp 328 89
* 1 325
+ 330 5
= 313 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
+ 94 17
* 339 339
+ 340 94
= 280 341
= 137 121
v n18
s 344
= 124 345
imp 346 89
all 347
imp 348 89
s 306
= 148 350
imp 351 89
all 352
imp 353 89
s 313
= 59 355
imp 356 89
all 357
imp 358 89
= 1 51
imp 360 89
= 1 350
imp 361 362
imp 359 363
all 364
imp 365 89
imp 354 366
imp 367 89
* 350 1
= 369 344
imp 370 89
all 371
imp 372 89
= 369 17
imp 374 89
all 375
imp 376 89
imp 377 89
imp 373 378
imp 379 89
imp 380 89
imp 368 381
imp 382 89
v n21
s 384
v n12
* 385 386
v n14
= 387 388
+ 164 289
* 390 390
+ 391 164
+ 306 392
* 393 393
+ 394 306
+ 313 395
* 396 396
+ 397 313
+ 301 398
* 399 399
+ 400 301
+ 386 401
* 402 402
+ 403 386
s 404
+ 405 1
v n15
s 407
* 408 344
s 409
= 406 410
imp 411 89
all 412
imp 413 89
v n19
* 1 410
+ 416 404
= 415 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 414 422
imp 423 89
* 18 18
+ 425 17
+ 94 426
* 427 427
+ 428 94
+ 137 429
* 430 430
+ 431 137
+ 280 432
* 433 433
+ 434 280
+ 119 435
* 436 436
+ 437 119
s 438
+ 439 1
* 126 344
s 441
= 440 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 438
= 415 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
* 301 137
* 313 280
+ 306 17
+ 164 94
+ 289 1
+ 119 5
+ 460 461
* 462 462
+ 463 460
+ 459 464
* 465 465
+ 466 459
+ 458 467
* 468 468
+ 469 458
+ 457 470
* 471 471
+ 472 457
+ 456 473
* 474 474
+ 475 456
= 125 476
imp 477 89
imp 455 478
imp 479 89
imp 480 89
imp 424 481
imp 482 89
imp 483 89
imp 389 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 383 525
imp 383 89
* 123 280
s 528
= 7 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 5
= 119 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
+ 17 121
* 543 543
+ 544 17
+ 94 545
* 546 546
+ 547 94
+ 137 548
* 549 549
+ 550 137
+ 280 551
* 552 552
+ 553 280
= 119 554
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
imp 542 574
imp 575 89
imp 527 576
imp 577 89
imp 526 578
imp 579 89
imp 146 580
imp 349 581
all 582
all 583
imp 584 89
imp 343 585
imp 586 89
imp 587 89
imp 342 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 338 602
imp 322 603
imp 305 604
all 605
all 606
all 607
s 164
* 609 119
s 610
= 194 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 137
= 289 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 280 121
imp 146 573
imp 130 626
all 627
all 628
imp 629 89
imp 625 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 638 89
imp 624 639
imp 640 89
imp 641 89
imp 608 642
imp 643 89
imp 644 89
imp 298 645
imp 646 89
imp 647 89
imp 279 648
imp 649 89
= 148 313
imp 651 89
all 652
imp 653 89
= 148 94
imp 655 89
all 656
imp 657 89
= 59 137
imp 659 89
all 660
imp 661 89
= 1 94
imp 361 663
imp 662 664
all 665
imp 666 89
imp 658 667
imp 668 89
= 124 289
imp 670 89
all 671
imp 672 89
* 5 407
s 674
+ 675 1
= 676 175
imp 677 89
all 678
imp 679 89
+ 180 674
= 137 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 680 686
imp 687 89
imp 146 688
imp 673 689
all 690
all 691
* 281 5
s 693
= 300 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 94
= 17 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 707 89
imp 692 708
imp 709 89
imp 710 89
imp 163 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 716 89
all 717
imp 718 89
* 280 5
+ 17 720
* 280 1
+ 51 722
= 721 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
imp 719 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 228 89
all 737
imp 738 89
= 7 94
imp 740 89
all 741
imp 742 89
= 124 119
imp 744 89
all 745
imp 746 89
v n16
* 5 748
s 749
+ 750 1
= 751 175
imp 752 89
all 753
imp 754 89
+ 180 749
= 137 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 755 761
imp 762 89
imp 146 763
imp 747 764
all 765
all 766
* 193 5
s 768
= 300 769
imp 770 89
all 771
imp 772 89
* 1 769
+ 774 94
= 17 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 773 780
imp 781 89
imp 782 89
imp 767 783
imp 784 89
imp 785 89
imp 163 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 89
all 792
imp 793 89
* 119 5
+ 17 795
* 119 1
+ 51 797
= 796 798
imp 799 89
all 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
imp 794 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
imp 743 812
imp 739 813
all 814
= 148 5
imp 816 89
all 817
imp 818 89
= 59 17
imp 820 89
all 821
imp 822 89
= 1 5
imp 361 824
imp 823 825
all 826
imp 827 89
imp 819 828
imp 829 89
= 59 306
imp 831 89
all 832
imp 833 89
* 94 1
= 835 5
imp 836 89
all 837
imp 838 89
imp 839 89
= 223 408
imp 841 89
all 842
imp 843 89
+ 164 1
= 845 0
imp 846 89
all 847
imp 848 89
= 223 289
imp 850 89
all 851
imp 852 89
s 289
+ 854 1
s 748
= 855 856
imp 857 89
all 858
imp 859 89
= 8 0
imp 861 89
all 862
imp 863 89
v n17
= 59 865
imp 866 89
all 867
imp 868 89
= 59 164
imp 870 89
all 871
imp 872 89
imp 869 873
imp 830 874
imp 864 875
all 876
* 164 1
= 878 289
imp 879 89
all 880
imp 881 89
* 306 1
= 883 289
imp 884 89
all 885
imp 886 89
* 306 164
* 888 1
= 889 289
imp 890 89
all 891
imp 892 89
imp 887 893
s 426
+ 895 1
* 51 407
s 897
= 896 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 426
= 748 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
+ 137 94
* 912 912
+ 913 137
+ 280 914
* 915 915
+ 916 280
+ 119 917
* 918 918
+ 919 119
+ 289 920
* 921 921
+ 922 289
+ 164 923
* 924 924
+ 925 164
s 926
+ 927 1
* 350 5
s 929
= 928 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 926
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
imp 943 89
imp 911 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
+ 125 1
= 953 51
imp 954 89
all 955
imp 956 89
= 17 0
imp 957 958
= 164 0
imp 960 958
* 5 344
s 962
+ 963 1
= 964 175
imp 965 89
all 966
imp 967 89
+ 180 962
= 137 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 968 974
imp 975 89
imp 146 976
imp 168 977
all 978
all 979
= 300 197
imp 981 89
all 982
imp 983 89
+ 202 94
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 984 990
imp 991 89
imp 992 89
imp 980 993
imp 994 89
imp 995 89
imp 163 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
= 64 306
imp 1005 89
imp 1004 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
= 148 125
imp 1012 89
all 1013
imp 1014 89
imp 960 89
* 125 1
= 1017 5
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1016 1022
imp 1015 1023
imp 1024 89
imp 1011 1025
imp 1026 89
imp 1027 89
imp 961 1028
imp 1029 89
imp 1030 89
imp 959 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
= 5 0
imp 957 1037
= 289 0
imp 1039 1037
imp 673 977
all 1041
all 1042
imp 1043 708
imp 1044 89
imp 1045 89
imp 163 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
= 64 164
imp 1055 89
imp 1054 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1039 89
imp 1062 1022
imp 1015 1063
imp 1064 89
imp 1061 1065
imp 1066 89
imp 1067 89
imp 1040 1068
imp 1069 89
imp 1070 89
imp 1038 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 5 1
imp 1076 1077
imp 1036 1078
all 1079
all 1080
imp 952 1081
imp 894 1082
imp 882 1083
imp 877 1084
imp 860 1085
imp 853 1086
imp 849 1087
imp 844 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
all 1095
imp 840 1096
imp 834 1097
imp 830 1098
imp 815 1099
imp 736 1100
imp 227 1101
imp 669 1102
imp 654 1103
imp 650 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
hyp
intro 1116
= 223 0
imp 1118 89
all 1119
imp 1120 89
spec 117 0 1116
= 223 164
imp 1123 89
all 1124
imp 1125 89
= 223 306
imp 1127 89
all 1128
imp 1129 89
+ 306 1
= 1131 5
imp 1132 89
all 1133
imp 1134 89
imp 1135 739
imp 1130 1136
imp 103 739
imp 227 1138
all 1139
spec 111 51 1116
spec 1140 289 1141
spec 1137 0 1142
= 148 164
imp 1144 89
all 1145
imp 1146 89
= 223 147
imp 1148 89
all 1149
imp 1150 89
imp 819 739
imp 1151 1152
spec 1140 147 1141
spec 1153 289 1154
spec 92 51 1116
mp 1151 1155 1156
= 1 164
imp 361 1158
imp 834 1159
all 1160
imp 1161 89
imp 1147 1162
mp 1147 1116 1116
intro 1164
intro 1165
mp 1163 1116 1166
intro 1167
dne 1168
mp 1147 1157 1169
mp 1126 1143 1170
mp 849 1171 1116
mp 1121 1122 1172
intro 1173
dne 1174
intro 1175
intro 1176
intro 1177
intro 1178
intro 1179
intro 1180
intro 1181
intro 1182
gen 1183
gen 1184
gen 1185
gen 1186
gen 1187
gen 1188
gen 1189
intro 1190
intro 1191
intro 1192
intro 1193
intro 1194
intro 1195
intro 1196
intro 1197
intro 1198
gen 1199
gen 1200
gen 1201
gen 1202
gen 1203
gen 1204
gen 1205
gen 1206
gen 1207
gen 1208
mp 1115 1117 1209
intro 1210
s 1
= 1212 0
nz 1
law 1214
+ 5 1212
+ 5 0
= 1216 1217
+ 1 6
+ 1 0
= 1219 1220
= 6 0
imp 1221 1222
+ 1 123
= 1224 13
= 123 5
imp 1225 1226
all 1227
spec 46 1212 1116
spec 1228 0 1229
spec 1223 5 1230
+ 17 6
= 1232 1
+ 123 5
= 1234 1
+ 17 0
= 1 1236
add0 5
law 1238
refl 1217
law 1240
subst 1237 1217 5 1239 1241
subst 1235 5 1217 1242 1116
+ 51 13
= 1 1234
+ 51 5
+ 1246 1
+ 51 17
+ 1248 5
= 1249 1
+ 51 8
+ 51 18
= 1252 223
= 25 42
spec 15 5 1116
spec 1254 1 1255
refl 1251
law 1257
subst 1253 8 13 1256 1258
+ 1248 1
+ 51 25
= 1260 1261
= 1247 1251
all 1263
spec 23 51 1116
spec 1264 5 1265
spec 1262 1 1266
subst 1250 1251 1244 1259 1267
= 1234 13
= 123 1
+ 5 51
spec 1254 51 1255
+ 17 51
= 1 1273
= 1273 1
s 1217
s 1236
= 1277 1212
refl 1276
law 1279
subst 1278 1217 5 1239 1280
addS 5 0
law 1282
subst 1275 1276 6 1281 1283
refl 1271
law 1285
subst 1274 1271 6 1284 1286
subst 1270 1271 1246 1272 1287
refl 7
law 1289
subst 1269 6 1246 1288 1290
subst 1235 1247 1244 1268 1291
subst 1245 7 1244 1292 1290
+ 5 223
+ 17 1246
= 1295 1
+ 17 223
= 1297 1261
+ 94 8
+ 5 95
= 1299 1300
all 1301
spec 34 5 1116
spec 1302 51 1303
spec 1298 1 1304
subst 1296 1251 1244 1259 1305
= 1232 25
= 6 1
+ 1 51
spec 15 1 1116
spec 14 51 1310
= 1 1271
= 1271 1
s 1220
= 1276 1212
add0 1
law 1316
refl 1314
law 1318
subst 1315 1220 1 1317 1319
addS 1 0
law 1321
subst 1313 1314 1212 1320 1322
refl 1309
law 1324
subst 1312 1309 1212 1323 1325
subst 1308 1309 223 1311 1326
refl 1216
law 1328
subst 1307 1212 223 1327 1329
subst 1233 1294 1244 1306 1330
subst 1233 1244 7 1293 1331
subst 1233 7 1217 1243 1332
mp 1218 1231 1333
mp 1213 1215 1334
mp 89 1116 1335
intro 1336
gen 1337
mp 115 1116 1338
intro 1339
dne 1340
intro 1341
gen 1342
mp 118 1211 1343
intro 1344
+ 137 1
= 1346 17
imp 1347 89
all 1348
imp 1349 89
+ 280 1
= 1351 94
imp 1352 89
all 1353
imp 1354 89
+ 137 8
= 1356 17
spec 1353 8 1116
+ 280 18
= 1359 1
+ 137 5
= 1 1361
refl 95
law 1363
subst 1362 95 17 1116 1364
refl 17
law 1366
subst 663 17 95 1365 1367
= 1359 13
= 1 137
+ 280 17
= 1 1371
refl 1361
law 1373
subst 1372 1361 94 1116 1374
refl 94
law 1376
subst 1370 94 1361 1375 1377
+ 5 137
+ 1 1379
+ 1361 1
+ 1371 5
= 1 1382
= 1382 1
+ 1379 1
+ 17 280
+ 1386 5
= 1387 1
+ 1 137
+ 5 1389
spec 1302 1 1303
spec 32 137 1391
+ 5 1346
+ 280 5
+ 17 1394
= 1395 25
+ 1 280
= 1351 1397
spec 15 137 1116
spec 1398 1 1399
refl 1393
law 1401
subst 1396 1346 1389 1400 1402
+ 1386 1
+ 17 1351
= 1404 1405
+ 94 5
+ 1407 1
= 1408 1299
all 1409
spec 23 5 1116
spec 1410 137 1411
spec 1406 1 1412
subst 1388 1393 1390 1403 1413
subst 1388 1390 1380 1392 1414
= 1382 13
spec 1398 5 1399
refl 1381
law 1418
subst 1416 1361 1379 1417 1419
subst 1384 1385 1380 1415 1420
subst 1383 1381 1380 1421 1419
+ 137 13
+ 5 17
+ 280 1424
= 1425 1
+ 1 1361
+ 5 1371
= 1428 8
refl 1427
law 1430
subst 1429 1361 1379 1417 1431
+ 280 8
+ 5 1351
= 1433 1434
+ 119 8
+ 119 1
+ 5 1437
= 1436 1438
all 1439
spec 34 137 1116
spec 1440 1 1441
spec 1435 5 1442
subst 1426 1427 1380 1432 1443
= 1359 1351
refl 1356
law 1446
subst 1445 8 13 1256 1447
subst 1360 1423 1380 1444 1448
subst 1360 1380 1381 1422 1449
subst 1369 1361 94 1378 1450
subst 1360 95 17 1368 1451
mp 1357 1358 1452
intro 1453
mp 1355 1116 1454
intro 1455
gen 1456
mp 98 1116 1457
intro 1458
dne 1459
mp 1350 1116 1460
intro 1461
gen 1462
mp 98 1116 1463
intro 1464
dne 1465
intro 1466
intro 1467
gen 1468
gen 1469
gen 1470
mp 112 1345 1471
intro 1472
= 1309 1212
spec 90 51 1116
= 1 6
refl 1212
law 1477
subst 1476 1212 223 1327 1478
subst 1313 223 1212 1479 1311
mp 1474 1475 1480
intro 1481
gen 1482
mp 93 1473 1483
intro 1484
* 69 1212
* 5 1212
* 17 1487
= 1486 1488
imp 84 1489
all 1490
* 59 0
* 1 0
* 5 1493
= 1492 1494
ind 84
* 69 0
= 1497 1
= 0 1
* 5 0
* 17 0
= 1501 70
= 1 1500
mul0 1
law 1504
refl 1493
law 1506
subst 1503 1493 0 1505 1507
refl 1500
law 1509
subst 1502 0 1493 1508 1510
= 1 1501
mul0 5
law 1513
subst 1512 1500 0 1514 1510
subst 1499 1500 1494 1511 1515
mul0 59
law 1517
subst 1498 0 1494 1516 1518
mp 1495 1496 1519
* 94 17
* 1521 6
= 1522 1
+ 82 69
* 1521 5
+ 1525 1521
= 1526 1
+ 83 69
* 94 69
+ 1529 1521
= 1530 1
+ 59 5
* 17 1532
+ 69 17
* 94 1534
= 1535 835
* 17 6
= 1 1537
mulS 5 1
law 1539
refl 1487
law 1541
subst 1538 1487 1532 1540 1542
refl 1533
law 1544
subst 1536 1532 1487 1543 1545
= 1 1535
+ 69 1
* 94 1548
+ 1529 835
= 1549 1550
* 137 8
* 137 5
* 137 1
+ 1553 1554
= 1552 1555
all 1556
spec 74 17 1116
spec 1557 59 1558
spec 1551 5 1559
subst 1547 1533 1528 1560 1545
subst 1531 1533 1488 1546 1561
+ 1 1521
= 1526 1563
refl 1524
law 1565
subst 1564 82 83 1116 1566
subst 1527 1528 1488 1562 1567
mulS 69 1
law 1569
subst 1523 1524 1488 1568 1570
intro 1571
gen 1572
mp 1491 1520 1573
gen 1574
gen 1575
mp 87 1485 1576
intro 1577
* 339 5
= 1579 1
* 1 18
* 5 339
= 1582 1
* 1 17
+ 1584 64
* 5 94
* 5 17
+ 1586 1587
= 1588 1
+ 70 64
* 94 5
+ 1591 1587
+ 1591 1
= 1592 1593
spec 66 1 1116
spec 65 5 1595
refl 1590
law 1597
subst 1594 64 59 1596 1598
+ 1 1587
= 1588 1600
spec 65 17 1595
refl 1585
law 1603
subst 1601 1584 70 1602 1604
subst 1589 1590 77 1599 1605
* 5 95
+ 1586 59
= 1607 1608
spec 74 1 1116
spec 73 17 1610
spec 1609 5 1611
subst 1583 1585 77 1606 1612
* 339 1
* 1 339
= 1614 1615
spec 66 18 1116
spec 1616 1 1617
subst 1580 1581 77 1613 1618
gen 1619
gen 1620
gen 1621
mp 81 1578 1622
intro 1623
* 17 1216
* 17 1212
+ 69 1626
= 1625 1627
imp 72 1628
all 1629
* 5 1220
+ 59 1500
= 1631 1632
ind 72
* 17 1217
= 1635 1
= 69 1
+ 59 0
+ 69 0
= 1639 1548
refl 1638
law 1641
subst 1640 0 1500 1515 1642
= 1 1639
add0 59
law 1645
subst 1644 1638 59 1646 1642
subst 1637 1638 1632 1643 1647
= 1635 70
refl 1631
law 1650
subst 1649 1220 1 1317 1651
subst 1636 59 1632 1648 1652
mp 1633 1634 1653
* 94 1232
= 1655 1
* 17 9
s 18
* 94 1658
= 1659 1
+ 68 17
* 94 18
+ 1662 94
= 1663 1
+ 71 17
+ 1521 1591
+ 1666 94
= 1667 1
+ 70 17
+ 69 1669
+ 1591 94
+ 1521 1671
+ 1521 1
= 1672 1673
* 94 6
= 1 1675
mulS 17 1
law 1677
refl 1626
law 1679
subst 1676 1626 1669 1678 1680
refl 1670
law 1682
subst 1674 1669 1626 1681 1683
+ 1666 1
+ 1521 1593
= 1685 1686
* 137 94
+ 1688 5
+ 1689 1
+ 1688 8
= 1690 1691
all 1692
spec 23 69 1116
spec 1693 70 1694
spec 1687 17 1695
subst 1668 1670 1627 1684 1696
+ 1 94
= 1663 1698
refl 1661
law 1700
subst 1699 68 71 1116 1701
subst 1664 1665 1627 1697 1702
mulS 17 8
law 1704
subst 1660 1661 1627 1703 1705
= 1655 835
addS 5 1
law 1708
refl 1625
law 1710
subst 1707 1216 9 1709 1711
subst 1656 1657 1627 1706 1712
intro 1713
gen 1714
mp 1630 1654 1715
gen 1716
gen 1717
mp 75 1624 1718
intro 1719
* 1212 5
= 1487 1721
imp 65 1722
all 1723
= 1493 48
ind 65
= 1500 1
* 0 5
= 1 1728
spec 49 1 1116
refl 48
law 1731
subst 1729 48 0 1730 1732
subst 1727 0 48 1733 1505
mp 1725 1726 1734
= 1537 1
= 1534 1
+ 64 5
* 6 17
= 1 1739
spec 62 1 1116
spec 61 5 1741
refl 1721
law 1743
subst 1740 1721 1738 1742 1744
= 1534 42
refl 1532
law 1747
subst 1746 59 64 1116 1748
subst 1737 1738 1721 1745 1749
subst 1736 1532 1721 1750 1540
intro 1751
gen 1752
mp 1724 1735 1753
gen 1754
mp 67 1720 1755
intro 1756
* 6 1212
+ 1487 1212
= 1758 1759
imp 61 1760
all 1761
* 1212 0
+ 1493 0
= 1763 1764
ind 61
* 6 0
= 1767 1
+ 1500 0
= 1 1769
add0 1493
law 1771
refl 1764
law 1773
subst 1770 1764 1493 1772 1774
subst 1499 1493 1764 1775 1508
mul0 1212
law 1777
subst 1768 0 1764 1776 1778
mp 1765 1766 1779
* 123 6
= 1781 1
+ 58 6
* 123 5
+ 1784 123
= 1785 1
+ 60 6
+ 69 5
+ 1788 123
= 1789 1
+ 60 5
s 1791
+ 1788 17
s 1793
= 1794 1
+ 1532 1
s 1796
+ 1534 5
s 1798
= 1799 1
+ 1532 1212
+ 1534 6
= 1802 1219
refl 1801
law 1804
subst 1803 1532 1487 1543 1805
= 1 1802
addS 1532 1
law 1808
subst 1807 1801 1797 1809 1805
subst 1800 1801 1759 1806 1810
= 1794 1212
+ 1788 1
+ 1548 5
= 1813 1814
+ 1521 5
+ 1816 1
+ 1673 5
= 1817 1818
all 1819
spec 29 59 1116
spec 1820 1 1821
spec 1815 5 1822
refl 1792
law 1824
subst 1812 1791 1796 1823 1825
subst 1795 1797 1759 1811 1826
addS 60 5
law 1828
subst 1790 1792 1759 1827 1829
= 1785 1224
refl 1783
law 1832
subst 1831 58 60 1116 1833
subst 1786 1787 1759 1830 1834
mulS 6 1
law 1836
subst 1782 1783 1759 1835 1837
intro 1838
gen 1839
mp 1762 1780 1840
gen 1841
mp 63 1757 1842
intro 1843
* 51 1212
= 1845 1212
imp 56 1846
all 1847
* 51 0
= 1849 0
ind 56
mul0 51
law 1852
mp 1850 1851 1853
* 51 6
= 1855 1
+ 55 51
+ 149 51
= 1858 1
+ 55 0
s 1860
+ 149 0
s 1862
= 1863 1
s 55
= 150 1212
refl 1865
law 1867
subst 1866 55 1 1116 1868
= 1863 1212
add0 55
law 1871
refl 1861
law 1873
subst 1870 1860 55 1872 1874
subst 1864 1865 1212 1869 1875
addS 55 0
law 1877
subst 1859 1861 1212 1876 1878
mulS 51 1
law 1880
subst 1856 1857 1212 1879 1881
intro 1882
gen 1883
mp 1848 1854 1884
mp 57 1844 1885
intro 1886
* 5 51
= 1888 1
+ 1493 1
+ 1500 5
= 1891 1
spec 3 1 1116
= 1891 13
refl 1890
law 1895
subst 1894 1493 0 1505 1896
subst 1892 2 1 1893 1897
mulS 1 0
law 1899
subst 1889 1890 1 1898 1900
gen 1901
mp 54 1887 1902
intro 1903
* 0 1212
= 1905 0
imp 49 1906
all 1907
* 0 0
= 1909 0
ind 49
mul0 0
law 1912
mp 1910 1911 1913
* 0 6
= 1915 1
+ 48 0
+ 1728 0
= 1918 1
add0 48
law 1920
subst 1919 48 0 1116 1921
mulS 0 1
law 1923
subst 1916 1917 0 1922 1924
intro 1925
gen 1926
mp 1908 1914 1927
mp 50 1904 1928
intro 1929
= 95 25
= 94 17
imp 1931 1932
= 1346 8
= 137 5
imp 1934 1935
all 1936
spec 40 17 1116
spec 1937 5 1938
spec 1933 1 1939
= 1407 1
+ 5 94
= 1942 1
spec 14 5 1310
subst 1943 13 8 1944 1116
= 95 1698
spec 15 17 1116
spec 1946 1 1947
subst 1941 42 8 1945 1948
mp 36 1940 1949
intro 1950
gen 1951
gen 1952
gen 1953
mp 47 1930 1954
intro 1955
+ 17 1212
= 1957 1216
imp 1958 37
imp 38 1959
all 1960
= 1217 1220
imp 1962 1077
ind 38
= 17 1
= 1236 1
subst 1966 1220 1 1317 1116
subst 1965 1217 1 1967 1242
intro 1968
mp 1963 1964 1969
s 25
= 1971 9
inj 25 8
law 1973
s 1407
= 1975 1
+ 94 6
= 1977 1
subst 1978 1216 9 1709 1116
= 1 1977
addS 17 1
law 1981
refl 1957
law 1983
subst 1980 1957 1971 1982 1984
subst 1976 1957 9 1979 1985
mp 1972 1974 1986
mp 36 1116 1987
intro 1988
intro 1989
gen 1990
mp 1961 1970 1991
gen 1992
gen 1993
mp 41 1956 1994
intro 1995
+ 94 18
= 1997 1
+ 339 5
= 1999 1
+ 1424 1
+ 17 94
+ 2002 1
+ 17 95
= 2003 2004
spec 1410 17 1411
spec 2005 1 2006
= 1999 13
spec 1946 5 1947
refl 19
law 2010
subst 2008 18 1424 2009 2011
subst 2000 2001 31 2007 2012
= 1 1999
+ 339 1
+ 94 25
= 2015 2016
= 1381 1356
all 2018
spec 23 17 1116
spec 2019 5 2020
spec 2017 1 2021
subst 2014 19 20 2022 2011
subst 1998 19 31 2013 2023
gen 2024
gen 2025
gen 2026
mp 35 1996 2027
intro 2028
+ 17 13
+ 1407 17
= 1 2031
spec 2019 1 2020
spec 1409 5 2033
refl 26
law 2035
subst 2032 26 2030 2034 2036
= 1997 95
refl 20
law 2039
subst 2038 8 13 1256 2040
subst 1998 2030 26 2037 2041
subst 2000 20 26 2042 2022
gen 2043
gen 2044
gen 2045
mp 30 2029 2046
intro 2047
+ 18 1212
+ 17 1216
= 2049 2050
imp 21 2051
all 2052
+ 8 0
+ 5 1220
= 2054 2055
ind 21
+ 18 0
= 2058 1
= 18 25
= 1 1217
refl 1220
law 2062
subst 2061 1220 1 1317 2063
refl 8
law 2065
subst 2060 1 1220 2064 2066
add0 8
law 2068
subst 2059 8 2055 2067 2069
mp 2056 2057 2070
+ 339 6
= 2072 1
s 19
s 1999
= 2075 1
s 20
s 1997
= 2078 1
+ 17 9
+ 94 1658
= 2081 95
= 1 1232
subst 2083 1216 9 1709 1329
refl 2080
law 2085
subst 2082 9 1216 2084 2086
= 1 2081
addS 17 8
law 2089
subst 2088 2080 2077 2090 2086
subst 2079 2080 2050 2087 2091
= 2075 1212
refl 2074
law 2094
subst 2093 19 20 1116 2095
subst 2076 2077 2050 2092 2096
addS 18 1
law 2098
subst 2073 2074 2050 2097 2099
intro 2100
gen 2101
mp 2053 2071 2102
gen 2103
gen 2104
mp 24 2048 2105
intro 2106
+ 1212 5
= 1216 2108
imp 14 2109
all 2110
= 1220 2
ind 14
= 1217 1
+ 0 5
= 1 2115
refl 2
law 2117
subst 2116 2 1 1893 2118
subst 2114 1 2 2119 1317
mp 2112 2113 2120
= 1658 1
s 13
+ 6 17
= 1 2124
spec 11 1 1116
spec 10 5 2126
refl 2108
law 2128
subst 2125 2108 2123 2127 2129
= 1658 1212
refl 9
law 2132
subst 2131 8 13 1116 2133
subst 2122 2123 2108 2130 2134
subst 1233 9 2108 2135 1709
intro 2136
gen 2137
mp 2111 2121 2138
gen 2139
mp 16 2107 2140
intro 2141
+ 6 1212
s 1216
= 2143 2144
imp 10 2145
all 2146
+ 1212 0
= 2148 1314
ind 10
+ 6 0
= 2151 1
= 6 1212
subst 2153 1 1220 2064 1478
add0 1212
law 2155
subst 2152 1212 1314 2154 2156
mp 2149 2150 2157
+ 123 6
= 2159 1
s 7
s 1234
= 2162 1
s 9
s 1658
= 2165 1212
refl 2164
law 2167
subst 2166 9 1216 2084 2168
= 2162 1212
refl 2161
law 2171
subst 2170 7 9 1116 2172
subst 2163 2164 2144 2169 2173
addS 6 1
law 2175
subst 2160 2161 2144 2174 2176
intro 2177
gen 2178
mp 2147 2158 2179
gen 2180
mp 12 2142 2181
intro 2182
+ 0 1212
= 2184 1212
imp 3 2185
all 2186
+ 0 0
= 2188 0
ind 3
add0 0
law 2191
mp 2189 2190 2192
+ 0 6
= 2194 1
s 2
s 2115
= 2197 1212
refl 2196
law 2199
subst 2198 2 1 1116 2200
addS 0 1
law 2202
subst 2195 2196 1212 2201 2203
intro 2204
gen 2205
mp 2187 2193 2206
mp 4 2183 2207"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, ((((n5 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n14) → False)) → False) → (((Nat.succ 0) + n15) = n14)) → ((((∀ n16 : Nat, (((n14 + n16) = (Nat.succ 0)) → False)) → False) → (n15 = 0)) → False)) → False) → ((n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 = (((n13 + n14) * (n13 + n14)) + n13)) → ((((n12 = (((n15 + n16) * (n15 + n16)) + n15)) → ((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((Nat.succ n10) * n19) = n17) → (((((((∀ n32 : Nat, ((((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))) → False)) → False) → False)) → False) → (((((((∀ n32 : Nat, ((((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))) → False)) → False) → False)) → False) → ((n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7)))) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9)))) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → ((((∀ n10 : Nat, (((n7 * n10) = n9) → False)) → False) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ n2)) → False)) → False) → (((∀ n17 : Nat, (((n9 + n17) = 0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ 0) + n17) = n10) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ n1)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n17 + n18) = 0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False) → (((∀ n18 : Nat, (((n17 * n18) = n1) → False)) → False) → ((∀ n18 : Nat, (((n17 * n18) = n10) → False)) → False))))) → (((∀ n17 : Nat, (((n9 * n17) = n10) → False)) → False) → ((((∀ n17 : Nat, (((n8 * n17) = n10) → False)) → False) → ((∀ n17 : Nat, ((((n8 * n9) * n17) = n10) → False)) → False)) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n19 : Nat, ((n3 = ((n19 * (Nat.succ ((Nat.succ 0) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (((n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12)) * (n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12))) + n11)) + n19) = (Nat.succ ((Nat.succ n10) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n10) * n18))) + (((n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12)) * (n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12))) + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((((∀ n20 : Nat, (((n7 + n20) = (Nat.succ 0)) → False)) → False) → (n17 = 0)) → (((((n11 = 0) → (n17 = 0)) → (((((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n7)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n20 * n19) = n11) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = n7) → False)) → False) → (((n11 = 0) → False) → (((∀ n20 : Nat, (((n7 * n20) = n19) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n19 : Nat, ((((((∀ n20 : Nat, (((n7 + n20) = (Nat.succ 0)) → False)) → False) → (n18 = 0)) → (((((n12 = 0) → (n18 = 0)) → (((((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n18) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n7)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n18) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n20 * n19) = n12) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = n7) → False)) → False) → (((n12 = 0) → False) → (((∀ n20 : Nat, (((n7 * n20) = n19) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n17 = n18))))))))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (∃ n11 : Nat, ((n5 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)))))))) ∧ ((((∃ n16 : Nat, (((Nat.succ 0) + n16) = n14)) → (((Nat.succ 0) + n15) = n14)) ∧ ((∃ n16 : Nat, ((n14 + n16) = (Nat.succ 0))) → (n15 = 0))) ∧ (n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((n11 = (((n13 + n14) * (n13 + n14)) + n13)) ∧ ((n12 = (((n15 + n16) * (n15 + n16)) + n15)) ∧ (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((Nat.succ n10) * n19) = n17) ∧ (((∃ n32 : Nat, (((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))))) ∧ (((∃ n32 : Nat, (((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))))) ∧ (n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27)))))))))))))))))))) ∧ (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → False) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) ∧ (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19))))))))))))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14))))))))))))))))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n7)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n7)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n8)) → ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, ((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n8)) → ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)))))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, ((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))))))) → False)))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n9)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9))))) → ((∃ n10 : Nat, ((n9 * n10) = n1)) → (((∃ n10 : Nat, ((n7 * n10) = n9)) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ n2))) → ((∃ n17 : Nat, ((n9 + n17) = 0)) → ((∃ n17 : Nat, (((Nat.succ 0) + n17) = n10)) → ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ n1))) → ((∀ n17 : Nat, ((∃ n18 : Nat, ((n17 + n18) = 0)) → (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17))))) → ((∃ n18 : Nat, ((n17 * n18) = n1)) → (∃ n18 : Nat, ((n17 * n18) = n10)))))) → ((∃ n17 : Nat, ((n9 * n17) = n10)) → (((∃ n17 : Nat, ((n8 * n17) = n10)) → (∃ n17 : Nat, (((n8 * n9) * n17) = n10))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n19 : Nat, (n3 = ((n19 * (Nat.succ ((Nat.succ 0) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))))) ∧ ((∃ n19 : Nat, (((Nat.succ (((n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12)) * (n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12))) + n11)) + n19) = (Nat.succ ((Nat.succ n10) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n10) * n18))) + (((n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12)) * (n11 + (((n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) * (n13 + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) + n13))) + n12))) + n11)))))))) → (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((∃ n20 : Nat, ((n7 + n20) = (Nat.succ 0))) → (n17 = 0)) ∧ (((n11 = 0) → (n17 = 0)) ∧ ((∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n7)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n7))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ ((n20 * n19) = n11))) ∧ ((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = n7)) → (((n11 = 0) → False) → ((∃ n20 : Nat, ((n7 * n20) = n19)) → False))))))) → ((∃ n19 : Nat, (((∃ n20 : Nat, ((n7 + n20) = (Nat.succ 0))) → (n18 = 0)) ∧ (((n12 = 0) → (n18 = 0)) ∧ ((∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n18)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n7)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n7))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n18) * n22))) + n20)))))))) ∧ ((n20 * n19) = n12))) ∧ ((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = n7)) → (((n12 = 0) → False) → ((∃ n20 : Nat, ((n7 * n20) = n19)) → False))))))) → (n17 = n18))))))))))))))))))))))))))))))))))))))) :=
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
