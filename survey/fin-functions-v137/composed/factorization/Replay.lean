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
z
= 0 1
bot
imp 2 3
v n0
= 5 1
imp 6 3
s 1
s 8
+ 9 5
v n3
= 10 11
imp 12 3
all 13
imp 14 3
* 0 5
v n4
= 16 17
imp 18 3
all 19
imp 20 3
= 5 8
imp 22 3
= 5 11
imp 23 24
imp 21 25
all 26
imp 27 3
imp 15 28
imp 29 3
+ 17 5
= 31 8
imp 32 3
all 33
imp 34 3
v n2
= 36 1
imp 35 37
v n5
= 39 1
imp 40 37
* 8 0
s 42
= 10 43
imp 44 3
all 45
imp 46 3
* 5 43
+ 48 8
= 36 49
imp 50 3
all 51
imp 52 3
imp 53 3
imp 47 54
imp 55 3
s 36
+ 57 5
v n8
= 58 59
imp 60 3
all 61
imp 62 3
s 0
+ 64 5
* 57 11
s 66
= 65 67
imp 68 3
all 69
imp 70 3
* 5 67
+ 72 0
= 17 73
imp 74 3
all 75
imp 76 3
imp 77 3
imp 71 78
imp 79 3
v n9
* 0 81
s 82
+ 83 5
s 57
* 85 11
s 86
= 84 87
imp 88 3
all 89
imp 90 3
* 5 87
+ 92 82
= 17 93
imp 94 3
all 95
imp 96 3
imp 97 3
imp 91 98
imp 99 3
imp 80 100
imp 63 101
all 102
all 103
s 11
+ 105 5
v n6
s 107
* 108 0
s 109
= 106 110
imp 111 3
all 112
imp 113 3
* 5 110
+ 115 11
= 36 116
imp 117 3
all 118
imp 119 3
imp 120 3
imp 114 121
imp 122 3
imp 123 3
imp 104 124
imp 125 3
imp 126 3
imp 56 127
imp 128 3
imp 129 3
all 130
imp 131 3
imp 132 3
all 133
imp 134 3
* 5 0
= 136 107
imp 137 3
imp 135 138
imp 139 3
imp 140 3
all 141
imp 142 3
= 10 17
imp 144 3
all 145
imp 146 3
imp 40 3
* 17 5
= 149 0
imp 150 3
all 151
imp 152 3
imp 153 3
imp 148 154
imp 147 155
imp 156 3
imp 143 157
imp 158 3
imp 159 3
imp 41 160
imp 161 3
imp 162 3
imp 38 163
imp 164 3
imp 165 3
all 166
imp 167 3
imp 30 168
imp 30 3
imp 170 2
imp 171 3
imp 169 172
imp 173 3
imp 35 2
= 17 1
imp 176 2
v n7
= 58 178
imp 179 3
all 180
imp 181 3
imp 182 101
all 183
all 184
s 39
* 186 0
s 187
= 106 188
imp 189 3
all 190
imp 191 3
* 5 188
+ 193 11
= 36 194
imp 195 3
all 196
imp 197 3
imp 198 3
imp 192 199
imp 200 3
imp 201 3
imp 185 202
imp 203 3
imp 204 3
imp 56 205
imp 206 3
imp 207 3
all 208
imp 209 3
imp 210 3
all 211
imp 212 3
= 136 39
imp 214 3
imp 213 215
imp 216 3
imp 217 3
all 218
imp 219 3
imp 176 3
imp 221 154
imp 147 222
imp 223 3
imp 220 224
imp 225 3
imp 226 3
imp 177 227
imp 228 3
imp 229 3
imp 175 230
imp 231 3
imp 232 3
all 233
imp 234 3
imp 30 235
imp 170 6
imp 237 3
imp 236 238
imp 239 3
= 0 5
imp 240 241
imp 174 242
imp 30 243
all 244
all 245
all 246
imp 247 241
imp 7 248
imp 4 249
all 250
all 251"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 51
+ 249 1
* 51 5
s 251
= 250 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 51
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 184 0
imp 266 89
all 267
imp 268 89
* 183 127
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 142 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
* 5 285
s 286
+ 287 1
s 183
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 142 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
imp 265 89
imp 308 309
imp 310 89
imp 311 89
imp 265 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
s 142
+ 322 1
= 323 127
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 17
imp 329 89
all 330
imp 331 89
s 161
+ 333 1
= 334 163
imp 335 89
all 336
imp 337 89
imp 123 338
imp 332 339
imp 327 340
all 341
all 342
all 343
all 344
= 7 17
imp 346 89
all 347
imp 348 89
imp 215 349
all 350
all 351
= 328 6
imp 353 89
all 354
imp 355 89
all 356
= 328 5
imp 358 89
all 359
imp 360 89
= 328 69
imp 362 89
all 363
imp 364 89
imp 361 365
imp 332 366
all 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 69
imp 375 89
all 376
imp 377 89
imp 374 378
all 379
all 380
all 381
= 25 69
imp 383 89
all 384
imp 385 89
imp 361 386
all 387
all 388
= 8 127
imp 390 89
all 391
imp 392 89
= 59 17
imp 394 89
all 395
imp 396 89
imp 393 397
imp 361 398
all 399
imp 136 89
imp 400 401
imp 402 89
imp 403 89
imp 361 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
* 271 1
+ 431 5
= 432 142
imp 433 89
all 434
imp 435 89
imp 436 89
imp 275 437
imp 438 89
imp 439 284
all 440
all 441
all 442
all 443
imp 284 89
all 445
imp 446 89
all 447
all 448
all 449
imp 361 212
all 451
* 5 5
* 5 453
s 454
= 58 455
imp 456 89
all 457
imp 458 89
imp 361 459
all 460
* 127 17
* 462 59
* 163 70
= 463 464
all 465
all 466
all 467
all 468
= 328 142
imp 470 89
all 471
imp 472 89
= 8 142
imp 474 89
all 475
imp 476 89
= 59 285
imp 478 89
all 479
imp 480 89
imp 477 481
imp 361 482
all 483
= 25 127
imp 485 89
all 486
imp 487 89
* 183 285
s 489
* 490 5
* 412 285
s 492
* 493 1
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 349 502
imp 488 503
imp 484 504
imp 473 505
all 506
all 507
all 508
all 509
s 70
* 5 511
+ 512 1
* 17 513
s 514
s 69
* 516 511
= 515 517
all 518
all 519
all 520
= 59 127
imp 522 89
all 523
imp 524 89
imp 219 525
imp 361 526
all 527
= 7 127
imp 529 89
all 530
imp 531 89
* 6 142
s 533
* 534 1
* 412 142
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 532 543
all 544
imp 545 89
all 546
imp 547 89
imp 528 548
imp 332 549
all 550
all 551
s 417
+ 462 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 412
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 184 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 285 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 285 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 328 127
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 393 606
imp 361 607
all 608
= 5 571
imp 610 89
all 611
imp 612 89
imp 613 89
imp 569 614
imp 615 89
= 184 285
imp 617 89
all 618
imp 619 89
v n6
* 183 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n7
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
= 127 630
imp 638 89
all 639
imp 640 89
imp 641 89
imp 627 642
imp 643 89
imp 637 644
imp 620 645
all 646
all 647
imp 648 89
imp 616 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 393 654
imp 609 655
imp 602 656
all 657
all 658
all 659
all 660
imp 284 477
all 662
all 663
all 664
all 665
s 285
= 323 667
imp 668 89
all 669
imp 670 89
* 322 5
+ 672 127
= 673 285
* 322 1
+ 675 17
= 676 285
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 412
imp 687 89
all 688
imp 689 89
+ 417 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 418 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 416 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 284 439
all 712
all 713
all 714
all 715
= 7 537
imp 717 89
all 718
imp 719 89
+ 570 5
= 285 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 578 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 637 754
imp 620 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 400 762
imp 361 763
all 764
all 765
all 766
all 767
+ 412 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 621
imp 784 89
all 785
imp 786 89
* 183 628
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 284
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 183 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 637
imp 620 837
all 838
all 839
= 184 127
imp 841 89
all 842
imp 843 89
= 285 747
imp 845 89
all 846
imp 847 89
imp 848 89
imp 745 849
imp 850 89
imp 851 637
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 628
s 862
+ 863 1
= 864 291
imp 865 89
all 866
imp 867 89
+ 296 862
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 284 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 265 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 621
= 184 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 127 285
s 901
+ 902 1
s 322
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 265 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
* 5 621
s 936
+ 937 1
= 938 291
imp 939 89
all 940
imp 941 89
+ 296 936
= 142 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 942 948
imp 949 89
imp 284 950
imp 269 951
all 952
all 953
= 769 252
imp 955 89
all 956
imp 957 89
+ 257 127
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 958 964
imp 965 89
imp 966 89
imp 954 967
imp 968 89
imp 969 89
imp 265 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 1 51
imp 978 979
all 980
all 981
= 769 906
imp 983 89
all 984
imp 985 89
+ 911 127
= 17 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 986 992
imp 993 89
imp 994 89
imp 900 995
imp 996 89
imp 997 89
imp 265 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
= 184 628
imp 1007 89
all 1008
imp 1009 89
* 5 794
s 1011
+ 1012 1
= 1013 291
imp 1014 89
all 1015
imp 1016 89
+ 296 1011
= 142 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 284 1025
imp 1010 1026
all 1027
all 1028
* 667 5
s 1030
= 769 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 127
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1029 1045
imp 1046 89
imp 1047 89
imp 265 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
* 1 127
= 5 1057
imp 1058 89
imp 1056 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1006 1064
all 1065
all 1066
all 1067
= 323 1031
imp 1069 89
all 1070
imp 1071 89
+ 1036 142
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 1029 1081
imp 1082 89
imp 1083 89
imp 265 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1056 119
imp 1092 1093
all 1094
all 1095
all 1096
all 1097
imp 892 89
all 1099
imp 1100 89
all 1101
all 1102
= 70 5
imp 1104 89
all 1105
imp 1106 89
= 370 5
imp 1108 89
all 1109
imp 1110 89
imp 1107 1111
imp 374 1112
all 1113
all 1114
all 1115
* 5 827
s 1117
+ 1118 1
= 1119 291
imp 1120 89
all 1121
imp 1122 89
+ 296 1117
= 142 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 284 1131
imp 787 1132
all 1133
all 1134
imp 1135 881
imp 1136 89
imp 1137 89
imp 265 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
+ 794 621
= 184 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 1132
all 1152
all 1153
* 285 127
s 1155
+ 1156 1
+ 621 142
s 1158
* 1159 5
s 1160
= 1157 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 1155
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1154 1175
imp 1176 89
imp 1177 89
imp 265 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1146 1186
all 1187
all 1188
imp 892 1189
all 1190
all 1191
all 1192
= 184 794
imp 1194 89
all 1195
imp 1196 89
imp 1197 1132
all 1198
all 1199
* 893 5
s 1201
= 323 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 142
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 89
imp 1200 1216
imp 1217 89
imp 1218 89
imp 265 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1010 1132
all 1228
all 1229
imp 1230 1045
imp 1231 89
imp 1232 89
imp 265 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 1107
imp 1227 1242
imp 147 1243
all 1244
all 1245
all 1246
all 1247
all 1248
= 17 0
imp 1250 89
* 462 1
= 1252 163
imp 1253 89
all 1254
imp 1255 89
imp 1256 1107
imp 1251 1257
all 1258
all 1259
all 1260
= 250 285
imp 1262 89
all 1263
imp 1264 89
v n10
* 5 1266
s 1267
+ 1268 1
= 1269 291
imp 1270 89
all 1271
imp 1272 89
+ 296 1267
= 142 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1273 1279
imp 1280 89
imp 284 1281
imp 1010 1282
all 1283
all 1284
imp 1285 1045
imp 1286 89
imp 1287 89
imp 265 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
= 64 127
imp 1296 1297
all 1298
* 285 1
= 1300 5
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
= 184 827
imp 1306 89
all 1307
imp 1308 89
imp 1309 1282
all 1310
all 1311
s 628
* 1313 5
s 1314
= 769 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 127
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
imp 1328 89
imp 1312 1329
imp 1330 89
imp 1331 89
imp 265 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 606
all 1341
= 143 17
imp 1343 89
all 1344
imp 1345 89
imp 1342 1346
imp 1346 1342
imp 1348 89
imp 1347 1349
imp 1350 89
imp 1305 1351
imp 1299 1352
imp 1251 1353
imp 1265 1354
all 1355
all 1356
all 1357
all 1358
all 1359
= 184 51
imp 1361 89
all 1362
imp 1363 89
imp 1364 305
all 1365
all 1366
* 249 5
s 1368
= 769 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 127
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1382 89
imp 1367 1383
imp 1384 89
imp 1385 89
imp 265 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
all 1394
imp 231 89
all 1396
imp 1397 89
imp 1398 206
all 1399
imp 397 397
imp 102 1401
all 1402
imp 1403 89
imp 92 1404
imp 1405 89
imp 1406 89
imp 102 1407
imp 1408 89
all 1409
+ 69 1
= 1411 127
imp 1412 89
imp 532 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 361 1421
all 1422
all 1423
= 1 127
imp 1250 1425
+ 370 5
= 1427 142
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 532 1432
imp 1433 89
imp 602 1434
imp 1435 89
imp 1426 1436
imp 1437 89
imp 1415 1438
all 1439
all 1440
all 1441
all 1442
= 5 0
= 1 17
imp 1444 1445
+ 70 5
= 1447 127
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 349 1452
imp 1453 89
imp 332 1454
imp 1455 89
imp 1446 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
all 1461
all 1462
imp 525 397
imp 606 1464
all 1465
imp 1466 89
imp 397 1467
imp 1468 89
imp 1469 89
imp 525 1470
imp 1471 89
imp 606 397
imp 525 1473
all 1474
imp 1475 89
imp 525 1476
imp 1477 89
imp 1478 89
imp 397 1479
imp 1480 89
imp 1472 1481
all 1482
all 1483
all 1484
= 370 18
imp 1486 89
all 1487
imp 1488 89
imp 1489 1111
imp 374 1490
all 1491
all 1492
all 1493
imp 1489 374
imp 1111 1495
all 1496
all 1497
all 1498
+ 17 163
+ 0 370
= 1500 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 1107
all 1509
all 1510
* 285 5
+ 142 1512
+ 127 1300
= 1513 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
+ 127 1512
+ 17 1300
= 1522 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
= 1513 1523
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1530 1537
imp 1521 1538
all 1539
all 1540
all 1541
all 1542
* 142 5
+ 127 1544
* 142 1
+ 17 1546
= 1545 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
+ 17 1544
+ 127 1546
= 1555 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1554 1563
all 1564
all 1565
all 1566
= 1546 127
imp 1568 89
all 1569
imp 1570 89
imp 1554 1530
imp 1571 1572
all 1573
all 1574
all 1575
all 1576
imp 1107 1508
all 1578
all 1579
imp 481 397
imp 606 1581
all 1582
imp 1583 89
imp 606 1584
imp 1585 89
imp 1586 89
imp 525 1587
imp 1588 89
imp 525 1581
all 1590
imp 1591 89
imp 606 1592
imp 1593 89
imp 1594 89
imp 397 1595
imp 1596 89
imp 1589 1597
imp 1521 1598
all 1599
all 1600
all 1601
all 1602
imp 1250 1444
= 7 142
imp 1605 89
all 1606
imp 1607 89
+ 462 1
= 1609 142
imp 1610 89
imp 1608 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 602 1616
imp 1617 89
imp 1604 1618
imp 1619 89
imp 1415 1620
all 1621
all 1622
all 1623
all 1624
imp 1444 206
imp 332 1418
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
all 1633
all 1634
= 769 285
imp 1636 89
all 1637
imp 1638 89
* 142 127
+ 1640 17
= 1641 285
imp 1642 89
imp 1639 1643
imp 1644 89
= 7 285
imp 1646 89
all 1647
imp 1648 89
+ 1544 1
= 1650 285
imp 1651 89
imp 1649 1652
imp 1653 89
= 127 5
= 17 1
imp 1656 89
imp 1655 1657
imp 1658 89
imp 1654 1659
imp 1645 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
imp 1438 1415
imp 1620 1668
imp 602 1669
all 1670
all 1671
all 1672
all 1673
imp 1438 1412
imp 1620 1675
all 1676
all 1677
all 1678
all 1679
+ 142 370
= 1500 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1458 1688
all 1689
all 1690
all 1691
= 127 0
= 5 17
imp 1693 1694
= 184 142
imp 1696 89
all 1697
imp 1698 89
+ 1546 17
= 1700 127
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 473 1707
imp 1708 89
imp 1695 1709
imp 1710 89
imp 481 1473
all 1712
imp 1713 89
imp 525 1714
imp 1715 89
imp 1716 89
imp 606 1717
imp 1718 89
imp 1597 1719
imp 1711 1720
all 1721
all 1722
all 1723
all 1724
imp 1472 89
all 1726
imp 1727 89
imp 488 1728
all 1729
all 1730
all 1731
all 1728
all 1733
imp 1107 1256
all 1735
all 1736
all 1737
= 370 285
imp 1739 89
all 1740
imp 1741 89
= 370 142
imp 1743 89
all 1744
imp 1745 89
= 59 621
imp 1747 89
all 1748
imp 1749 89
imp 481 606
imp 1750 1751
all 1752
imp 1753 89
imp 1746 1754
imp 1755 89
imp 1756 89
imp 1742 1757
imp 1758 89
* 17 285
= 59 1760
imp 1761 89
all 1762
imp 1763 89
* 17 142
= 59 1765
imp 1766 89
all 1767
imp 1768 89
* 17 127
= 59 1770
imp 1771 89
all 1772
imp 1773 89
imp 1769 1774
imp 1764 1775
imp 1759 1776
all 1777
all 1778
all 1779
all 1780
all 1781
imp 119 1107
all 1783
all 1784
imp 397 979
imp 525 1786
all 1787
= 55 17
imp 1789 89
all 1790
imp 1791 89
= 59 51
imp 1793 89
all 1794
imp 1795 89
imp 397 1796
imp 525 1797
all 1798
imp 1799 89
imp 97 1800
imp 1801 89
imp 1802 89
imp 1792 1803
imp 1804 89
imp 1788 1805
all 1806
all 1807
imp 525 979
imp 397 1809
all 1810
= 59 462
imp 1812 89
all 1813
imp 1814 89
imp 1815 525
imp 525 1815
imp 1817 89
imp 1816 1818
imp 1819 89
imp 1811 1820
all 1821
all 1822
all 1823
imp 606 979
imp 397 1825
all 1826
imp 1815 397
imp 397 1815
imp 1829 89
imp 1828 1830
imp 1831 89
imp 1827 1832
all 1833
all 1834
all 1835
= 250 127
imp 1837 89
all 1838
imp 1839 89
imp 979 89
imp 1841 1425
imp 606 1842
all 1843
imp 1844 89
imp 1840 1845
imp 1846 89
imp 374 89
imp 1111 89
imp 378 89
imp 1849 1850
imp 1848 1851
imp 1847 1852
all 1853
all 1854
all 1855
imp 207 123
imp 1107 1857
all 1858
all 1859
= 48 5
imp 1861 89
all 1862
imp 1863 89
imp 1864 206
all 1865
imp 397 119
imp 1107 1867
all 1868
all 1869
imp 1796 979
all 1871
= 250 5
imp 1873 89
all 1874
imp 1875 89
= 1 5
imp 1841 1877
imp 397 1878
all 1879
imp 1880 89
imp 1876 1881
imp 1882 89
imp 1883 89
imp 1877 89
imp 1885 89
imp 1841 1886
imp 1887 89
imp 1888 89
imp 397 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1884 1894
imp 1876 1895
all 1896
imp 1444 89
imp 207 1898
imp 1107 1899
all 1900
all 1901
imp 349 89
imp 1876 1903
imp 1904 89
imp 1905 89
imp 397 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1884 1911
imp 1876 1912
all 1913
* 0 0
+ 1915 1
= 1916 0
imp 1917 89
all 1918
imp 1919 89
* 51 51
= 328 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 201 89
imp 1929 219
all 1930
all 1931
s 453
+ 1933 1
* 6 6
= 1934 1935
imp 1936 89
all 1937
imp 1938 89
all 1939
+ 453 1
= 1941 453
imp 1942 89
all 1943
imp 1944 89
imp 1939 89
imp 1945 1946
imp 1947 89
all 1948
= 1941 17
imp 1950 89
all 1951
imp 1952 89
= 184 1935
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1953 1958
imp 1959 89
= 1941 412
imp 1961 89
all 1962
imp 1963 89
s 412
+ 1965 1
= 1966 1935
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1960 1976
all 1977
all 1978
imp 1960 89
all 1980
imp 1981 89
all 1982
= 5 51
imp 1984 89
imp 202 1884
imp 1985 1986
imp 1107 1987
all 1988
all 1989
= 250 17
imp 1991 89
all 1992
imp 1993 89
imp 201 1884
imp 1994 1995
imp 1107 1996
all 1997
all 1998
= 7 453
imp 2000 89
all 2001
imp 2002 89
imp 1876 2003
all 2004
imp 1960 349
imp 1994 2006
all 2007
all 2008
all 2006
imp 1876 2010
all 2011
* 17 17
+ 2013 1
= 2014 127
imp 2015 89
all 2016
imp 2017 89
= 1941 127
imp 2019 89
all 2020
imp 2021 89
= 769 1935
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2022 2027
imp 2028 89
imp 2029 123
imp 2018 2030
all 2031
all 2032
all 2033
all 2030
imp 397 89
imp 2035 2036
imp 1876 2037
all 2038
imp 2039 89
imp 1876 2040
imp 2041 89
imp 1883 2042
imp 2042 1883
imp 2044 89
imp 2043 2045
imp 2046 89
all 2047
imp 525 89
imp 219 2049
imp 1876 2050
all 2051
imp 1841 1445
imp 525 2053
all 2054
imp 2055 89
imp 1994 2056
imp 2057 89
imp 2052 2058
imp 1957 2059
imp 1994 2060
all 2061
all 2062
= 250 249
imp 2064 89
all 2065
imp 2066 89
= 59 249
imp 2068 89
all 2069
imp 2070 89
= 1 249
imp 1841 2072
imp 2071 2073
all 2074
imp 2075 89
imp 2067 2076
imp 2077 89
imp 1883 2036
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 1841 2083
all 2084
= 143 51
imp 2086 89
all 2087
imp 2088 89
imp 2089 1444
imp 1297 89
imp 1241 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 250 142
imp 2097 89
all 2098
imp 2099 89
= 1546 5
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 1251 2105
imp 2100 2106
imp 2107 89
imp 2096 2108
imp 2109 89
imp 2110 89
imp 1604 2111
imp 2112 89
imp 2113 89
imp 2090 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
all 2122
all 2123
= 128 51
imp 2125 89
all 2126
imp 2127 89
imp 2128 1444
imp 1693 1444
= 64 142
imp 2131 89
imp 1056 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 1693 89
imp 2138 1849
imp 1840 2139
imp 2140 89
imp 2137 2141
imp 2142 89
imp 2143 89
imp 2130 2144
imp 2145 89
imp 2146 89
imp 2129 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2058 2152
imp 2058 89
imp 2154 206
imp 2155 89
imp 2153 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
all 2161
all 2162
+ 285 1
= 2164 51
imp 2165 89
all 2166
imp 2167 89
imp 2168 1250
imp 1693 1250
imp 1197 1282
all 2171
all 2172
= 769 1202
imp 2174 89
all 2175
imp 2176 89
+ 1207 127
= 17 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2177 2183
imp 2184 89
imp 2185 89
imp 2173 2186
imp 2187 89
imp 2188 89
imp 265 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
* 1 17
= 2198 142
imp 2199 89
imp 2197 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
= 1300 17
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2138 2210
imp 1265 2211
imp 2212 89
imp 2205 2213
imp 2214 89
imp 2215 89
imp 2170 2216
imp 2217 89
imp 2218 89
imp 2169 2219
imp 2220 89
imp 1241 1297
imp 2221 2222
all 2223
all 2224
all 2225
all 2226
all 2227
all 2222
imp 2116 2229
all 2230
all 2231
all 2232
all 2233
imp 2116 2107
all 2235
all 2236
all 2237
all 2238
imp 1241 606
all 2240
imp 2116 2241
all 2242
all 2243
all 2244
all 2245
= 0 0
imp 2247 1444
= 64 0
imp 2249 89
imp 1056 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2247 89
imp 2256 1849
imp 1840 2257
imp 2258 89
imp 2255 2259
imp 2260 89
imp 2261 89
imp 2248 2262
imp 2263 89
imp 2264 89
imp 2129 2265
imp 2266 89
imp 2267 1444
all 2268
all 2269
all 2270
imp 2116 2090
all 2272
all 2273
all 2274
all 2275
+ 621 1
= 2277 51
imp 2278 89
all 2279
imp 2280 89
imp 2281 1693
= 142 0
imp 2283 1693
v n11
* 5 2285
s 2286
+ 2287 1
= 2288 291
imp 2289 89
all 2290
imp 2291 89
+ 296 2286
= 142 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2292 2298
imp 2299 89
imp 284 2300
imp 1309 2301
all 2302
all 2303
imp 2304 1329
imp 2305 89
imp 2306 89
imp 265 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
= 1057 285
imp 2316 89
imp 2315 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
= 250 621
imp 2323 89
all 2324
imp 2325 89
imp 2283 89
* 621 1
= 2328 127
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2326 2334
imp 2335 89
imp 2322 2336
imp 2337 89
imp 2338 89
imp 2284 2339
imp 2340 89
imp 2341 89
imp 2282 2342
imp 2343 89
imp 2281 1444
imp 2283 1444
imp 1010 2301
all 2347
all 2348
imp 2349 1045
imp 2350 89
imp 2351 89
imp 265 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
= 64 285
imp 2361 89
imp 2360 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
= 2328 5
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2327 2372
imp 2326 2373
imp 2374 89
imp 2367 2375
imp 2376 89
imp 2377 89
imp 2346 2378
imp 2379 89
imp 2380 89
imp 2345 2381
imp 2382 89
imp 2383 1655
imp 2344 2384
all 2385
all 2386
all 2387
all 2388
all 2389
all 2390
imp 1107 89
imp 2119 206
all 2393
imp 2392 2394
all 2395
all 2396
imp 2158 206
all 2398
imp 2036 2399
all 2400
all 2401
imp 2158 361
all 2403
imp 2404 397
all 2405
all 2406
imp 2197 2132
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2138 1305
imp 1265 2413
imp 2414 89
imp 2412 2415
imp 2416 89
imp 2417 89
imp 2170 2418
imp 2419 89
imp 2420 89
imp 2169 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2168 1444
imp 1296 2132
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 2415
imp 2433 89
imp 2434 89
imp 2130 2435
imp 2436 89
imp 2437 89
imp 2427 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 119
imp 2426 2444
all 2445
all 2446
all 2447
all 2448
imp 2089 1250
imp 2283 1250
imp 1200 2186
imp 2452 89
imp 2453 89
imp 265 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 2362
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2327 2105
imp 2100 2468
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2472 89
imp 2451 2473
imp 2474 89
imp 2475 89
imp 2450 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 1847 2481
imp 1847 89
imp 2483 1444
imp 2484 89
imp 2482 2485
imp 2486 89
imp 1241 2362
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 2470
imp 2493 89
imp 2494 89
imp 2346 2495
imp 2496 89
imp 2497 89
imp 2090 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 1847 2503
imp 2483 206
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2508 119
imp 2487 2509
all 2510
all 2511
all 2512
all 2513
imp 1056 397
all 2515
imp 1296 2091
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 1251 1305
imp 1265 2522
imp 2523 89
imp 2521 2524
imp 2525 89
imp 2526 89
imp 1604 2527
imp 2528 89
imp 2529 89
imp 2427 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 136
all 2536
imp 2516 2537
imp 2537 2516
imp 2539 89
imp 2538 2540
imp 2541 89
imp 207 2542
imp 1840 2543
all 2544
all 2545
all 2546
= 1 142
imp 1841 2548
imp 481 2549
all 2550
imp 2551 89
imp 2100 2552
imp 2553 89
imp 2554 2535
imp 2554 89
imp 2556 206
imp 2557 89
imp 2555 2558
imp 2559 89
imp 2560 136
all 2561
imp 2516 2562
imp 2562 2516
imp 2564 89
imp 2563 2565
imp 2566 89
imp 207 2567
imp 1847 2568
all 2569
all 2570
all 2571
imp 1847 2119
imp 2573 2506
imp 2574 89
imp 2575 361
all 2576
imp 1107 2577
imp 2577 1107
imp 2579 89
imp 2578 2580
imp 2581 89
imp 207 2582
imp 2058 2583
all 2584
all 2585
imp 397 2404
imp 1898 2587
imp 1883 2588
all 2589
all 2590
imp 2383 89
all 2592
imp 2593 89
imp 2594 1445
all 2595
imp 2116 2596
all 2597
all 2598
all 2599
all 2600
= 250 628
imp 2602 89
all 2603
imp 2604 89
= 59 794
imp 2606 89
all 2607
imp 2608 89
= 1 628
imp 1841 2610
imp 2609 2611
all 2612
imp 2613 89
imp 2605 2614
imp 2615 89
= 285 0
imp 2617 89
+ 628 1
= 2619 51
imp 2620 89
all 2621
imp 2622 89
imp 2623 1693
imp 2617 1693
v n12
* 5 2626
s 2627
+ 2628 1
= 2629 291
imp 2630 89
all 2631
imp 2632 89
+ 296 2627
= 142 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 284 2641
imp 1309 2642
all 2643
all 2644
imp 2645 1329
imp 2646 89
imp 2647 89
imp 265 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
= 2198 621
imp 2657 89
imp 2656 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
* 628 1
= 2664 17
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2618 2669
imp 2605 2670
imp 2671 89
imp 2663 2672
imp 2673 89
imp 2674 89
imp 2625 2675
imp 2676 89
imp 2677 89
imp 2624 2678
imp 2679 89
imp 2623 1250
imp 1197 2642
all 2682
all 2683
imp 2684 2186
imp 2685 89
imp 2686 89
imp 265 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 2362
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
= 2664 5
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2327 2705
imp 2605 2706
imp 2707 89
imp 2700 2708
imp 2709 89
imp 2710 89
imp 2451 2711
imp 2712 89
imp 2713 89
imp 2681 2714
imp 2715 89
+ 127 17
= 2717 0
imp 2623 2718
* 285 142
= 2720 0
imp 2721 2718
+ 827 794
= 184 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 2642
all 2728
all 2729
+ 628 621
s 2731
* 2732 5
s 2733
= 769 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 127
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2730 2748
imp 2749 89
imp 2750 89
imp 265 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
* 1 69
* 621 285
= 2760 2761
imp 2762 89
imp 2759 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2721 89
= 2664 69
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2769 2774
imp 2605 2775
imp 2776 89
imp 2768 2777
imp 2778 89
imp 2779 89
imp 2722 2780
imp 2781 89
imp 2782 89
imp 2719 2783
imp 2784 89
imp 2716 2785
imp 2680 2786
imp 2327 2787
imp 2618 2788
imp 2616 2789
all 2790
all 2791
all 2792
all 2793
all 2794
all 2795
all 2796
imp 2721 1693
= 64 2761
imp 2799 89
imp 2656 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2769 2705
imp 2605 2806
imp 2807 89
imp 2805 2808
imp 2809 89
imp 2810 89
imp 2798 2811
imp 2812 89
imp 2813 89
imp 2624 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2617 1250
= 64 621
imp 2821 89
imp 2695 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2618 2705
imp 2605 2828
imp 2829 89
imp 2827 2830
imp 2831 89
imp 2832 89
imp 2820 2833
imp 2834 89
imp 2835 89
imp 2681 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2623 1444
imp 1010 2642
all 2843
all 2844
imp 2845 1045
imp 2846 89
imp 2847 89
imp 265 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 2362
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 2708
imp 2862 89
imp 2863 89
imp 2346 2864
imp 2865 89
imp 2866 89
imp 2842 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
= 17 8
imp 2872 2873
imp 2841 2874
imp 2819 2875
all 2876
all 2877
all 2878
imp 207 2879
imp 1898 2880
imp 1847 2881
all 2882
all 2883
all 2884
= 59 628
imp 2886 89
all 2887
imp 2888 89
= 1 621
imp 1841 2890
imp 2889 2891
all 2892
imp 2893 89
imp 2326 2894
imp 2895 89
imp 2896 2819
imp 2896 89
imp 2898 1250
imp 2899 89
imp 2897 2900
imp 2901 89
imp 2896 2841
imp 2898 1444
imp 2904 89
imp 2903 2905
imp 2906 89
imp 2896 2872
imp 2898 206
imp 2909 89
imp 2908 2910
imp 2911 89
imp 2912 2873
imp 2907 2913
imp 2902 2914
all 2915
all 2916
all 2917
imp 207 2918
imp 1898 2919
all 2920
all 2921
all 2922
= 25 51
imp 2924 89
all 2925
imp 2926 89
imp 2927 2394
all 2928
all 2929
= 51 0
imp 2931 1444
= 64 51
imp 2933 89
imp 1056 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2931 89
imp 2940 1849
imp 1840 2941
imp 2942 89
imp 2939 2943
imp 2944 89
imp 2945 89
imp 2932 2946
imp 2947 89
imp 2948 89
imp 2129 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 206
all 2955
all 2956
imp 2058 2954
imp 2958 2156
imp 2959 89
imp 2960 206
all 2961
all 2962
imp 2462 2822
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2618 2105
imp 2100 2969
imp 2970 89
imp 2968 2971
imp 2972 89
imp 2973 89
imp 2820 2974
imp 2975 89
imp 2976 89
imp 2450 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 1847 2982
imp 2983 2485
imp 2984 89
imp 2985 2509
imp 1847 2986
all 2987
all 2988
all 2989
imp 2990 119
imp 207 2991
imp 1898 2992
all 2993
all 2994
hyp
intro 2996
imp 349 2994
all 2998
all 2999
= 7 6
imp 3001 89
all 3002
imp 3003 89
= 7 183
imp 3005 89
all 3006
imp 3007 89
imp 3008 2994
spec 2999 208 2996
spec 3009 1 3010
spec 107 208 2996
mp 3004 3011 3012
gen 3013
intro 3014
all 3009
imp 2999 3016
all 3017
= 7 0
imp 3019 89
all 3020
imp 3021 89
imp 3022 2994
all 3023
ind 2999
spec 196 1 2996
imp 112 201
imp 269 3027
= 769 17
imp 3029 89
all 3030
imp 3031 89
= 769 5
imp 3033 89
all 3034
imp 3035 89
imp 123 3036
imp 3032 3037
all 3038
spec 140 208 2996
spec 3039 0 3040
spec 3028 1 3041
mp 3022 3042 2996
spec 112 1 2996
mp 112 3043 3044
mp 195 3026 3045
intro 3046
dne 3047
intro 3048
gen 3049
mp 3024 3025 3050
imp 1883 2049
imp 3052 89
imp 3053 89
all 3054
spec 2084 5 2996
mp 1985 3056 2996
= 127 17
= 70 127
imp 3059 89
all 3060
= 142 127
= 285 1
= 462 1
= 462 370
= 621 0
imp 3066 1250
= 64 628
imp 3068 89
imp 2462 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3066 89
imp 3075 2105
imp 2100 3076
imp 3077 89
imp 3074 3078
imp 3079 89
imp 3080 89
imp 3067 3081
imp 3082 89
imp 3083 89
imp 2450 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 1847 3089
imp 3090 2485
imp 3091 89
imp 3092 2509
imp 1847 3093
all 3094
all 3095
all 3096
imp 3097 1656
imp 207 3098
imp 1251 3099
= 7 621
imp 3101 89
all 3102
imp 3103 89
imp 3104 2994
spec 3105 5 2996
* 51 17
s 3107
+ 3108 1
= 3109 285
imp 3110 89
all 3111
imp 3112 89
= 184 3108
imp 3114 89
all 3115
imp 3116 89
* 51 127
s 3118
= 769 3119
imp 3120 89
all 3121
imp 3122 89
+ 3119 1
= 3124 5
imp 3125 89
all 3126
imp 3127 89
imp 3128 3036
imp 3123 3129
= 323 17
imp 3131 89
all 3132
imp 3133 89
= 323 5
imp 3135 89
all 3136
imp 3137 89
imp 123 3138
imp 3134 3139
all 3140
spec 140 6 2996
spec 3141 252 3142
spec 3130 142 3143
= 6 252
= 183 1
imp 3146 3036
spec 125 6 2996
spec 3147 252 3148
+ 51 5
= 1 3108
= 3108 1
+ 5 51
= 25 42
spec 15 5 2996
spec 3154 51 3155
+ 17 51
= 1 3157
= 3157 1
+ 5 0
s 3160
+ 17 0
s 3162
= 3163 208
add0 5
law 3165
refl 3161
law 3167
subst 3164 3160 5 3166 3168
addS 5 0
law 3170
subst 3159 3161 6 3169 3171
refl 3153
law 3173
subst 3158 3153 6 3172 3174
= 3108 208
spec 56 5 2996
refl 252
law 3178
subst 3176 251 5 3177 3179
subst 3152 6 3153 3175 3180
subst 3152 3153 3150 3156 3181
subst 3151 252 3150 3182 3179
subst 3146 3153 3150 3156 3175
subst 3146 3150 252 3183 3184
mp 3145 3149 3185
mp 3117 3144 3186
= 1609 285
imp 3188 89
all 3189
imp 3190 89
= 3109 462
imp 3192 89
all 3193
imp 3194 89
= 3124 1640
imp 3196 89
all 3197
imp 3198 89
+ 1640 1
= 3200 5
imp 3201 89
all 3202
imp 3203 89
imp 3204 3128
imp 3199 3205
* 51 142
s 3207
+ 3208 1
= 3209 17
imp 3210 89
all 3211
imp 3212 89
= 3209 5
imp 3214 89
all 3215
imp 3216 89
imp 123 3217
imp 3213 3218
all 3219
spec 140 252 2996
spec 3220 69 3221
spec 3206 142 3222
= 25 17
imp 3224 89
all 3225
imp 3226 89
= 3124 1544
imp 3228 89
all 3229
imp 3230 89
imp 136 3231
imp 602 3232
imp 2100 3233
= 3109 1512
imp 3235 89
all 3236
imp 3237 89
imp 123 3238
imp 332 3239
imp 1265 3240
all 3241
= 3109 163
imp 3243 89
all 3244
imp 3245 89
imp 123 3246
imp 332 3247
imp 1840 3248
all 3249
all 3250
spec 344 51 2996
spec 3251 17 3252
spec 3242 5 3253
spec 3234 5 3254
mp 1840 2996 2996
intro 3256
intro 3257
mp 1846 2996 3258
intro 3259
dne 3260
mp 1840 3255 3261
= 0 5
imp 3263 89
= 2 17
imp 3265 89
all 3266
imp 3267 89
= 0 1
imp 3269 89
imp 3270 361
imp 112 3271
spec 225 0 2996
spec 3272 5 3273
spec 112 5 2996
mp 3268 3274 3275
= 370 0
refl 5
law 3278
subst 1445 5 0 2996 3279
mul0 17
law 3281
subst 3277 0 5 3280 3282
= 1 462
refl 69
law 3285
subst 3284 69 142 2996 3286
subst 3063 69 0 3283 3287
mp 2283 2996 3288
intro 3289
refl 0
law 3291
subst 206 0 5 2996 3292
mp 1444 3290 3293
intro 3294
mp 3264 3276 3295
mp 332 3262 3296
spec 107 5 2996
mp 3227 3297 3298
mp 3195 3223 3299
= 69 142
imp 3064 3204
spec 125 69 2996
spec 3302 142 3303
mp 3301 3304 2996
mp 3191 3300 3305
mp 3113 3187 3306
mp 620 3106 3307
spec 3100 1 3308
mp 1898 3309 3290
= 142 1
refl 1
law 3312
subst 1877 1 0 2996 3313
subst 3277 0 1 3314 3282
= 1 163
refl 70
law 3317
subst 3316 70 127 2996 3318
subst 3311 70 0 3315 3319
mp 1693 2996 3320
intro 3321
mp 207 3310 3322
= 628 0
imp 3324 1444
= 64 794
imp 3326 89
imp 1296 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3324 89
imp 3333 1305
imp 1265 3334
imp 3335 89
imp 3332 3336
imp 3337 89
imp 3338 89
imp 3325 3339
imp 3340 89
imp 3341 89
imp 2427 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 2554 3347
imp 3348 2558
imp 3349 89
imp 3350 89
all 3351
= 794 0
imp 3353 1444
= 64 827
imp 3355 89
imp 1056 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3353 89
imp 3362 1849
imp 1840 3363
imp 3364 89
imp 3361 3365
imp 3366 89
imp 3367 89
imp 3354 3368
imp 3369 89
imp 3370 89
imp 2129 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 2058 3376
imp 3377 2156
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
spec 2162 285 2996
spec 3382 17 3383
= 1 285
imp 1841 3385
imp 1750 3386
all 3387
imp 3388 89
imp 1265 3389
imp 3390 89
= 1266 0
imp 3392 1444
= 64 2285
imp 3394 89
imp 2360 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3392 89
imp 3401 2372
imp 2326 3402
imp 3403 89
imp 3400 3404
imp 3405 89
imp 3406 89
imp 3393 3407
imp 3408 89
imp 3409 89
imp 2345 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3391 3415
imp 3391 89
imp 3417 206
imp 3418 89
imp 3416 3419
imp 3420 89
imp 3421 89
all 3422
= 2285 0
imp 3424 1444
= 64 2626
imp 3426 89
imp 1056 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3424 89
imp 3433 1849
imp 1840 3434
imp 3435 89
imp 3432 3436
imp 3437 89
imp 3438 89
imp 3425 3439
imp 3440 89
imp 3441 89
imp 2129 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 2058 3447
imp 3448 2156
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
spec 2162 794 2996
spec 3453 127 3454
imp 2856 3395
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3401 2705
imp 2605 3461
imp 3462 89
imp 3460 3463
imp 3464 89
imp 3465 89
imp 3393 3466
imp 3467 89
imp 3468 89
imp 2842 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2896 3474
imp 3475 2910
imp 3476 89
imp 3477 89
all 3478
spec 3453 142 3454
+ 17 142
+ 17 127
= 3481 3482
+ 1 285
+ 1 142
= 3484 3485
= 285 142
imp 3486 3487
+ 1 621
= 3489 13
= 621 5
imp 3490 3491
all 3492
spec 46 142 2996
spec 3493 127 3494
spec 3488 17 3495
+ 127 285
= 3497 1
imp 2623 2283
imp 3324 2283
= 184 1266
imp 3501 89
all 3502
imp 3503 89
imp 3504 2642
all 3505
all 3506
s 794
* 3508 5
s 3509
= 769 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 127
= 17 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
imp 3523 89
imp 3507 3524
imp 3525 89
imp 3526 89
imp 265 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 3327
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3333 2705
imp 2605 3541
imp 3542 89
imp 3540 3543
imp 3544 89
imp 3545 89
imp 3500 3546
imp 3547 89
imp 3548 89
imp 3499 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 2896 3554
imp 2898 1693
imp 3556 89
imp 3555 3557
imp 3558 89
= 827 0
imp 3560 1693
= 64 1266
imp 3562 89
imp 2656 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3560 89
imp 3569 2705
imp 2605 3570
imp 3571 89
imp 3568 3572
imp 3573 89
imp 3574 89
imp 3561 3575
imp 3576 89
imp 3577 89
imp 2624 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 2896 3583
imp 3584 2900
imp 3585 89
* 827 628
= 3587 0
imp 3588 1444
* 1266 794
= 64 3590
imp 3591 89
imp 2856 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3588 89
imp 3598 2705
imp 2605 3599
imp 3600 89
imp 3597 3601
imp 3602 89
imp 3603 89
imp 3589 3604
imp 3605 89
imp 3606 89
imp 2842 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 2896 3612
imp 3613 2910
imp 3614 89
+ 794 1
= 3616 51
imp 3617 89
all 3618
imp 3619 89
imp 3620 1250
= 3590 0
imp 3622 1250
v n13
* 5 3624
s 3625
+ 3626 1
= 3627 291
imp 3628 89
all 3629
imp 3630 89
+ 296 3625
= 142 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3631 3637
imp 3638 89
imp 284 3639
imp 1197 3640
all 3641
all 3642
imp 3643 2186
imp 3644 89
imp 3645 89
imp 265 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
* 2285 827
= 64 3655
imp 3656 89
imp 3654 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 250 794
imp 3663 89
all 3664
imp 3665 89
imp 3622 89
* 794 1
= 3668 5
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3666 3674
imp 3675 89
imp 3662 3676
imp 3677 89
imp 3678 89
imp 3623 3679
imp 3680 89
imp 3681 89
imp 3621 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 2616 3687
imp 2616 89
imp 3689 1444
imp 3690 89
imp 3688 3691
imp 3692 89
imp 3620 2283
imp 3392 2283
imp 3504 3640
all 3696
all 3697
imp 3698 3524
imp 3699 89
imp 3700 89
imp 265 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 3395
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3401 3673
imp 3666 3715
imp 3716 89
imp 3714 3717
imp 3718 89
imp 3719 89
imp 3695 3720
imp 3721 89
imp 3722 89
imp 3694 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 2616 3728
imp 3689 1693
imp 3730 89
imp 3729 3731
imp 3732 89
imp 3620 1444
imp 1010 3640
all 3735
all 3736
imp 3737 1045
imp 3738 89
imp 3739 89
imp 265 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 3356
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3362 3673
imp 3666 3754
imp 3755 89
imp 3753 3756
imp 3757 89
imp 3758 89
imp 3354 3759
imp 3760 89
imp 3761 89
imp 3734 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 2616 3767
imp 3689 206
imp 3769 89
imp 3768 3770
imp 3771 89
= 5 128
imp 3772 3773
imp 3733 3774
imp 3693 3775
= 59 827
imp 3777 89
all 3778
imp 3779 89
= 1 794
imp 1841 3781
imp 3780 3782
all 3783
imp 3784 89
imp 3666 3785
imp 3786 89
+ 827 1
= 3788 51
imp 3789 89
all 3790
imp 3791 89
imp 3792 1693
= 3655 0
imp 3794 1693
v n14
* 5 3796
s 3797
+ 3798 1
= 3799 291
imp 3800 89
all 3801
imp 3802 89
+ 296 3797
= 142 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
imp 284 3811
imp 1309 3812
all 3813
all 3814
imp 3815 1329
imp 3816 89
imp 3817 89
imp 265 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
* 2626 1266
= 64 3827
imp 3828 89
imp 3826 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
= 250 827
imp 3835 89
all 3836
imp 3837 89
imp 3794 89
* 827 1
= 3840 5
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3839 3845
imp 3838 3846
imp 3847 89
imp 3834 3848
imp 3849 89
imp 3850 89
imp 3795 3851
imp 3852 89
imp 3853 89
imp 3793 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3787 3859
imp 3787 89
imp 3861 1250
imp 3862 89
imp 3860 3863
imp 3864 89
imp 3792 1250
imp 3424 1250
imp 1197 3812
all 3868
all 3869
imp 3870 2186
imp 3871 89
imp 3872 89
imp 265 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 3427
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3433 3845
imp 3838 3887
imp 3888 89
imp 3886 3889
imp 3890 89
imp 3891 89
imp 3867 3892
imp 3893 89
imp 3894 89
imp 3866 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3787 3900
imp 3861 1444
imp 3902 89
imp 3901 3903
imp 3904 89
imp 3792 1444
imp 3560 1444
imp 1010 3812
all 3908
all 3909
imp 3910 1045
imp 3911 89
imp 3912 89
imp 265 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 3563
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3569 3845
imp 3838 3927
imp 3928 89
imp 3926 3929
imp 3930 89
imp 3931 89
imp 3907 3932
imp 3933 89
imp 3934 89
imp 3906 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3787 3940
imp 3861 206
imp 3942 89
imp 3941 3943
imp 3944 89
imp 3945 2873
imp 3905 3946
imp 3865 3947
all 3948
= 59 1266
imp 3950 89
all 3951
imp 3952 89
= 1 827
imp 1841 3954
imp 3953 3955
all 3956
imp 3957 89
imp 3838 3958
imp 3959 89
+ 1266 1
= 3961 51
imp 3962 89
all 3963
imp 3964 89
imp 3965 1693
= 3827 0
imp 3967 1693
v n15
* 5 3969
s 3970
+ 3971 1
= 3972 291
imp 3973 89
all 3974
imp 3975 89
+ 296 3970
= 142 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 284 3984
imp 1309 3985
all 3986
all 3987
imp 3988 1329
imp 3989 89
imp 3990 89
imp 265 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
* 3624 2285
= 64 4000
imp 4001 89
imp 3999 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
= 250 1266
imp 4008 89
all 4009
imp 4010 89
imp 3967 89
* 1266 1
= 4013 5
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4011 4019
imp 4020 89
imp 4007 4021
imp 4022 89
imp 4023 89
imp 3968 4024
imp 4025 89
imp 4026 89
imp 3966 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 3960 4032
imp 3960 89
imp 4034 1250
imp 4035 89
imp 4033 4036
imp 4037 89
imp 3965 1250
= 2626 0
imp 4040 1250
imp 1197 3985
all 4042
all 4043
imp 4044 2186
imp 4045 89
imp 4046 89
imp 265 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
= 64 3624
imp 4056 89
imp 4055 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4040 89
imp 4063 4018
imp 4011 4064
imp 4065 89
imp 4062 4066
imp 4067 89
imp 4068 89
imp 4041 4069
imp 4070 89
imp 4071 89
imp 4039 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 3960 4077
imp 4034 1444
imp 4079 89
imp 4078 4080
imp 4081 89
imp 3965 1444
imp 1010 3985
all 4084
all 4085
imp 4086 1045
imp 4087 89
imp 4088 89
imp 265 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 3395
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 3401 4018
imp 4011 4103
imp 4104 89
imp 4102 4105
imp 4106 89
imp 4107 89
imp 3393 4108
imp 4109 89
imp 4110 89
imp 4083 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 3960 4116
imp 4034 206
imp 4118 89
imp 4117 4119
imp 4120 89
imp 4121 2873
imp 4082 4122
imp 4038 4123
all 4124
all 4125
= 59 2285
imp 4127 89
all 4128
imp 4129 89
= 1 1266
imp 1841 4131
imp 4130 4132
all 4133
imp 4134 89
imp 4011 4135
imp 4136 89
+ 2285 1
= 4138 51
imp 4139 89
all 4140
imp 4141 89
imp 4142 1693
* 3624 142
= 4144 0
imp 4145 1693
v n16
* 5 4147
s 4148
+ 4149 1
= 4150 291
imp 4151 89
all 4152
imp 4153 89
+ 296 4148
= 142 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
imp 284 4162
imp 1309 4163
all 4164
all 4165
imp 4166 1329
imp 4167 89
imp 4168 89
imp 265 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
* 3796 285
= 64 4178
imp 4179 89
imp 4177 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
= 250 2285
imp 4186 89
all 4187
imp 4188 89
imp 4145 89
* 2285 1
= 4191 5
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4189 4197
imp 4198 89
imp 4185 4199
imp 4200 89
imp 4201 89
imp 4146 4202
imp 4203 89
imp 4204 89
imp 4143 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4137 4210
imp 4137 89
imp 4212 1250
imp 4213 89
imp 4211 4214
imp 4215 89
imp 4142 1250
= 3624 0
imp 4218 1250
imp 1197 4163
all 4220
all 4221
imp 4222 2186
imp 4223 89
imp 4224 89
imp 265 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
= 64 3796
imp 4234 89
imp 4233 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4218 89
imp 4241 4196
imp 4189 4242
imp 4243 89
imp 4240 4244
imp 4245 89
imp 4246 89
imp 4219 4247
imp 4248 89
imp 4249 89
imp 4217 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4137 4255
imp 4212 1444
imp 4257 89
imp 4256 4258
imp 4259 89
imp 4142 1444
imp 1010 4163
all 4262
all 4263
imp 4264 1045
imp 4265 89
imp 4266 89
imp 265 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 2362
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 2327 4196
imp 4189 4281
imp 4282 89
imp 4280 4283
imp 4284 89
imp 4285 89
imp 2346 4286
imp 4287 89
imp 4288 89
imp 4261 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4137 4294
imp 4212 206
imp 4296 89
imp 4295 4297
imp 4298 89
imp 4299 2873
imp 4260 4300
imp 4216 4301
all 4302
all 4303
all 4304
imp 207 4305
imp 3569 4306
= 59 2626
imp 4308 89
all 4309
imp 4310 89
= 1 2285
imp 1841 4312
imp 4311 4313
all 4314
imp 4315 89
imp 4189 4316
imp 4317 89
+ 2626 1
= 4319 51
imp 4320 89
all 4321
imp 4322 89
imp 4323 1693
v n17
* 5 4325
s 4326
+ 4327 1
= 4328 291
imp 4329 89
all 4330
imp 4331 89
+ 296 4326
= 142 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 284 4340
imp 1309 4341
all 4342
all 4343
imp 4344 1329
imp 4345 89
imp 4346 89
imp 265 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 2800
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
= 250 2626
imp 4361 89
all 4362
imp 4363 89
* 2626 1
= 4365 5
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 2769 4370
imp 4364 4371
imp 4372 89
imp 4360 4373
imp 4374 89
imp 4375 89
imp 2798 4376
imp 4377 89
imp 4378 89
imp 4324 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4318 4384
imp 4318 89
imp 4386 1250
imp 4387 89
imp 4385 4388
imp 4389 89
imp 4323 1250
imp 1197 4341
all 4392
all 4393
imp 4394 2186
imp 4395 89
imp 4396 89
imp 265 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 2822
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 2618 4370
imp 4364 4411
imp 4412 89
imp 4410 4413
imp 4414 89
imp 4415 89
imp 2820 4416
imp 4417 89
imp 4418 89
imp 4391 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4318 4424
imp 4386 1444
imp 4426 89
imp 4425 4427
imp 4428 89
imp 4323 1444
imp 1010 4341
all 4431
all 4432
imp 4433 1045
imp 4434 89
imp 4435 89
imp 265 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 2362
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 2327 4370
imp 4364 4450
imp 4451 89
imp 4449 4452
imp 4453 89
imp 4454 89
imp 2346 4455
imp 4456 89
imp 4457 89
imp 4430 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4318 4463
imp 4386 206
imp 4465 89
imp 4464 4466
imp 4467 89
imp 4468 2873
imp 4429 4469
imp 4390 4470
all 4471
all 4472
all 4473
imp 207 4474
imp 1898 4475
all 4476
spec 2922 285 2996
spec 4477 794 4478
spec 4307 621 4479
= 0 794
= 328 827
imp 4482 89
all 4483
imp 4484 89
imp 361 3270
spec 204 0 2996
spec 4486 794 4487
= 328 249
imp 4489 89
all 4490
imp 4491 89
imp 1876 361
imp 4492 4493
imp 123 361
imp 332 4495
all 4496
spec 140 51 2996
spec 4497 249 4498
spec 4494 794 4499
spec 117 51 2996
mp 4492 4500 4501
mp 3838 2996 2996
intro 4503
intro 4504
mp 3959 2996 4505
intro 4506
dne 4507
mp 3838 4502 4508
mp 4485 4488 4509
refl 794
law 4511
subst 3954 794 0 2996 4512
mp 4481 4510 4513
intro 4514
mp 3362 4480 4515
= 1266 1
* 794 621
= 3840 0
refl 621
law 4520
subst 2610 621 0 2996 4521
mul0 794
law 4523
subst 4519 0 621 4522 4524
= 1 3587
refl 4518
law 4527
subst 4526 4518 827 2996 4528
subst 4517 4518 0 4525 4529
mp 3560 2996 4530
intro 4531
mp 3075 4516 4532
spec 4126 1 4533
spec 3949 17 4534
spec 3776 127 4535
imp 1444 1250
= 64 17
imp 4538 89
imp 3654 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 1898 3673
imp 3666 4545
imp 4546 89
imp 4544 4547
imp 4548 89
imp 4549 89
imp 4537 4550
imp 4551 89
imp 4552 89
imp 3621 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 2616 4558
imp 4559 3691
imp 4560 89
subst 4561 827 4518 4529 2996
mp 3615 4536 4562
mp 3586 4563 2996
mp 3559 4564 2996
imp 2695 3427
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 3433 2705
imp 2605 4571
imp 4572 89
imp 4570 4573
imp 4574 89
imp 4575 89
imp 3867 4576
imp 4577 89
imp 4578 89
imp 2681 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 2896 4584
imp 4585 2905
imp 4586 89
imp 3620 1693
imp 4040 1693
imp 1309 3640
all 4590
all 4591
imp 4592 1329
imp 4593 89
imp 4594 89
imp 265 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 4057
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4063 3673
imp 3666 4609
imp 4610 89
imp 4608 4611
imp 4612 89
imp 4613 89
imp 4589 4614
imp 4615 89
imp 4616 89
imp 4588 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 2616 4622
imp 3689 1250
imp 4624 89
imp 4623 4625
imp 4626 89
imp 3748 3427
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 3433 3673
imp 3666 4633
imp 4634 89
imp 4632 4635
imp 4636 89
imp 4637 89
imp 3425 4638
imp 4639 89
imp 4640 89
imp 3734 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 2616 4646
imp 4647 3770
imp 4648 89
imp 4649 1656
imp 4627 4650
imp 2616 4651
imp 3881 4235
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4241 3845
imp 3838 4658
imp 4659 89
imp 4657 4660
imp 4661 89
imp 4662 89
imp 4219 4663
imp 4664 89
imp 4665 89
imp 3866 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 3787 4671
imp 4672 3903
imp 4673 89
imp 4040 1444
imp 3921 4057
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4063 3845
imp 3838 4681
imp 4682 89
imp 4680 4683
imp 4684 89
imp 4685 89
imp 4675 4686
imp 4687 89
imp 4688 89
imp 3906 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 3787 4694
imp 4695 3943
imp 4696 89
imp 4697 119
imp 4674 4698
imp 3787 4699
all 4700
= 3796 0
imp 4702 1250
= 64 3969
imp 4704 89
imp 2462 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4702 89
imp 4711 2105
imp 2100 4712
imp 4713 89
imp 4710 4714
imp 4715 89
imp 4716 89
imp 4703 4717
imp 4718 89
imp 4719 89
imp 2450 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 1847 4725
imp 4726 2485
imp 4727 89
imp 4218 1444
imp 1241 4235
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4241 2105
imp 2100 4735
imp 4736 89
imp 4734 4737
imp 4738 89
imp 4739 89
imp 4729 4740
imp 4741 89
imp 4742 89
imp 2090 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 1847 4748
imp 4749 2506
imp 4750 89
imp 4751 119
imp 4728 4752
imp 1847 4753
all 4754
all 4755
spec 4756 285 2996
spec 4701 5 4757
spec 4652 1 4758
mp 2896 4759 2996
mp 4587 4760 2996
mp 3477 4761 2996
subst 1656 1 3482 4565 4762
imp 2623 2617
imp 3353 2617
= 184 2285
imp 4766 89
all 4767
imp 4768 89
imp 4769 2642
all 4770
all 4771
s 827
* 4773 5
s 4774
= 769 4775
imp 4776 89
all 4777
imp 4778 89
* 1 4775
+ 4780 127
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4779 4786
imp 4787 89
imp 4788 89
imp 4772 4789
imp 4790 89
imp 4791 89
imp 265 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 3356
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 3362 2705
imp 2605 4806
imp 4807 89
imp 4805 4808
imp 4809 89
imp 4810 89
imp 4765 4811
imp 4812 89
imp 4813 89
imp 4764 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 2896 4819
imp 2898 2283
imp 4821 89
imp 4820 4822
imp 4823 89
* 827 794
= 4825 0
imp 4826 1250
* 1266 827
= 64 4828
imp 4829 89
imp 2695 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4826 89
imp 4836 2705
imp 2605 4837
imp 4838 89
imp 4835 4839
imp 4840 89
imp 4841 89
imp 4827 4842
imp 4843 89
imp 4844 89
imp 2681 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 2896 4850
imp 4851 2905
imp 4852 89
= 4828 0
imp 4854 1693
* 2285 1266
= 64 4856
imp 4857 89
imp 4603 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4854 89
imp 4864 3673
imp 3666 4865
imp 4866 89
imp 4863 4867
imp 4868 89
imp 4869 89
imp 4855 4870
imp 4871 89
imp 4872 89
imp 4588 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 2616 4878
imp 4879 4625
imp 4880 89
imp 3748 3563
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 3569 3673
imp 3666 4887
imp 4888 89
imp 4886 4889
imp 4890 89
imp 4891 89
imp 3907 4892
imp 4893 89
imp 4894 89
imp 3734 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 2616 4900
imp 4901 3770
imp 4902 89
= 17 128
imp 4903 4904
imp 3733 4905
imp 4881 4906
imp 3792 2283
= 4856 0
imp 4909 2283
imp 3504 3812
all 4911
all 4912
imp 4913 3524
imp 4914 89
imp 4915 89
imp 265 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
* 2626 2285
= 64 4925
imp 4926 89
imp 4924 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4909 89
imp 4933 3845
imp 3838 4934
imp 4935 89
imp 4932 4936
imp 4937 89
imp 4938 89
imp 4910 4939
imp 4940 89
imp 4941 89
imp 4908 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 3787 4947
imp 3861 1693
imp 4949 89
imp 4948 4950
imp 4951 89
imp 3921 3395
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 3401 3845
imp 3838 4958
imp 4959 89
imp 4957 4960
imp 4961 89
imp 4962 89
imp 3393 4963
imp 4964 89
imp 4965 89
imp 3906 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 3787 4971
imp 4972 3943
imp 4973 89
= 127 8
imp 4974 4975
imp 3905 4976
imp 4952 4977
all 4978
= 4925 0
imp 4980 1693
* 3624 2626
= 64 4982
imp 4983 89
imp 3999 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4980 89
imp 4990 4018
imp 4011 4991
imp 4992 89
imp 4989 4993
imp 4994 89
imp 4995 89
imp 4981 4996
imp 4997 89
imp 4998 89
imp 3966 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 3960 5004
imp 5005 4036
imp 5006 89
imp 4097 3427
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 3433 4018
imp 4011 5013
imp 5014 89
imp 5012 5015
imp 5016 89
imp 5017 89
imp 3425 5018
imp 5019 89
imp 5020 89
imp 4083 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 3960 5026
imp 5027 4119
imp 5028 89
imp 5029 2873
imp 4082 5030
imp 5007 5031
all 5032
all 5033
spec 4307 628 4479
mp 3362 5035 4515
= 2285 1
* 794 628
refl 628
law 5039
subst 3781 628 0 2996 5040
subst 4519 0 628 5041 4524
= 1 4825
refl 5038
law 5044
subst 5043 5038 1266 2996 5045
subst 5037 5038 0 5042 5046
mp 3392 2996 5047
intro 5048
mp 3333 5036 5049
spec 5034 5 5050
spec 4979 17 5051
spec 4907 142 5052
imp 1444 1693
imp 4603 4539
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 4547
imp 5060 89
imp 5061 89
imp 5054 5062
imp 5063 89
imp 5064 89
imp 4588 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 2616 5070
imp 5071 4625
imp 5072 89
subst 5073 1266 5038 5046 2996
mp 4853 5053 5074
mp 3586 5075 2996
mp 4824 5076 2996
subst 1445 5 3481 5077 3279
subst 3498 5 3482 4763 5078
mp 3483 3496 5079
mp 3062 2996 5080
intro 5081
gen 5082
mp 3479 3480 5083
intro 5084
dne 5085
mp 3058 2996 5086
intro 5087
gen 5088
mp 3423 3455 5089
intro 5090
dne 5091
mp 37 2996 5092
intro 5093
gen 5094
mp 3352 3384 5095
intro 5096
dne 5097
intro 5098
intro 5099
intro 5100
gen 5101
gen 5102
gen 5103
mp 2990 3323 5104
subst 3065 5 1 5105 3286
subst 3064 70 127 2996 5106
subst 3063 69 127 5107 3287
mp 3062 2996 5108
intro 5109
gen 5110
mp 3061 2996 5111
intro 5112
dne 5113
mp 3058 2996 5114
intro 5115
gen 5116
mp 524 2996 5117
intro 5118
dne 5119
intro 5120
imp 1056 2362
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 2327 1849
imp 1840 5127
imp 5128 89
imp 5126 5129
imp 5130 89
imp 5131 89
imp 2346 5132
imp 5133 89
imp 5134 89
imp 2129 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 2058 5140
imp 5141 2156
imp 5142 89
imp 5143 89
all 5144
imp 2617 1444
imp 1056 2822
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 2618 1849
imp 1840 5152
imp 5153 89
imp 5151 5154
imp 5155 89
imp 5156 89
imp 5146 5157
imp 5158 89
imp 5159 89
imp 2129 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 2058 5165
imp 5166 2156
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
spec 2162 17 2996
spec 5171 1 5172
imp 3061 89
imp 2508 89
all 5175
spec 5171 5 5172
imp 1296 2822
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 2618 1305
imp 1265 5183
imp 5184 89
imp 5182 5185
imp 5186 89
imp 5187 89
imp 5146 5188
imp 5189 89
imp 5190 89
imp 2427 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 2554 5196
imp 5197 2558
imp 5198 89
imp 5199 361
all 5200
imp 3066 1444
imp 1056 3069
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 3075 1849
imp 1840 5208
imp 5209 89
imp 5207 5210
imp 5211 89
imp 5212 89
imp 5202 5213
imp 5214 89
imp 5215 89
imp 2129 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 2058 5221
imp 5222 2156
imp 5223 89
imp 5224 361
all 5225
imp 5226 481
spec 2406 127 2996
spec 5227 17 5228
imp 2197 2822
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 5185
imp 5235 89
imp 5236 89
imp 2820 5237
imp 5238 89
imp 5239 89
imp 2169 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 2554 5245
imp 2556 1444
imp 5247 89
imp 5246 5248
imp 5249 89
imp 3066 1693
imp 2315 3069
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 3075 2372
imp 2326 5257
imp 5258 89
imp 5256 5259
imp 5260 89
imp 5261 89
imp 5251 5262
imp 5263 89
imp 5264 89
imp 2282 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 3391 5270
imp 3417 1250
imp 5272 89
imp 5271 5273
imp 5274 89
imp 2360 3069
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 5259
imp 5281 89
imp 5282 89
imp 5202 5283
imp 5284 89
imp 5285 89
imp 2345 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 3391 5291
imp 5292 3419
imp 5293 89
imp 5294 1656
imp 5275 5295
imp 3324 1250
imp 2695 3327
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 3543
imp 5303 89
imp 5304 89
imp 5297 5305
imp 5306 89
imp 5307 89
imp 2681 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 2896 5313
imp 5314 2905
imp 5315 89
imp 2856 3327
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 3543
imp 5322 89
imp 5323 89
imp 3325 5324
imp 5325 89
imp 5326 89
imp 2842 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 2896 5332
imp 5333 2910
imp 5334 89
imp 5335 119
imp 5316 5336
all 5337
imp 3353 1250
imp 2462 3356
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 3362 2105
imp 2100 5345
imp 5346 89
imp 5344 5347
imp 5348 89
imp 5349 89
imp 5339 5350
imp 5351 89
imp 5352 89
imp 2450 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 1847 5358
imp 5359 2485
imp 5360 89
imp 1241 3356
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 5347
imp 5367 89
imp 5368 89
imp 3354 5369
imp 5370 89
imp 5371 89
imp 2090 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 1847 5377
imp 5378 2506
imp 5379 89
imp 5380 119
imp 5361 5381
all 5382
all 5383
spec 2513 142 2996
spec 5384 127 5385
spec 5338 5 5386
spec 5296 1 5387
mp 5250 5388 2996
mp 5199 5389 2996
imp 2168 1693
imp 1340 3069
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 3075 1305
imp 1265 5397
imp 5398 89
imp 5396 5399
imp 5400 89
imp 5401 89
imp 5251 5402
imp 5403 89
imp 5404 89
imp 5391 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 2554 5410
imp 2556 1250
imp 5412 89
imp 5411 5413
imp 5414 89
imp 2281 2283
imp 3504 2301
all 5417
all 5418
imp 5419 3524
imp 5420 89
imp 5421 89
imp 265 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 3327
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 3333 2372
imp 2326 5436
imp 5437 89
imp 5435 5438
imp 5439 89
imp 5440 89
imp 3500 5441
imp 5442 89
imp 5443 89
imp 5416 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 3391 5449
imp 3417 1693
imp 5451 89
imp 5450 5452
imp 5453 89
= 127 1
imp 5294 5455
imp 5454 5456
imp 3391 5457
imp 2695 3356
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 4808
imp 5464 89
imp 5465 89
imp 5339 5466
imp 5467 89
imp 5468 89
imp 2681 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 2896 5474
imp 5475 2905
imp 5476 89
imp 5477 5336
imp 2896 5478
all 5479
imp 3560 1250
imp 2462 3563
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 3569 2105
imp 2100 5487
imp 5488 89
imp 5486 5489
imp 5490 89
imp 5491 89
imp 5481 5492
imp 5493 89
imp 5494 89
imp 2450 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 1847 5500
imp 5501 2485
imp 5502 89
imp 5503 5381
imp 1847 5504
all 5505
all 5506
spec 5507 127 2996
spec 5480 17 5508
spec 5458 5 5509
mp 2554 5510 2996
mp 5415 5511 2996
mp 5250 5512 2996
imp 2360 3327
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 5438
imp 5519 89
imp 5520 89
imp 3325 5521
imp 5522 89
imp 5523 89
imp 2345 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 3391 5529
imp 5530 3419
imp 5531 89
imp 5532 361
= 1546 621
imp 5534 89
all 5535
imp 5536 89
imp 3379 361
all 5538
imp 2889 5539
imp 3075 5540
imp 1883 5541
spec 2590 285 2996
spec 5542 127 5543
mp 2554 5544 2996
mp 2618 5545 2996
mp 5537 5546 2996
spec 5533 17 5547
mp 5415 5548 2996
subst 361 17 5 5513 5549
subst 361 5 1 5390 5550
intro 5551
gen 5552
mp 5201 5229 5553
mp 1746 2996 5554
intro 5555
gen 5556
mp 5176 5177 5557
intro 5558
dne 5559
mp 5174 2996 5560
intro 5561
gen 5562
mp 5145 5173 5563
intro 5564
dne 5565
mp 397 5121 5566
intro 5567
mp 525 2996 2996
intro 5569
intro 5570
mp 3052 2996 5571
intro 5572
dne 5573
mp 525 5568 5574
intro 5575
mp 1883 2996 2996
intro 5577
intro 5578
mp 3052 2996 5579
intro 5580
dne 5581
mp 1883 5576 5582
intro 5583
mp 3053 5584 2996
mp 37 2996 5585
intro 5586
gen 5587
mp 3055 3057 5588
intro 5589
dne 5590
mp 119 2996 5591
intro 5592
spec 2084 1 2996
mp 1841 5594 2996
spec 4486 1 4487
imp 481 5226
imp 2327 5597
imp 1883 5598
spec 2590 127 2996
spec 5599 17 5600
mp 1847 5601 2996
mp 2138 5602 2996
mp 1746 5603 2996
spec 5200 1 5604
mp 2508 5605 2996
mp 361 5596 5606
imp 5199 1656
imp 5415 5608
imp 2554 5609
imp 2281 1250
imp 1197 2301
all 5612
all 5613
imp 5614 2186
imp 5615 89
imp 5616 89
imp 265 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 3327
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 5438
imp 5631 89
imp 5632 89
imp 5297 5633
imp 5634 89
imp 5635 89
imp 5611 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 3391 5641
imp 3417 1444
imp 5643 89
imp 5642 5644
imp 5645 89
imp 5294 119
imp 5646 5647
imp 3391 5648
all 5649
imp 1241 3327
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 3333 2105
imp 2100 5656
imp 5657 89
imp 5655 5658
imp 5659 89
imp 5660 89
imp 3325 5661
imp 5662 89
imp 5663 89
imp 2090 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 1847 5669
imp 5670 2506
imp 5671 89
imp 5672 119
imp 5361 5673
imp 1847 5674
all 5675
all 5676
spec 5677 17 2996
spec 5650 5 5678
spec 5610 1 5679
mp 1847 5680 2996
mp 2985 5681 2996
mp 2508 5682 2996
imp 2931 1250
imp 2462 2934
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 2940 2105
imp 2100 5690
imp 5691 89
imp 5689 5692
imp 5693 89
imp 5694 89
imp 5684 5695
imp 5696 89
imp 5697 89
imp 2450 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 1847 5703
imp 5704 2485
imp 5705 89
imp 1296 2934
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 2940 1305
imp 1265 5712
imp 5713 89
imp 5711 5714
imp 5715 89
imp 5716 89
imp 2932 5717
imp 5718 89
imp 5719 89
imp 2427 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 2554 5725
imp 5726 2558
imp 5727 89
imp 5728 206
spec 2962 17 2996
spec 5729 5 5730
imp 1340 4539
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 1898 1305
imp 1265 5737
imp 5738 89
imp 5736 5739
imp 5740 89
imp 5741 89
imp 5054 5742
imp 5743 89
imp 5744 89
imp 5391 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 2554 5750
imp 5751 5413
imp 5752 89
subst 5753 142 51 2996 2996
mp 5706 5731 5754
subst 1445 5 0 5755 3279
subst 3269 5 1 5683 5756
mp 3269 5607 5757
mp 89 2996 5758
intro 5759
gen 5760
mp 5176 5177 5761
intro 5762
dne 5763
mp 89 2996 5764
intro 5765
gen 5766
mp 5145 5173 5767
intro 5768
dne 5769
intro 5770
mp 397 2996 2996
intro 5772
intro 5773
mp 2079 2996 5774
intro 5775
dne 5776
mp 397 5771 5777
intro 5778
mp 2079 2996 5579
intro 5780
dne 5781
mp 1883 5779 5782
intro 5783
mp 2080 5784 2996
mp 89 2996 5785
intro 5786
gen 5787
mp 2082 5595 5788
intro 5789
dne 5790
intro 5791
dne 5792
subst 1877 1 51 5793 3313
subst 1656 51 1 5794 2996
mp 119 2996 5795
intro 5796
mp 1985 5593 5797
intro 5798
dne 5799
intro 5800
intro 5801
intro 5802
gen 5803
intro 5804
imp 1608 2994
spec 5806 1 2996
imp 136 201
imp 844 5808
spec 3039 5 3040
spec 5809 17 5810
mp 349 5811 2996
= 769 6
imp 5813 89
all 5814
imp 5815 89
imp 5816 136
spec 247 5 2996
spec 5817 17 5818
mp 690 5819 2996
mp 488 5812 5820
mp 532 5807 5821
intro 5822
gen 5823
mp 2999 5805 5824
intro 5825
gen 5826
intro 5827
gen 5828
mp 3018 3051 5829
mp 3000 3015 5830
mp 2995 2997 5831
intro 5832
mp 2155 2996 2996
intro 5834
intro 5835
mp 2959 2996 5836
intro 5837
dne 5838
mp 2154 5839 2996
mp 206 2996 5840
intro 5841
imp 1241 2934
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 5692
imp 5848 89
imp 5849 89
imp 2932 5850
imp 5851 89
imp 5852 89
imp 2090 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 206
spec 2956 5 2996
spec 5859 1 5860
mp 2958 2996 2996
intro 5862
intro 5863
mp 2959 2996 5864
intro 5865
dne 5866
mp 2058 5867 2996
mp 2954 5861 5868
mp 206 2996 5869
intro 5870
mp 2154 5842 5871
intro 5872
dne 5873
intro 5874
gen 5875
gen 5876
mp 2963 5833 5877
intro 5878
= 8 51
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 1796 89
spec 2396 1 2996
spec 2395 51 5886
spec 125 1 2996
spec 124 51 5888
spec 1871 1 2996
mp 1796 5890 2996
mp 979 5889 5891
mp 5883 2996 5892
intro 5893
mp 5885 5887 5894
mp 2956 2996 5895
intro 5896
spec 2929 1 2996
spec 2928 51 5898
mp 5883 5899 2996
mp 2956 2996 5900
intro 5901
mp 5884 5897 5902
intro 5903
dne 5904
gen 5905
mp 2957 5879 5906
intro 5907
imp 2423 2169
imp 2383 2345
all 5910
imp 2856 2091
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 1251 2705
imp 2605 5917
imp 5918 89
imp 5916 5919
imp 5920 89
imp 5921 89
imp 1604 5922
imp 5923 89
imp 5924 89
imp 2842 5925
imp 5926 89
imp 5927 2842
all 5928
all 5929
spec 2275 127 2996
spec 5930 17 5931
spec 5911 5 5932
spec 5909 1 5933
mp 2116 5934 2996
mp 2089 5935 2996
mp 1444 2996 5936
intro 5937
gen 5938
mp 2118 2996 5939
intro 5940
dne 5941
intro 5942
gen 5943
intro 5944
gen 5945
gen 5946
mp 2930 5908 5947
intro 5948
= 1 18
= 13 0
mp 2904 2996 2996
intro 5952
intro 5953
mp 2906 2996 5954
intro 5955
dne 5956
mp 2898 5957 2996
subst 1445 5 0 5958 3279
= 2 0
mp 2909 2996 2996
intro 5961
intro 5962
mp 2911 2996 5963
intro 5964
dne 5965
mp 2898 5966 2996
subst 1877 1 0 5967 3313
add0 0
law 5969
subst 5960 0 1 5968 5970
subst 5951 0 5 5959 5971
refl 8
law 5973
subst 5950 8 0 5972 5974
mp 2899 2996 2996
intro 5976
intro 5977
mp 2901 2996 5978
intro 5979
dne 5980
mp 2898 5981 2996
subst 5455 0 8 5975 5982
mp 2873 2996 5983
intro 5984
= 2761 0
imp 5986 2283
* 628 621
= 64 5988
imp 5989 89
imp 3709 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5986 89
imp 5996 3673
imp 3666 5997
imp 5998 89
imp 5995 5999
imp 6000 89
imp 6001 89
imp 5987 6002
imp 6003 89
imp 6004 89
imp 3694 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 4603 3069
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 3075 3673
imp 3666 6016
imp 6017 89
imp 6015 6018
imp 6019 89
imp 6020 89
imp 5251 6021
imp 6022 89
imp 6023 89
imp 4588 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 3748 2822
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 2618 3673
imp 3666 6035
imp 6036 89
imp 6034 6037
imp 6038 89
imp 6039 89
imp 5146 6040
imp 6041 89
imp 6042 89
imp 3734 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
= 127 25
imp 6048 6049
imp 6029 6050
imp 6010 6051
imp 3792 2617
= 5988 0
imp 6054 2617
imp 4769 3812
all 6056
all 6057
imp 6058 4789
imp 6059 89
imp 6060 89
imp 265 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 64 5038
imp 6070 89
imp 6069 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6054 89
imp 6077 3845
imp 3838 6078
imp 6079 89
imp 6076 6080
imp 6081 89
imp 6082 89
imp 6055 6083
imp 6084 89
imp 6085 89
imp 6053 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 3881 3327
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 3333 3845
imp 3838 6097
imp 6098 89
imp 6096 6099
imp 6100 89
imp 6101 89
imp 5297 6102
imp 6103 89
imp 6104 89
imp 3866 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 3921 3069
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 3075 3845
imp 3838 6116
imp 6117 89
imp 6115 6118
imp 6119 89
imp 6120 89
imp 5202 6121
imp 6122 89
imp 6123 89
imp 3906 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
= 142 8
imp 6129 6130
imp 6110 6131
imp 6091 6132
all 6133
= 5038 0
imp 6135 1693
= 64 4825
imp 6137 89
imp 3999 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6135 89
imp 6144 4018
imp 4011 6145
imp 6146 89
imp 6143 6147
imp 6148 89
imp 6149 89
imp 6136 6150
imp 6151 89
imp 6152 89
imp 3966 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 4055 3356
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 3362 4018
imp 4011 6164
imp 6165 89
imp 6163 6166
imp 6167 89
imp 6168 89
imp 5339 6169
imp 6170 89
imp 6171 89
imp 4039 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 4097 3327
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 3333 4018
imp 4011 6183
imp 6184 89
imp 6182 6185
imp 6186 89
imp 6187 89
imp 3325 6188
imp 6189 89
imp 6190 89
imp 4083 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 2873
imp 6177 6197
imp 6158 6198
all 6199
all 6200
* 827 142
= 6202 0
imp 6203 1693
* 1266 285
= 64 6205
imp 6206 89
imp 4177 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6203 89
imp 6213 4196
imp 4189 6214
imp 6215 89
imp 6212 6216
imp 6217 89
imp 6218 89
imp 6204 6219
imp 6220 89
imp 6221 89
imp 4143 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 4233 3563
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 3569 4196
imp 4189 6233
imp 6234 89
imp 6232 6235
imp 6236 89
imp 6237 89
imp 5481 6238
imp 6239 89
imp 6240 89
imp 4217 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 4294 2873
imp 6246 6247
imp 6227 6248
all 6249
all 6250
all 6251
imp 207 6252
imp 2618 6253
imp 2616 6254
imp 4463 2873
imp 4424 6256
imp 4384 6257
all 6258
all 6259
all 6260
imp 207 6261
imp 1898 6262
imp 3787 6263
all 6264
spec 2884 285 2996
spec 6265 142 6266
spec 6255 127 6267
mp 2896 6268 2996
mp 2327 6269 2996
mp 2138 6270 2996
spec 6201 17 6271
spec 6134 5 6272
spec 6052 1 6273
mp 2897 2996 2996
intro 6275
intro 6276
mp 2901 2996 6277
intro 6278
dne 6279
mp 2896 6280 2996
mp 2819 6274 6281
mp 2903 2996 2996
intro 6283
intro 6284
mp 2906 2996 6285
intro 6286
dne 6287
mp 2896 6288 2996
mp 2841 6282 6289
mp 2908 2996 2996
intro 6291
intro 6292
mp 2911 2996 6293
intro 6294
dne 6295
mp 2896 6296 2996
mp 2872 6290 6297
mp 2873 2996 6298
intro 6299
mp 2898 5985 6300
intro 6301
dne 6302
intro 6303
intro 6304
intro 6305
gen 6306
gen 6307
gen 6308
intro 6309
intro 6310
gen 6311
gen 6312
gen 6313
mp 2923 5949 6314
intro 6315
= 127 18
imp 3654 2822
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 6037
imp 6323 89
imp 6324 89
imp 2820 6325
imp 6326 89
imp 6327 89
imp 3621 6328
imp 6329 89
imp 6330 89
all 6331
= 142 2717
imp 6135 1444
imp 4097 6138
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 6147
imp 6340 89
imp 6341 89
imp 6334 6342
imp 6343 89
imp 6344 89
imp 4083 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
+ 142 127
= 1 6351
imp 6350 6352
imp 3620 2718
imp 5986 2718
imp 2727 3640
all 6356
all 6357
imp 6358 2748
imp 6359 89
imp 6360 89
imp 265 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
= 2760 5988
imp 6370 89
imp 6369 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
= 3668 69
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 5996 6381
imp 3666 6382
imp 6383 89
imp 6376 6384
imp 6385 89
imp 6386 89
imp 6355 6387
imp 6388 89
imp 6389 89
imp 6354 6390
imp 6391 89
= 6351 0
imp 3792 6393
imp 6054 6393
+ 1266 827
= 184 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 3812
all 6401
all 6402
+ 794 628
s 6404
* 6405 5
s 6406
= 769 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 127
= 17 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
imp 6420 89
imp 6403 6421
imp 6422 89
imp 6423 89
imp 265 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 6071
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 6080
imp 6438 89
imp 6439 89
imp 6395 6440
imp 6441 89
imp 6442 89
imp 6394 6443
imp 6444 89
imp 4826 1444
imp 4275 4830
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 4836 4196
imp 4189 6452
imp 6453 89
imp 6451 6454
imp 6455 89
imp 6456 89
imp 6446 6457
imp 6458 89
imp 6459 89
imp 4261 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
+ 285 142
= 1 6466
imp 6465 6467
all 6468
imp 6445 6469
imp 4854 1444
imp 4444 4858
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 4864 4370
imp 4364 6477
imp 6478 89
imp 6476 6479
imp 6480 89
imp 6481 89
imp 6471 6482
imp 6483 89
imp 6484 89
imp 4430 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 1445
all 6491
imp 6347 6492
all 6493
imp 4275 2091
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 1251 4196
imp 4189 6500
imp 6501 89
imp 6499 6502
imp 6503 89
imp 6504 89
imp 1604 6505
imp 6506 89
imp 6507 89
imp 4261 6508
imp 6509 89
+ 3624 1
= 6511 51
imp 6512 89
all 6513
imp 6514 89
imp 6515 1444
v n18
* 5 6517
s 6518
+ 6519 1
= 6520 291
imp 6521 89
all 6522
imp 6523 89
+ 296 6518
= 142 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6524 6530
imp 6531 89
imp 284 6532
imp 1010 6533
all 6534
all 6535
imp 6536 1045
imp 6537 89
imp 6538 89
imp 265 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 2362
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 250 3624
imp 6553 89
all 6554
imp 6555 89
* 3624 1
= 6557 5
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 2327 6562
imp 6556 6563
imp 6564 89
imp 6552 6565
imp 6566 89
imp 6567 89
imp 2346 6568
imp 6569 89
imp 6570 89
imp 6516 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 1445
all 6577
imp 6510 6578
all 6579
all 6580
spec 2600 628 2996
spec 6581 2761 6582
spec 6494 2717 6583
spec 6470 59 6584
= 2198 628
imp 6586 89
imp 4603 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
= 3668 17
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 3075 6597
imp 3666 6598
imp 6599 89
imp 6592 6600
imp 6601 89
imp 6602 89
imp 5251 6603
imp 6604 89
imp 6605 89
imp 4588 6606
imp 6607 89
= 1057 794
imp 6609 89
imp 4924 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
= 3840 127
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 3333 6620
imp 3838 6621
imp 6622 89
imp 6615 6623
imp 6624 89
imp 6625 89
imp 3500 6626
imp 6627 89
imp 6628 89
imp 4908 6629
imp 6630 89
imp 3826 3069
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 6118
imp 6637 89
imp 6638 89
imp 5251 6639
imp 6640 89
imp 6641 89
imp 3793 6642
imp 6643 89
* 1 163
= 6645 5038
imp 6646 89
imp 6432 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
= 3840 163
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6077 6657
imp 3838 6658
imp 6659 89
imp 6652 6660
imp 6661 89
imp 6662 89
imp 6395 6663
imp 6664 89
imp 6665 89
imp 6394 6666
imp 6667 89
imp 6644 6668
imp 6631 6669
imp 3075 6670
imp 3333 6671
imp 3960 6672
imp 3965 2617
imp 4769 3985
all 6675
all 6676
imp 6677 4789
imp 6678 89
imp 6679 89
imp 265 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
= 2198 827
imp 6689 89
imp 6688 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
= 4013 17
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 3362 6700
imp 4011 6701
imp 6702 89
imp 6695 6703
imp 6704 89
imp 6705 89
imp 4765 6706
imp 6707 89
imp 6708 89
imp 6674 6709
imp 6710 89
imp 3965 2283
imp 3504 3985
all 6713
all 6714
imp 6715 3524
imp 6716 89
imp 6717 89
imp 265 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 3327
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 6185
imp 6732 89
imp 6733 89
imp 3500 6734
imp 6735 89
imp 6736 89
imp 6712 6737
imp 6738 89
= 6466 0
imp 3965 6740
imp 6135 6740
+ 2285 1266
= 184 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 3985
all 6748
all 6749
s 2723
* 6751 5
s 6752
= 769 6753
imp 6754 89
all 6755
imp 6756 89
* 1 6753
+ 6758 127
= 17 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6757 6764
imp 6765 89
imp 6766 89
imp 6750 6767
imp 6768 89
imp 6769 89
imp 265 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
= 2760 4825
imp 6779 89
imp 6778 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
= 4013 69
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6144 6790
imp 4011 6791
imp 6792 89
imp 6785 6793
imp 6794 89
imp 6795 89
imp 6742 6796
imp 6797 89
imp 6798 89
imp 6741 6799
imp 6800 89
imp 6739 6801
imp 6711 6802
imp 3333 6803
imp 3362 6804
imp 4137 6805
all 6806
imp 4142 3066
imp 3560 3066
= 184 2626
imp 6810 89
all 6811
imp 6812 89
imp 6813 4163
all 6814
all 6815
s 1266
* 6817 5
s 6818
= 769 6819
imp 6820 89
all 6821
imp 6822 89
* 1 6819
+ 6824 127
= 17 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6823 6830
imp 6831 89
imp 6832 89
imp 6816 6833
imp 6834 89
imp 6835 89
imp 265 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
= 2198 1266
imp 6845 89
imp 6844 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
= 4191 17
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 3569 6856
imp 4189 6857
imp 6858 89
imp 6851 6859
imp 6860 89
imp 6861 89
imp 6809 6862
imp 6863 89
imp 6864 89
imp 6808 6865
imp 6866 89
imp 4233 3356
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 3362 4196
imp 4189 6873
imp 6874 89
imp 6872 6875
imp 6876 89
imp 6877 89
imp 5339 6878
imp 6879 89
imp 6880 89
imp 4217 6881
imp 6882 89
+ 621 17
= 6884 0
imp 4142 6885
imp 4826 6885
+ 2626 794
= 184 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 4163
all 6893
all 6894
+ 1266 621
s 6896
* 6897 5
s 6898
= 769 6899
imp 6900 89
all 6901
imp 6902 89
* 1 6899
+ 6904 127
= 17 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
imp 6912 89
imp 6895 6913
imp 6914 89
imp 6915 89
imp 265 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
= 2760 4828
imp 6925 89
imp 6924 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
= 4191 69
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 4836 6936
imp 4189 6937
imp 6938 89
imp 6931 6939
imp 6940 89
imp 6941 89
imp 6887 6942
imp 6943 89
imp 6944 89
imp 6886 6945
imp 6946 89
imp 6883 6947
imp 6867 6948
imp 3362 6949
imp 3569 6950
imp 4318 6951
all 6952
all 6953
= 59 3624
imp 6955 89
all 6956
imp 6957 89
= 1 2626
imp 1841 6959
imp 6958 6960
all 6961
imp 6962 89
imp 4364 6963
imp 6964 89
imp 3392 1693
= 2198 2285
imp 6967 89
imp 4355 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
= 4365 17
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 3401 6978
imp 4364 6979
imp 6980 89
imp 6973 6981
imp 6982 89
imp 6983 89
imp 6966 6984
imp 6985 89
imp 6986 89
imp 4324 6987
imp 6988 89
imp 4405 3563
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 3569 4370
imp 4364 6995
imp 6996 89
imp 6994 6997
imp 6998 89
imp 6999 89
imp 5481 7000
imp 7001 89
imp 7002 89
imp 4391 7003
imp 7004 89
imp 4323 2718
imp 4854 2718
imp 2727 4341
all 7008
all 7009
imp 7010 2748
imp 7011 89
imp 7012 89
imp 265 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
= 2760 4856
imp 7022 89
imp 7021 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
= 4365 69
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 4864 7033
imp 4364 7034
imp 7035 89
imp 7028 7036
imp 7037 89
imp 7038 89
imp 7007 7039
imp 7040 89
imp 7041 89
imp 7006 7042
imp 7043 89
imp 7005 7044
imp 6989 7045
imp 3569 7046
imp 3401 7047
imp 6965 7048
all 7049
all 7050
all 7051
= 59 3796
imp 7053 89
all 7054
imp 7055 89
= 1 3624
imp 1841 7057
imp 7056 7058
all 7059
imp 7060 89
imp 6556 7061
imp 7062 89
imp 6515 1693
imp 3424 1693
imp 1309 6533
all 7066
all 7067
imp 7068 1329
imp 7069 89
imp 7070 89
imp 265 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
= 2198 2626
imp 7080 89
imp 7079 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
= 6557 17
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 3433 7091
imp 6556 7092
imp 7093 89
imp 7086 7094
imp 7095 89
imp 7096 89
imp 7065 7097
imp 7098 89
imp 7099 89
imp 7064 7100
imp 7101 89
imp 6515 1250
imp 1197 6533
all 7104
all 7105
imp 7106 2186
imp 7107 89
imp 7108 89
imp 265 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 2362
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 6565
imp 7123 89
imp 7124 89
imp 2451 7125
imp 7126 89
imp 7127 89
imp 7103 7128
imp 7129 89
imp 6515 2718
* 2285 142
= 7132 0
imp 7133 2718
imp 2727 6533
all 7135
all 7136
imp 7137 2748
imp 7138 89
imp 7139 89
imp 265 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
* 2626 285
= 2760 7149
imp 7150 89
imp 7148 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7133 89
= 6557 69
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7157 7162
imp 6556 7163
imp 7164 89
imp 7156 7165
imp 7166 89
imp 7167 89
imp 7134 7168
imp 7169 89
imp 7170 89
imp 7131 7171
imp 7172 89
imp 7130 7173
imp 7102 7174
imp 2327 7175
imp 3433 7176
imp 7063 7177
all 7178
all 7179
all 7180
all 7181
= 250 3796
imp 7183 89
all 7184
imp 7185 89
= 59 3969
imp 7187 89
all 7188
imp 7189 89
= 1 3796
imp 1841 7191
imp 7190 7192
all 7193
imp 7194 89
imp 7186 7195
imp 7196 89
+ 3796 1
= 7198 51
imp 7199 89
all 7200
imp 7201 89
imp 7202 1693
v n19
* 5 7204
s 7205
+ 7206 1
= 7207 291
imp 7208 89
all 7209
imp 7210 89
+ 296 7205
= 142 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
imp 284 7219
imp 1309 7220
all 7221
all 7222
imp 7223 1329
imp 7224 89
imp 7225 89
imp 265 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 2658
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
* 3796 1
= 7240 17
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 2618 7245
imp 7186 7246
imp 7247 89
imp 7239 7248
imp 7249 89
imp 7250 89
imp 2625 7251
imp 7252 89
imp 7253 89
imp 7203 7254
imp 7255 89
imp 7202 1250
imp 1197 7220
all 7258
all 7259
imp 7260 2186
imp 7261 89
imp 7262 89
imp 265 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 2362
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
= 7240 5
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 2327 7281
imp 7186 7282
imp 7283 89
imp 7276 7284
imp 7285 89
imp 7286 89
imp 2451 7287
imp 7288 89
imp 7289 89
imp 7257 7290
imp 7291 89
imp 7202 2718
imp 2727 7220
all 7294
all 7295
imp 7296 2748
imp 7297 89
imp 7298 89
imp 265 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 2763
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
= 7240 69
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 2769 7317
imp 7186 7318
imp 7319 89
imp 7312 7320
imp 7321 89
imp 7322 89
imp 2722 7323
imp 7324 89
imp 7325 89
imp 7293 7326
imp 7327 89
imp 7292 7328
imp 7256 7329
imp 2327 7330
imp 2618 7331
imp 7197 7332
all 7333
all 7334
all 7335
all 7336
all 7337
spec 2796 628 2996
spec 7338 621 7339
spec 7182 285 7340
spec 7052 127 7341
spec 6954 17 7342
spec 6807 5 7343
spec 6673 1 7344
mp 3787 7345 2996
mp 3075 7346 2996
mp 2618 7347 2996
mp 6608 7348 2996
mp 6330 7349 2996
mp 6392 6585 7350
spec 6353 142 7351
mp 6091 7352 2996
mp 6333 2996 7353
intro 7354
gen 7355
mp 6332 2996 7356
intro 7357
dne 7358
mp 6317 2996 7359
intro 7360
gen 7361
mp 2840 2996 7362
intro 7363
dne 7364
intro 7365
intro 7366
intro 7367
gen 7368
gen 7369
gen 7370
intro 7371
intro 7372
intro 7373
gen 7374
gen 7375
gen 7376
mp 2885 6316 7377
intro 7378
imp 3620 6393
imp 5986 6393
imp 6400 3640
all 7382
all 7383
imp 7384 6421
imp 7385 89
imp 7386 89
imp 265 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
* 1 462
= 7396 5988
imp 7397 89
imp 7395 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
= 3668 462
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 5996 7408
imp 3666 7409
imp 7410 89
imp 7403 7411
imp 7412 89
imp 7413 89
imp 7381 7414
imp 7415 89
imp 7416 89
imp 7380 7417
imp 7418 89
imp 4603 2658
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 2618 6597
imp 3666 7425
imp 7426 89
imp 7424 7427
imp 7428 89
imp 7429 89
imp 2625 7430
imp 7431 89
imp 7432 89
imp 4588 7433
imp 7434 89
imp 3792 6740
imp 6054 6740
imp 6747 3812
all 7438
all 7439
imp 7440 6767
imp 7441 89
imp 7442 89
imp 265 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
* 1 1640
= 7452 5038
imp 7453 89
imp 7451 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
= 3840 1640
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 6077 7464
imp 3838 7465
imp 7466 89
imp 7459 7467
imp 7468 89
imp 7469 89
imp 7437 7470
imp 7471 89
imp 7472 89
imp 7436 7473
imp 7474 89
= 250 51
imp 7476 89
all 7477
imp 7478 89
spec 196 51 2996
= 3961 5
imp 7481 89
all 7482
imp 7483 89
imp 7484 1876
imp 4011 7485
imp 123 1876
imp 1994 7487
all 7488
spec 140 249 2996
spec 7489 794 7490
spec 7486 51 7491
mp 3838 7492 4508
mp 3792 7493 2996
mp 7479 7480 7494
intro 7495
dne 7496
intro 7497
mp 7436 2996 7498
= 0 5988
= 328 5038
imp 7501 89
all 7502
imp 7503 89
spec 4486 5988 4487
= 328 628
imp 7506 89
all 7507
imp 7508 89
= 328 794
imp 7510 89
all 7511
imp 7512 89
* 827 5
= 328 7514
imp 7515 89
all 7516
imp 7517 89
imp 361 7518
imp 4485 7519
spec 368 628 2996
spec 7520 621 7521
= 0 628
imp 7523 89
= 2 794
imp 7525 89
all 7526
imp 7527 89
spec 3272 628 3273
spec 112 628 2996
mp 7528 7529 7530
subst 206 0 628 2996 3292
mp 3324 2996 7532
intro 7533
mp 7524 7531 7534
mp 7513 7522 7535
= 0 621
imp 7537 89
= 2 628
imp 7539 89
all 7540
imp 7541 89
spec 3272 621 3273
spec 112 621 2996
mp 7542 7543 7544
subst 206 0 621 2996 3292
mp 3066 2996 7546
intro 7547
mp 7538 7545 7548
mp 7509 7536 7549
mp 7504 7505 7550
= 1 5038
refl 5988
law 7553
subst 7552 5988 0 2996 7554
mp 7500 7551 7555
intro 7556
mp 6054 7557 2996
intro 7558
dne 7559
intro 7560
mp 7437 2996 7561
s 1640
+ 7563 1
= 7564 6407
imp 7565 89
all 7566
imp 7567 89
+ 6412 1640
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7568 7574
imp 7575 89
imp 7576 89
imp 7384 7577
imp 7578 89
imp 7579 89
imp 265 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
* 59 462
= 7589 5988
imp 7590 89
imp 7588 7591
imp 7592 89
spec 7457 59 2996
= 1157 6753
imp 7595 89
all 7596
imp 7597 89
+ 6758 1155
= 17 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7598 7604
imp 7605 89
imp 7606 89
imp 7440 7607
imp 7608 89
imp 7609 89
imp 265 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 4924 7618
imp 787 3985
all 7620
all 7621
imp 7622 881
imp 7623 89
imp 7624 89
imp 265 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
+ 2626 621
= 184 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 3985
all 7639
all 7640
* 621 127
s 7642
+ 7643 1
+ 1266 142
s 7645
* 7646 5
s 7647
= 7644 7648
imp 7649 89
all 7650
imp 7651 89
* 1 7648
+ 7653 7642
= 17 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7652 7659
imp 7660 89
imp 7661 89
imp 7641 7662
imp 7663 89
imp 7664 89
imp 265 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7633 7673
all 7674
= 323 3510
imp 7676 89
all 7677
imp 7678 89
+ 3515 142
= 17 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7679 7685
imp 7686 89
imp 7687 89
imp 3698 7688
imp 7689 89
imp 7690 89
imp 265 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 787 4163
all 7700
all 7701
imp 7702 881
imp 7703 89
imp 7704 89
imp 265 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
+ 3624 621
= 184 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 4163
all 7719
all 7720
+ 2285 142
s 7722
* 7723 5
s 7724
= 1157 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 1155
= 17 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
imp 7738 89
imp 7721 7739
imp 7740 89
imp 7741 89
imp 265 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7713 7750
all 7751
all 7752
imp 6069 7753
imp 787 4341
all 7755
all 7756
imp 7757 881
imp 7758 89
imp 7759 89
imp 265 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 1151 4341
all 7769
all 7770
imp 7771 1175
imp 7772 89
imp 7773 89
imp 265 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7768 7782
all 7783
all 7784
imp 7633 7785
all 7786
spec 1192 794 2996
spec 7787 285 7788
spec 7754 5 7789
mp 7699 7790 2996
spec 7675 142 7791
spec 7619 1 7792
mp 4603 7793 2996
mp 7588 2996 7794
* 69 1640
= 7796 1
* 5 127
* 7798 2198
* 1765 7798
= 7800 1
* 628 2198
* 794 7798
= 7803 3668
refl 7802
law 7805
subst 7804 2198 621 2996 7806
* 1 7798
= 7800 7808
refl 7799
law 7810
subst 7809 7798 628 2996 7811
subst 7801 7802 5988 7807 7812
* 5 1770
* 1 7814
= 1 7800
* 1 1770
* 5 7817
* 127 142
* 5 7819
* 17 7820
= 7821 1
* 64 1770
* 5 17
* 7824 1
* 5 70
= 7825 7826
spec 86 1 2996
spec 85 5 7828
spec 7827 1770 7829
* 59 1770
* 69 7819
* 1 7819
= 7832 7833
= 70 2198
spec 66 5 2996
spec 7835 1 7836
refl 7831
law 7838
subst 7834 59 64 7837 7839
= 1 7832
* 163 1
* 127 59
= 7842 7843
all 7844
spec 86 5 2996
spec 7845 1 7846
spec 84 1770 7847
subst 7841 7831 7818 7848 7839
subst 7822 7831 7823 7840 7849
subst 7822 7823 7815 7830 7850
* 127 2198
* 5 7852
* 142 7798
* 17 7854
= 7855 70
= 7854 1
* 5 1640
= 7858 59
* 1 142
= 1546 7860
spec 66 127 2996
spec 7861 17 7862
refl 7396
law 7864
subst 7859 462 1770 7863 7865
* 1057 17
* 5 142
* 7868 1
* 5 1546
= 7869 7870
spec 85 127 7828
spec 7871 17 7872
* 370 17
* 1544 127
= 7875 1057
spec 7861 1 7862
refl 7874
law 7878
subst 7876 370 1057 7877 7879
= 1 7875
* 1544 1
* 142 59
= 7882 7883
* 1512 1
* 285 59
= 7885 7886
all 7887
spec 86 127 2996
spec 7888 1 7889
spec 7884 17 7890
subst 7881 7874 7852 7891 7879
subst 7857 7874 7867 7880 7892
subst 7857 7867 7396 7873 7893
subst 7857 7396 7817 7866 7894
refl 7853
law 7896
subst 7856 7852 7817 7895 7897
* 1765 1
* 17 1546
= 7899 7900
spec 7845 127 7846
spec 7901 2198 7902
subst 7801 7853 7818 7898 7903
subst 7801 7818 7815 7851 7904
subst 7816 7799 7815 7905 7811
* 64 462
* 7824 1640
= 7908 7825
refl 7907
law 7910
subst 7909 462 1770 7863 7911
= 7796 7452
refl 7589
law 7914
subst 7913 59 64 7837 7915
subst 7797 7907 7823 7912 7916
subst 7797 7823 7815 7830 7917
subst 7797 7815 7799 7906 7918
subst 7797 7799 5988 7813 7919
mp 7590 7795 7920
intro 7921
mp 7593 7594 7922
intro 7923
mp 7459 2996 7924
= 3840 142
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
= 4013 285
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
= 4013 1512
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 4018 7940
imp 7935 7941
imp 4137 7942
imp 4196 6936
imp 6856 7944
imp 4318 7945
all 7946
spec 1855 794 2996
spec 7947 127 7948
spec 7943 17 7949
mp 3960 7950 2996
imp 3324 2617
= 7860 794
imp 7953 89
imp 6069 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 3333 7930
imp 3838 7960
imp 7961 89
imp 7959 7962
imp 7963 89
imp 7964 89
imp 7952 7965
imp 7966 89
imp 7967 89
imp 6053 7968
imp 7969 89
imp 3965 3066
imp 3353 3066
imp 6813 3985
all 7973
all 7974
imp 7975 6833
imp 7976 89
imp 7977 89
imp 265 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 3356
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 6166
imp 7992 89
imp 7993 89
imp 7972 7994
imp 7995 89
imp 7996 89
imp 7971 7997
imp 7998 89
imp 7999 6165
imp 4275 3563
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 6235
imp 8006 89
imp 8007 89
imp 3907 8008
imp 8009 89
imp 8010 89
imp 4261 8011
imp 8012 89
imp 8013 6234
all 8014
imp 4444 2091
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 1251 4370
imp 4364 8021
imp 8022 89
imp 8020 8023
imp 8024 89
imp 8025 89
imp 1604 8026
imp 8027 89
imp 8028 89
imp 4430 8029
imp 8030 89
imp 8031 8022
all 8032
all 8033
spec 2238 794 2996
spec 8034 628 8035
spec 8015 285 8036
spec 8000 127 8037
mp 7970 8038 2996
mp 3838 8039 4508
mp 3333 8040 2996
mp 7930 7951 8041
imp 3066 2283
= 1057 628
imp 8044 89
imp 4924 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 3075 6620
imp 3838 8051
imp 8052 89
imp 8050 8053
imp 8054 89
imp 8055 89
imp 8043 8056
imp 8057 89
imp 8058 89
imp 4908 8059
imp 8060 89
imp 6688 3327
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 6185
imp 8067 89
imp 8068 89
imp 7952 8069
imp 8070 89
imp 8071 89
imp 6674 8072
imp 8073 89
imp 8074 6184
imp 4275 3356
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 6875
imp 8081 89
imp 8082 89
imp 3354 8083
imp 8084 89
imp 8085 89
imp 4261 8086
imp 8087 89
imp 8088 6874
all 8089
spec 8034 621 8035
spec 8090 142 8091
spec 8075 17 8092
mp 8061 8093 2996
mp 3838 8094 4508
mp 3075 8095 2996
mp 6620 8042 8096
intro 8097
intro 8098
mp 7466 7925 8099
intro 8100
mp 7469 7562 8101
intro 8102
mp 7472 7499 8103
intro 8104
intro 8105
mp 2657 2996 2996
intro 8107
intro 8108
mp 7420 2996 8109
intro 8110
dne 8111
mp 2657 8106 8112
intro 8113
mp 4603 2996 2996
intro 8115
intro 8116
mp 7420 2996 8117
intro 8118
dne 8119
mp 4603 8114 8120
intro 8121
mp 7421 8122 2996
mp 7475 2996 8123
intro 8124
gen 8125
mp 7423 2996 8126
intro 8127
dne 8128
intro 8129
mp 7426 2996 2996
intro 8131
intro 8132
mp 7428 2996 8133
intro 8134
dne 8135
mp 7426 8130 8136
intro 8137
mp 7424 2996 2996
intro 8139
intro 8140
mp 7428 2996 8141
intro 8142
dne 8143
mp 7424 8138 8144
intro 8145
mp 7429 2996 2996
intro 8147
intro 8148
mp 7431 2996 8149
intro 8150
dne 8151
mp 7429 8146 8152
intro 8153
mp 2625 2996 2996
intro 8155
intro 8156
mp 7431 2996 8157
intro 8158
dne 8159
mp 2625 8154 8160
intro 8161
mp 7432 2996 2996
intro 8163
intro 8164
mp 7434 2996 8165
intro 8166
dne 8167
mp 7432 8162 8168
intro 8169
mp 4588 2996 2996
intro 8171
intro 8172
mp 7434 2996 8173
intro 8174
dne 8175
mp 4588 8170 8176
intro 8177
mp 7435 8178 2996
intro 8179
mp 2659 2996 8109
intro 8181
dne 8182
mp 2657 8180 8183
intro 8184
mp 2656 2996 2996
intro 8186
intro 8187
mp 2659 2996 8188
intro 8189
dne 8190
mp 2656 8185 8191
intro 8192
mp 2660 8193 2996
mp 7419 2996 8194
intro 8195
gen 8196
mp 2662 2996 8197
intro 8198
dne 8199
intro 8200
mp 2671 2996 2996
intro 8202
intro 8203
mp 2673 2996 8204
intro 8205
dne 8206
mp 2671 8201 8207
intro 8208
mp 2663 2996 2996
intro 8210
intro 8211
mp 2673 2996 8212
intro 8213
dne 8214
mp 2663 8209 8215
intro 8216
mp 2674 2996 2996
intro 8218
intro 8219
mp 2676 2996 8220
intro 8221
dne 8222
mp 2674 8217 8223
intro 8224
mp 2676 2996 8157
intro 8226
dne 8227
mp 2625 8225 8228
intro 8229
mp 2677 2996 2996
intro 8231
intro 8232
mp 2679 2996 8233
intro 8234
dne 8235
mp 2677 8230 8236
intro 8237
mp 2624 2996 2996
intro 8239
intro 8240
mp 2679 2996 8241
intro 8242
dne 8243
mp 2624 8238 8244
intro 8245
mp 2680 8246 2996
intro 8247
intro 8248
intro 8249
intro 8250
intro 8251
gen 8252
gen 8253
gen 8254
gen 8255
gen 8256
gen 8257
gen 8258
mp 2797 7379 8259
intro 8260
= 5 127
imp 2695 2658
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 2672
imp 8268 89
imp 8269 89
imp 2820 8270
imp 8271 89
imp 8272 89
imp 2681 8273
imp 8274 89
imp 2617 2283
imp 3535 2822
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 2830
imp 8282 89
imp 8283 89
imp 8276 8284
imp 8285 89
imp 8286 89
imp 3499 8287
imp 8288 89
= 17 142
imp 8289 8290
imp 8275 8291
imp 4603 8045
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
= 3668 127
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 3075 8302
imp 3666 8303
imp 8304 89
imp 8297 8305
imp 8306 89
imp 8307 89
imp 5251 8308
imp 8309 89
imp 8310 89
imp 4588 8311
imp 8312 89
imp 3748 3069
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 6018
imp 8319 89
imp 8320 89
imp 5202 8321
imp 8322 89
imp 8323 89
imp 3734 8324
imp 8325 89
imp 8326 1655
imp 8313 8327
all 8328
imp 3921 3327
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 6099
imp 8335 89
imp 8336 89
imp 3325 8337
imp 8338 89
imp 8339 89
imp 3906 8340
imp 8341 89
= 142 5
imp 8342 8343
imp 6631 8344
all 8345
all 8346
imp 3353 1693
= 1057 827
imp 8349 89
imp 3999 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
= 4013 127
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 3362 8360
imp 4011 8361
imp 8362 89
imp 8355 8363
imp 8364 89
imp 8365 89
imp 8348 8366
imp 8367 89
imp 8368 89
imp 3966 8369
imp 8370 89
imp 4097 3356
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 6166
imp 8377 89
imp 8378 89
imp 3354 8379
imp 8380 89
imp 8381 89
imp 4083 8382
imp 8383 89
imp 8384 1655
imp 8371 8385
all 8386
all 8387
all 8388
imp 4177 2317
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
= 4191 127
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 2327 8399
imp 4189 8400
imp 8401 89
imp 8394 8402
imp 8403 89
imp 8404 89
imp 2284 8405
imp 8406 89
imp 8407 89
imp 4143 8408
imp 8409 89
imp 4291 1655
imp 8410 8411
all 8412
all 8413
all 8414
all 8415
spec 2390 285 2996
spec 8416 142 8417
spec 8389 5 8418
spec 8347 1 8419
spec 8329 127 8420
spec 8292 17 8421
mp 2383 8422 2996
mp 2344 8423 2996
mp 8262 2996 8424
intro 8425
gen 8426
mp 2593 2996 8427
intro 8428
dne 8429
intro 8430
gen 8431
intro 8432
gen 8433
gen 8434
gen 8435
gen 8436
mp 2601 8261 8437
intro 8438
imp 2405 89
imp 2587 8440
spec 2585 1 2996
spec 2584 5 8442
mp 1883 8443 2996
mp 1898 8444 2996
mp 2587 2996 2996
intro 8446
intro 8447
mp 8441 8445 8448
intro 8449
dne 8450
mp 397 8451 2996
intro 8452
intro 8453
intro 8454
gen 8455
gen 8456
mp 2591 8439 8457
intro 8458
imp 1364 877
all 8460
all 8461
imp 8462 1383
imp 8463 89
imp 8464 89
imp 265 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 397
all 8474
imp 8475 2577
imp 2577 8475
imp 8477 89
imp 8476 8478
imp 1364 1026
all 8480
all 8481
imp 8482 1383
imp 8483 89
imp 8484 89
imp 265 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 397
all 8494
imp 2560 361
all 8496
imp 8495 8497
imp 8497 8495
imp 8499 89
imp 8498 8500
imp 8501 89
imp 207 8502
imp 1847 8503
imp 1241 397
all 8505
imp 2360 2091
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 1251 2372
imp 2326 8512
imp 8513 89
imp 8511 8514
imp 8515 89
imp 8516 89
imp 1604 8517
imp 8518 89
imp 8519 89
imp 2345 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 3391 8525
imp 8526 3419
imp 8527 89
imp 8528 136
all 8529
imp 8506 8530
imp 8530 8506
imp 8532 89
imp 8531 8533
imp 8534 89
imp 207 8535
imp 2554 8536
all 8537
spec 2571 5 2996
spec 8538 51 8539
spec 8504 1 8540
mp 2058 8541 2996
mp 207 8542 2996
mp 8476 2996 2996
intro 8544
intro 8545
mp 8479 8543 8546
intro 8547
dne 8548
+ 667 1
= 8550 1369
imp 8551 89
all 8552
imp 8553 89
+ 1374 285
= 17 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8554 8560
imp 8561 89
imp 8562 89
imp 8462 8563
imp 8564 89
imp 8565 89
imp 265 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
= 323 1369
imp 8575 89
all 8576
imp 8577 89
+ 1374 142
= 17 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
imp 8586 89
imp 8482 8587
imp 8588 89
imp 8589 89
imp 265 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8493 119
imp 8598 8599
imp 1364 1132
all 8601
all 8602
imp 8603 8587
imp 8604 89
imp 8605 89
imp 265 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8603 1383
imp 8615 89
imp 8616 89
imp 265 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 119
imp 8614 8626
all 8627
imp 1285 1081
imp 8629 89
imp 8630 89
imp 265 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 1296 119
imp 8639 8640
all 8641
all 8642
spec 1097 17 2996
spec 8643 51 8644
spec 8628 1 8645
spec 8600 17 8646
mp 8473 8647 2996
spec 1394 17 2996
mp 8574 8648 8649
subst 1877 1 17 8650 3313
subst 525 17 1 8651 2996
intro 8652
gen 8653
mp 8475 8549 8654
intro 8655
mp 2578 2996 8656
imp 1364 951
all 8658
all 8659
imp 8660 8587
imp 8661 89
imp 8662 89
imp 265 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
mp 8477 2996 2996
intro 8672
intro 8673
mp 8479 8543 8674
intro 8675
dne 8676
mp 2577 8677 2996
spec 8474 5 8678
spec 1394 5 2996
mp 8671 8679 8680
intro 8681
mp 2579 8657 8682
intro 8683
intro 8684
intro 8685
gen 8686
gen 8687
mp 2586 8459 8688
intro 8689
imp 2360 2132
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 2138 2372
imp 2326 8696
imp 8697 89
imp 8695 8698
imp 8699 89
imp 8700 89
imp 2130 8701
imp 8702 89
imp 8703 89
imp 2345 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 739
spec 8710 1 2996
mp 2555 2996 2996
intro 8712
intro 8713
mp 2559 2996 8714
intro 8715
dne 8716
mp 2554 8717 2996
mp 2535 8711 8718
intro 8719
gen 8720
intro 8721
imp 2462 397
all 8723
imp 8525 739
all 8725
imp 8724 8726
imp 8726 8724
imp 8728 89
imp 8727 8729
imp 8730 89
imp 207 8731
imp 2100 8732
imp 1296 397
all 8734
imp 5927 89
all 8736
imp 8737 89
imp 8738 136
all 8739
imp 8735 8740
imp 8740 8735
imp 8742 89
imp 8741 8743
imp 8744 89
imp 207 8745
imp 1265 8746
all 8747
spec 2546 17 2996
spec 8748 5 8749
spec 8733 1 8750
mp 1840 8751 3261
mp 207 8752 2996
mp 2538 2996 2996
intro 8754
intro 8755
mp 2541 8753 8756
intro 8757
dne 8758
mp 2516 8759 2996
mp 2537 8722 8760
intro 8761
mp 2563 2996 8762
mp 2539 2996 2996
intro 8764
intro 8765
mp 2541 8753 8766
intro 8767
dne 8768
imp 3391 8709
imp 8770 3419
imp 8771 89
imp 8772 89
all 8773
imp 5145 89
spec 2162 5 2996
spec 8775 127 8776
= 2164 5
imp 8778 89
all 8779
imp 8780 89
imp 5625 2132
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 8698
imp 8787 89
imp 8788 89
imp 2170 8789
imp 8790 89
imp 8791 89
imp 5611 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 2716 89
all 8798
imp 8799 89
imp 2872 119
imp 8800 8801
imp 6332 89
imp 6048 119
imp 8803 8804
all 8805
imp 3881 2132
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 2138 3845
imp 3838 8812
imp 8813 89
imp 8811 8814
imp 8815 89
imp 8816 89
imp 2170 8817
imp 8818 89
imp 8819 89
imp 3866 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 3921 2132
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 8814
imp 8831 89
imp 8832 89
imp 2130 8833
imp 8834 89
imp 8835 89
imp 3906 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 119
imp 8825 8842
all 8843
all 8844
spec 2448 142 2996
spec 8845 17 8846
spec 8806 1 8847
spec 8802 5 8848
mp 8770 2996 2996
intro 8850
intro 8851
mp 8771 2996 8852
intro 8853
dne 8854
mp 3391 8855 2996
mp 8709 8849 8856
mp 8797 8857 2996
imp 2912 8781
spec 8859 1 2996
mp 8772 8860 2996
subst 8781 1 5 8858 8861
mp 1346 2996 8862
intro 8863
gen 8864
mp 8774 8777 8865
intro 8866
dne 8867
intro 8868
gen 8869
mp 2537 8769 8870
intro 8871
mp 2564 8763 8872
intro 8873
intro 8874
intro 8875
gen 8876
gen 8877
gen 8878
mp 2572 8690 8879
intro 8880
imp 5625 2131
all 8882
imp 5430 481
all 8884
= 2164 127
imp 8886 89
all 8887
imp 8888 89
imp 8885 8889
imp 8889 8885
imp 8891 89
imp 8890 8892
imp 8893 89
imp 2372 8894
imp 8883 8895
imp 2138 8896
imp 2326 8897
imp 2856 2361
all 8899
imp 4800 1750
all 8901
= 2277 17
imp 8903 89
all 8904
imp 8905 89
imp 8902 8906
imp 8906 8902
imp 8908 89
imp 8907 8909
imp 8910 89
imp 2705 8911
imp 8900 8912
imp 2327 8913
imp 2605 8914
all 8915
imp 3748 1297
all 8917
imp 6813 3640
all 8919
all 8920
imp 8921 6833
imp 8922 89
imp 8923 89
imp 265 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8932 606
all 8933
= 2619 17
imp 8935 89
all 8936
imp 8937 89
imp 8934 8938
imp 8938 8934
imp 8940 89
imp 8939 8941
imp 8942 89
imp 3673 8943
imp 8918 8944
imp 1251 8945
imp 3666 8946
all 8947
all 8948
imp 3921 1297
all 8950
imp 3826 606
all 8952
imp 8953 1346
imp 1346 8953
imp 8955 89
imp 8954 8956
imp 8957 89
imp 3845 8958
imp 8951 8959
imp 1251 8960
imp 3838 8961
all 8962
all 8963
all 8964
spec 1359 142 2996
spec 8965 127 8966
spec 8949 17 8967
spec 8916 5 8968
spec 8898 1 8969
mp 1265 8970 2996
mp 1251 8971 2996
imp 8794 8883
imp 2869 8900
all 8974
imp 3748 2091
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 1251 3673
imp 3666 8981
imp 8982 89
imp 8980 8983
imp 8984 89
imp 8985 89
imp 1604 8986
imp 8987 89
imp 8988 89
imp 3734 8989
imp 8990 89
imp 8991 8918
all 8992
all 8993
spec 2233 142 2996
spec 8994 17 8995
spec 8975 5 8996
spec 8973 1 8997
mp 2532 8998 2996
mp 1299 8972 8999
imp 8794 8697
imp 2869 2707
all 9002
imp 8991 8982
all 9004
all 9005
spec 2238 142 2996
spec 9006 17 9007
spec 9003 5 9008
spec 9001 1 9009
mp 2532 9010 2996
mp 1265 9011 2996
mp 1251 9012 2996
mp 1305 9000 9013
mp 1347 2996 2996
intro 9015
intro 9016
mp 1350 9014 9017
intro 9018
dne 9019
mp 1342 9020 2996
mp 1346 2996 9021
intro 9022
gen 9023
mp 2534 2996 9024
intro 9025
dne 9026
intro 9027
gen 9028
intro 9029
mp 2538 2996 9030
imp 2535 89
all 9032
imp 8525 89
all 9034
imp 9035 89
spec 2123 17 2996
spec 9036 1 9037
imp 2462 525
all 9039
mp 1348 2996 2996
intro 9041
intro 9042
mp 1350 9014 9043
intro 9044
dne 9045
imp 2872 8781
spec 9047 5 2996
spec 8795 1 2996
mp 2532 9049 2996
intro 9050
mp 8797 9048 9051
mp 1346 9046 9052
mp 1342 2996 9053
intro 9054
gen 9055
mp 2534 2996 9056
intro 9057
dne 9058
mp 9040 2996 9059
intro 9060
gen 9061
mp 9033 9038 9062
intro 9063
dne 9064
intro 9065
mp 2539 9031 9066
intro 9067
intro 9068
intro 9069
gen 9070
gen 9071
gen 9072
mp 2547 8881 9073
intro 9074
mp 2505 2996 2996
intro 9076
intro 9077
mp 2507 2996 9078
intro 9079
dne 9080
mp 2483 9081 2996
subst 1877 1 0 9082 3313
mp 2484 2996 2996
intro 9084
intro 9085
mp 2486 2996 9086
intro 9087
dne 9088
mp 2483 9089 2996
subst 1656 0 1 9083 9090
mp 119 2996 9091
intro 9092
imp 1340 2822
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 5185
imp 9099 89
imp 9100 89
imp 2625 9101
imp 9102 89
imp 9103 89
imp 5391 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 5196 1656
imp 9109 9110
imp 5625 3069
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 5259
imp 9117 89
imp 9118 89
imp 3067 9119
imp 9120 89
imp 9121 89
imp 5611 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 5291 119
imp 9127 9128
all 9129
imp 2695 2132
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 2138 2705
imp 2605 9136
imp 9137 89
imp 9135 9138
imp 9139 89
imp 9140 89
imp 2170 9141
imp 9142 89
imp 9143 89
imp 2681 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 2856 2132
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 9138
imp 9155 89
imp 9156 89
imp 2130 9157
imp 9158 89
imp 9159 89
imp 2842 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 119
imp 9149 9166
all 9167
all 9168
spec 2448 17 2996
spec 9169 127 9170
spec 9130 5 9171
spec 9111 1 9172
mp 2482 2996 2996
intro 9174
intro 9175
mp 2486 2996 9176
intro 9177
dne 9178
mp 1847 9179 2996
mp 2481 9173 9180
mp 2504 2996 2996
intro 9182
intro 9183
mp 2507 2996 9184
intro 9185
dne 9186
mp 1847 9187 2996
mp 2503 9181 9188
mp 119 2996 9189
intro 9190
mp 2483 9093 9191
intro 9192
dne 9193
intro 9194
intro 9195
gen 9196
gen 9197
gen 9198
gen 9199
mp 2514 9075 9200
intro 9201
imp 5625 2362
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 2375
imp 9208 89
imp 9209 89
imp 2451 9210
imp 9211 89
imp 9212 89
imp 5611 9213
imp 9214 89
imp 9215 89
all 9216
= 2198 285
imp 9218 89
imp 2315 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
= 2328 17
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 2327 9229
imp 2326 9230
imp 9231 89
imp 9224 9232
imp 9233 89
imp 9234 89
imp 2284 9235
imp 9236 89
imp 9237 89
imp 2282 9238
imp 9239 89
= 1057 621
imp 9241 89
imp 3535 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
= 2664 127
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 2618 9252
imp 2605 9253
imp 9254 89
imp 9247 9255
imp 9256 89
imp 9257 89
imp 8276 9258
imp 9259 89
imp 9260 89
imp 3499 9261
imp 9262 89
imp 2656 2822
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 2830
imp 9269 89
imp 9270 89
imp 2625 9271
imp 9272 89
imp 9273 89
imp 2624 9274
imp 9275 89
imp 9276 3062
imp 9263 9277
imp 3620 2617
imp 3066 2617
imp 4769 3640
all 9281
all 9282
imp 9283 4789
imp 9284 89
imp 9285 89
imp 265 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
= 7860 628
imp 9295 89
imp 9294 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
= 3668 142
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 3075 9306
imp 3666 9307
imp 9308 89
imp 9301 9309
imp 9310 89
imp 9311 89
imp 9280 9312
imp 9313 89
imp 9314 89
imp 9279 9315
imp 9316 89
= 285 5
imp 8326 9318
imp 9317 9319
all 9320
imp 3792 3066
imp 3324 3066
imp 6813 3812
all 9324
all 9325
imp 9326 6833
imp 9327 89
imp 9328 89
imp 265 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 6610
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 6623
imp 9343 89
imp 9344 89
imp 9323 9345
imp 9346 89
imp 9347 89
imp 9322 9348
imp 9349 89
imp 8342 3491
imp 9350 9351
all 9352
all 9353
spec 8389 127 8418
spec 9354 5 9355
spec 9321 17 9356
spec 9278 1 9357
mp 9240 9358 2996
mp 9215 9359 2996
mp 3058 2996 9360
intro 9361
gen 9362
mp 9217 2996 9363
intro 9364
dne 9365
mp 37 2996 9366
intro 9367
gen 9368
mp 2425 2996 9369
intro 9370
dne 9371
intro 9372
intro 9373
gen 9374
gen 9375
gen 9376
gen 9377
mp 2449 9202 9378
intro 9379
spec 8775 1 8776
imp 2508 361
spec 9382 1 2996
mp 2158 9383 2996
mp 361 5596 9384
imp 2508 206
imp 5174 89
imp 606 89
imp 5168 206
all 9389
imp 9388 9390
spec 2401 17 2996
spec 9391 5 9392
mp 9387 9393 2996
spec 9386 1 9394
mp 2158 9395 2996
subst 1877 1 0 9396 3313
mp 3269 9385 9397
mp 89 2996 9398
intro 9399
gen 9400
mp 2160 9381 9401
intro 9402
dne 9403
intro 9404
dne 9405
intro 9406
gen 9407
gen 9408
mp 2407 9380 9409
intro 9410
mp 2157 2996 5836
intro 9412
dne 9413
mp 2154 9414 2996
mp 206 2996 9415
intro 9416
imp 2503 206
imp 2535 206
all 9419
imp 1849 9420
spec 2396 5 2996
spec 9421 17 9422
mp 9387 9423 2996
spec 9418 1 9424
mp 2153 2996 2996
intro 9426
intro 9427
mp 2157 2996 9428
intro 9429
dne 9430
mp 2058 9431 2996
mp 2152 9425 9432
mp 206 2996 9433
intro 9434
mp 2154 9417 9435
intro 9436
dne 9437
intro 9438
gen 9439
intro 9440
gen 9441
gen 9442
mp 2402 9411 9443
intro 9444
imp 2089 2247
imp 1250 2247
imp 269 1132
all 9448
all 9449
imp 9450 967
imp 9451 89
imp 9452 89
imp 265 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
= 1057 127
imp 9462 89
imp 9461 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 1571 89
imp 1251 9469
imp 2100 9470
imp 9471 89
imp 9468 9472
imp 9473 89
imp 9474 89
imp 9447 9475
imp 9476 89
imp 9477 89
imp 9446 9478
imp 9479 89
imp 2168 2247
imp 1693 2247
imp 269 1282
all 9483
all 9484
imp 9485 967
imp 9486 89
imp 9487 89
imp 265 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 2132
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 2415
imp 9502 89
imp 9503 89
imp 9482 9504
imp 9505 89
imp 9506 89
imp 9481 9507
imp 9508 89
imp 9509 1250
imp 2221 9510
imp 2856 2822
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 2830
imp 9517 89
imp 9518 89
imp 5146 9519
imp 9520 89
imp 9521 89
imp 2842 9522
imp 9523 89
imp 9524 8343
imp 9263 9525
all 9526
all 9527
all 8329
all 9529
imp 3826 2317
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 2327 6620
imp 3838 9536
imp 9537 89
imp 9535 9538
imp 9539 89
imp 9540 89
imp 2284 9541
imp 9542 89
imp 9543 89
imp 3793 9544
imp 9545 89
imp 3921 2362
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 2327 3845
imp 3838 9552
imp 9553 89
imp 9551 9554
imp 9555 89
imp 9556 89
imp 2346 9557
imp 9558 89
imp 9559 89
imp 3906 9560
imp 9561 89
imp 9562 1655
imp 9546 9563
all 9564
all 9565
all 9566
all 9567
spec 2390 127 2996
spec 9568 17 9569
spec 9530 5 9570
spec 9528 1 9571
spec 2386 0 9572
spec 9511 17 9573
mp 2116 9574 2996
intro 3292
mp 9446 2996 9576
mp 9447 2996 9576
imp 269 1026
all 9579
all 9580
imp 9581 309
imp 9582 89
imp 9583 89
imp 265 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
= 3107 17
imp 9593 89
imp 9592 9594
imp 9595 89
spec 9466 51 2996
spec 320 127 2996
mp 9592 2996 9598
spec 56 17 2996
mp 9593 9599 9600
intro 9601
mp 9596 9597 9602
intro 9603
mp 9468 2996 9604
intro 2997
mp 9471 9605 9606
intro 9607
mp 9474 9578 9608
intro 9609
mp 9477 9577 9610
intro 9611
mp 9480 9575 9612
mp 1444 2996 9613
intro 9614
gen 9615
mp 2118 2996 9616
intro 9617
dne 9618
intro 9619
gen 9620
intro 9621
gen 9622
gen 9623
mp 2397 9445 9624
intro 9625
imp 2281 89
= 25 142
imp 9628 89
all 9629
imp 9630 89
= 8 285
imp 9632 89
all 9633
imp 9634 89
imp 9635 3311
imp 8781 9636
spec 229 127 2996
spec 9637 5 9638
imp 2315 1750
all 9640
imp 9641 1346
imp 1346 9641
imp 9643 89
imp 9642 9644
imp 2360 2361
all 9646
imp 2695 2821
all 9648
imp 3535 2889
all 9650
imp 9651 8889
imp 8889 9651
imp 9653 89
imp 9652 9654
imp 9655 89
imp 2705 9656
imp 9649 9657
imp 2618 9658
imp 2605 9659
imp 3748 3068
all 9661
imp 9294 2609
all 9663
imp 9664 8906
imp 8906 9664
imp 9666 89
imp 9665 9667
imp 9668 89
imp 3673 9669
imp 9662 9670
imp 3075 9671
imp 3666 9672
all 9673
imp 9337 606
all 9675
imp 9676 8938
imp 8938 9676
imp 9678 89
imp 9677 9679
imp 9680 89
imp 3845 9681
imp 8951 9682
imp 1251 9683
imp 3838 9684
all 9685
all 9686
imp 4097 1297
all 9688
imp 3999 606
all 9690
imp 9691 1346
imp 1346 9691
imp 9693 89
imp 9692 9694
imp 9695 89
imp 4018 9696
imp 9689 9697
imp 1251 9698
imp 4011 9699
all 9700
all 9701
all 9702
spec 1359 285 2996
spec 9703 127 9704
spec 9687 142 9705
spec 9674 5 9706
spec 9660 1 9707
= 2619 5
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
= 7 628
imp 9714 89
all 9715
imp 9716 89
imp 9713 9717
spec 351 285 2996
spec 9718 51 9719
mp 9627 9720 2996
mp 2326 9708 9721
mp 2327 9722 2996
imp 2838 9649
imp 8326 9662
all 9725
imp 3921 2091
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 1251 3845
imp 3838 9732
imp 9733 89
imp 9731 9734
imp 9735 89
imp 9736 89
imp 1604 9737
imp 9738 89
imp 9739 89
imp 3906 9740
imp 9741 89
imp 9742 8951
all 9743
all 9744
spec 2233 285 2996
spec 9745 142 9746
spec 9726 5 9747
spec 9724 1 9748
mp 2383 9749 2996
mp 9647 9723 9750
imp 2838 2829
imp 8326 6017
all 9753
imp 9742 9733
all 9755
all 9756
spec 2238 285 2996
spec 9757 142 9758
spec 9754 5 9759
spec 9752 1 9760
mp 2383 9761 2996
mp 2326 9762 9721
mp 2327 9763 2996
mp 2372 9751 9764
mp 9642 2996 2996
intro 9766
intro 9767
mp 9645 9765 9768
intro 9769
dne 9770
imp 8289 9651
imp 3748 2609
all 9773
imp 8326 9774
all 9775
imp 3921 606
all 9777
imp 9742 9778
all 9779
all 9780
spec 2245 285 2996
spec 9781 142 9782
spec 9776 127 9783
spec 9772 17 9784
mp 2344 9785 2996
mp 9641 9771 9786
mp 1346 9639 9787
imp 2360 1750
all 9789
imp 9790 9631
imp 9631 9790
imp 9792 89
imp 9791 9793
imp 2315 2316
all 9795
imp 3535 2821
all 9797
imp 2695 2889
all 9799
= 128 285
imp 9801 89
all 9802
imp 9803 89
imp 9800 9804
imp 9804 9800
imp 9806 89
imp 9805 9807
imp 9808 89
imp 2705 9809
imp 9798 9810
imp 2618 9811
imp 2605 9812
imp 4603 2609
all 9814
imp 9815 1346
imp 1346 9815
imp 9817 89
imp 9816 9818
imp 9819 89
imp 3673 9820
imp 9662 9821
imp 3075 9822
imp 3666 9823
all 9824
imp 4924 606
all 9826
= 2164 17
imp 9828 89
all 9829
imp 9830 89
imp 9827 9831
imp 9831 9827
imp 9833 89
imp 9832 9834
imp 9835 89
imp 3845 9836
imp 8951 9837
imp 1251 9838
imp 3838 9839
all 9840
all 9841
spec 9703 5 9704
spec 9842 142 9843
spec 9825 127 9844
spec 9813 17 9845
mp 2326 9846 9721
mp 2327 9847 2996
imp 8289 9798
spec 9726 127 9747
spec 9849 17 9850
mp 2344 9851 2996
mp 9796 9848 9852
imp 8289 2829
spec 9754 127 9759
spec 9854 17 9855
mp 2344 9856 2996
mp 2326 9857 9721
mp 2327 9858 2996
mp 2333 9853 9859
mp 9791 2996 2996
intro 9861
intro 9862
mp 9794 9860 9863
intro 9864
dne 9865
imp 2838 9800
spec 9776 5 9783
spec 9867 1 9868
mp 2383 9869 2996
mp 9790 9866 9870
mp 9631 9788 9871
mp 1655 2996 9872
intro 9873
imp 2360 2250
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 2256 2372
imp 2326 9880
imp 9881 89
imp 9879 9882
imp 9883 89
imp 9884 89
imp 2248 9885
imp 9886 89
imp 9887 89
imp 2345 9888
imp 9889 89
imp 2247 1250
imp 2695 2250
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 2256 2705
imp 2605 9897
imp 9898 89
imp 9896 9899
imp 9900 89
imp 9901 89
imp 9891 9902
imp 9903 89
imp 9904 89
imp 2681 9905
imp 9906 89
imp 9907 1250
imp 3748 2250
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 2256 3673
imp 3666 9914
imp 9915 89
imp 9913 9916
imp 9917 89
imp 9918 89
imp 2248 9919
imp 9920 89
imp 9921 89
imp 3734 9922
imp 9923 89
imp 9924 1444
all 9925
spec 2270 285 2996
spec 9926 5 9927
spec 9908 1 9928
imp 206 1250
= 2198 5
imp 9931 89
imp 2695 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 207 2669
imp 2605 9938
imp 9939 89
imp 9937 9940
imp 9941 89
imp 9942 89
imp 9930 9943
imp 9944 89
imp 9945 89
imp 2681 9946
imp 9947 89
subst 9948 142 0 2996 2996
mp 9890 9929 9949
subst 1445 5 0 9950 3279
imp 2247 1693
= 1057 0
imp 9953 89
imp 2315 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 2256 2333
imp 2326 9960
imp 9961 89
imp 9959 9962
imp 9963 89
imp 9964 89
imp 9952 9965
imp 9966 89
imp 9967 89
imp 2282 9968
imp 9969 89
imp 2247 2283
imp 3535 2250
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 9899
imp 9977 89
imp 9978 89
imp 9971 9979
imp 9980 89
imp 9981 89
imp 3499 9982
imp 9983 89
imp 9984 2283
spec 9926 127 9927
spec 9985 17 9986
imp 206 2283
= 7860 5
imp 9989 89
imp 3535 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
= 2664 142
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 207 10000
imp 2605 10001
imp 10002 89
imp 9995 10003
imp 10004 89
imp 10005 89
imp 9988 10006
imp 10007 89
imp 10008 89
imp 3499 10009
imp 10010 89
subst 10011 142 0 2996 2996
mp 9970 9987 10012
subst 3311 0 5 9951 10013
mp 1655 2996 10014
intro 10015
mp 2327 9874 10016
intro 10017
dne 10018
mp 1655 2996 10019
intro 10020
imp 2838 2681
imp 8326 3734
all 10023
imp 9742 3906
all 10025
all 10026
spec 2275 285 2996
spec 10027 142 10028
spec 10024 5 10029
spec 10022 1 10030
mp 2383 10031 2996
mp 2281 10032 2996
subst 1445 5 0 10033 3279
imp 8289 3499
spec 10024 127 10029
spec 10035 17 10036
mp 2344 10037 2996
mp 2281 10038 2996
subst 3311 0 5 10034 10039
mp 1655 2996 10040
intro 10041
mp 9627 10021 10042
intro 10043
dne 10044
intro 10045
intro 10046
gen 10047
gen 10048
gen 10049
gen 10050
gen 10051
gen 10052
mp 2391 9626 10053
intro 10054
mp 2089 2996 2996
intro 10056
mp 2107 2996 2996
intro 10058
intro 10059
mp 2109 2996 10060
intro 10061
dne 10062
mp 2107 10057 10063
intro 10064
mp 2096 2996 2996
intro 10066
intro 10067
mp 2109 2996 10068
intro 10069
dne 10070
mp 2096 10065 10071
intro 10072
mp 2110 2996 2996
intro 10074
intro 10075
mp 2112 2996 10076
intro 10077
dne 10078
mp 2110 10073 10079
intro 10080
mp 1604 2996 2996
intro 10082
intro 10083
mp 2112 2996 10084
intro 10085
dne 10086
mp 1604 10081 10087
intro 10088
mp 2113 2996 2996
intro 10090
intro 10091
mp 2115 2996 10092
intro 10093
dne 10094
mp 2113 10089 10095
intro 10096
mp 2090 2996 2996
intro 10098
intro 10099
mp 2115 2996 10100
intro 10101
dne 10102
mp 2090 10097 10103
intro 10104
mp 2116 10105 2996
intro 10106
intro 10107
gen 10108
gen 10109
gen 10110
gen 10111
mp 2276 10055 10112
intro 10113
mp 2247 2996 3292
intro 10115
mp 2258 2996 2996
intro 10117
intro 10118
mp 2260 2996 10119
intro 10120
dne 10121
mp 2258 10116 10122
intro 10123
mp 2255 2996 2996
intro 10125
intro 10126
mp 2260 2996 10127
intro 10128
dne 10129
mp 2255 10124 10130
intro 10131
mp 2261 2996 2996
intro 10133
intro 10134
mp 2263 2996 10135
intro 10136
dne 10137
mp 2261 10132 10138
intro 10139
mp 2248 2996 2996
intro 10141
intro 10142
mp 2263 2996 10143
intro 10144
dne 10145
mp 2248 10140 10146
intro 10147
mp 2264 2996 2996
intro 10149
intro 10150
mp 2266 2996 10151
intro 10152
dne 10153
mp 2264 10148 10154
intro 10155
mp 2129 2996 2996
intro 10157
intro 10158
mp 2266 2996 10159
intro 10160
dne 10161
mp 2129 10156 10162
intro 10163
mp 2267 10164 2996
intro 10165
gen 10166
gen 10167
gen 10168
mp 2271 10114 10169
intro 10170
spec 604 5 2996
imp 2197 2199
imp 2344 10173
imp 3535 2658
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 2672
imp 10180 89
imp 10181 89
imp 8276 10182
imp 10183 89
imp 10184 89
imp 3499 10185
imp 10186 89
imp 2315 2361
imp 10187 10188
all 10189
imp 3654 6587
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 6600
imp 10196 89
imp 10197 89
imp 3067 10198
imp 10199 89
imp 10200 89
imp 3621 10201
imp 10202 89
imp 2856 2821
imp 10203 10204
all 10205
all 10206
imp 3881 2200
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
= 3840 17
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 2138 10217
imp 3838 10218
imp 10219 89
imp 10212 10220
imp 10221 89
imp 10222 89
imp 2170 10223
imp 10224 89
imp 10225 89
imp 3866 10226
imp 10227 89
imp 10228 8917
all 10229
all 10230
all 10231
spec 2227 142 2996
spec 10232 127 10233
spec 10207 17 10234
spec 10190 5 10235
spec 10174 1 10236
mp 2221 10237 2996
mp 1241 10238 2996
mp 1297 10172 10239
intro 10240
intro 10241
gen 10242
intro 10243
gen 10244
gen 10245
gen 10246
gen 10247
mp 2246 10171 10248
intro 10249
mp 2100 2996 2996
mp 1251 10251 2996
intro 10252
mp 2107 10253 10063
intro 10254
mp 2096 10255 10071
intro 10256
mp 2110 10257 10079
intro 10258
mp 1604 10259 10087
intro 10260
mp 2113 10261 10095
intro 10262
mp 2090 10263 10103
intro 10264
mp 2116 10265 2996
intro 10266
intro 10267
intro 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 2239 10250 10273
intro 10274
intro 10239
gen 10276
intro 10277
gen 10278
gen 10279
gen 10280
gen 10281
mp 2234 10275 10282
intro 10283
= 7824 142
imp 2173 1216
imp 10286 89
imp 10287 89
imp 265 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
= 323 1315
imp 10297 89
all 10298
imp 10299 89
+ 1320 142
= 17 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10300 10306
imp 10307 89
imp 10308 89
imp 2304 10309
imp 10310 89
imp 10311 89
imp 265 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 2315 119
imp 10320 10321
imp 3507 7688
imp 10323 89
imp 10324 89
imp 265 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 3535 119
imp 10333 10334
all 10335
imp 3737 1081
imp 10337 89
imp 10338 89
imp 265 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 3748 119
imp 10347 10348
all 10349
all 10350
spec 1097 285 2996
spec 10351 127 10352
spec 10336 1 10353
spec 10322 5 10354
mp 2197 10355 2996
mp 10296 10356 2996
subst 2316 1 5 10357 2996
intro 10358
mp 2199 2996 2996
intro 10360
intro 10361
mp 2201 2996 10362
intro 10363
dne 10364
mp 2199 10359 10365
intro 10366
mp 2197 2996 2996
intro 10368
intro 10369
mp 2201 2996 10370
intro 10371
dne 10372
mp 2197 10367 10373
intro 10374
mp 2202 10375 2996
mp 10285 2996 10376
intro 10377
gen 10378
mp 2204 2996 10379
intro 10380
dne 10381
intro 10382
mp 2212 2996 2996
intro 10384
intro 10385
mp 2214 2996 10386
intro 10387
dne 10388
mp 2212 10383 10389
intro 10390
mp 2205 2996 2996
intro 10392
intro 10393
mp 2214 2996 10394
intro 10395
dne 10396
mp 2205 10391 10397
intro 10398
mp 2215 2996 2996
intro 10400
intro 10401
mp 2217 2996 10402
intro 10403
dne 10404
mp 2215 10399 10405
intro 10406
mp 2170 2996 2996
intro 10408
intro 10409
mp 2217 2996 10410
intro 10411
dne 10412
mp 2170 10407 10413
intro 10414
mp 2218 2996 2996
intro 10416
intro 10417
mp 2220 2996 10418
intro 10419
dne 10420
mp 2218 10415 10421
intro 10422
mp 2169 2996 2996
intro 10424
intro 10425
mp 2220 2996 10426
intro 10427
dne 10428
mp 2169 10423 10429
intro 10430
mp 2221 10431 2996
intro 10432
intro 10433
gen 10434
gen 10435
gen 10436
gen 10437
gen 10438
mp 2228 10284 10439
intro 10440
imp 2927 2247
imp 269 877
all 10443
all 10444
imp 10445 967
imp 10446 89
imp 10447 89
imp 265 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 2091
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 1251 2392
imp 1994 10462
imp 10463 89
imp 10461 10464
imp 10465 89
imp 10466 89
imp 9447 10467
imp 10468 89
imp 10469 89
imp 10442 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 1883 10475
imp 1884 2247
imp 10477 89
imp 10476 10478
imp 10479 89
spec 2159 0 2996
dne 5578
intro 10482
mp 10476 2996 10483
mp 10477 10484 9576
intro 10485
mp 10480 10481 10486
intro 10487
mp 2161 2996 10488
intro 10489
imp 2152 89
all 10491
spec 2123 1 2996
spec 2122 5 10493
imp 5176 89
spec 5175 1 2996
mp 2153 2996 2997
mp 2058 2996 2996
intro 10498
dne 10499
intro 10500
mp 2155 10497 10501
intro 10502
mp 2158 10496 10503
intro 10504
mp 10495 2996 10505
intro 10506
gen 10507
mp 10492 10494 10508
intro 10509
dne 10510
mp 2161 2996 10511
intro 10512
mp 1884 10490 10513
intro 10514
dne 10515
gen 10516
gen 10517
mp 2163 10441 10518
intro 10519
imp 9033 89
spec 2123 5 2996
spec 10521 1 10522
imp 2443 89
all 10524
imp 10525 89
imp 2594 89
all 10527
imp 10528 89
spec 10527 5 2996
spec 2424 1 2996
mp 2116 10531 2996
intro 10532
mp 2426 10530 10533
intro 10534
mp 10529 2996 10535
intro 10536
gen 10537
mp 2118 2996 10538
intro 10539
dne 10540
mp 10526 2996 10541
intro 10542
gen 10543
mp 2121 10523 10544
intro 10545
dne 10546
gen 10547
gen 10548
mp 2124 10520 10549
intro 10550
imp 349 10521
all 10552
all 10553
imp 3008 10521
imp 349 9036
all 10556
spec 10557 208 2996
spec 10555 1 10558
mp 3004 10559 3012
gen 10560
intro 10561
all 10555
imp 10553 10563
all 10564
imp 3022 2122
all 10566
ind 10553
mp 10567 10568 3050
imp 2128 89
imp 1444 2247
imp 9461 4539
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 1898 2105
imp 2100 10577
imp 10578 89
imp 10576 10579
imp 10580 89
imp 10581 89
imp 10571 10582
imp 10583 89
imp 10584 89
imp 9446 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
spec 9032 0 2996
imp 2128 2247
imp 206 2247
imp 9581 967
imp 10594 89
imp 10595 89
imp 265 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
= 64 5
imp 10605 89
imp 10604 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 207 1849
imp 1840 10612
imp 10613 89
imp 10611 10614
imp 10615 89
imp 10616 89
imp 10593 10617
imp 10618 89
imp 10619 89
imp 10592 10620
imp 10621 89
spec 10588 1 2996
mp 10592 2996 9576
mp 10593 2996 9576
imp 10445 309
imp 10626 89
imp 10627 89
imp 265 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 56 89
imp 10636 10637
imp 10638 89
spec 10609 51 2996
spec 320 17 2996
mp 10636 2996 10641
spec 56 1 2996
mp 56 10642 10643
intro 10644
mp 10639 10640 10645
intro 10646
mp 10611 2996 10647
mp 10613 10648 9606
intro 10649
mp 10616 10625 10650
intro 10651
mp 10619 10624 10652
intro 10653
mp 10622 10623 10654
intro 10655
mp 10590 10591 10656
intro 10657
mp 10521 2996 10658
intro 10659
imp 8709 89
all 10661
imp 10662 89
imp 8738 89
all 10664
imp 10665 89
imp 532 10666
spec 10667 1 2996
+ 252 1
= 10669 17
imp 10670 89
all 10671
imp 10672 89
= 7 252
imp 10674 89
all 10675
imp 10676 89
= 3109 5
imp 10678 89
all 10679
imp 10680 89
imp 10681 201
imp 3117 10682
s 55
spec 3039 10684 3040
spec 10683 5 10685
= 208 10684
= 6 1
imp 10688 201
spec 125 208 2996
spec 10689 10684 10690
= 1 252
= 252 1
+ 1 51
spec 15 1 2996
spec 14 51 10695
= 1 3153
= 3153 1
+ 1 0
s 10699
= 3161 208
add0 1
law 10702
refl 10700
law 10704
subst 10701 10699 1 10703 10705
addS 1 0
law 10707
subst 10698 10700 208 10706 10708
refl 10694
law 10710
subst 10697 10694 208 10709 10711
= 252 208
refl 10684
law 10714
subst 10713 55 1 10643 10715
subst 10693 208 10694 10712 10716
subst 10693 10694 328 10696 10717
subst 10692 10684 328 10718 10715
subst 10688 10694 328 10696 10712
subst 10688 328 10684 10719 10720
mp 10687 10691 10721
mp 10677 10686 10722
= 1650 17
imp 10724 89
all 10725
imp 10726 89
= 10669 1544
imp 10728 89
all 10729
imp 10730 89
* 285 17
= 3109 10732
imp 10733 89
all 10734
imp 10735 89
+ 10732 1
= 10737 5
imp 10738 89
all 10739
imp 10740 89
imp 10741 10681
imp 10736 10742
= 3124 17
imp 10744 89
all 10745
imp 10746 89
imp 123 3128
imp 10747 10748
all 10749
spec 140 10684 2996
spec 10750 370 10751
spec 10743 5 10752
* 621 5
= 3109 10754
imp 10755 89
all 10756
imp 10757 89
imp 123 10758
imp 332 10759
imp 2326 10760
all 10761
spec 3251 127 3252
spec 10762 1 10763
spec 3241 1 10764
imp 2089 89
imp 8781 89
imp 10767 1649
spec 351 127 2996
spec 10768 51 10769
mp 10766 10770 2996
mp 2100 10765 10771
spec 3272 1 3273
mp 112 10773 3044
= 1546 0
mul0 127
law 10776
subst 10775 0 1 3314 10777
= 1 1544
refl 370
law 10780
subst 10779 370 5 2996 10781
subst 1656 370 0 10778 10782
mp 1444 2996 10783
intro 10784
subst 206 0 1 2996 3292
mp 206 10785 10786
intro 10787
mp 3270 10774 10788
mp 361 10772 10789
spec 107 1 2996
mp 107 10790 10791
mp 10731 10753 10792
= 1544 1
imp 10794 10741
spec 125 370 2996
spec 10795 5 10796
mp 1108 10797 2996
mp 10727 10793 10798
mp 10673 10723 10799
mp 349 10668 10800
imp 2872 89
all 10802
imp 10803 89
imp 6048 89
all 10805
imp 10806 89
imp 6129 89
all 10808
imp 10809 89
= 412 0
imp 3620 10811
imp 2617 10811
= 184 4773
imp 10814 89
all 10815
imp 10816 89
imp 10817 3640
all 10818
all 10819
s 1313
* 10821 5
s 10822
= 769 10823
imp 10824 89
all 10825
imp 10826 89
* 1 10823
+ 10828 127
= 17 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10827 10834
imp 10835 89
imp 10836 89
imp 10820 10837
imp 10838 89
imp 10839 89
imp 265 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 2822
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 6037
imp 10854 89
imp 10855 89
imp 10813 10856
imp 10857 89
imp 10858 89
imp 10812 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
spec 10808 183 2996
= 183 0
imp 2623 10866
imp 2283 10866
= 184 3508
imp 10869 89
all 10870
imp 10871 89
imp 10872 2642
all 10873
all 10874
s 893
* 10876 5
s 10877
= 769 10878
imp 10879 89
all 10880
imp 10881 89
* 1 10878
+ 10883 127
= 17 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10882 10889
imp 10890 89
imp 10891 89
imp 10875 10892
imp 10893 89
imp 10894 89
imp 265 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 10903 9219
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 2327 2669
imp 2605 10909
imp 10910 89
imp 10908 10911
imp 10912 89
imp 10913 89
imp 10868 10914
imp 10915 89
imp 10916 89
imp 10867 10917
imp 10918 89
spec 10862 5 2996
mp 2623 2996 2996
intro 10921
dne 10922
intro 10923
mp 10867 2996 10924
mp 2283 2996 2996
intro 10926
dne 10927
intro 10928
mp 10868 2996 10929
= 184 1313
imp 10931 89
all 10932
imp 10933 89
imp 10934 2301
all 10935
all 10936
* 127 827
s 10938
+ 10939 1
s 667
* 10941 5
s 10942
= 10940 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 10938
= 17 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
imp 10956 89
imp 10937 10957
imp 10958 89
imp 10959 89
imp 265 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
* 1 621
* 10969 5
= 10970 142
imp 10971 89
imp 10968 10972
imp 10973 89
spec 10906 10969 2996
* 127 1266
s 10976
+ 10977 1
= 10978 10878
imp 10979 89
all 10980
imp 10981 89
+ 10883 10976
= 17 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10982 10988
imp 10989 89
imp 10990 89
imp 10875 10991
imp 10992 89
imp 10993 89
imp 265 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 2695 11002
imp 787 3640
all 11004
all 11005
imp 11006 881
imp 11007 89
imp 11008 89
imp 265 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 897 3640
all 11018
all 11019
* 127 2285
s 11021
+ 11022 1
= 11023 906
imp 11024 89
all 11025
imp 11026 89
+ 911 11021
= 17 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 89
imp 11020 11036
imp 11037 89
imp 11038 89
imp 265 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11017 11047
all 11048
spec 934 621 2996
spec 11049 17 11050
spec 11003 1 11051
mp 2360 11052 2996
mp 10968 2996 11053
* 862 17
= 11055 1
* 621 64
* 628 7824
= 11058 1
= 11058 2664
refl 11057
law 11061
subst 11060 64 127 2996 11062
subst 11059 7642 142 2996 11063
* 1 936
= 1 11058
* 1 10754
* 628 17
* 5 11068
= 11069 59
* 1 628
= 2664 11071
spec 66 621 2996
spec 11072 5 11073
refl 11067
law 11075
subst 11070 10754 936 11074 11076
* 862 1
* 5 2664
= 11078 11079
spec 85 621 7828
spec 11080 5 11081
* 2328 5
* 628 5
* 11084 17
= 11085 2198
spec 11072 1 11073
refl 11083
law 11088
subst 11086 2328 10969 11087 11089
= 1 11085
* 11084 1
* 628 59
= 11092 11093
* 794 5
* 11095 1
* 794 59
= 11096 11097
all 11098
spec 86 621 2996
spec 11099 1 11100
spec 11094 5 11101
subst 11091 11083 11057 11102 11089
subst 11059 11083 10970 11090 11103
subst 11059 10970 11067 11082 11104
subst 11059 11067 11065 11077 11105
subst 11066 11057 11065 11106 11062
subst 11056 11067 11065 11077 11082
subst 11056 11065 11057 11107 11108
subst 11056 11057 142 11064 11109
mp 10971 11054 11110
intro 11111
mp 10974 10975 11112
intro 11113
mp 10908 2996 11114
mp 2605 2996 2996
= 2664 0
refl 127
law 11118
subst 2548 127 0 2996 11119
mul0 621
law 11121
subst 11117 0 127 11120 11122
* 628 142
= 1 11124
refl 7642
law 11126
subst 11125 7642 142 2996 11127
subst 3063 7642 0 11123 11128
mp 2283 2996 11129
intro 11130
mp 2138 11116 11131
intro 11132
intro 11133
mp 10910 11115 11134
intro 11135
mp 10913 10930 11136
intro 11137
mp 10916 10925 11138
intro 11139
mp 10919 10920 11140
intro 11141
mp 10864 10865 11142
intro 11143
intro 11144
mp 1297 2996 2996
intro 11146
intro 11147
mp 8507 2996 11148
intro 11149
dne 11150
mp 1297 11145 11151
intro 11152
mp 2360 2996 2996
intro 11154
intro 11155
mp 8507 2996 11156
intro 11157
dne 11158
mp 2360 11153 11159
intro 11160
mp 8508 11161 2996
mp 10810 2996 11162
intro 11163
gen 11164
mp 8510 2996 11165
intro 11166
dne 11167
intro 11168
mp 8513 2996 2996
intro 11170
intro 11171
mp 8515 2996 11172
intro 11173
dne 11174
mp 8513 11169 11175
intro 11176
mp 8511 2996 2996
intro 11178
intro 11179
mp 8515 2996 11180
intro 11181
dne 11182
mp 8511 11177 11183
intro 11184
mp 8516 2996 2996
intro 11186
intro 11187
mp 8518 2996 11188
intro 11189
dne 11190
mp 8516 11185 11191
intro 11192
mp 8518 2996 10084
intro 11194
dne 11195
mp 1604 11193 11196
intro 11197
mp 8519 2996 2996
intro 11199
intro 11200
mp 8521 2996 11201
intro 11202
dne 11203
mp 8519 11198 11204
intro 11205
mp 2345 2996 2996
intro 11207
intro 11208
mp 8521 2996 11209
intro 11210
dne 11211
mp 2345 11206 11212
intro 11213
mp 8522 11214 2996
mp 10807 2996 11215
intro 11216
gen 11217
mp 8524 2996 11218
intro 11219
dne 11220
mp 10804 2996 11221
intro 11222
gen 11223
mp 9035 10801 11224
intro 11225
dne 11226
mp 10663 2996 11227
intro 11228
gen 11229
mp 1110 2996 11230
intro 11231
dne 11232
mp 10521 2996 11233
intro 11234
mp 1849 10660 11235
intro 11236
dne 11237
mp 10521 2996 11238
intro 11239
mp 206 2996 2996
intro 11241
dne 11242
intro 11243
intro 11244
mp 10613 10648 11245
intro 11246
mp 10616 10625 11247
intro 11248
mp 10619 10624 11249
intro 11250
mp 10622 10623 11251
intro 11252
mp 10590 10591 11253
intro 11254
mp 10521 2996 11255
intro 11256
mp 207 11240 11257
intro 11258
dne 11259
mp 10521 2996 11260
intro 11261
imp 739 1876
imp 2100 11263
spec 7489 17 7490
spec 11264 51 11265
mp 1840 11266 2996
mp 2128 11267 2996
mp 7479 7480 11268
intro 11269
dne 11270
intro 11271
intro 11272
mp 10613 10648 11273
intro 11274
mp 10616 10625 11275
intro 11276
mp 10619 10624 11277
intro 11278
mp 10622 10623 11279
intro 11280
mp 10590 10591 11281
intro 11282
mp 10521 2996 11283
intro 11284
mp 10570 11262 11285
intro 11286
dne 11287
intro 11288
imp 1608 10666
spec 11290 1 2996
mp 532 11291 5821
intro 11292
gen 11293
mp 10557 11289 11294
intro 11295
gen 11296
intro 11297
gen 11298
mp 10565 10569 11299
mp 10554 10562 11300
gen 11301
mp 2124 10551 11302
intro 11303
imp 349 2084
all 11305
all 11306
imp 3008 2084
spec 11306 208 2996
spec 11308 1 11309
mp 3004 11310 3012
gen 11311
intro 11312
all 11308
imp 11306 11314
all 11315
imp 3022 2084
all 11317
ind 11306
mp 11318 11319 3050
spec 1913 1 2996
= 51 1
imp 11322 89
imp 11323 1876
imp 361 11324
spec 225 51 2996
spec 11325 1 11326
mp 206 2996 10786
intro 11328
mp 3270 10774 11329
mp 361 11327 11330
refl 51
law 11332
subst 979 51 1 2996 11333
mp 979 2996 11334
intro 11335
mp 11323 11331 11336
mp 1876 11321 11337
mp 1884 11338 2996
imp 3055 89
imp 532 2084
spec 11341 1 2996
mp 349 11342 2996
imp 1876 11323
spec 204 51 2996
spec 11344 1 11345
mp 1876 11346 2996
subst 1877 1 51 2996 3313
mp 11322 11347 11348
intro 11349
mp 1841 11343 11350
imp 1883 9388
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
spec 11354 1 2996
imp 1111 1107
imp 5174 11358
spec 1115 1 2996
spec 1114 5 11360
spec 11359 17 11361
mp 397 11362 2996
mp 5174 11363 2996
mp 525 5577 11364
intro 11365
mp 3053 11357 11366
intro 11367
intro 11368
mp 397 11369 5777
intro 11370
mp 1883 11371 5782
intro 11372
mp 2080 11373 2996
mp 11356 2996 11374
intro 11375
gen 11376
mp 2082 11351 11377
intro 11378
dne 11379
intro 11380
mp 349 2996 2996
intro 11382
intro 11383
mp 1904 2996 11384
intro 11385
dne 11386
mp 349 11381 11387
intro 11388
mp 1876 2996 2996
intro 11390
intro 11391
mp 1904 2996 11392
intro 11393
dne 11394
mp 1876 11389 11395
intro 11396
mp 1905 2996 2996
intro 11398
intro 11399
mp 1907 2996 11400
intro 11401
dne 11402
mp 1905 11397 11403
intro 11404
mp 1907 2996 5774
intro 11406
dne 11407
mp 397 11405 11408
intro 11409
mp 1908 11410 2996
mp 11340 2996 11411
intro 11412
gen 11413
mp 1910 11339 11414
intro 11415
dne 11416
mp 2083 2996 11417
intro 11418
imp 92 89
imp 1883 11420
imp 11421 89
spec 2081 1 2996
spec 92 1 2996
mp 92 5577 11424
intro 11425
mp 11422 11423 11426
intro 11427
mp 2083 2996 11428
intro 11429
mp 1884 11419 11430
intro 11431
dne 11432
mp 2083 2996 11433
intro 11434
* 249 1
= 11436 5
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 2078 11441
imp 11442 89
spec 2081 249 2996
mp 2078 2996 2996
spec 102 249 2996
subst 11440 0 1 3314 11446
mp 11440 11445 11447
intro 11448
mp 11443 11444 11449
intro 11450
mp 2083 2996 11451
intro 11452
mp 207 11435 11453
intro 11454
dne 11455
intro 11456
intro 11457
imp 1608 2084
spec 11459 1 2996
mp 532 11460 5821
intro 11461
gen 11462
mp 11306 11458 11463
intro 11464
gen 11465
intro 11466
gen 11467
mp 11316 11320 11468
mp 11307 11313 11469
mp 2085 11304 11470
intro 11471
imp 2071 89
imp 5883 11473
imp 1876 11474
all 11475
s 249
+ 11477 1
* 249 249
= 11478 11479
imp 11480 89
all 11481
imp 11482 89
= 11478 1935
imp 11484 89
all 11485
imp 11486 89
imp 219 11473
imp 1876 11488
all 11489
imp 11490 2078
imp 11487 11491
imp 2067 11492
spec 2062 249 2996
spec 11493 51 11494
+ 249 0
= 11496 249
spec 2065 0 2996
= 11496 1
+ 51 51
= 1 11500
= 11500 1
+ 51 0
s 11503
= 11504 208
add0 51
law 11506
refl 11504
law 11508
subst 11505 11503 51 11507 11509
addS 51 0
law 11511
subst 11502 11504 249 11510 11512
refl 11500
law 11514
subst 11501 11500 249 11513 11515
refl 249
law 11517
subst 2072 249 11500 11516 11518
+ 11500 0
add0 11500
law 11521
= 11496 10699
refl 11496
law 11524
subst 11523 249 11500 11516 11525
subst 11499 11520 11500 11522 11526
subst 11499 11500 249 11519 11527
mp 11497 11498 11528
intro 11529
mp 2067 11495 11530
+ 11477 51
= 11532 11479
spec 11481 51 2996
= 11532 1
+ 51 11500
+ 51 11536
= 1 11479
= 11479 1
* 11500 11500
= 11540 1
+ 11500 11500
+ 11500 1
+ 51 328
= 11543 11544
+ 3150 1
+ 51 8
= 11546 11547
all 11548
spec 23 51 2996
spec 11549 51 11550
spec 11545 11500 11551
* 51 11500
+ 11553 11553
= 11554 1
+ 11500 11553
= 11556 11543
= 11553 1
+ 1921 1921
= 11559 1
+ 51 1921
= 11561 328
spec 56 51 2996
refl 11561
law 11564
subst 11562 1921 51 11563 11565
+ 1 1921
= 11559 11567
refl 11559
law 11569
subst 11568 1921 51 11563 11570
subst 11560 11561 11500 11566 11571
* 51 328
+ 1921 55
= 11573 11574
* 51 8
+ 251 55
= 11576 11577
all 11578
spec 74 51 2996
spec 11579 51 11580
spec 11575 51 11581
subst 11558 11559 11500 11572 11582
refl 11556
law 11584
subst 11557 11553 11500 11583 11585
+ 1 11553
= 11554 11587
refl 11554
law 11589
subst 11588 11553 11500 11583 11590
subst 11555 11556 11542 11586 11591
* 11500 1
+ 55 55
= 11593 11594
* 3150 1
+ 55 59
= 11596 11597
all 11598
spec 80 51 2996
spec 11599 51 11600
spec 11595 11500 11601
subst 11541 11554 11542 11592 11602
subst 11541 11542 11537 11552 11603
* 11500 249
= 11605 11593
refl 11605
law 11607
subst 11606 249 11500 11516 11608
* 1 249
= 11479 11610
refl 11479
law 11612
subst 11611 249 11500 11516 11613
subst 11539 11605 11540 11609 11614
subst 11539 11540 11537 11604 11615
subst 11538 11479 11537 11616 11613
+ 11536 51
= 11618 1
+ 11500 51
+ 51 11620
= 11621 328
spec 11545 51 11551
refl 11621
law 11624
subst 11622 11620 11536 11623 11625
+ 11536 1
+ 51 11543
= 11627 11628
spec 11549 11500 11550
spec 11629 51 11630
subst 11619 11621 11537 11626 11631
= 11532 10694
= 11477 1
s 11500
= 1 11620
= 11620 1
s 11520
= 11638 208
refl 11638
law 11640
subst 11639 11520 11500 11522 11641
addS 11500 0
law 11643
subst 11637 11638 11635 11642 11644
refl 11620
law 11646
subst 11636 11620 11635 11645 11647
= 11477 208
refl 11477
law 11650
subst 11649 249 11500 11516 11651
subst 11634 11635 11620 11648 11652
subst 11634 11620 11536 11623 11653
refl 11532
law 11655
subst 11633 11477 11536 11654 11656
subst 11535 11618 11537 11632 11657
subst 11535 11537 11479 11617 11658
mp 11533 11534 11659
intro 11660
mp 11483 11531 11661
spec 7489 1 7490
spec 7488 51 11663
mp 1876 11664 2996
mp 5883 11665 2996
mp 7479 7480 11666
intro 11667
intro 11668
intro 11669
gen 11670
mp 11476 11662 11671
mp 2078 11472 11672
intro 11673
= 1941 142
imp 11675 89
all 11676
imp 11677 89
= 323 1935
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11678 11683
imp 11684 89
imp 11685 123
all 11686
imp 11687 2049
imp 1876 11688
all 11689
imp 11690 89
imp 1994 11691
imp 11692 89
imp 2058 11693
imp 11693 2058
imp 11695 89
imp 11694 11696
spec 2047 5 2996
mp 11695 2996 2996
intro 11699
intro 11700
mp 11697 11698 11701
intro 11702
dne 11703
mp 1994 2996 2996
imp 393 9388
imp 1876 11706
spec 11707 1 2996
mp 1876 11708 2996
imp 3036 89
imp 11710 393
spec 1931 5 2996
spec 11711 1 11712
imp 11685 89
all 11714
spec 1982 17 2996
= 323 142
imp 11717 89
all 11718
imp 11719 89
spec 196 127 2996
* 412 412
+ 11722 1
= 11723 142
imp 11724 89
all 11725
imp 11726 89
= 323 11722
imp 11728 89
all 11729
imp 11730 89
* 322 322
= 8550 11732
imp 11733 89
all 11734
imp 11735 89
+ 11732 1
= 11737 5
imp 11738 89
all 11739
imp 11740 89
= 8550 5
imp 11742 89
all 11743
imp 11744 89
imp 11741 11745
imp 11736 11746
+ 893 1
= 11748 17
imp 11749 89
all 11750
imp 11751 89
= 11748 5
imp 11753 89
all 11754
imp 11755 89
imp 123 11756
imp 11752 11757
all 11758
* 183 183
spec 140 412 2996
spec 11759 11760 11761
spec 11747 127 11762
mp 11731 11763 2996
= 11723 453
imp 11765 89
all 11766
imp 11767 89
= 11737 2013
imp 11769 89
all 11770
imp 11771 89
= 2014 5
imp 11773 89
all 11774
imp 11775 89
imp 11776 11741
imp 11772 11777
* 667 667
+ 11779 1
= 11780 17
imp 11781 89
all 11782
imp 11783 89
= 11780 5
imp 11785 89
all 11786
imp 11787 89
imp 123 11788
imp 11784 11789
all 11790
* 1 1
spec 140 11760 2996
spec 11791 11792 11793
spec 11778 127 11794
= 11737 69
imp 11796 89
all 11797
imp 11798 89
imp 3138 11799
imp 3134 11800
= 8550 127
imp 11802 89
all 11803
imp 11804 89
* 667 17
+ 11806 1
= 11807 163
imp 11808 89
all 11809
imp 11810 89
imp 123 11811
imp 11805 11812
all 11813
= 11748 127
imp 11815 89
all 11816
imp 11817 89
* 893 17
+ 11819 1
= 11820 163
imp 11821 89
all 11822
imp 11823 89
imp 123 11824
imp 11818 11825
all 11826
all 11827
spec 172 183 2996
spec 11828 1 11829
spec 11814 183 11830
spec 11801 1 11831
imp 136 3138
imp 327 11833
= 8550 17
imp 11835 89
all 11836
imp 11837 89
imp 123 11745
imp 11838 11839
all 11840
spec 140 183 2996
spec 11841 5 11842
spec 11834 1 11843
mp 3032 11844 2996
= 1941 285
imp 11846 89
all 11847
imp 11848 89
= 8550 1935
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11849 11854
imp 11855 89
imp 11856 136
spec 11857 1 2996
mp 11685 11858 2996
mp 123 11845 11859
mp 3036 11832 11860
mp 3036 11861 11860
mp 11768 11795 11862
mp 11678 2996 2996
intro 11864
intro 11865
mp 11684 2996 11866
intro 11867
dne 11868
mp 11678 11863 11869
mp 11727 11764 11870
mp 11720 11721 11871
mp 89 2996 11872
intro 11873
gen 11874
mp 11715 11716 11875
intro 11876
dne 11877
intro 11878
mp 1929 11713 11879
mp 219 11709 11880
mp 525 11881 2996
intro 11882
intro 11883
intro 11884
gen 11885
mp 11690 11705 11886
intro 11887
mp 11693 11704 11888
intro 11889
intro 11890
intro 11891
gen 11892
gen 11893
mp 2063 11674 11894
intro 11895
mp 1882 2996 11392
intro 11897
dne 11898
mp 1876 2996 11899
imp 2029 89
all 11901
spec 1982 5 2996
imp 3036 1884
imp 1840 11904
imp 1111 11905
spec 1998 5 2996
spec 11906 17 11907
mp 5174 11908 2996
mp 1994 11909 2996
= 769 183
imp 11911 89
all 11912
imp 11913 89
imp 201 3036
imp 11914 11915
spec 3141 208 3142
spec 11916 17 11917
imp 136 5816
spec 190 5 2996
spec 11919 1 11920
imp 11685 136
spec 11922 1 2996
mp 2029 11923 2996
mp 123 11921 11924
mp 188 11918 11925
imp 11685 1608
spec 2011 17 2996
mp 1840 11928 3261
spec 11927 1 11929
mp 2029 11930 2996
mp 532 11926 11931
mp 844 11910 11932
mp 1847 11933 2996
mp 89 2996 11934
intro 11935
gen 11936
mp 11902 11903 11937
intro 11938
dne 11939
intro 11940
intro 11941
intro 11942
gen 11943
mp 2039 11900 11944
intro 11945
intro 11946
mp 2043 2996 11947
mp 1876 11321 2996
mp 1884 11949 2996
imp 11856 123
all 11951
imp 11952 9388
imp 1876 11953
spec 11954 1 2996
spec 1901 1 2996
spec 1900 17 11956
spec 523 5 2996
= 7824 1
= 1 69
refl 59
law 11961
subst 11960 59 64 7837 11962
subst 11959 59 17 2996 11963
mp 4538 11958 11964
intro 11965
mp 525 11957 11966
= 0 17
spec 4486 17 4487
spec 4494 17 4499
mp 4492 11970 4501
mp 1840 11971 2996
mp 602 11969 11972
refl 17
law 11974
subst 1425 17 0 2996 11975
mp 11968 11973 11976
intro 11977
mp 1251 11967 11978
mp 206 11979 10786
intro 11980
mp 3270 10774 11981
mp 361 11327 11982
imp 3036 1657
spec 204 5 2996
spec 11984 17 11985
mp 844 11986 2996
= 70 17
spec 53 5 2996
subst 11988 51 1 11348 11989
subst 11960 59 5 11990 11962
subst 1656 59 17 2996 11991
mp 1694 11987 11992
intro 11993
mp 979 11994 11334
intro 11995
mp 11323 11983 11996
mp 1876 11955 11997
= 2014 142
imp 11999 89
all 12000
imp 12001 89
* 127 127
+ 12003 1
= 12004 285
imp 12005 89
all 12006
imp 12007 89
imp 12008 11857
= 2014 621
imp 12010 89
all 12011
imp 12012 89
= 1941 621
imp 12014 89
all 12015
imp 12016 89
= 11748 1935
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 12017 12022
imp 12023 89
imp 12024 123
imp 12013 12025
all 12026
spec 2033 127 2996
spec 12027 5 12028
spec 12009 1 12029
all 1611
imp 12031 89
= 2014 462
imp 12033 89
all 12034
imp 12035 89
= 12004 1640
imp 12037 89
all 12038
imp 12039 89
= 12004 5
imp 12041 89
all 12042
imp 12043 89
imp 3204 12044
imp 12040 12045
* 142 142
+ 12047 1
= 12048 17
imp 12049 89
all 12050
imp 12051 89
= 12048 5
imp 12053 89
all 12054
imp 12055 89
imp 123 12056
imp 12052 12057
all 12058
spec 140 453 2996
spec 12059 69 12060
spec 12046 127 12061
= 128 142
imp 12063 89
all 12064
imp 12065 89
= 12004 1544
imp 12067 89
all 12068
imp 12069 89
imp 136 12070
imp 12066 12071
= 143 285
imp 12073 89
all 12074
imp 12075 89
= 162 1512
imp 12077 89
all 12078
imp 12079 89
imp 123 12080
imp 12076 12081
all 12082
= 10737 163
imp 12084 89
all 12085
imp 12086 89
imp 123 12087
imp 8889 12088
all 12089
all 12090
spec 172 5 2996
spec 12091 17 12092
spec 12083 5 12093
spec 12072 5 12094
imp 132 89
imp 739 89
imp 12097 477
spec 221 17 2996
spec 12098 5 12099
mp 12096 12100 2996
mp 488 12095 12101
mp 3227 12102 3298
mp 12036 12062 12103
= 69 127
spec 3302 127 3303
mp 12105 12106 2996
mp 12032 12104 12107
mp 12002 12030 12108
mp 11685 12109 2996
intro 12110
gen 12111
mp 11687 11998 12112
mp 525 12113 11966
mp 89 2996 12114
intro 12115
all 11922
spec 11954 5 2996
mp 1994 12118 2996
= 12004 142
imp 12120 89
all 12121
imp 12122 89
= 12048 285
imp 12124 89
all 12125
imp 12126 89
imp 11856 739
imp 12127 12128
spec 12027 17 12028
spec 12129 1 12130
= 12004 462
imp 12132 89
all 12133
imp 12134 89
= 12048 1640
imp 12136 89
all 12137
imp 12138 89
imp 3204 12056
imp 12139 12140
* 285 285
+ 12142 1
= 12143 17
imp 12144 89
all 12145
imp 12146 89
= 12143 5
imp 12148 89
all 12149
imp 12150 89
imp 123 12151
imp 12147 12152
all 12153
spec 140 2013 2996
spec 12154 69 12155
spec 12141 127 12156
= 128 127
imp 12158 89
all 12159
imp 12160 89
= 143 142
imp 12162 89
all 12163
imp 12164 89
= 12048 1544
imp 12166 89
all 12167
imp 12168 89
imp 739 12169
imp 12165 12170
= 2164 285
imp 12172 89
all 12173
imp 12174 89
= 10737 1512
imp 12176 89
all 12177
imp 12178 89
imp 123 12179
imp 12175 12180
all 12181
= 2277 127
imp 12183 89
all 12184
imp 12185 89
* 621 17
+ 12187 1
= 12188 163
imp 12189 89
all 12190
imp 12191 89
imp 123 12192
imp 12186 12193
all 12194
all 12195
spec 172 17 2996
spec 12196 17 12197
spec 12182 17 12198
spec 12171 5 12199
spec 107 17 2996
mp 12161 12200 12201
mp 132 12202 2996
mp 12135 12157 12203
mp 12032 12204 12107
mp 12123 12131 12205
mp 11685 12206 2996
intro 12207
gen 12208
mp 12117 12119 12209
mp 5174 12210 2996
mp 89 2996 12211
intro 12212
mp 215 12116 12213
intro 12214
dne 12215
mp 89 2996 12216
intro 12217
gen 12218
mp 396 2996 12219
intro 12220
dne 12221
intro 12222
mp 349 12223 11387
intro 12224
mp 1876 12225 11395
intro 12226
mp 1905 12227 11403
intro 12228
mp 397 12229 11408
intro 12230
mp 1908 12231 2996
mp 89 2996 12232
intro 12233
gen 12234
mp 1910 11950 12235
intro 12236
dne 12237
intro 12238
dne 12239
intro 12240
mp 2039 2996 2996
intro 12242
intro 12243
mp 2041 2996 12244
intro 12245
dne 12246
mp 2039 12241 12247
intro 12248
mp 2041 2996 11392
intro 12250
dne 12251
mp 1876 12249 12252
intro 12253
mp 2042 12254 2996
intro 12255
mp 2044 11948 12256
intro 12257
gen 12258
mp 2048 11896 12259
intro 12260
spec 1931 1 2996
spec 1930 5 12262
= 769 127
imp 12264 89
all 12265
imp 12266 89
spec 196 17 2996
+ 1935 1
= 12269 127
imp 12270 89
all 12271
imp 12272 89
= 323 11760
imp 12274 89
all 12275
imp 12276 89
+ 11760 1
= 12278 5
imp 12279 89
all 12280
imp 12281 89
imp 12282 3138
imp 12277 12283
* 208 208
spec 11841 12285 11842
spec 12284 17 12286
mp 2026 2996 2996
intro 12288
intro 12289
mp 2028 2996 12290
intro 12291
dne 12292
mp 2026 12287 12293
= 12269 2013
imp 12295 89
all 12296
imp 12297 89
= 12278 12003
imp 12299 89
all 12300
imp 12301 89
imp 12044 12282
imp 12302 12303
= 11723 17
imp 12305 89
all 12306
imp 12307 89
= 11723 5
imp 12309 89
all 12310
imp 12311 89
imp 123 12312
imp 12308 12313
all 12314
spec 140 12285 2996
spec 12315 453 12316
spec 12304 17 12317
= 12278 163
imp 12319 89
all 12320
imp 12321 89
imp 201 12322
imp 844 12323
= 769 142
imp 12325 89
all 12326
imp 12327 89
* 412 17
+ 12329 1
= 12330 1544
imp 12331 89
all 12332
imp 12333 89
imp 123 12334
imp 12328 12335
all 12336
* 322 17
+ 12338 1
= 12339 163
imp 12340 89
all 12341
imp 12342 89
imp 123 12343
imp 327 12344
all 12345
all 12346
spec 172 208 2996
spec 12347 5 12348
spec 12337 208 12349
spec 12324 5 12350
mp 349 12351 2996
mp 349 12352 2996
mp 12298 12318 12353
mp 2018 12354 2996
mp 12273 12294 12355
mp 12267 12268 12356
intro 12357
mp 1903 12263 12358
intro 12359
intro 12360
gen 12361
gen 12362
gen 12363
mp 2034 12261 12364
intro 12365
imp 2029 532
imp 1840 12367
spec 2008 5 2996
spec 12368 1 12369
mp 1994 12370 2996
mp 1960 12371 2996
intro 12372
gen 12373
intro 12374
gen 12375
mp 2012 12366 12376
intro 12377
imp 401 532
spec 351 5 2996
spec 12379 1 12380
= 184 17
imp 12382 89
all 12383
imp 12384 89
spec 196 5 2996
= 2014 17
imp 12387 89
all 12388
imp 12389 89
= 184 2013
imp 12391 89
all 12392
imp 12393 89
= 769 12003
imp 12395 89
all 12396
imp 12397 89
imp 12044 3036
imp 12398 12399
spec 3141 453 3142
spec 12400 5 12401
spec 2004 5 2996
mp 1994 12403 2996
mp 12394 12402 12404
= 2014 453
imp 12406 89
all 12407
imp 12408 89
= 12004 2013
imp 12410 89
all 12411
imp 12412 89
imp 11776 12044
imp 12413 12414
spec 12059 11792 12060
spec 12415 5 12416
= 12004 69
imp 12418 89
all 12419
imp 12420 89
imp 136 12421
imp 132 12422
spec 12091 1 12092
spec 170 5 12424
spec 12423 1 12425
mp 123 12426 2996
mp 123 12427 2996
mp 12409 12417 12428
mp 1953 2996 2996
intro 12430
intro 12431
mp 1959 2996 12432
intro 12433
dne 12434
mp 1953 12429 12435
mp 12390 12405 12436
mp 12385 12386 12437
intro 12438
mp 215 12381 12439
intro 12440
intro 12441
gen 12442
gen 12443
mp 2009 12378 12444
intro 12445
= 10669 453
imp 12447 89
all 12448
imp 12449 89
spec 10683 11792 10685
mp 10677 12451 10722
= 3109 2013
imp 12453 89
all 12454
imp 12455 89
imp 11776 10681
imp 12456 12457
spec 10750 11792 10751
spec 12458 11792 12459
= 3109 69
imp 12461 89
all 12462
imp 12463 89
imp 123 12464
imp 332 12465
imp 1994 12466
spec 3251 1 3252
spec 3250 1 12468
spec 12467 1 12469
mp 1876 12470 2996
spec 4494 1 4499
mp 4492 12472 4501
mp 1876 12473 2996
mp 361 12471 12474
mp 107 12475 10791
mp 12450 12460 12476
= 11792 11792
= 453 1
imp 12479 11776
spec 125 11792 2996
spec 12480 11792 12481
refl 11792
law 12483
mp 12478 12482 12484
mp 1945 12477 12485
mp 12450 12452 12486
intro 12487
gen 12488
mp 2005 12446 12489
intro 12490
= 17 51
imp 12492 89
imp 1657 1884
imp 12493 12494
imp 1111 12495
spec 1989 5 2996
spec 12496 1 12497
mp 1107 12498 2996
= 51 5
spec 11344 5 11345
mp 1994 12501 2996
subst 1445 5 51 2996 3279
mp 12500 12502 12503
intro 12504
mp 1985 12499 12505
spec 11984 1 11985
mp 201 12507 2996
mp 202 12506 12508
intro 12509
intro 12510
intro 12511
gen 12512
gen 12513
mp 1999 12491 12514
intro 12515
mp 1880 2996 2996
intro 12517
intro 12518
mp 1882 2996 12519
intro 12520
dne 12521
spec 1879 5 12522
mp 1107 12523 2996
mp 1985 12524 2996
mp 119 2996 12525
intro 12526
intro 12527
intro 12528
intro 12529
gen 12530
gen 12531
mp 1990 12516 12532
intro 12533
= 1941 183
imp 12535 89
all 12536
imp 12537 89
+ 289 1
= 12539 1935
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12538 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 1982 12549
all 12550
= 1941 0
imp 12552 89
all 12553
imp 12554 89
= 328 1935
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12555 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
ind 1982
spec 12563 0 2996
mp 1928 12567 2996
intro 12568
mp 12565 12566 12569
= 1941 322
imp 12571 89
all 12572
imp 12573 89
+ 904 1
= 12575 1935
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12574 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 2029 12585
spec 1978 5 2996
spec 12586 1 12587
mp 1960 12588 2996
mp 1976 2996 12589
intro 12590
gen 12591
mp 1981 2996 12592
intro 12593
dne 12594
intro 12595
gen 12596
mp 12551 12570 12597
mp 1983 12534 12598
intro 12599
= 12269 183
imp 12601 89
all 12602
imp 12603 89
s 6
* 12605 12605
= 12539 12606
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 12604 12611
imp 12612 89
spec 1974 208 2996
* 289 289
= 7 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12282 12620
imp 12621 89
= 8 11760
imp 12623 89
all 12624
imp 12625 89
= 1935 1
imp 12626 12627
imp 12282 12628
spec 229 12285 2996
spec 12629 6 12630
= 1966 5
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
= 8 412
imp 12637 89
all 12638
imp 12639 89
imp 12636 12640
spec 1931 6 2996
spec 12641 12285 12642
mp 12544 12643 2996
mp 12604 12631 12644
mp 1957 2996 2996
intro 12646
intro 12647
mp 1959 2996 12648
intro 12649
dne 12650
mp 1957 12645 12651
spec 1948 208 2996
subst 12622 12285 6 12652 12653
mp 12613 12614 12654
intro 12655
mp 1976 2996 12656
intro 12657
spec 1974 1 2996
= 25 183
imp 12660 89
all 12661
imp 12662 89
imp 136 11776
imp 2018 12664
= 12004 17
imp 12666 89
all 12667
imp 12668 89
imp 123 12044
imp 12669 12670
all 12671
spec 140 11792 2996
spec 12672 5 12673
spec 12665 6 12674
mp 1953 12675 12435
spec 117 5 2996
mp 12663 12676 12677
mp 12538 2996 12678
mp 12543 12679 2996
intro 12680
mp 12546 12659 12681
intro 12682
mp 1976 2996 12683
intro 12684
mp 12544 12658 12685
intro 12686
dne 12687
intro 12688
gen 12689
gen 12690
mp 1979 12600 12691
intro 12692
spec 107 11792 2996
mp 1945 2996 12694
spec 1939 1 2996
mp 1939 12695 12696
intro 12697
gen 12698
mp 1949 12693 12699
intro 12700
s 11792
+ 1 1
+ 12702 12703
= 12704 12285
spec 1937 12703 2996
+ 5 5
+ 1933 12707
= 12708 1
+ 1 11792
+ 1 12710
+ 51 12711
= 1 1935
* 328 328
* 3150 3150
= 12715 1
+ 328 12710
spec 11549 1 11550
spec 11548 12710 12718
* 1 328
+ 11573 12720
* 51 3150
* 5 3150
+ 12722 12723
= 12724 1
+ 328 12720
+ 3150 12723
= 12727 11546
= 12723 1
+ 52 11792
* 5 51
+ 12731 453
+ 1 453
= 12732 12733
spec 53 1 2996
refl 12730
law 12736
subst 12734 52 1 12735 12737
* 5 328
+ 12731 59
= 12739 12740
spec 74 1 2996
spec 73 51 12742
spec 12741 1 12743
subst 12729 12730 12710 12738 12744
refl 12726
law 12746
subst 12728 12720 12710 12745 12747
+ 1 12723
= 12724 12749
= 12722 1
+ 1921 251
= 12752 1
+ 51 55
+ 51 251
= 12755 328
refl 12754
law 12757
subst 12756 55 1 10643 12758
+ 1 251
= 12752 12760
refl 11574
law 12762
subst 12761 1921 51 11563 12763
subst 12753 12754 328 12759 12764
spec 11575 1 11581
subst 12751 11574 328 12765 12766
refl 12721
law 12768
subst 12750 11573 328 12767 12769
subst 12725 12726 12717 12748 12770
spec 11599 1 11600
spec 11598 328 12772
subst 12716 12721 12717 12771 12773
subst 12716 12717 12712 12719 12774
* 328 208
* 3150 6
= 12777 11596
refl 12776
law 12779
subst 12778 208 328 10720 12780
* 1 6
= 1935 12782
refl 12285
law 12784
subst 12783 208 328 10720 12785
subst 12627 12776 12714 12781 12786
subst 12627 12714 12712 12775 12787
subst 12713 12285 12712 12788 12785
+ 51 11792
+ 12790 12703
+ 51 453
+ 12792 12707
= 12793 1
+ 11792 12703
+ 51 12795
+ 453 12707
+ 51 12797
= 12798 328
= 12797 1
+ 11792 1
+ 1 12801
+ 453 5
+ 5 12803
= 12804 8
= 1941 12733
spec 15 11792 2996
spec 12806 1 12807
refl 12802
law 12809
subst 12805 12801 12710 12808 12810
+ 453 8
+ 5 1941
= 12812 12813
+ 2013 8
+ 5 2014
= 12815 12816
all 12817
spec 34 11792 2996
spec 12818 1 12819
spec 12814 1 12820
subst 12800 12802 12711 12811 12821
refl 12796
law 12823
subst 12799 12795 12711 12822 12824
+ 12792 1
+ 51 1941
= 12826 12827
spec 11549 11792 11550
spec 12828 12703 12829
subst 12794 12796 12712 12825 12830
+ 1 12707
= 12708 12832
= 1933 1
+ 11792 51
spec 12806 51 12807
+ 453 51
= 1 12837
= 12837 1
+ 11792 0
s 12840
+ 453 0
s 12842
= 12843 208
add0 11792
law 12845
refl 12841
law 12847
subst 12844 12840 11792 12846 12848
addS 11792 0
law 12850
subst 12839 12841 12702 12849 12851
refl 12835
law 12853
subst 12838 12835 12702 12852 12854
subst 12834 12835 12790 12836 12855
refl 12704
law 12857
subst 12833 12702 12790 12856 12858
subst 12709 12791 12712 12831 12859
subst 12709 12712 12285 12789 12860
mp 12705 12706 12861
intro 12862
gen 12863
mp 1940 12701 12864
intro 12865
imp 219 89
spec 351 1 2996
spec 350 5 12868
mp 12867 12869 2996
mp 201 2996 12870
intro 12871
dne 12872
intro 12873
gen 12874
gen 12875
mp 1932 12866 12876
intro 12877
+ 1915 0
= 12879 0
spec 1918 0 2996
= 12879 1
+ 0 0
= 12879 10699
mul0 0
law 12885
refl 12879
law 12887
subst 12884 1915 0 12886 12888
subst 12882 12883 0 5970 12889
mp 12880 12881 12890
intro 12891
mp 1920 2996 12892
= 11503 1921
spec 1923 0 2996
= 11503 1
= 1 1921
refl 1921
law 12898
subst 12897 1921 51 11563 12899
subst 12896 51 1921 12900 11507
mp 12894 12895 12901
intro 12902
mp 1925 12893 12903
intro 12904
mp 1928 12878 12905
intro 12906
spec 1896 1 2996
mp 1876 12908 2996
mp 1884 12909 2996
imp 532 89
imp 1876 12911
imp 12912 89
imp 12913 89
imp 525 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
spec 12917 1 2996
spec 1900 5 11956
mp 397 12921 2996
spec 4486 5 4487
spec 4494 5 4499
mp 4492 12924 4501
mp 1994 12925 2996
mp 332 12923 12926
mp 3263 12927 3280
intro 12928
mp 1898 12922 12929
mp 206 12930 10786
intro 12931
mp 3270 10774 12932
mp 361 11327 12933
mp 11323 12934 11336
mp 1876 2996 12935
spec 225 1 2996
spec 224 5 12937
spec 1859 1 2996
spec 1858 5 12939
mp 397 12940 2996
mp 1898 12941 12929
mp 219 12938 12942
mp 1885 12943 2996
mp 349 12936 12944
intro 12945
mp 1905 5772 12946
intro 12947
mp 1908 12920 12948
intro 12949
intro 12950
mp 1885 2996 2996
intro 12952
intro 12953
mp 1887 2996 12954
intro 12955
dne 12956
mp 1885 12951 12957
intro 12958
mp 1841 2996 2996
intro 12960
intro 12961
mp 1887 2996 12962
intro 12963
dne 12964
mp 1841 12959 12965
intro 12966
mp 1888 2996 2996
intro 12968
intro 12969
mp 1890 2996 12970
intro 12971
dne 12972
mp 1888 12967 12973
intro 12974
mp 1890 2996 5774
intro 12976
dne 12977
mp 397 12975 12978
intro 12979
mp 1891 12980 2996
mp 12919 2996 12981
intro 12982
gen 12983
mp 1893 12910 12984
intro 12985
dne 12986
intro 12987
intro 12988
gen 12989
mp 1914 12907 12990
intro 12991
spec 1865 1 2996
subst 397 5 0 2996 2996
mp 1864 12993 12994
mp 206 2996 12995
intro 12996
intro 12997
intro 12998
gen 12999
gen 13000
mp 1902 12992 13001
intro 13002
imp 1445 89
imp 13004 89
imp 1841 13005
imp 13006 89
imp 13007 89
imp 525 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
spec 13011 1 2996
mp 1885 12960 2996
intro 13015
mp 1888 5772 13016
intro 13017
mp 1891 13014 13018
intro 13019
mp 13013 2996 13020
intro 13021
dne 13022
intro 13023
intro 13024
gen 13025
mp 1880 11390 13026
intro 13027
mp 1883 2996 13028
intro 13029
dne 13030
intro 13031
intro 13032
gen 13033
mp 1897 13003 13034
intro 13035
spec 1869 1 2996
spec 1868 51 13037
mp 1796 13038 2996
spec 97 1 2996
mp 97 13039 13040
intro 13041
gen 13042
mp 1872 13036 13043
intro 13044
imp 393 1656
imp 136 13046
spec 229 5 2996
spec 13047 1 13048
imp 207 136
imp 1111 13050
spec 1859 5 2996
spec 13051 1 13052
mp 1107 13053 2996
mp 207 13054 2996
mp 123 13049 13055
mp 1898 12941 2996
mp 219 13056 13057
mp 119 2996 13058
intro 13059
subst 119 0 5 3280 2996
intro 13061
= 48 17
imp 13063 89
all 13064
imp 13065 89
spec 1865 5 2996
subst 525 1 0 2996 2996
mp 13066 13067 13068
mp 1444 13062 13069
subst 1877 1 5 13070 3313
mp 119 2996 13071
intro 13072
mp 207 13060 13073
intro 13074
dne 13075
mp 119 2996 13076
intro 13077
subst 1656 0 1 3314 2996
intro 13079
mp 206 13080 12995
mp 119 2996 13081
intro 13082
mp 1898 13078 13083
intro 13084
dne 13085
intro 13086
intro 13087
gen 13088
gen 13089
mp 1870 13045 13090
intro 13091
spec 49 1 2996
* 0 5
= 1 13094
refl 48
law 13096
subst 13095 48 5 2996 13097
subst 1656 48 0 13093 13098
mp 1444 2996 13099
intro 13100
gen 13101
mp 1863 2996 13102
intro 13103
dne 13104
intro 13105
gen 13106
mp 1866 13092 13107
intro 13108
+ 163 1
= 13110 17
imp 13111 89
all 13112
imp 13113 89
= 128 163
imp 13115 89
all 13116
imp 13117 89
= 143 161
imp 13119 89
all 13120
imp 13121 89
= 162 5
imp 13123 89
all 13124
imp 13125 89
imp 13126 739
imp 13122 13127
imp 123 8781
imp 9831 13129
all 13130
spec 140 17 2996
spec 13131 70 13132
spec 13128 5 13133
= 143 1544
imp 13135 89
all 13136
imp 13137 89
imp 361 13138
spec 388 17 2996
spec 13139 1 13140
mp 361 13141 11330
mp 13118 13134 13142
= 163 1
imp 13144 13126
spec 125 70 2996
spec 13145 5 13146
mp 1104 13147 2996
mp 13114 13143 13148
intro 13149
* 17 0
= 163 370
subst 13152 1 0 2996 3318
subst 13144 13151 0 3282 13153
subst 3316 70 5 2996 3318
subst 1656 70 0 13154 13155
mp 1444 2996 13156
intro 13157
mp 207 13150 13158
mp 132 2996 13159
intro 13160
gen 13161
mp 1106 2996 13162
intro 13163
dne 13164
intro 13165
intro 13166
gen 13167
gen 13168
mp 1860 13109 13169
intro 13170
imp 378 1111
imp 1111 378
imp 13173 89
imp 13172 13174
imp 606 1809
all 13176
imp 481 979
imp 397 13178
all 13179
= 59 161
imp 13181 89
all 13182
imp 13183 89
imp 13184 397
imp 397 13184
imp 13186 89
imp 13185 13187
imp 13188 89
imp 13180 13189
all 13190
spec 1835 5 2996
spec 13191 1 13192
spec 1833 17 13193
mp 2551 2996 2996
intro 13195
intro 13196
mp 2553 2996 13197
intro 13198
dne 13199
spec 2550 1 13200
mp 606 13201 2996
mp 1841 13202 2996
subst 606 1 127 13203 2996
mp 1571 2996 13204
intro 13205
dne 13206
intro 13207
intro 13208
gen 13209
mp 13177 13194 13210
mp 13172 2996 2996
intro 13212
intro 13213
mp 13175 13211 13214
intro 13215
dne 13216
mp 378 13217 2996
mp 1111 2996 13218
intro 13219
intro 13220
intro 13221
intro 13222
gen 13223
gen 13224
gen 13225
mp 1856 13171 13226
intro 13227
imp 1774 397
imp 397 1774
imp 13230 89
imp 13229 13231
= 59 7819
imp 13233 89
all 13234
imp 13235 89
imp 13236 525
imp 525 13236
imp 13238 89
imp 13237 13239
imp 13240 89
imp 13180 13241
imp 13184 606
imp 606 13184
imp 13244 89
imp 13243 13245
imp 13246 89
imp 1811 13247
all 13248
spec 1823 5 2996
spec 13249 17 13250
spec 13242 1 13251
mp 1827 13252 2996
mp 13229 2996 2996
intro 13254
intro 13255
mp 13232 13253 13256
intro 13257
dne 13258
= 370 1057
spec 66 17 2996
spec 13260 5 13261
subst 1107 69 7824 13262 2996
mp 1774 13259 13263
intro 13264
mp 1828 2996 13265
subst 3284 69 7824 13262 3286
= 70 163
imp 13268 89
all 13269
imp 13270 89
imp 5174 13271
spec 381 1 2996
spec 380 5 13273
spec 13272 17 13274
mp 397 13275 2996
subst 1107 7824 69 13267 13276
intro 13277
mp 1829 13266 13278
intro 13279
intro 13280
gen 13281
gen 13282
gen 13283
mp 1836 13228 13284
intro 13285
* 17 51
spec 53 17 2996
= 59 163
imp 13289 89
all 13290
imp 13291 89
imp 525 1796
imp 397 13293
all 13294
imp 13295 89
imp 1792 13296
imp 13297 89
imp 13298 89
imp 97 13299
imp 13300 89
= 55 127
imp 13302 89
all 13303
imp 13304 89
imp 606 1796
imp 525 13306
all 13307
imp 13308 89
imp 13305 13309
imp 13310 89
imp 13311 89
imp 1792 13312
imp 13313 89
= 59 1640
imp 13315 89
all 13316
imp 13317 89
* 142 51
= 59 13319
imp 13320 89
all 13321
imp 13322 89
imp 13318 13323
imp 13184 13324
imp 13314 13325
= 55 142
imp 13327 89
all 13328
imp 13329 89
imp 481 1796
imp 606 13331
all 13332
imp 13333 89
imp 13330 13334
imp 13335 89
imp 13336 89
imp 13305 13337
imp 13338 89
= 59 13287
imp 13340 89
all 13341
imp 13342 89
imp 1769 13343
imp 1774 13344
imp 13339 13345
all 13346
imp 1750 606
imp 481 13348
all 13349
imp 13350 89
imp 1742 13351
imp 13352 89
imp 13353 89
imp 1746 13354
imp 13355 89
imp 1764 1774
imp 1769 13357
imp 13356 13358
all 13359
all 13360
spec 1781 1 2996
spec 1780 5 13362
spec 13361 51 13363
spec 13347 17 13364
spec 13326 1 13365
spec 1807 1 2996
spec 1806 5 13367
mp 1811 13368 2996
mp 13301 13366 13369
= 2198 70
spec 13290 17 2996
spec 13260 1 13261
subst 3316 70 2198 13373 3318
mp 13371 13372 13374
intro 13375
mp 13292 13370 13376
mp 1815 13377 2996
subst 1107 13287 17 13288 13378
intro 13379
mp 1816 2996 13380
= 70 142
imp 13382 89
all 13383
imp 13384 89
= 70 1544
imp 13386 89
all 13387
imp 13388 89
imp 13385 13389
spec 380 17 13273
spec 13390 5 13391
mp 525 13392 2996
intro 13393
mp 1817 13381 13394
intro 13395
intro 13396
gen 13397
gen 13398
gen 13399
mp 1824 13286 13400
intro 13401
spec 97 5 2996
mp 1792 2996 13403
mp 97 2996 13040
spec 1784 1 2996
spec 1783 51 13406
spec 13176 1 2996
mp 525 13408 2996
mp 397 13409 2996
mp 979 13407 13410
intro 13411
intro 13412
gen 13413
mp 1799 13405 13414
intro 13415
mp 1802 13404 13416
intro 13417
intro 13418
gen 13419
gen 13420
mp 1808 13402 13421
intro 13422
spec 92 5 2996
subst 1111 5 1 2996 13424
intro 13425
gen 13426
gen 13427
mp 1785 13423 13428
intro 13429
* 127 621
= 59 13431
imp 13432 89
all 13433
imp 13434 89
= 59 901
imp 13436 89
all 13437
imp 13438 89
* 142 628
= 59 13440
imp 13441 89
all 13442
imp 13443 89
* 142 621
= 59 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 397
imp 13444 13450
all 13451
imp 13452 89
imp 13439 13453
imp 13454 89
imp 13455 89
imp 13435 13456
imp 13457 89
imp 13458 89
all 13459
* 285 794
= 59 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 1464
all 13466
imp 13467 89
imp 397 13468
imp 13469 89
imp 13470 89
imp 13444 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
spec 1733 7868 2996
spec 13476 7798 13477
= 70 7819
imp 13479 89
all 13480
imp 13481 89
= 370 901
imp 13483 89
all 13484
imp 13485 89
= 370 13431
imp 13487 89
all 13488
imp 13489 89
mp 13455 2996 2996
intro 13491
intro 13492
mp 13457 2996 13493
intro 13494
dne 13495
mp 13452 2996 2996
intro 13497
intro 13498
mp 13454 13496 13499
intro 13500
dne 13501
spec 13451 17 13502
= 1760 1760
spec 13488 285 2996
refl 1760
law 13506
mp 13504 13505 13507
intro 13508
mp 13490 13503 13509
= 1765 1765
spec 13484 142 2996
refl 1765
law 13513
mp 13511 13512 13514
intro 13515
mp 13486 13510 13516
* 142 285
= 370 13518
imp 13519 89
all 13520
imp 13521 89
= 70 13518
imp 13523 89
all 13524
imp 13525 89
imp 1111 2104
imp 1571 13527
imp 1107 1304
imp 2209 13529
all 13530
spec 1115 17 2996
spec 13531 5 13532
spec 13528 7819 13533
= 370 13445
imp 13535 89
all 13536
imp 13537 89
= 370 13440
imp 13539 89
all 13540
imp 13541 89
* 285 628
= 59 13543
imp 13544 89
all 13545
imp 13546 89
imp 13547 525
imp 13465 13548
= 70 13445
imp 13550 89
all 13551
imp 13552 89
all 13549
imp 13554 89
imp 13553 13555
= 70 13440
imp 13557 89
all 13558
imp 13559 89
imp 13556 89
imp 13561 89
imp 13560 13562
mp 13561 2996 2996
intro 13564
intro 13565
mp 13563 2996 13566
intro 13567
dne 13568
mp 13554 2996 2996
intro 13570
intro 13571
mp 13556 13569 13572
intro 13573
dne 13574
spec 13549 17 13575
mp 13542 13576 2996
mp 13538 13577 2996
mp 374 13534 13578
* 285 621
= 59 13580
imp 13581 89
all 13582
imp 13583 89
* 10732 1
= 13585 1512
imp 13586 89
all 13587
imp 13588 89
imp 1107 13589
* 12187 1
= 13591 10754
imp 13592 89
all 13593
imp 13594 89
imp 1107 13595
all 13596
spec 1737 127 2996
spec 13597 1 13598
spec 13590 142 13599
imp 2889 1750
imp 2609 13601
= 1300 621
imp 13603 89
all 13604
imp 13605 89
all 13602
imp 13607 89
imp 13606 13608
= 1300 628
imp 13610 89
all 13611
imp 13612 89
imp 13609 89
imp 13614 89
imp 13613 13615
mp 13614 2996 2996
intro 13617
intro 13618
mp 13616 2996 13619
intro 13620
dne 13621
mp 13607 2996 2996
intro 13623
intro 13624
mp 13609 13622 13625
intro 13626
dne 13627
spec 13602 1 13628
= 7882 13440
imp 13630 89
all 13631
imp 13632 89
imp 13589 1107
imp 2327 13634
imp 13595 1107
imp 2618 13636
all 13637
spec 1260 127 2996
spec 13638 1 13639
spec 13635 621 13640
mp 2138 13641 2996
mp 13560 2996 2996
intro 13643
intro 13644
mp 13563 2996 13645
intro 13646
dne 13647
subst 13465 5 370 10782 13648
mp 13633 13642 13649
mp 2889 13629 13650
= 7882 13445
imp 13652 89
all 13653
imp 13654 89
spec 13635 285 13640
mp 2138 13656 2996
mp 13553 2996 2996
intro 13658
intro 13659
mp 13556 13569 13660
intro 13661
dne 13662
subst 13547 5 370 10782 13663
mp 13655 13657 13664
mp 1750 13651 13665
mp 481 13600 13666
subst 13584 370 5 2996 13667
mp 13526 13579 13668
mp 13522 2996 13669
intro 13670
gen 13671
mp 1110 13517 13672
intro 13673
dne 13674
mp 13482 2996 13675
intro 13676
gen 13677
mp 13460 13478 13678
intro 13679
dne 13680
mp 1774 2996 13681
intro 13682
= 1 1770
spec 49 17 2996
subst 9953 0 5 3280 13685
refl 7824
law 13687
subst 13684 7824 0 13686 13688
spec 102 1 2996
subst 1107 0 7824 13689 13690
mp 1774 2996 13691
intro 13692
mp 1898 13683 13693
intro 13694
dne 13695
intro 13696
intro 13697
intro 13698
gen 13699
gen 13700
gen 13701
gen 13702
gen 13703
mp 1782 13430 13704
intro 13705
* 1640 1
= 13707 161
imp 13708 89
all 13709
imp 13710 89
spec 13709 1 2996
* 1640 5
= 13713 1
* 127 70
* 142 163
= 13716 1546
refl 13715
law 13718
subst 13717 70 5 2996 13719
= 1 13716
= 13716 1
subst 13717 70 2198 13373 13719
subst 13722 7852 7817 7895 13723
subst 13721 13715 7817 13724 13719
* 1770 1
* 7819 5
= 13727 1
* 17 1057
* 127 7868
= 13730 1
* 2198 127
* 7798 1
* 5 370
= 13733 13734
spec 85 17 7828
spec 13735 127 13736
* 70 127
* 163 142
= 13739 7860
refl 13738
law 13741
subst 13740 70 2198 13373 13742
= 1 13739
all 7884
spec 86 17 2996
spec 13745 1 13746
spec 7844 127 13747
subst 13744 13738 13729 13748 13742
subst 13731 13738 13732 13743 13749
subst 13731 13732 7817 13737 13750
* 17 370
* 127 1544
= 13753 370
refl 13752
law 13755
subst 13754 370 1057 7877 13756
* 7819 1
* 127 1546
= 13758 13759
spec 13745 127 13746
spec 13760 1 13761
subst 13728 13752 13729 13757 13762
subst 13728 13729 7817 13751 13763
= 13713 64
refl 1252
law 13766
subst 13765 462 1770 7863 13767
subst 13714 13726 7817 13764 13768
subst 13714 7817 13715 13725 13769
subst 13714 13715 163 13720 13770
mp 1253 13712 13771
intro 13772
mp 13711 2996 13773
intro 13774
gen 13775
mp 1106 2996 13776
intro 13777
dne 13778
intro 13779
gen 13780
gen 13781
gen 13782
mp 1738 13706 13783
intro 13784
imp 481 1464
all 13786
imp 13787 89
imp 397 13788
imp 13789 89
imp 13790 89
imp 606 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 12161 13796
imp 9631 1728
all 13798
spec 1731 5 2996
spec 13799 5 13800
spec 13797 1 13801
mp 3227 13802 3298
gen 13803
gen 13804
mp 1734 13785 13805
intro 13806
= 25 412
imp 13808 89
all 13809
imp 13810 89
imp 13811 1728
all 13812
all 13813
imp 1731 13814
all 13815
= 25 0
imp 13817 89
all 13818
imp 13819 89
imp 13820 1728
all 13821
all 13822
ind 1731
imp 525 1401
all 13825
imp 13826 89
imp 92 13827
imp 13828 89
imp 13829 89
imp 397 13830
imp 13831 89
spec 1726 1 2996
imp 11988 89
all 13834
imp 13835 89
imp 525 525
imp 397 13837
all 13838
imp 13839 89
imp 13836 13840
imp 13841 89
imp 13842 89
imp 1107 13843
imp 13844 89
spec 1399 5 2996
mp 13820 13846 2996
subst 1445 5 0 13847 3279
spec 1409 1 2996
subst 13845 0 5 13848 13849
mp 13832 13833 13850
intro 13851
intro 13852
gen 13853
gen 13854
mp 13823 13824 13855
imp 1250 1877
= 1427 17
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 532 13862
imp 13863 89
imp 602 13864
imp 13865 89
imp 13857 13866
imp 13867 89
imp 13868 89
all 13869
spec 1462 1 2996
spec 1461 5 13871
imp 1719 89
all 13873
imp 13874 89
imp 1597 89
all 13876
= 25 285
imp 13878 89
all 13879
imp 13880 89
imp 13881 1728
= 25 621
imp 13883 89
all 13884
imp 13885 89
imp 13886 1728
all 13887
spec 13888 1 2996
spec 13882 17 13889
= 7 322
imp 13891 89
all 13892
imp 13893 89
spec 247 1 2996
spec 246 127 13895
= 128 322
imp 13897 89
all 13898
imp 13899 89
imp 739 201
imp 1699 13901
spec 3039 17 3040
spec 13902 412 13903
mp 13865 2996 2996
intro 13905
intro 13906
mp 13867 2996 13907
intro 13908
dne 13909
imp 11968 89
= 2 127
imp 13912 89
all 13913
imp 13914 89
spec 3272 17 3273
spec 112 17 2996
mp 13915 13916 13917
subst 206 0 17 2996 3292
mp 1250 2996 13919
intro 13920
mp 13911 13918 13921
mp 602 13910 13922
mp 532 2996 2996
intro 13924
intro 13925
mp 13863 13923 13926
intro 13927
dne 13928
mp 532 13904 13929
mp 13900 13930 2996
mp 13894 13896 13931
mp 477 13890 13932
imp 1750 1581
all 13934
imp 13935 89
imp 606 13936
imp 13937 89
imp 13938 89
imp 481 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
spec 13942 1 2996
= 17 127
imp 2283 13946
= 328 285
imp 13948 89
all 13949
imp 13950 89
+ 1300 127
= 13952 142
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 1639 13957
imp 13958 89
imp 13951 13959
imp 13960 89
imp 13947 13961
imp 13962 89
imp 1750 397
imp 606 13964
all 13965
imp 13966 89
imp 481 13967
imp 13968 89
imp 13969 89
imp 525 13970
imp 13971 89
imp 13972 13941
imp 13963 13973
= 5 142
imp 2617 13975
= 328 621
imp 13977 89
all 13978
imp 13979 89
+ 2328 17
= 13981 285
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
imp 787 13986
imp 13987 89
imp 13980 13988
imp 13989 89
imp 13976 13990
imp 13991 89
imp 2889 397
imp 525 13993
all 13994
imp 13995 89
imp 1750 13996
imp 13997 89
imp 13998 89
imp 397 13999
imp 14000 89
imp 2889 13964
all 14002
imp 14003 89
imp 481 14004
imp 14005 89
imp 14006 89
imp 1750 14007
imp 14008 89
imp 14001 14009
imp 13992 14010
all 14011
imp 3066 1694
+ 2664 17
= 14014 127
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 1010 14019
imp 14020 89
imp 7509 14021
imp 14022 89
imp 14013 14023
imp 14024 89
imp 2609 397
imp 525 14026
all 14027
imp 14028 89
imp 2889 14029
imp 14030 89
imp 14031 89
imp 397 14032
imp 14033 89
imp 2609 1473
all 14035
imp 14036 89
imp 525 14037
imp 14038 89
imp 14039 89
imp 2889 14040
imp 14041 89
imp 14034 14042
imp 14025 14043
all 14044
all 14045
spec 1724 127 2996
spec 14046 17 14047
spec 14012 5 14048
spec 13974 1 14049
mp 1711 14050 2996
mp 1597 14051 2996
mp 1719 13945 14052
intro 14053
mp 13944 2996 14054
intro 14055
gen 14056
mp 13877 13933 14057
intro 14058
dne 14059
mp 13875 2996 14060
intro 14061
gen 14062
mp 13870 13872 14063
intro 14064
dne 14065
mp 1728 2996 14066
intro 14067
subst 13845 0 5 3280 13849
mp 13832 13833 14069
intro 14070
mp 1728 2996 14071
intro 14072
mp 1898 14068 14073
intro 14074
dne 14075
intro 14076
gen 14077
gen 14078
intro 14079
gen 14080
mp 13816 13856 14081
mp 1732 13807 14082
intro 14083
imp 481 13964
all 14085
imp 14086 89
imp 481 14087
imp 14088 89
imp 14089 89
imp 606 14090
imp 14091 89
imp 14092 13941
imp 1750 1464
all 14094
imp 14095 89
imp 397 14096
imp 14097 89
imp 14098 89
imp 481 14099
imp 14100 89
imp 525 13964
all 14102
imp 14103 89
imp 481 14104
imp 14105 89
imp 14106 89
imp 397 14107
imp 14108 89
imp 14101 14109
all 14110
spec 1484 17 2996
spec 14111 127 14112
spec 14093 1 14113
+ 142 1300
= 1522 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
+ 142 10754
+ 285 2328
= 14123 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 13972 14092
imp 14131 14132
+ 285 11084
+ 127 2664
= 14134 14135
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 481 13993
all 14143
imp 14144 89
imp 1750 14145
imp 14146 89
imp 14147 89
imp 606 14148
imp 14149 89
imp 14150 14001
imp 14142 14151
all 14152
+ 142 11095
+ 127 3668
= 14154 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 606 14026
all 14163
imp 14164 89
imp 2889 14165
imp 14166 89
imp 14167 89
imp 525 14168
imp 14169 89
imp 14170 14034
imp 14162 14171
all 14172
all 14173
spec 1602 127 2996
spec 14174 5 14175
spec 14153 17 14176
spec 14133 1 14177
imp 2283 1425
+ 1300 5
= 14180 142
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 1649 14185
imp 14186 89
imp 13951 14187
imp 14188 89
imp 14179 14189
imp 14190 89
+ 17 10754
= 14192 14124
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14191 14199
imp 1444 2548
= 1447 285
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 349 14206
imp 14207 89
imp 332 14208
imp 14209 89
imp 14201 14210
imp 14211 89
+ 621 370
= 1500 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 14212 14220
all 14221
spec 1691 17 2996
spec 14222 127 14223
spec 14200 5 14224
mp 1711 14225 2996
mp 14122 14178 14226
mp 1597 14227 2996
mp 1589 14114 14228
intro 14229
intro 14230
gen 14231
gen 14232
gen 14233
gen 14234
mp 1725 14084 14235
intro 14236
imp 1250 206
= 13110 142
imp 14239 89
imp 1608 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 602 14245
imp 14246 89
imp 14238 14247
imp 14248 89
imp 14249 89
all 14250
= 1411 285
imp 14252 89
imp 532 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 332 14258
imp 14259 89
imp 1626 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
spec 1634 17 2996
spec 14265 5 14266
+ 285 1546
= 1545 14268
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
spec 14273 1 2996
+ 5 70
+ 127 13151
= 14277 14278
spec 1683 0 2996
= 1500 1
+ 163 17
= 14282 1
* 127 0
+ 142 14284
= 1 14285
= 14285 1
+ 127 0
add0 127
law 14289
= 14285 143
refl 14278
law 14292
subst 14291 13151 0 3282 14293
subst 14287 14288 127 14290 14294
subst 14286 14278 127 14295 14293
imp 1250 8262
+ 370 17
= 14298 142
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 844 14303
imp 14304 89
imp 602 14305
imp 14306 89
imp 14297 14307
imp 14308 89
= 162 285
imp 14310 89
imp 1649 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 473 14316
imp 14317 89
imp 2130 14318
imp 14319 89
imp 1693 2548
+ 1546 5
= 14322 285
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 1608 14327
imp 14328 89
imp 473 14329
imp 14330 89
imp 14321 14331
imp 14332 89
imp 14333 14239
imp 14320 14334
= 10737 621
imp 14336 89
imp 3104 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 13951 14342
imp 14343 89
imp 2346 14344
imp 14345 89
imp 2283 3385
= 14180 621
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 1649 14352
imp 14353 89
imp 13951 14354
imp 14355 89
imp 14347 14356
imp 14357 89
imp 14358 1651
imp 14346 14359
all 14360
= 1609 628
imp 14362 89
imp 1608 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 602 14368
imp 14369 89
imp 1604 14370
imp 14371 89
imp 1250 2890
= 1427 628
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 532 14378
imp 14379 89
imp 602 14380
imp 14381 89
imp 14373 14382
imp 14383 89
= 1411 621
imp 14384 14385
imp 14372 14386
all 14387
all 14388
spec 1679 127 2996
spec 14389 17 14390
spec 14361 1 14391
spec 14335 5 14392
mp 14249 14393 2996
mp 14309 14394 2996
subst 14283 127 14278 14296 14395
+ 2198 5
= 1 14282
= 14282 42
refl 1447
law 14400
subst 14399 70 2198 13373 14401
subst 14398 1447 14397 14402 14401
+ 5 2198
spec 3154 2198 3155
= 1500 25
refl 14277
law 14407
subst 14406 70 2198 13373 14408
subst 14281 14404 14397 14405 14409
subst 14281 14397 1447 14403 14410
subst 14281 1447 14278 14396 14411
mp 14279 14280 14412
intro 14413
mp 1685 14276 14414
intro 14415
mp 14275 2996 14416
intro 14417
gen 14418
mp 14251 14267 14419
intro 14420
dne 14421
intro 14422
gen 14423
gen 14424
gen 14425
mp 1692 14237 14426
intro 14427
= 3200 285
imp 14429 89
imp 1649 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 473 14435
imp 14436 89
imp 2170 14437
imp 14438 89
imp 14333 1613
imp 14439 14440
imp 473 14441
imp 14358 1654
imp 14346 14443
imp 13951 14444
all 14445
imp 14385 89
imp 532 14447
imp 14448 89
imp 14384 14449
imp 14372 14450
imp 602 14451
all 14452
all 14453
spec 1673 127 2996
spec 14454 17 14455
spec 14446 5 14456
spec 14442 1 14457
mp 602 14458 13922
mp 1620 14459 2996
mp 1438 14460 2996
mp 1412 2996 2996
intro 14462
intro 14463
mp 1414 14461 14464
intro 14465
dne 14466
mp 1412 2996 14467
intro 14468
= 554 1
mp 1426 2996 2996
intro 14471
intro 14472
mp 1437 2996 14473
intro 14474
dne 14475
mp 1250 14476 2996
spec 3 1 2996
= 554 13
spec 49 5 2996
= 462 2198
subst 14481 17 0 2996 3286
subst 3064 13094 0 14480 14482
refl 1411
law 14484
subst 14479 69 0 14483 14485
subst 14470 2 1 14478 14486
subst 14470 1 127 14477 14487
mp 1412 2996 14488
intro 14489
mp 1251 14469 14490
intro 14491
dne 14492
intro 14493
intro 14494
gen 14495
gen 14496
gen 14497
gen 14498
mp 1680 14428 14499
intro 14500
mp 1617 2996 2996
intro 14502
intro 14503
mp 1619 2996 14504
intro 14505
dne 14506
mp 602 14507 2996
= 554 142
imp 14509 89
imp 1699 14510
imp 14511 89
= 1700 285
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 1699 14517
imp 14518 89
imp 1639 14514
imp 14520 89
+ 2720 1
= 14522 621
imp 14523 89
imp 3104 14524
imp 14525 89
imp 1694 89
imp 5455 14527
+ 1640 5
= 14529 285
imp 14530 89
imp 620 14531
imp 14532 89
= 769 621
imp 14534 89
all 14535
imp 14536 89
+ 2720 17
= 14538 621
imp 14539 89
imp 14537 14540
imp 14541 89
+ 1512 1
= 14543 621
imp 14544 89
imp 3104 14545
imp 14546 89
imp 8343 1657
imp 14548 89
imp 14547 14549
imp 14542 14550
= 323 628
imp 14552 89
all 14553
imp 14554 89
+ 2761 127
= 14556 628
imp 14557 89
imp 14555 14558
imp 14559 89
+ 10754 1
= 14561 628
imp 14562 89
imp 9717 14563
imp 14564 89
imp 5455 89
imp 9318 14566
imp 14567 89
imp 14565 14568
imp 14560 14569
all 14570
= 769 794
imp 14572 89
all 14573
imp 14574 89
+ 5988 17
= 14576 794
imp 14577 89
imp 14575 14578
imp 14579 89
= 7 794
imp 14581 89
all 14582
imp 14583 89
+ 11084 1
= 14585 794
imp 14586 89
imp 14584 14587
imp 14588 89
imp 3491 1657
imp 14590 89
imp 14589 14591
imp 14580 14592
all 14593
all 14594
= 769 827
imp 14596 89
all 14597
imp 14598 89
* 794 127
+ 14600 17
= 14601 827
imp 14602 89
imp 14599 14603
imp 14604 89
= 7 827
imp 14606 89
all 14607
imp 14608 89
+ 11095 1
= 14610 827
imp 14611 89
imp 14609 14612
imp 14613 89
imp 14614 1659
imp 14605 14615
all 14616
all 14617
all 14618
= 1641 1266
imp 14620 89
imp 1639 14621
imp 14622 89
= 1650 1266
imp 14624 89
imp 1649 14625
imp 14626 89
imp 14627 1659
imp 14623 14628
all 14629
all 14630
all 14631
all 14632
spec 1666 285 2996
spec 14633 142 14634
spec 14619 127 14635
spec 14595 5 14636
spec 14571 1 14637
spec 14551 17 14638
mp 14533 14639 2996
mp 14521 14640 2996
mp 1694 2996 2996
intro 14642
intro 14643
mp 14528 14641 14644
intro 14645
dne 14646
subst 14526 5 17 14647 2996
intro 14648
mp 1639 2996 2996
mp 14513 14650 2996
intro 14651
mp 14521 14649 14652
mp 1645 2996 14653
intro 14654
gen 14655
mp 14515 2996 14656
intro 14657
dne 14658
intro 14659
mp 14516 2996 2996
intro 14661
intro 14662
mp 14518 2996 14663
intro 14664
dne 14665
mp 14516 14660 14666
intro 14667
mp 1699 2996 2996
intro 14669
intro 14670
mp 14518 2996 14671
intro 14672
dne 14673
mp 1699 14668 14674
intro 14675
imp 1693 13975
imp 473 14519
imp 14678 89
imp 14677 14679
mp 14678 2996 2996
intro 14681
intro 14682
mp 14680 2996 14683
intro 14684
dne 14685
mp 473 14686 2996
mp 14519 14676 14687
intro 14688
mp 1610 2996 2996
intro 14690
intro 14691
mp 1612 2996 14692
intro 14693
dne 14694
mp 1610 14689 14695
intro 14696
mp 1608 2996 2996
intro 14698
intro 14699
mp 1612 2996 14700
intro 14701
dne 14702
mp 1608 14697 14703
intro 14704
mp 1613 14705 2996
mp 14512 2996 14706
intro 14707
gen 14708
mp 1615 14508 14709
intro 14710
dne 14711
intro 14712
intro 14713
intro 14714
gen 14715
gen 14716
gen 14717
gen 14718
mp 1674 14501 14719
intro 14720
= 285 208
imp 14722 89
all 14723
spec 451 142 2996
= 328 412
imp 14726 89
all 14727
imp 14728 89
= 328 322
imp 14730 89
all 14731
imp 14732 89
imp 3138 361
imp 14733 14734
spec 4497 183 4498
spec 14735 142 14736
imp 112 356
spec 190 0 2996
spec 14738 17 14739
mp 13915 14740 13917
mp 14729 14737 14741
intro 14650
intro 14743
mp 1644 2996 14744
intro 14745
dne 14746
mp 1639 14742 14747
mp 13951 14725 14748
= 142 17
imp 1655 89
imp 14750 14751
imp 14752 89
= 323 6
imp 14754 89
all 14755
imp 14756 89
* 208 142
+ 14758 127
= 14759 621
imp 14760 89
imp 14757 14761
imp 14762 89
* 208 17
+ 14764 5
= 14765 621
imp 14766 89
imp 188 14767
imp 14768 89
= 2277 5
imp 14770 89
all 14771
imp 14772 89
= 8 621
imp 14774 89
all 14775
imp 14776 89
imp 14777 3063
imp 14773 14778
spec 229 142 2996
spec 14779 17 14780
* 6 127
+ 14782 17
= 14783 628
+ 58 142
= 14785 628
imp 14786 477
imp 14784 14787
imp 11914 14788
= 323 412
imp 14790 89
all 14791
imp 14792 89
* 183 5
+ 14794 127
= 14795 794
* 183 1
+ 14797 285
= 14798 794
imp 14799 219
imp 14796 14800
imp 14793 14801
all 14802
= 8550 322
imp 14804 89
all 14805
imp 14806 89
* 412 5
+ 14808 142
= 14809 827
= 691 827
imp 14811 219
imp 14810 14812
imp 14807 14813
all 14814
all 14815
= 673 1266
= 676 1266
imp 14818 219
imp 14817 14819
imp 671 14820
all 14821
all 14822
all 14823
= 673 2285
= 676 2285
imp 14826 219
imp 14825 14827
imp 671 14828
all 14829
all 14830
all 14831
all 14832
spec 685 621 2996
spec 14833 1 14834
spec 14824 5 14835
spec 14816 127 14836
spec 14803 17 14837
spec 14789 142 14838
mp 188 14839 2996
mp 14766 14840 2996
mp 14760 14841 2996
mp 8889 14781 14842
= 8550 183
imp 14844 89
all 14845
imp 14846 89
* 6 285
+ 14848 142
= 14849 628
+ 58 17
= 14851 628
imp 14852 14777
imp 14850 14853
imp 14847 14854
= 11748 412
imp 14856 89
all 14857
imp 14858 89
+ 14794 285
= 14860 794
+ 14797 127
= 14862 794
imp 14863 219
imp 14861 14864
imp 14859 14865
all 14866
+ 1313 1
= 14868 322
imp 14869 89
all 14870
imp 14871 89
+ 14808 621
= 14873 827
imp 14874 14812
imp 14872 14875
all 14876
all 14877
spec 14824 127 14835
spec 14878 5 14879
spec 14867 142 14880
spec 14855 17 14881
mp 14757 14882 2996
mp 14760 14883 2996
mp 14766 14884 2996
mp 9804 14843 14885
mp 14750 2996 14886
+ 14758 5
= 14759 14888
= 3485 42
imp 14890 14750
= 3484 13
imp 14892 9318
all 14893
spec 46 127 2996
spec 14894 5 14895
spec 14891 14758 14896
= 14849 1
= 628 1
= 14783 14851
refl 142
law 14901
subst 3385 142 17 14886 14902
refl 14765
law 14904
subst 14900 17 142 14903 14905
= 1 14783
subst 14907 14765 621 2996 14905
subst 14899 14765 14888 14906 14908
subst 14898 621 14888 14909 2996
mp 14889 14897 14910
mp 1655 14887 14911
intro 14912
intro 14913
mp 14766 2996 2996
intro 14915
intro 14916
mp 14768 2996 14917
intro 14918
dne 14919
mp 14766 14914 14920
intro 14921
mp 188 2996 2996
intro 14923
intro 14924
mp 14768 2996 14925
intro 14926
dne 14927
mp 188 14922 14928
intro 14929
+ 1057 17
= 14931 628
imp 14932 89
imp 3036 14933
imp 14934 89
subst 14935 285 208 2996 2996
mp 14769 14930 14936
intro 14937
mp 14760 2996 2996
intro 14939
intro 14940
mp 14762 2996 14941
intro 14942
dne 14943
mp 14760 14938 14944
intro 14945
mp 14757 2996 2996
intro 14947
intro 14948
mp 14762 2996 14949
intro 14950
dne 14951
mp 14757 14946 14952
intro 14953
* 1 285
+ 14955 142
= 14956 628
imp 14957 89
imp 11745 14958
imp 14959 89
subst 14960 285 208 2996 2996
mp 14763 14954 14961
mp 14753 2996 14962
intro 14963
gen 14964
mp 14724 14749 14965
intro 14966
dne 14967
intro 14968
intro 14969
gen 14970
gen 14971
gen 14972
gen 14973
gen 14974
gen 14975
mp 1667 14721 14976
intro 14977
= 1411 142
imp 14979 89
imp 532 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 361 14988
spec 1423 5 2996
spec 14989 1 14990
mp 361 14991 11330
imp 14251 89
imp 1693 206
imp 1654 89
all 14995
imp 14996 89
imp 473 14997
imp 14998 89
imp 14994 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
spec 15002 5 2996
imp 1613 14439
imp 1654 14346
all 15007
imp 14449 14372
all 15009
all 15010
spec 1624 127 2996
spec 15011 17 15012
spec 15008 5 15013
spec 15006 1 15014
mp 1415 15015 2996
mp 1620 15005 15016
intro 15017
mp 15004 2996 15018
intro 15019
gen 15020
mp 1417 2996 15021
intro 15022
dne 15023
mp 14993 2996 15024
intro 15025
gen 15026
mp 1420 14992 15027
intro 15028
dne 15029
mp 1633 2996 15030
intro 15031
* 5 0
+ 15033 1
= 15034 17
imp 15035 89
imp 349 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 361 15041
imp 15042 89
imp 10593 15043
imp 15044 89
spec 1631 0 2996
mp 361 5596 2996
mp 3269 15047 3314
intro 15048
dne 15049
intro 15050
mp 15042 10625 15051
intro 15052
mp 15045 15046 15053
intro 15054
mp 1633 2996 15055
intro 15056
mp 207 15032 15057
intro 15058
dne 15059
gen 15060
gen 15061
mp 1635 14978 15062
intro 15063
= 328 183
imp 15065 89
all 15066
imp 15067 89
imp 201 361
imp 15068 15069
spec 4497 208 4498
spec 15070 17 15071
spec 14738 1 14739
mp 112 15073 3044
mp 356 15072 15074
mp 1414 2996 13926
intro 15076
dne 15077
mp 532 15075 15078
mp 602 11969 15079
mp 11968 15080 11976
intro 15081
dne 15082
intro 15083
mp 1604 2996 15084
spec 1614 1 2996
mp 1415 15086 2996
intro 15087
intro 15088
mp 1617 15085 15089
intro 15090
intro 15091
gen 15092
gen 15093
gen 15094
gen 15095
mp 1625 15064 15096
intro 15097
+ 127 69
+ 0 70
= 15099 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
spec 1510 1 2996
spec 1509 5 15108
+ 142 69
= 15110 15100
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
+ 142 70
= 15099 15118
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
+ 142 163
+ 285 370
= 15126 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
+ 285 163
+ 17 370
= 15135 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
= 15126 15136
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15143 15150
imp 15134 15151
+ 285 1544
= 15153 1556
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
= 15153 1547
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 1554 15167
imp 15160 15168
all 15169
spec 1542 1 2996
spec 1541 5 15171
spec 15170 17 15172
spec 15152 0 15173
+ 127 70
= 15110 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
= 1500 15127
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15143 15189
spec 1566 1 2996
spec 1565 17 15191
spec 15190 5 15192
= 70 285
imp 15194 89
all 15195
imp 15196 89
+ 285 10754
+ 17 2328
= 15198 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 15143
imp 15197 15207
= 370 621
imp 15209 89
all 15210
imp 15211 89
+ 127 11084
+ 17 2664
= 15213 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 1554
imp 15212 15222
all 15223
spec 1576 1 2996
spec 1575 127 15225
spec 15224 17 15226
spec 15208 5 15227
mp 1586 2996 2996
intro 15229
intro 15230
mp 1588 2996 15231
intro 15232
dne 15233
mp 606 2996 2996
intro 15235
intro 15236
mp 1585 15234 15237
intro 15238
dne 15239
mp 606 15228 15240
mp 1521 15241 2996
mp 15182 15193 15242
mp 15125 15174 15243
spec 1579 1 2996
spec 1578 17 15245
mp 1588 2996 5571
intro 15247
dne 15248
mp 525 15246 15249
mp 15117 15244 15250
mp 15107 15109 15251
mp 397 2996 15252
mp 606 2996 15240
imp 1750 525
imp 481 15255
all 15256
imp 15257 89
imp 15197 15258
imp 15259 89
imp 15260 89
imp 13385 15261
mp 15260 2996 2996
intro 15263
intro 15264
mp 15262 2996 15265
intro 15266
dne 15267
mp 15257 2996 2996
intro 15269
intro 15270
mp 15259 15268 15271
intro 15272
dne 15273
spec 15256 1 15274
+ 285 69
= 15276 15100
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
spec 1509 127 15108
= 15276 15118
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
+ 621 163
= 15292 15127
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
= 15292 15136
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
imp 15143 15306
imp 15299 15307
+ 628 1544
= 15309 1556
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
= 15309 1547
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 1554 15323
imp 15316 15324
all 15325
spec 1541 127 15171
spec 15326 17 15327
spec 15308 0 15328
+ 285 70
= 15110 15330
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
spec 15190 127 15192
= 70 621
imp 15339 89
all 15340
imp 15341 89
= 14134 15214
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 15143
imp 15342 15350
= 370 628
imp 15352 89
all 15353
imp 15354 89
+ 127 11095
+ 17 3668
= 15356 15357
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15364 1554
imp 15355 15365
all 15366
spec 1575 142 15225
spec 15367 17 15368
spec 15351 127 15369
mp 481 15370 2996
+ 142 2328
= 15198 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
+ 621 11084
= 15380 15214
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
+ 17 11084
+ 621 2664
= 15388 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15387 15396
+ 17 11095
= 15398 14155
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15364 15405
all 15406
spec 1566 142 2996
spec 15407 127 15408
spec 15397 17 15409
mp 15379 15410 2996
mp 14131 15371 15411
mp 15337 15338 15412
mp 15291 15329 15413
mp 525 15246 2996
mp 15117 15414 15415
mp 15283 15284 15416
mp 606 15275 15417
mp 481 15418 2996
intro 15419
intro 15420
gen 15421
mp 1591 15254 15422
intro 15423
mp 1594 15253 15424
intro 15425
intro 15426
intro 15427
gen 15428
gen 15429
gen 15430
gen 15431
mp 1603 15098 15432
intro 15433
+ 0 1546
= 1545 15435
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
+ 17 14284
= 15443 1501
imp 15444 89
all 15445
imp 15446 89
spec 15440 0 2996
+ 5 13151
= 15449 15100
spec 15445 1 2996
= 15443 1
+ 0 163
= 1 15453
= 15453 1
+ 0 2198
spec 3 2198 2996
= 15453 2
refl 15100
law 15459
subst 15458 70 2198 13373 15460
subst 15455 15456 2198 15457 15461
subst 15454 15100 2198 15462 15460
subst 13144 2198 15100 15463 13373
subst 1656 70 15100 15464 13155
= 15443 25
refl 15449
law 15467
subst 15466 13151 0 3282 15468
subst 15452 3160 5 3166 15469
subst 15452 5 15100 15465 15470
mp 15450 15451 15471
intro 15472
mp 15447 15448 15473
intro 15474
mp 15442 2996 15475
intro 15476
gen 15477
mp 1106 2996 15478
intro 15479
dne 15480
intro 15481
gen 15482
gen 15483
mp 1580 15434 15484
intro 15485
+ 127 2328
= 14123 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
+ 142 2664
= 14134 15495
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
+ 621 11095
+ 285 3668
= 15503 15504
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
* 628 462
+ 285 15512
= 15513 15495
imp 15514 89
all 15515
imp 15516 89
spec 15509 69 2996
* 621 69
+ 142 15519
* 621 70
+ 127 15521
= 15520 15522
spec 15515 70 2996
= 15513 1
* 12187 5
+ 142 15526
* 628 127
* 15528 17
+ 285 15529
= 15530 1
+ 285 12187
= 15532 1
= 14123 1
+ 127 13591
* 15528 5
+ 142 15536
= 15537 1
* 17 621
* 1 15539
+ 15540 127
* 628 163
+ 142 15542
= 1 15543
= 15543 1
+ 127 15540
= 143 3485
spec 15 127 2996
spec 15547 15540 15548
= 15543 143
= 15542 1
* 621 2198
* 628 7798
= 15553 1
* 1 12187
* 5 15528
= 15556 59
spec 11072 17 11073
refl 15555
law 15559
subst 15557 12187 15539 15558 15560
* 10969 17
spec 11080 17 11081
* 2328 17
* 11084 127
= 15565 1057
refl 15564
law 15567
subst 15566 2328 10969 11087 15568
= 1 15565
spec 11094 17 11101
subst 15570 15564 15552 15571 15568
subst 15554 15564 15562 15569 15572
subst 15554 15562 15555 15563 15573
subst 15554 15555 15540 15561 15574
= 15542 2664
refl 15521
law 15577
subst 15576 70 2198 13373 15578
subst 15551 15552 15540 15575 15579
refl 15522
law 15581
subst 15550 15521 15540 15580 15582
subst 15545 15546 15541 15549 15583
subst 15544 15522 15541 15584 15582
= 15537 143
= 15536 1
* 15539 1
* 127 628
* 15589 5
= 15590 1
* 17 10969
* 127 862
= 15593 1
* 2198 621
spec 13735 621 13736
* 70 621
* 163 628
= 15598 11071
refl 15597
law 15600
subst 15599 70 2198 13373 15601
= 1 15598
spec 7844 621 13747
subst 15603 15597 15592 15604 15601
subst 15594 15597 15595 15602 15605
subst 15594 15595 15540 15596 15606
* 17 2328
* 127 11084
= 15609 370
refl 15608
law 15611
subst 15610 2328 10969 11087 15612
* 15589 1
* 127 2664
= 15614 15615
spec 13745 621 13746
spec 15616 1 15617
subst 15591 15608 15592 15613 15618
subst 15591 15592 15540 15607 15619
= 15536 64
refl 13591
law 15622
subst 15621 12187 15539 15558 15623
subst 15587 15588 15540 15620 15624
refl 15535
law 15626
subst 15586 13591 15540 15625 15627
subst 15538 15546 15541 15549 15628
subst 15538 15541 15522 15585 15629
+ 142 64
= 14123 15631
= 1 15528
refl 12187
law 15634
subst 15633 12187 285 2996 15635
refl 1514
law 15637
subst 15632 285 12187 15636 15638
subst 15534 15535 15522 15630 15639
subst 15533 1514 15522 15640 2996
+ 285 2198
= 15530 15642
refl 15527
law 15644
subst 15643 12187 285 2996 15645
subst 15531 1513 15522 15641 15646
* 5 15539
+ 15648 142
= 1 15530
+ 142 15648
= 2164 3484
spec 15 142 2996
spec 15652 15648 15653
= 15530 2164
= 15529 1
* 15539 5
* 15589 17
= 15658 1
* 17 936
* 17 628
* 127 15661
= 15662 1
* 7824 621
= 13726 13752
spec 7845 17 7846
spec 15665 621 15666
* 69 621
* 462 628
= 15669 11071
refl 15668
law 15671
subst 15670 69 7824 13262 15672
= 1 15669
= 1252 13715
spec 13745 5 13746
spec 15675 621 15676
subst 15674 15668 15660 15677 15672
subst 15663 15668 15664 15673 15678
subst 15663 15664 15648 15667 15679
* 17 10754
* 127 11068
= 15682 370
refl 15681
law 15684
subst 15683 10754 936 11074 15685
spec 15616 5 15617
subst 15659 15681 15660 15686 15687
subst 15659 15660 15648 15680 15688
= 15529 2198
refl 15526
law 15691
subst 15690 12187 15539 15558 15692
subst 15656 15657 15648 15689 15693
subst 15655 15526 15648 15694 15645
subst 15531 15651 15649 15654 15695
subst 15650 15527 15649 15696 15645
= 15513 2164
= 15512 1
* 621 7824
* 628 1770
= 15701 1
* 5 12187
* 17 15528
= 15704 70
refl 15703
law 15706
subst 15705 12187 15539 15558 15707
* 936 17
* 15661 1
* 17 2664
= 15710 15711
spec 7845 621 7846
spec 15712 17 15713
* 10754 17
* 11068 127
= 15716 1057
refl 15715
law 15718
subst 15717 10754 936 11074 15719
= 1 15716
* 11068 1
* 628 70
= 15722 15723
spec 11099 5 11100
spec 15724 17 15725
subst 15721 15715 15700 15726 15719
subst 15702 15715 15709 15720 15727
subst 15702 15709 15703 15714 15728
subst 15702 15703 15648 15708 15729
= 15512 2664
refl 15519
law 15732
subst 15731 69 7824 13262 15733
subst 15699 15700 15648 15730 15734
refl 15520
law 15736
subst 15698 15519 15648 15735 15737
subst 15525 15651 15649 15654 15738
subst 15525 15649 15527 15697 15739
subst 15525 15527 15522 15647 15740
mp 15523 15524 15741
intro 15742
mp 15517 15518 15743
intro 15744
mp 15511 2996 15745
intro 15746
gen 15747
mp 1517 2996 15748
intro 15749
dne 15750
mp 15502 2996 15751
intro 15752
gen 15753
mp 1520 2996 15754
intro 15755
dne 15756
mp 15494 2996 15757
intro 15758
gen 15759
mp 1570 2996 15760
intro 15761
dne 15762
intro 15763
intro 15764
gen 15765
gen 15766
gen 15767
gen 15768
mp 1577 15486 15769
intro 15770
spec 14129 1 2996
= 1547 1545
spec 14117 5 2996
+ 142 10732
= 1 15775
refl 1545
law 15777
subst 15776 1545 1547 2996 15778
mp 15773 15774 15779
intro 15780
mp 14119 15772 15781
intro 15782
mp 14131 2996 15783
intro 15784
gen 15785
mp 1550 2996 15786
intro 15787
dne 15788
mp 14122 2996 15789
intro 15790
gen 15791
mp 1553 2996 15792
intro 15793
dne 15794
intro 15795
gen 15796
gen 15797
gen 15798
mp 1567 15771 15799
intro 15800
= 15198 15487
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
= 15380 15495
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
+ 628 11095
= 15816 15504
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
+ 794 7514
+ 621 3840
= 15824 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
* 794 148
+ 628 15833
= 15834 15504
imp 15835 89
all 15836
imp 15837 89
spec 15830 150 2996
* 628 150
+ 621 15840
* 628 25
+ 142 15842
= 15841 15843
spec 15836 25 2996
= 15834 1
+ 621 15528
+ 15847 11084
* 794 142
+ 628 15849
* 794 17
+ 15850 15851
= 15852 1
+ 285 11068
+ 15854 11084
+ 621 14600
+ 15856 15851
= 15857 1
+ 14134 11068
+ 621 15851
+ 15860 14600
= 15861 1
+ 15495 11068
+ 285 11095
+ 15864 14600
= 15865 1
+ 15661 142
+ 11071 15867
* 794 150
+ 285 15869
= 1 15870
= 15870 1
+ 11071 15661
+ 142 15873
* 127 794
+ 1011 15875
+ 285 15876
= 15877 1
+ 142 15661
+ 11071 15879
+ 285 15875
+ 1011 15881
+ 1011 1
= 15882 15883
spec 15652 15661 15653
refl 15880
law 15886
subst 15884 15879 15867 15885 15887
+ 285 15883
+ 1011 2164
= 15889 15890
+ 621 8
+ 5 2277
= 15892 15893
all 15894
spec 34 142 2996
spec 15895 11071 15896
spec 15891 15661 15897
subst 15878 15880 15868 15888 15898
= 15870 2164
= 15869 1
* 628 42
+ 5 127
* 794 15903
= 15904 1
+ 2664 11068
+ 11095 14600
= 15907 1
+ 11071 11068
+ 1011 14600
= 15910 15883
* 1 794
= 3668 15912
spec 66 628 2996
spec 15913 17 15914
refl 15909
law 15916
subst 15911 11068 15661 15915 15917
+ 1 14600
= 15907 15919
spec 15913 1 15914
refl 15906
law 15922
subst 15920 2664 11071 15921 15923
subst 15908 15909 15873 15918 15924
* 794 8
+ 11095 3668
= 15926 15927
* 827 8
+ 7514 3840
= 15929 15930
all 15931
spec 74 628 2996
spec 15932 1 15933
spec 15928 17 15934
subst 15905 15906 15873 15925 15935
= 15869 3668
+ 1 127
= 128 15938
spec 15 17 2996
spec 15939 1 15940
refl 15842
law 15942
subst 15937 25 42 15941 15943
subst 15901 15902 15873 15936 15944
refl 15843
law 15946
subst 15900 15842 15873 15945 15947
subst 15872 15874 15868 15899 15948
subst 15871 15843 15868 15949 15947
+ 11071 142
+ 15951 15661
+ 1011 285
+ 15953 15875
= 15954 1
+ 15953 1
= 15956 15890
* 17 827
+ 15958 5
+ 15959 1
+ 15958 8
= 15960 15961
all 15962
spec 23 11071 2996
spec 15963 142 15964
spec 15957 15661 15965
subst 15955 15880 15868 15888 15966
+ 15951 11068
+ 15953 14600
= 15969 15956
refl 15968
law 15971
subst 15970 11068 15661 15915 15972
= 15865 15919
= 15864 1
+ 142 11071
spec 15652 11071 15653
= 15864 2164
refl 15495
law 15979
subst 15978 2664 11071 15921 15980
subst 15975 15976 15951 15977 15981
refl 15863
law 15983
subst 15974 15495 15951 15982 15984
subst 15866 15968 15952 15973 15985
subst 15866 15952 15868 15967 15986
subst 15866 15868 15843 15950 15987
= 15861 15919
refl 15859
law 15990
subst 15989 14134 15495 2996 15991
subst 15862 15863 15843 15988 15992
+ 15661 285
+ 862 15994
= 1 15861
+ 862 285
+ 15997 15661
* 17 794
+ 15999 621
+ 16000 15875
= 16001 1
+ 285 15661
+ 862 16003
+ 621 15875
+ 15999 16005
+ 15999 1
= 16006 16007
= 2277 3489
spec 15 285 2996
spec 16009 15661 16010
refl 16004
law 16012
subst 16008 16003 15994 16011 16013
+ 16000 1
+ 15999 2277
= 16015 16016
+ 10938 5
+ 16018 1
+ 10938 8
= 16019 16020
all 16021
spec 23 862 2996
spec 16022 285 16023
spec 16017 15661 16024
subst 16002 16004 15995 16014 16025
+ 15997 11068
+ 16000 14600
= 16028 16015
refl 16027
law 16030
subst 16029 11068 15661 15915 16031
= 15860 1
+ 285 862
spec 16009 862 16010
= 15860 2277
spec 15913 5 15914
refl 14134
law 16038
subst 16036 11084 862 16037 16039
subst 16033 16034 15997 16035 16040
subst 15989 14134 15997 16041 15991
subst 15862 16027 15998 16032 16042
subst 15862 15998 15995 16026 16043
subst 15996 15859 15995 16044 15991
+ 15994 862
+ 15875 621
+ 16047 15999
= 16048 1
+ 15661 15997
+ 15875 16007
+ 15875 1
+ 15999 16052
= 16051 16053
* 142 827
+ 16055 8
+ 16055 1
+ 5 16057
= 16056 16058
all 16059
spec 34 15661 2996
spec 16060 862 16061
spec 16054 285 16062
+ 15661 16034
+ 621 15999
+ 15875 16065
= 16066 16052
refl 16064
law 16068
subst 16067 16034 15997 16035 16069
+ 16047 1
+ 15875 2277
= 16071 16072
+ 16055 5
+ 16074 1
= 16075 16056
all 16076
spec 23 15661 2996
spec 16077 285 16078
spec 16073 862 16079
subst 16049 16064 16050 16070 16080
subst 16049 16050 15995 16063 16081
+ 15994 11084
+ 16047 15851
= 16084 16071
refl 16083
law 16086
subst 16085 11084 862 16037 16087
+ 1 15851
= 15857 16089
= 15856 1
= 15856 2277
refl 15854
law 16093
subst 16092 11068 15661 15915 16094
subst 16091 16003 15994 16011 16095
refl 15855
law 16097
subst 16090 15854 15994 16096 16098
subst 15858 16083 16046 16088 16099
subst 15858 16046 15995 16082 16100
subst 15858 15995 15859 16045 16101
subst 15858 15859 15843 15993 16102
= 15852 16089
refl 15848
law 16105
subst 16104 15847 15854 2996 16106
subst 15853 15855 15843 16103 16107
+ 15589 621
+ 862 16109
= 1 15852
+ 16109 862
* 142 794
+ 16113 628
+ 16114 15999
= 16115 1
+ 862 621
+ 15589 16117
+ 16113 16007
+ 16113 1
+ 15999 16120
= 16119 16121
* 285 827
+ 16123 8
+ 16123 1
+ 5 16125
= 16124 16126
all 16127
spec 34 15589 2996
spec 16128 862 16129
spec 16122 621 16130
+ 621 862
+ 15589 16132
+ 628 15999
+ 16113 16134
= 16135 16120
+ 1 628
= 2619 16137
spec 15 621 2996
spec 16138 862 16139
refl 16133
law 16141
subst 16136 16132 16117 16140 16142
+ 16114 1
+ 16113 2619
= 16144 16145
+ 16123 5
+ 16147 1
= 16148 16124
all 16149
spec 23 15589 2996
spec 16150 621 16151
spec 16146 862 16152
subst 16116 16133 16118 16143 16153
subst 16116 16118 16110 16131 16154
+ 16109 11084
+ 16114 15851
= 16157 16144
refl 16156
law 16159
subst 16158 11084 862 16037 16160
= 15850 1
+ 621 15589
spec 16138 15589 16139
= 15850 2619
spec 15913 127 15914
refl 15847
law 16167
subst 16165 15528 15589 16166 16168
subst 16162 16163 16109 16164 16169
subst 16104 15847 16109 16170 16106
subst 15853 16156 16112 16161 16171
subst 15853 16112 16110 16155 16172
subst 16111 15848 16110 16173 16106
+ 862 15589
+ 621 16175
+ 15999 16113
+ 628 16177
= 16178 1
+ 862 16163
+ 628 16113
+ 15999 16181
= 16182 16007
refl 16180
law 16184
subst 16183 16163 16109 16164 16185
+ 628 16007
+ 15999 2619
= 16187 16188
+ 794 8
+ 5 3616
= 16190 16191
all 16192
spec 34 621 2996
spec 16193 862 16194
spec 16189 15589 16195
subst 16179 16180 16110 16186 16196
= 15834 2619
= 15833 1
* 628 15903
* 794 3481
= 16201 1
+ 11084 15528
+ 15851 15849
= 16204 1
+ 862 15528
+ 15999 15849
= 16207 16007
refl 16206
law 16209
subst 16208 15528 15589 16166 16210
+ 1 15849
= 16204 16212
refl 16203
law 16214
subst 16213 11084 862 16037 16215
subst 16205 16206 16175 16211 16216
* 794 25
+ 15851 3668
= 16218 16219
spec 15932 5 15933
spec 16220 127 16221
subst 16202 16203 16175 16217 16222
= 15833 3668
spec 15547 5 15548
refl 15840
law 16226
subst 16224 150 15903 16225 16227
subst 16199 16200 16175 16223 16228
refl 15841
law 16230
subst 16198 15840 16175 16229 16231
subst 15846 16176 16110 16197 16232
subst 15846 16110 15848 16174 16233
subst 15846 15848 15843 16108 16234
mp 15844 15845 16235
intro 16236
mp 15838 15839 16237
intro 16238
mp 15832 2996 16239
intro 16240
gen 16241
mp 15498 2996 16242
intro 16243
dne 16244
mp 15823 2996 16245
intro 16246
gen 16247
mp 15501 2996 16248
intro 16249
dne 16250
mp 15815 2996 16251
intro 16252
gen 16253
mp 1517 2996 16254
intro 16255
dne 16256
mp 15808 2996 16257
intro 16258
gen 16259
mp 1520 2996 16260
intro 16261
dne 16262
intro 16263
intro 16264
gen 16265
gen 16266
gen 16267
gen 16268
mp 1543 15801 16269
intro 16270
+ 127 161
= 1546 16272
imp 16273 89
all 16274
imp 16275 89
= 1546 161
imp 16277 89
all 16278
imp 16279 89
+ 142 5
= 1300 16281
imp 16282 89
all 16283
imp 16284 89
= 1300 142
imp 16286 89
all 16287
imp 16288 89
imp 16285 16289
imp 1304 16290
= 2328 18
imp 16292 89
all 16293
imp 16294 89
imp 16295 9228
imp 2371 16296
all 16297
spec 1498 127 2996
spec 16298 17 16299
spec 16291 163 16300
= 163 163
spec 16278 5 2996
refl 163
law 16304
mp 16302 16303 16305
intro 16306
mp 16280 16301 16307
= 370 1500
spec 16274 1 2996
= 1 16272
refl 1500
law 16312
subst 16311 1500 1501 2996 16313
+ 0 1544
= 1 16315
= 16315 1
+ 0 1057
spec 3 1057 2996
= 16315 2
refl 1501
law 16321
subst 16320 370 1057 7877 16322
subst 16317 16318 1057 16319 16323
subst 16316 1501 1057 16324 16322
subst 10794 1057 1501 16325 7877
subst 10794 1501 1500 16314 16326
mp 16309 16310 16327
intro 16328
mp 16276 16308 16329
mp 1571 2996 16330
intro 16331
gen 16332
mp 1504 2996 16333
intro 16334
dne 16335
mp 374 2996 16336
intro 16337
gen 16338
mp 1507 2996 16339
intro 16340
dne 16341
intro 16342
gen 16343
gen 16344
mp 1511 16271 16345
intro 16346
+ 5 17
= 370 16348
imp 16349 89
all 16350
imp 16351 89
= 1546 17
imp 16353 89
all 16354
imp 16355 89
= 1546 18
imp 16357 89
all 16358
imp 16359 89
imp 16360 2104
imp 16356 16361
= 1300 18
imp 16363 89
all 16364
imp 16365 89
imp 16366 1304
imp 2209 16367
all 16368
spec 1493 17 2996
spec 16369 1 16370
spec 16362 5 16371
mp 1111 16372 2996
spec 3154 1 3155
subst 2104 8 13 16374 2996
mp 16352 16373 16375
intro 16376
intro 16377
gen 16378
gen 16379
gen 16380
mp 1499 16347 16381
intro 16382
= 1546 2717
imp 16384 89
all 16385
= 1300 127
imp 16387 89
all 16388
imp 16389 89
+ 6351 1
= 16391 142
imp 16392 89
all 16393
imp 16394 89
spec 102 142 2996
subst 2371 0 17 11976 16396
intro 16397
= 128 0
imp 16399 89
all 16400
imp 16401 89
spec 1399 17 2996
+ 127 142
+ 16404 1
+ 0 142
= 16405 16406
imp 16407 89
all 16408
imp 16409 89
+ 16281 1
+ 0 5
= 16411 16412
imp 16413 89
all 16414
imp 16415 89
= 143 0
imp 16417 89
all 16418
imp 16419 89
imp 16416 16420
+ 584 1
= 16422 18
imp 16423 89
all 16424
imp 16425 89
imp 16426 9831
all 16427
spec 181 17 2996
spec 16428 0 16429
spec 16421 127 16430
= 16391 16406
imp 16432 89
all 16433
imp 16434 89
= 16405 6351
imp 16436 89
all 16437
imp 16438 89
+ 142 285
+ 16440 1
= 16441 6466
imp 16442 89
all 16443
imp 16444 89
+ 6466 1
= 16446 5
imp 16447 89
all 16448
imp 16449 89
= 16441 5
imp 16451 89
all 16452
imp 16453 89
imp 16450 16454
imp 16445 16455
+ 0 127
+ 285 621
+ 16458 1
= 16459 17
imp 16460 89
all 16461
imp 16462 89
= 16459 5
imp 16464 89
all 16465
imp 16466 89
imp 123 16467
imp 16463 16468
all 16469
spec 140 3482 2996
spec 16470 2717 16471
spec 16456 16457 16472
= 3482 2717
= 16404 1
imp 16475 16454
spec 125 3482 2996
spec 16476 2717 16477
spec 15547 17 15548
refl 2717
law 16480
subst 6352 2717 3482 16479 16481
mp 16474 16478 16482
mp 16439 16473 16483
= 143 16406
imp 16485 89
all 16486
imp 16487 89
= 16446 285
imp 16489 89
all 16490
imp 16491 89
imp 8781 16450
imp 16492 16493
+ 621 285
+ 16495 1
= 16496 17
imp 16497 89
all 16498
imp 16499 89
= 16496 5
imp 16501 89
all 16502
imp 16503 89
imp 123 16504
imp 16500 16505
all 16506
spec 140 2717 2996
spec 16507 127 16508
spec 16494 16457 16509
mp 16395 16510 2996
= 127 16457
imp 3311 8781
spec 125 127 2996
spec 16513 16457 16514
= 1 16406
spec 3 127 2996
refl 16457
law 16518
subst 16516 16457 127 16517 16519
mp 16512 16515 16520
mp 16488 16511 16521
mp 16435 16484 16522
mp 16410 16431 16523
mp 16402 16403 16524
mp 1250 16398 16525
intro 16526
= 14543 142
imp 16528 89
all 16529
imp 16530 89
= 16391 1512
imp 16532 89
all 16533
imp 16534 89
= 16446 12187
imp 16536 89
all 16537
imp 16538 89
= 12188 5
imp 16540 89
all 16541
imp 16542 89
imp 16543 16450
imp 16539 16544
spec 16507 1546 16508
spec 16545 127 16546
= 2717 1546
= 6351 1
imp 16549 16450
spec 125 2717 2996
spec 16550 1546 16551
= 1 1512
refl 1546
law 16554
subst 16553 1546 2717 2996 16555
mp 16548 16552 16556
mp 16535 16547 16557
= 10737 142
imp 16559 89
all 16560
imp 16561 89
= 14543 10732
imp 16563 89
all 16564
imp 16565 89
= 12188 7642
imp 16567 89
all 16568
imp 16569 89
+ 7642 1
= 16571 5
imp 16572 89
all 16573
imp 16574 89
imp 16575 16543
imp 16570 16576
+ 15528 1
= 16578 17
imp 16579 89
all 16580
imp 16581 89
= 16578 5
imp 16583 89
all 16584
imp 16585 89
imp 123 16586
imp 16582 16587
all 16588
spec 140 1546 2996
spec 16589 1544 16590
spec 16577 127 16591
= 2277 621
imp 16593 89
all 16594
imp 16595 89
= 12188 10754
imp 16597 89
all 16598
imp 16599 89
imp 123 16600
imp 16596 16601
= 2619 628
imp 16603 89
all 16604
imp 16605 89
+ 11068 1
= 16607 11084
imp 16608 89
all 16609
imp 16610 89
imp 123 16611
imp 16606 16612
all 16613
= 3616 127
imp 16615 89
all 16616
imp 16617 89
+ 15851 1
= 16619 163
imp 16620 89
all 16621
imp 16622 89
imp 123 16623
imp 16618 16624
all 16625
all 16626
spec 172 142 2996
spec 16627 142 16628
spec 16614 1 16629
spec 16602 5 16630
spec 107 142 2996
mp 12175 16631 16632
imp 401 393
spec 221 5 2996
spec 16634 1 16635
mp 215 16636 2996
mp 219 16633 16637
mp 16566 16592 16638
= 1544 127
= 10732 1
imp 16641 16575
spec 125 1544 2996
spec 16642 127 16643
mp 16640 16644 2996
mp 16562 16639 16645
mp 16531 16558 16646
mp 16395 16527 16647
mp 16390 2996 16648
intro 16649
= 2328 142
imp 16651 89
all 16652
imp 16653 89
spec 16652 1 2996
= 14115 6351
+ 1 10754
= 16657 3485
= 10754 142
imp 16658 16659
+ 1 11068
= 16661 13
= 11068 5
imp 16662 16663
all 16664
spec 46 1300 2996
spec 16665 127 16666
spec 16660 142 16667
= 15198 1
+ 10732 1300
+ 7642 10754
= 16671 1
* 285 25
* 621 150
= 16674 1
= 16674 2328
refl 16673
law 16677
subst 16676 25 5 2996 16678
subst 16675 1512 6351 2996 16679
= 1 16674
* 621 128
+ 7642 2328
= 16682 16683
* 628 8
+ 11084 2664
= 16685 16686
all 16687
spec 74 285 2996
spec 16688 17 16689
spec 16684 1 16690
subst 16681 16673 16670 16691 16678
subst 16672 16673 6351 16680 16692
= 15198 16657
= 1 7642
refl 10732
law 16696
subst 16695 10732 142 2996 16697
refl 14115
law 16699
subst 16694 142 10732 16698 16700
subst 16669 16670 6351 16693 16701
mp 16656 16668 16702
mp 16387 16655 16703
intro 16704
mp 16654 2996 16705
intro 16706
gen 16707
mp 122 2996 16708
intro 16709
dne 16710
mp 16390 2996 16711
intro 16712
mp 215 16650 16713
intro 16714
dne 16715
mp 16390 2996 16716
intro 16717
gen 16718
mp 16386 2996 16719
intro 16720
dne 16721
mp 16356 2996 16722
intro 16723
gen 16724
mp 373 2996 16725
intro 16726
dne 16727
intro 16728
intro 16729
gen 16730
gen 16731
gen 16732
mp 1494 16383 16733
intro 16734
mp 1469 2996 2996
intro 16736
intro 16737
mp 1471 2996 16738
intro 16739
dne 16740
mp 1468 16741 5774
intro 16742
dne 16743
mp 397 2996 16744
mp 1471 2996 5571
intro 16746
dne 16747
mp 525 2996 16748
imp 606 525
imp 481 16750
all 16751
imp 16752 89
imp 5174 16753
imp 16754 89
imp 16755 89
imp 13385 16756
mp 16755 2996 2996
intro 16758
intro 16759
mp 16757 2996 16760
intro 16761
dne 16762
mp 16752 2996 2996
intro 16764
intro 16765
mp 16754 16763 16766
intro 16767
dne 16768
spec 16751 1 16769
mp 606 16770 2996
mp 525 16771 2996
intro 16772
intro 16773
gen 16774
mp 1475 16749 16775
intro 16776
mp 1478 16745 16777
intro 16778
intro 16779
gen 16780
gen 16781
gen 16782
mp 1485 16735 16783
intro 16784
imp 1438 89
all 16786
imp 16787 89
imp 14333 89
all 16789
imp 16790 89
spec 16789 1 2996
imp 1613 14333
imp 1654 14358
all 16794
imp 14449 14384
all 16796
all 16797
spec 1442 127 2996
spec 16798 17 16799
spec 16795 5 16800
spec 16793 1 16801
mp 1415 16802 2996
mp 1438 16792 16803
intro 16804
mp 16791 2996 16805
intro 16806
gen 16807
mp 1417 2996 16808
intro 16809
dne 16810
mp 16788 2996 16811
intro 16812
gen 16813
mp 1420 14992 16814
intro 16815
dne 16816
mp 1461 2996 16817
intro 16818
= 5 5
imp 206 16820
+ 59 17
= 16822 17
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
imp 201 16827
imp 16828 89
imp 361 16829
imp 16830 89
imp 16821 16831
imp 16832 89
spec 1459 5 2996
intro 3279
mp 16821 2996 16835
mp 16830 16836 15051
intro 16837
mp 16833 16834 16838
intro 16839
mp 1461 2996 16840
intro 16841
mp 207 16819 16842
intro 16843
dne 16844
gen 16845
gen 16846
mp 1463 16785 16847
intro 16848
mp 1426 2996 15084
mp 532 2996 15078
spec 1429 5 2996
mp 1414 2996 14464
intro 16853
dne 16854
mp 1412 16852 16855
intro 16856
mp 1431 16851 16857
intro 16858
intro 16859
mp 1435 16850 16860
intro 16861
intro 16862
gen 16863
gen 16864
gen 16865
gen 16866
mp 1443 16849 16867
intro 16868
spec 451 1 2996
mp 361 16870 2996
imp 14245 89
all 16872
imp 16873 89
imp 14258 89
all 16875
imp 16876 89
subst 1445 5 208 2996 3279
+ 14797 5
= 16879 142
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
imp 3008 16884
imp 16885 89
imp 16886 89
all 16887
spec 429 1 2996
spec 428 17 16889
+ 14808 1
= 16891 285
imp 16892 89
imp 13894 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
= 7 667
imp 16902 89
all 16903
imp 16904 89
+ 672 1
= 16906 621
imp 16907 89
imp 16905 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
spec 16914 1 2996
imp 690 16881
imp 16918 89
spec 16896 5 2996
mp 690 2996 2996
mp 16880 16921 2996
intro 16922
mp 16919 16920 16923
intro 16924
mp 16898 16917 16925
intro 16926
mp 16916 2996 16927
intro 16928
gen 16929
mp 16882 2996 16930
intro 16931
dne 16932
intro 16933
mp 16883 2996 2996
intro 16935
intro 16936
mp 16885 2996 16937
intro 16938
dne 16939
mp 16883 16934 16940
intro 16941
mp 3008 2996 2996
intro 16943
intro 16944
mp 16885 2996 16945
intro 16946
dne 16947
mp 3008 16942 16948
intro 16949
mp 16886 16950 2996
mp 16901 2996 16951
intro 16952
gen 16953
mp 16888 16890 16954
intro 16955
dne 16956
subst 16877 208 5 16878 16957
mp 16874 2996 16958
intro 16959
gen 16960
mp 211 16871 16961
intro 16962
dne 16963
intro 16964
gen 16965
gen 16966
mp 1424 16869 16967
intro 16968
mp 102 2996 13690
mp 92 2996 11424
gen 9606
mp 1403 16971 16972
intro 16973
mp 1406 16970 16974
intro 16975
gen 16976
mp 1410 16969 16977
intro 16978
spec 229 1 2996
spec 228 0 16980
mp 1398 16981 2996
mp 112 16982 3044
intro 16983
gen 16984
mp 1400 16979 16985
intro 16986
imp 8660 1383
imp 16988 89
imp 16989 89
imp 265 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
s 7819
+ 16999 1
= 17000 1369
imp 17001 89
all 17002
imp 17003 89
+ 1374 7819
= 17 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17004 17010
imp 17011 89
imp 17012 89
imp 8660 17013
imp 17014 89
imp 17015 89
imp 265 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 978 17024
spec 934 1 2996
spec 933 0 17026
spec 17025 51 17027
spec 320 1 2996
mp 320 17028 17029
subst 16998 55 1 10643 17030
gen 17031
mp 1395 16987 17032
intro 17033
imp 1296 89
all 17035
imp 787 2301
all 17037
all 17038
imp 17039 881
imp 17040 89
imp 17041 89
imp 265 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
spec 1102 142 2996
spec 17053 5 17054
imp 5430 89
all 17056
imp 787 2642
all 17058
all 17059
imp 17060 881
imp 17061 89
imp 17062 89
imp 265 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
spec 1102 285 2996
spec 17074 142 17075
= 15710 285
imp 17077 89
all 17078
imp 17079 89
= 15710 1770
imp 17081 89
all 17082
imp 17083 89
* 15875 1
= 17085 163
imp 17086 89
all 17087
imp 17088 89
imp 17089 3672
imp 1251 17090
* 161 1
= 17092 1544
imp 17093 89
all 17094
imp 17095 89
imp 17096 1107
imp 2138 17097
all 17098
spec 1260 5 2996
spec 17099 621 17100
spec 17091 17 17101
subst 13684 7824 142 2996 13688
subst 3063 7824 0 13686 17103
mp 2283 2996 17104
intro 17105
mp 1898 17102 17106
= 17085 5
imp 17108 89
all 17109
imp 17110 89
subst 17111 142 7824 17103 2996
mp 17084 17107 17112
mp 9251 2996 17113
intro 17114
= 15710 5
imp 17116 89
all 17117
imp 17118 89
= 17085 17
imp 17120 89
all 17121
imp 17122 89
imp 1107 17111
imp 17123 17124
* 16055 1
= 17126 17
imp 17127 89
all 17128
imp 17129 89
= 17126 5
imp 17131 89
all 17132
imp 17133 89
imp 1107 17134
imp 17130 17135
all 17136
spec 1115 936 2996
spec 17137 1 17138
spec 17125 142 17139
imp 10872 2301
all 17141
all 17142
s 16055
+ 17144 1
= 17145 10878
imp 17146 89
all 17147
imp 17148 89
+ 10883 16055
= 17 17150
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 17149 17155
imp 17156 89
imp 17157 89
imp 17143 17158
imp 17159 89
imp 17160 89
imp 265 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
= 323 621
imp 17170 89
all 17171
imp 17172 89
= 8550 628
imp 17174 89
all 17175
imp 17176 89
imp 10817 2642
all 17178
all 17179
* 285 1266
s 17181
+ 17182 1
= 17183 10823
imp 17184 89
all 17185
imp 17186 89
+ 10828 17181
= 17 17188
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
imp 17187 17193
imp 17194 89
imp 17195 89
imp 17180 17196
imp 17197 89
imp 17198 89
imp 265 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 4800 17111
imp 17207 17208
imp 17177 17209
= 11748 794
imp 17211 89
all 17212
imp 17213 89
= 184 6817
imp 17215 89
all 17216
imp 17217 89
imp 17218 3640
all 17219
all 17220
s 3508
* 17222 5
s 17223
= 323 17224
imp 17225 89
all 17226
imp 17227 89
* 1 17224
+ 17229 142
= 17 17230
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
imp 17228 17235
imp 17236 89
imp 17237 89
imp 17221 17238
imp 17239 89
imp 17240 89
imp 265 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 8932 1107
imp 17249 17250
imp 17214 17251
all 17252
= 14868 127
imp 17254 89
all 17255
imp 17256 89
s 2285
= 184 17258
imp 17259 89
all 17260
imp 17261 89
imp 17262 3812
all 17263
all 17264
s 4773
* 17266 5
s 17267
= 323 17268
imp 17269 89
all 17270
imp 17271 89
* 1 17268
+ 17273 142
= 17 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17272 17279
imp 17280 89
imp 17281 89
imp 17265 17282
imp 17283 89
imp 17284 89
imp 265 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 3921 1107
imp 17293 17294
imp 17257 17295
all 17296
all 17297
imp 4044 1216
imp 17299 89
imp 17300 89
imp 265 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 4097 1107
imp 17309 17310
imp 147 17311
all 17312
all 17313
all 17314
spec 1248 621 2996
spec 17315 412 17316
spec 17298 285 17317
spec 17253 936 17318
spec 17210 1 17319
= 2277 142
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
spec 9718 127 9719
mp 17325 17326 2996
mp 17173 17320 17327
imp 5614 1216
imp 17329 89
imp 17330 89
imp 265 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
= 10978 10823
imp 17340 89
all 17341
imp 17342 89
+ 10828 10976
= 17 17344
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
imp 17343 17349
imp 17350 89
imp 17351 89
imp 17180 17352
imp 17353 89
imp 17354 89
imp 265 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 2656 17363
spec 11049 127 11050
spec 17364 5 17365
mp 17339 17366 2996
mp 17169 17328 17367
mp 5430 17368 2996
mp 17119 17140 17369
spec 8901 1 2996
mp 5430 17371 2996
mp 481 17370 17372
mp 17080 17115 17373
intro 17374
imp 2656 2316
spec 17376 5 2996
mp 17339 17377 2996
mp 10285 17375 17378
mp 89 2996 17379
intro 17380
gen 17381
mp 17057 17076 17382
intro 17383
dne 17384
mp 89 2996 17385
intro 17386
gen 17387
mp 17036 17055 17388
intro 17389
dne 17390
intro 17391
dne 17392
intro 17393
mp 1347 2996 17394
imp 5625 89
all 17396
spec 17074 17 17075
imp 1107 2104
imp 16356 17399
all 17400
spec 1115 5 2996
spec 17401 1 17402
spec 1113 142 17403
imp 5419 7688
imp 17405 89
imp 17406 89
imp 265 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
= 2619 285
imp 17416 89
all 17417
imp 17418 89
= 8550 4775
imp 17420 89
all 17421
imp 17422 89
+ 4780 285
= 17 17424
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 17423 17429
imp 17430 89
imp 17431 89
imp 4772 17432
imp 17433 89
imp 17434 89
imp 265 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 2656 1111
imp 17443 17444
imp 17419 17445
= 3616 621
imp 17447 89
all 17448
imp 17449 89
= 323 6819
imp 17451 89
all 17452
imp 17453 89
+ 6824 142
= 17 17455
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 17454 17460
imp 17461 89
imp 17462 89
imp 8921 17463
imp 17464 89
imp 17465 89
imp 265 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 3709 1107
imp 17474 17475
imp 17450 17476
all 17477
= 3788 127
imp 17479 89
all 17480
imp 17481 89
= 184 3624
imp 17483 89
all 17484
imp 17485 89
imp 17486 3812
all 17487
all 17488
* 17258 5
s 17490
= 323 17491
imp 17492 89
all 17493
imp 17494 89
* 1 17491
+ 17496 142
= 17 17497
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 17495 17502
imp 17503 89
imp 17504 89
imp 17489 17505
imp 17506 89
imp 17507 89
imp 265 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 17516 17294
imp 17482 17517
all 17518
all 17519
spec 17315 285 17316
spec 17520 127 17521
spec 17478 5 17522
spec 17446 1 17523
mp 17324 17524 2996
mp 17415 17525 2996
mp 5625 17526 2996
mp 1107 17404 17527
spec 479 17 2996
spec 17376 1 2996
mp 5625 17530 2996
mp 2199 17529 17531
intro 17532
mp 481 17528 17533
mp 15197 2996 17534
intro 17535
gen 17536
mp 17397 17398 17537
intro 17538
dne 17539
intro 17540
gen 17541
intro 17542
mp 1348 17395 17543
intro 17544
intro 17545
intro 17546
intro 17547
intro 17548
gen 17549
gen 17550
gen 17551
gen 17552
gen 17553
mp 1360 17034 17554
intro 17555
spec 372 1 2996
= 142 208
imp 17558 89
all 17559
spec 213 127 2996
mp 2138 17561 2996
= 163 17
* 163 208
= 17564 235
* 161 208
* 127 208
= 17566 17567
= 161 127
imp 17568 17569
* 1155 208
= 17571 236
= 1155 5
imp 17572 17573
all 17574
spec 244 163 2996
spec 17575 17 17576
spec 17570 1 17577
= 17092 370
* 161 285
= 17580 1
* 2720 17
= 17582 1
= 1300 14955
spec 66 142 2996
spec 17584 17 17585
subst 17583 161 1765 17586 2996
= 1 17582
* 13518 17
= 17589 1
* 142 1760
= 17591 1
* 7798 142
spec 7901 142 7902
= 17580 14955
spec 7861 5 7862
refl 13739
law 17597
subst 17595 163 7798 17596 17598
= 1 17580
* 142 70
= 17092 17601
spec 7888 5 7889
spec 17602 142 17603
subst 17600 13739 13730 17604 17598
subst 17592 13739 17593 17599 17605
subst 17592 17593 7820 17594 17606
* 142 10732
= 17608 1546
spec 17584 5 17585
refl 13753
law 17611
subst 17609 1544 7868 17610 17612
* 13518 1
* 142 1300
= 17614 17615
spec 7888 142 7889
spec 17616 5 17617
subst 17590 13753 13730 17613 17618
subst 17590 13730 7820 17607 17619
= 17582 2198
spec 17584 127 17585
refl 13713
law 17623
subst 17621 1640 7819 17622 17624
subst 17583 13727 7820 17620 17625
subst 17588 13713 7820 17626 17624
subst 17581 17593 7820 17594 17599
subst 17581 7820 13713 17627 17628
subst 17581 13713 1765 17587 17629
subst 17579 142 208 2996 17630
mp 17565 17578 17631
mp 17563 2996 17632
intro 17633
gen 17634
mp 17560 17562 17635
intro 17636
dne 17637
mp 1104 17557 17638
intro 17639
mp 374 2996 17640
intro 17641
gen 17642
mp 1255 2996 17643
intro 17644
dne 17645
intro 17646
intro 17647
gen 17648
gen 17649
gen 17650
mp 1261 17556 17651
intro 17652
spec 17074 1 17075
= 8550 1315
imp 17655 89
all 17656
imp 17657 89
+ 1320 285
= 17 17659
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
imp 17658 17664
imp 17665 89
imp 17666 89
imp 2304 17667
imp 17668 89
imp 17669 89
imp 265 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
all 17676
imp 17677 89
= 7644 1315
imp 17679 89
all 17680
imp 17681 89
+ 1320 7642
= 17 17683
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 17682 17688
imp 17689 89
imp 17690 89
imp 2304 17691
imp 17692 89
imp 17693 89
imp 265 17694
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
s 11124
+ 17703 1
= 17704 3510
imp 17705 89
all 17706
imp 17707 89
+ 3515 11124
= 17 17709
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
imp 17708 17714
imp 17715 89
imp 17716 89
imp 3507 17717
imp 17718 89
imp 17719 89
imp 265 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 3535 10794
imp 17728 17729
= 323 4775
imp 17731 89
all 17732
imp 17733 89
+ 4780 142
= 17 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 17734 17740
imp 17741 89
imp 17742 89
imp 9283 17743
imp 17744 89
imp 17745 89
imp 265 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 9294 119
imp 17754 17755
all 17756
imp 3910 1081
imp 17758 89
imp 17759 89
imp 265 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 3921 119
imp 17768 17769
all 17770
all 17771
spec 1097 621 2996
spec 17772 142 17773
spec 17757 370 17774
spec 17730 17 17775
imp 620 2642
all 17777
all 17778
s 14808
= 17704 17780
imp 17781 89
all 17782
imp 17783 89
* 1 17780
+ 17785 11124
= 17 17786
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 17784 17791
imp 17792 89
imp 17793 89
imp 17779 17794
imp 17795 89
imp 17796 89
imp 265 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
+ 2285 628
= 184 17806
imp 17807 89
all 17808
imp 17809 89
imp 17810 2642
all 17811
all 17812
s 15528
+ 17814 1
+ 827 285
s 17816
* 17817 5
s 17818
= 17815 17819
imp 17820 89
all 17821
imp 17822 89
* 1 17819
+ 17824 15528
= 17 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 17823 17830
imp 17831 89
imp 17832 89
imp 17813 17833
imp 17834 89
imp 17835 89
imp 265 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 2856 17844
imp 7638 3640
all 17846
all 17847
s 14600
+ 17849 1
= 17850 7648
imp 17851 89
all 17852
imp 17853 89
+ 7653 14600
= 17 17855
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 17854 17860
imp 17861 89
imp 17862 89
imp 17848 17863
imp 17864 89
imp 17865 89
imp 265 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 11017 17874
all 17875
= 11748 3510
imp 17877 89
all 17878
imp 17879 89
+ 3515 621
= 17 17881
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 17880 17886
imp 17887 89
imp 17888 89
imp 5419 17889
imp 17890 89
imp 17891 89
imp 265 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 787 3812
all 17901
all 17902
imp 17903 881
imp 17904 89
imp 17905 89
imp 265 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 7718 3812
all 17915
all 17916
imp 17917 7739
imp 17918 89
imp 17919 89
imp 265 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17914 17928
all 17929
all 17930
imp 4800 17931
imp 1151 3985
all 17933
all 17934
imp 17935 1175
imp 17936 89
imp 17937 89
imp 265 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 7633 17946
all 17947
all 17948
imp 11017 17949
all 17950
spec 1192 621 2996
spec 17951 285 17952
spec 17932 127 17953
mp 17900 17954 2996
spec 17876 5 17955
spec 17845 1 17956
mp 17050 17957 2996
subst 17805 584 142 2996 17958
mp 17702 17776 17959
mp 17678 17960 2996
= 370 370
= 1546 1544
imp 17963 89
spec 17964 1 2996
mp 17962 17965 10781
intro 17966
subst 1304 370 17 17961 17967
mp 1571 2996 17968
intro 17969
gen 17970
mp 17052 17654 17971
intro 17972
dne 17973
mp 374 2996 17974
intro 17975
gen 17976
mp 146 2996 17977
intro 17978
dne 17979
intro 17980
intro 17981
intro 17982
gen 17983
gen 17984
gen 17985
gen 17986
gen 17987
mp 1249 17653 17988
intro 17989
imp 897 1132
all 17991
all 17992
imp 17993 995
imp 17994 89
imp 17995 89
imp 265 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
+ 794 893
= 184 18005
imp 18006 89
all 18007
imp 18008 89
imp 18009 1132
all 18010
all 18011
+ 621 322
s 18013
* 18014 5
s 18015
= 1157 18016
imp 18017 89
all 18018
imp 18019 89
* 1 18016
+ 18021 1155
= 17 18022
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
imp 18020 18027
imp 18028 89
imp 18029 89
imp 18012 18030
imp 18031 89
imp 18032 89
imp 265 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18004 18041
all 18042
imp 1188 18043
all 18044
+ 628 0
= 184 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 1026
all 18051
all 18052
+ 285 0
s 18054
* 18055 5
s 18056
= 7564 18057
imp 18058 89
all 18059
imp 18060 89
* 1 18057
+ 18062 1640
= 17 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 18061 18068
imp 18069 89
imp 18070 89
imp 18053 18071
imp 18072 89
imp 18073 89
imp 265 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 10604 18082
all 18083
ind 1188
+ 794 0
= 184 18086
imp 18087 89
all 18088
imp 18089 89
imp 18090 1132
all 18091
all 18092
+ 621 0
s 18094
* 18095 5
s 18096
= 769 18097
imp 18098 89
all 18099
imp 18100 89
* 1 18097
+ 18102 127
= 17 18103
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
imp 18101 18108
imp 18109 89
imp 18110 89
imp 18093 18111
imp 18112 89
imp 18113 89
imp 265 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 9461 979
spec 981 127 2996
spec 18123 1 18124
mp 10604 18125 2996
subst 1877 1 51 18126 3313
subst 11988 51 1 18127 11989
subst 11960 59 5 18128 11962
imp 620 1132
all 18130
all 18131
= 8550 17780
imp 18133 89
all 18134
imp 18135 89
+ 17785 285
= 17 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 18136 18142
imp 18143 89
imp 18144 89
imp 18132 18145
imp 18146 89
imp 18147 89
imp 265 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
= 1 14288
add0 17
law 18158
refl 3162
law 18160
subst 18157 3162 17 18159 18161
subst 18156 17 3162 18162 2996
subst 18122 5 59 18129 18163
intro 18164
gen 18165
mp 18084 18085 18166
= 5 14955
imp 18168 89
imp 1296 18169
imp 18170 89
imp 18171 89
all 18172
imp 10934 1282
all 18174
all 18175
= 769 10943
imp 18177 89
all 18178
imp 18179 89
+ 10948 127
= 17 18181
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
imp 18180 18186
imp 18187 89
imp 18188 89
imp 18176 18189
imp 18190 89
imp 18191 89
imp 265 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
= 5 10969
imp 18201 89
imp 5625 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18200 18207
imp 897 2301
all 18209
all 18210
imp 18211 995
imp 18212 89
imp 18213 89
imp 265 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
= 5 11071
imp 18223 89
imp 2856 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18222 18229
all 18230
spec 1067 142 2996
spec 18231 5 18232
spec 18208 1 18233
mp 18004 18234 2996
+ 827 1313
= 184 18236
imp 18237 89
all 18238
imp 18239 89
imp 18240 1282
all 18241
all 18242
* 621 142
s 18244
+ 18245 1
+ 628 667
s 18247
* 18248 5
s 18249
= 18246 18250
imp 18251 89
all 18252
imp 18253 89
* 1 18250
+ 18255 18244
= 17 18256
imp 18257 89
all 18258
imp 18259 89
imp 18260 89
imp 18254 18261
imp 18262 89
imp 18263 89
imp 18243 18264
imp 18265 89
imp 18266 89
imp 265 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
+ 1266 3508
= 184 18276
imp 18277 89
all 18278
imp 18279 89
imp 18280 2301
all 18281
all 18282
s 18005
* 18284 5
s 18285
= 769 18286
imp 18287 89
all 18288
imp 18289 89
* 1 18286
+ 18291 127
= 17 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 18290 18297
imp 18298 89
imp 18299 89
imp 18283 18300
imp 18301 89
imp 18302 89
imp 265 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
* 370 285
* 1544 621
= 18313 1
* 127 14955
* 142 936
= 18316 1546
subst 1445 5 14955 2996 3279
refl 18315
law 18319
subst 18317 14955 5 18318 18320
* 1 901
= 1 18316
= 18316 1
* 1057 285
spec 7871 285 7872
= 18313 10969
refl 18312
law 18328
subst 18327 370 1057 7877 18329
= 1 18313
spec 7884 285 7890
subst 18331 18312 18315 18332 18329
subst 18324 18312 18325 18330 18333
subst 18324 18325 18322 18326 18334
subst 18323 18315 18322 18335 18320
subst 18314 18325 18322 18326 18330
subst 18314 18322 18315 18336 18337
subst 18314 18315 163 18321 18338
imp 620 2301
all 18340
all 18341
* 11124 827
s 18343
+ 18344 1
= 18345 17780
imp 18346 89
all 18347
imp 18348 89
+ 17785 18343
= 17 18350
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 18349 18355
imp 18356 89
imp 18357 89
imp 18342 18358
imp 18359 89
imp 18360 89
imp 265 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
s 148
+ 142 183
+ 285 127
s 18372
= 18373 1
+ 51 3481
+ 285 412
= 1 18376
= 18376 1
+ 51 17
+ 142 18379
+ 51 127
+ 285 18381
= 18382 1
+ 51 148
+ 51 18372
= 18385 328
spec 15652 17 15653
refl 18384
law 18388
subst 18386 148 3481 18387 18389
+ 285 328
+ 51 2164
= 18391 18392
spec 15895 51 15896
spec 18393 17 18394
subst 18383 18384 18375 18390 18395
= 18376 2164
= 412 1
spec 15939 51 15940
+ 127 51
= 1 18400
= 18400 1
s 14288
= 18403 208
refl 3163
law 18405
subst 18404 3162 17 18159 18406
addS 17 0
law 18408
subst 18402 3163 183 18407 18409
refl 3157
law 18411
subst 18401 3157 183 18410 18412
subst 18398 3157 18379 18399 18413
refl 18371
law 18415
subst 18397 183 18379 18414 18416
subst 18378 18380 18375 18396 18417
subst 18377 18371 18375 18418 18416
+ 3481 51
+ 3497 51
= 18421 1
+ 51 142
+ 17 18423
+ 127 328
+ 51 128
= 18425 18426
+ 142 8
+ 5 143
= 18428 18429
all 18430
spec 34 17 2996
spec 18431 51 18432
spec 18427 142 18433
+ 142 51
+ 17 18435
+ 285 51
+ 127 18437
= 18438 128
spec 15652 51 15653
refl 18436
law 18441
subst 18439 18435 18423 18440 18442
+ 3497 1
+ 127 2164
= 18444 18445
= 16411 18428
all 18447
spec 23 17 2996
spec 18448 142 18449
spec 18446 51 18450
subst 18422 18436 18424 18443 18451
subst 18422 18424 18375 18434 18452
s 3481
= 1 18421
+ 3481 0
s 18456
+ 3497 0
s 18458
= 18459 208
add0 3481
law 18461
refl 18457
law 18463
subst 18460 18456 3481 18462 18464
addS 3481 0
law 18466
subst 18422 18457 18454 18465 18467
refl 18420
law 18469
subst 18455 18420 18454 18468 18470
= 18373 208
refl 18370
law 18473
subst 18472 148 3481 18387 18474
subst 18374 18454 18420 18471 18475
subst 18374 18420 18375 18453 18476
subst 18374 18375 18371 18419 18477
+ 827 628
= 184 18479
imp 18480 89
all 18481
imp 18482 89
imp 18483 1282
all 18484
all 18485
+ 628 285
s 18487
* 18488 5
s 18489
= 7644 18490
imp 18491 89
all 18492
imp 18493 89
* 1 18490
+ 18495 7642
= 17 18496
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18494 18501
imp 18502 89
imp 18503 89
imp 18486 18504
imp 18505 89
imp 18506 89
imp 265 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
+ 1266 794
= 184 18516
imp 18517 89
all 18518
imp 18519 89
imp 18520 2301
all 18521
all 18522
s 1147
* 18524 5
s 18525
= 769 18526
imp 18527 89
all 18528
imp 18529 89
* 1 18526
+ 18531 127
= 17 18532
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
imp 18530 18537
imp 18538 89
imp 18539 89
imp 18523 18540
imp 18541 89
imp 18542 89
imp 265 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
s 18516
= 184 18552
imp 18553 89
all 18554
imp 18555 89
imp 18556 2301
all 18557
all 18558
s 18524
* 18560 5
s 18561
= 10940 18562
imp 18563 89
all 18564
imp 18565 89
* 1 18562
+ 18567 10938
= 17 18568
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 18566 18573
imp 18574 89
imp 18575 89
imp 18559 18576
imp 18577 89
imp 18578 89
imp 265 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18551 18587
imp 897 2642
all 18589
all 18590
= 10978 906
imp 18592 89
all 18593
imp 18594 89
+ 911 10976
= 17 18596
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
imp 18595 18601
imp 18602 89
imp 18603 89
imp 18591 18604
imp 18605 89
imp 18606 89
imp 265 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 17071 18615
all 18616
spec 934 285 2996
spec 18617 148 18618
spec 18588 370 18619
= 17815 18526
imp 18621 89
all 18622
imp 18623 89
+ 18531 15528
= 17 18625
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 18624 18630
imp 18631 89
imp 18632 89
imp 18523 18633
imp 18634 89
imp 18635 89
imp 265 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 5625 18644
spec 18645 1 2996
mp 1296 18646 2996
mp 18515 18620 18647
subst 18369 18370 18371 18478 18648
subst 18311 18312 163 18339 18649
intro 18650
mp 18168 2996 2996
intro 18652
intro 18653
mp 18170 2996 18654
intro 18655
dne 18656
mp 18168 18651 18657
intro 18658
mp 1296 2996 2996
intro 18660
intro 18661
mp 18170 2996 18662
intro 18663
dne 18664
mp 1296 18659 18665
intro 18666
mp 18171 18667 2996
mp 18275 2996 18668
intro 18669
gen 18670
mp 18173 18235 18671
intro 18672
dne 18673
intro 18674
gen 18675
intro 18676
gen 18677
mp 18045 18167 18678
intro 18679
gen 18680
gen 18681
gen 18682
mp 1193 17990 18683
intro 18684
= 7883 17
spec 16388 59 2996
* 285 69
= 18688 1
* 10732 5
= 18690 1
= 18690 64
refl 7882
law 18693
subst 18692 1544 127 2996 18694
subst 18691 370 17 2996 18695
= 1 18690
* 285 70
= 13585 18698
* 10754 1
* 621 59
= 18700 18701
all 18702
spec 86 142 2996
spec 18703 5 18704
spec 18699 1 18705
subst 18697 7882 7883 18706 18694
subst 18689 7882 17 18696 18707
mp 18686 18687 18708
intro 18709
mp 16390 2996 18710
intro 18711
gen 18712
mp 373 2996 18713
intro 18714
dne 18715
mp 16356 2996 18716
intro 18717
gen 18718
mp 373 2996 18719
intro 18720
dne 18721
intro 18722
intro 18723
gen 18724
gen 18725
gen 18726
mp 1116 18685 18727
intro 18728
imp 1006 89
all 18730
imp 18731 89
imp 1101 18732
all 18733
imp 978 89
all 18735
imp 18736 89
ind 1101
spec 18735 51 2996
mp 320 18739 17029
intro 18740
mp 18737 18738 18741
imp 10934 1026
all 18743
all 18744
imp 18745 18189
imp 18746 89
imp 18747 89
imp 265 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
spec 18757 2198 2996
s 13431
+ 18761 1
= 18762 10943
imp 18763 89
all 18764
imp 18765 89
+ 10948 13431
= 17 18767
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
imp 18766 18772
imp 18773 89
imp 18774 89
imp 18745 18775
imp 18776 89
imp 18777 89
imp 265 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 1056 18786
s 15589
+ 18788 1
= 18789 906
imp 18790 89
all 18791
imp 18792 89
+ 911 15589
= 17 18794
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 18793 18799
imp 18800 89
imp 18801 89
imp 17993 18802
imp 18803 89
imp 18804 89
imp 265 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 1146 18813
all 18814
spec 934 17 2996
spec 18815 5 18816
spec 18787 1 18817
mp 892 18818 2996
mp 931 18760 18819
intro 18820
mp 18759 2996 18821
intro 18822
gen 18823
mp 1100 2996 18824
intro 18825
dne 18826
intro 18827
gen 18828
mp 18734 18742 18829
gen 18830
mp 1103 18729 18831
intro 18832
= 323 10943
imp 18834 89
all 18835
imp 18836 89
+ 10948 142
= 17 18838
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 18837 18843
imp 18844 89
imp 18845 89
imp 18745 18846
imp 18847 89
imp 18848 89
imp 265 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18756 119
imp 18857 18858
all 18859
all 18860
imp 1096 18861
all 18862
= 323 252
imp 18864 89
all 18865
imp 18866 89
+ 257 142
= 17 18868
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
imp 18867 18873
imp 18874 89
imp 18875 89
imp 10445 18876
imp 18877 89
imp 18878 89
imp 265 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 10456 119
imp 18887 18888
all 18889
all 18890
ind 1096
imp 10604 979
spec 981 17 2996
spec 18893 1 18894
mp 10456 18895 2996
subst 1877 1 51 18896 3313
spec 18893 5 18894
mp 18887 18898 2996
subst 1656 51 1 18897 18899
intro 18900
intro 18901
gen 18902
gen 18903
mp 18891 18892 18904
= 17 7860
imp 18906 89
imp 2462 18907
imp 18908 89
imp 18909 89
all 18910
imp 10872 1132
all 18912
all 18913
imp 18914 10892
imp 18915 89
imp 18916 89
imp 265 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 1340 18169
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18925 18930
imp 897 1282
all 18932
all 18933
imp 18934 995
imp 18935 89
imp 18936 89
imp 265 18937
imp 18938 89
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
all 18943
imp 18944 89
imp 2360 18202
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18945 18950
all 18951
spec 1067 127 2996
spec 18952 17 18953
spec 18931 5 18954
mp 18857 18955 2996
= 17 14955
imp 18957 89
imp 1340 18958
imp 18959 89
imp 18960 89
all 18961
= 323 10878
imp 18963 89
all 18964
imp 18965 89
+ 10883 142
= 17 18967
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 18966 18972
imp 18973 89
imp 18974 89
imp 18914 18975
imp 18976 89
imp 18977 89
imp 265 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 10817 1282
all 18987
all 18988
imp 18989 10837
imp 18990 89
imp 18991 89
imp 265 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 5430 18202
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 19000 19005
spec 18231 127 18232
spec 19006 5 19007
mp 18986 19008 2996
= 15539 1
mp 18957 2996 2996
intro 19011
intro 19012
mp 18959 2996 19013
intro 19014
dne 19015
subst 1425 17 14955 19016 11975
= 15539 10969
imp 1312 10309
imp 19019 89
imp 19020 89
imp 265 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
= 8550 3510
imp 19030 89
all 19031
imp 19032 89
+ 3515 285
= 17 19034
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
imp 19033 19039
imp 19040 89
imp 19041 89
imp 5419 19042
imp 19043 89
imp 19044 89
imp 265 19045
imp 19046 89
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
imp 5430 1656
imp 19053 19054
imp 4772 17743
imp 19056 89
imp 19057 89
imp 265 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 4800 119
imp 19066 19067
all 19068
spec 19069 5 2996
spec 19055 1 19070
= 127 286
imp 19072 89
imp 19029 19073
mp 19029 2996 2996
intro 19075
intro 19076
mp 19074 2996 19077
intro 19078
dne 19079
mp 19029 19071 19080
mp 1340 2996 2996
intro 19082
intro 19083
mp 18959 2996 19084
intro 19085
dne 19086
mp 1340 19081 19087
refl 286
law 19089
subst 19018 5 1 19088 19090
subst 19010 14955 17 19017 19091
mp 19072 2996 2996
intro 19093
intro 19094
mp 19074 2996 19095
intro 19096
dne 19097
subst 3311 286 17 19092 19098
mp 3058 2996 19099
intro 19100
gen 19101
mp 18962 19009 19102
intro 19103
dne 19104
mp 37 2996 19105
intro 19106
gen 19107
mp 18911 18956 19108
intro 19109
dne 19110
intro 19111
intro 19112
gen 19113
gen 19114
intro 19115
gen 19116
mp 18863 18905 19117
gen 19118
mp 1098 18833 19119
intro 19120
imp 18911 89
= 127 14955
imp 19123 89
imp 1340 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
s 11806
= 7 19130
imp 19131 89
all 19132
imp 19133 89
* 1 19130
+ 19135 5
= 127 19136
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 19134 19141
imp 19142 89
imp 19143 89
all 19144
= 285 277
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
imp 275 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
all 19155
spec 449 5 2996
spec 19156 1 19157
spec 447 127 19158
= 142 10969
imp 19160 89
imp 5430 19161
imp 19162 89
imp 19163 89
all 19164
imp 19165 89
spec 19164 1 2996
= 142 258
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
imp 256 19172
imp 19173 89
= 621 277
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
imp 275 19179
imp 19180 89
= 621 1124
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
imp 1123 19186
imp 19187 89
imp 19181 19188
imp 1197 19189
all 19190
all 19191
= 184 1202
imp 19193 89
all 19194
imp 19195 89
+ 1207 17
= 142 19197
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 19196 19202
imp 19203 89
imp 19204 89
imp 19192 19205
imp 19206 89
imp 19207 89
imp 19174 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
spec 1338 17 2996
= 250 3108
imp 19215 89
all 19216
imp 19217 89
* 1 3108
+ 19219 51
= 127 19220
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
imp 19218 19225
imp 19226 89
* 289 142
s 19228
= 1013 19229
imp 19230 89
all 19231
imp 19232 89
* 1 19229
+ 19234 1011
= 285 19235
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
imp 19233 19240
imp 19241 89
imp 851 19242
imp 1010 19243
all 19244
all 19245
imp 19246 19144
imp 19247 89
imp 19248 89
imp 19227 19249
imp 19250 89
spec 19211 5 2996
mp 19227 2996 2996
= 769 3508
imp 19254 89
all 19255
imp 19256 89
= 7 493
imp 19258 89
all 19259
imp 19260 89
* 1 493
+ 19262 5
= 621 19263
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 19261 19268
imp 19269 89
* 1965 285
s 19271
= 1119 19272
imp 19273 89
all 19274
imp 19275 89
* 1 19272
+ 19277 1117
= 621 19278
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 19276 19283
imp 19284 89
imp 19270 19285
imp 19257 19286
* 289 621
s 19288
= 1269 19289
imp 19290 89
all 19291
imp 19292 89
* 1 19289
+ 19294 1267
= 628 19295
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
imp 19293 19300
imp 19301 89
imp 637 19302
imp 10817 19303
all 19304
spec 19305 5 2996
spec 19287 1 19306
= 2619 1313
imp 19308 89
all 19309
imp 19310 89
= 3616 5
imp 19312 89
all 19313
imp 19314 89
imp 19315 3036
imp 14575 19316
spec 3141 621 3142
spec 19317 893 19318
mp 1010 19319 2996
spec 117 621 2996
mp 19311 19320 19321
mp 10934 19307 19322
mp 851 19323 2996
intro 19324
intro 19325
gen 19326
gen 19327
mp 19246 2996 19328
mp 19143 19329 2996
intro 19330
mp 19248 19253 19331
intro 19332
mp 19251 19252 19333
intro 19334
mp 19213 19214 19335
intro 19336
mp 1340 2996 19337
* 10941 17
s 19339
= 938 19340
imp 19341 89
all 19342
imp 19343 89
* 1 19340
+ 19345 936
= 127 19346
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19344 19351
imp 19352 89
= 323 19340
imp 19354 89
all 19355
imp 19356 89
+ 19345 142
= 127 19358
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
imp 19357 19363
imp 19364 89
* 10876 127
s 19366
= 8550 19367
imp 19368 89
all 19369
imp 19370 89
* 1 19367
+ 19372 285
= 142 19373
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 19371 19378
imp 19379 89
= 7 19367
imp 19381 89
all 19382
imp 19383 89
+ 19372 5
= 142 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 19384 19390
imp 19391 89
imp 19392 3311
imp 19380 19393
* 10821 142
s 19395
= 184 19396
imp 19397 89
all 19398
imp 19399 89
* 1 19396
+ 19401 17
= 285 19402
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
imp 19400 19407
imp 19408 89
= 7 19396
imp 19410 89
all 19411
imp 19412 89
+ 19401 5
= 285 19414
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 19413 19419
imp 19420 89
imp 19421 119
imp 19409 19422
all 19423
= 184 493
imp 19425 89
all 19426
imp 19427 89
+ 19262 17
= 621 19429
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 19428 19434
imp 19435 89
imp 19270 119
imp 19436 19437
all 19438
all 19439
= 628 571
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 569 19445
imp 19446 89
= 628 721
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 720 19452
imp 19453 89
imp 19454 119
imp 19447 19455
all 19456
all 19457
all 19458
spec 734 17 2996
spec 19459 5 19460
spec 19440 322 19461
spec 19424 127 19462
spec 19394 14955 19463
mp 19365 19464 2996
= 8550 667
imp 19466 89
all 19467
imp 19468 89
= 11748 893
imp 19470 89
all 19471
imp 19472 89
* 893 127
s 19474
= 7 19475
imp 19476 89
all 19477
imp 19478 89
* 1 19475
+ 19480 5
= 142 19481
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19479 19486
imp 19487 89
= 864 19367
imp 19489 89
all 19490
imp 19491 89
+ 19372 862
= 142 19493
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
imp 19492 19498
imp 19499 89
imp 19488 19500
imp 19473 19501
imp 10934 19243
all 19503
spec 19504 142 2996
spec 19502 1 19505
spec 107 322 2996
mp 19469 19506 19507
mp 19143 19508 2996
mp 19353 19465 19509
mp 19123 19338 19510
intro 19511
mp 19126 19167 19512
intro 19513
mp 19166 2996 19514
intro 19515
gen 19516
mp 19145 19159 19517
intro 19518
dne 19519
intro 19520
mp 994 2996 2996
intro 19522
intro 19523
mp 996 2996 19524
intro 19525
dne 19526
mp 994 19521 19527
intro 19528
mp 900 2996 2996
intro 19530
intro 19531
mp 996 2996 19532
intro 19533
dne 19534
mp 900 19529 19535
intro 19536
mp 997 2996 2996
intro 19538
intro 19539
mp 999 2996 19540
intro 19541
dne 19542
mp 997 19537 19543
intro 19544
mp 265 2996 2996
intro 19546
intro 19547
mp 999 2996 19548
intro 19549
dne 19550
mp 265 19545 19551
intro 19552
mp 1000 19553 2996
mp 19129 2996 19554
intro 19555
gen 19556
mp 1002 2996 19557
intro 19558
dne 19559
mp 19122 2996 19560
intro 19561
gen 19562
mp 1005 2996 19563
intro 19564
dne 19565
intro 19566
gen 19567
gen 19568
gen 19569
mp 1068 19121 19570
intro 19571
= 323 3108
imp 19573 89
all 19574
imp 19575 89
+ 19219 142
= 127 19577
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 19576 19582
imp 19583 89
= 7 3108
imp 19585 89
all 19586
imp 19587 89
+ 19219 5
= 127 19589
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
imp 19588 19594
imp 19595 89
imp 19596 5455
imp 19584 19597
= 184 3119
imp 19599 89
all 19600
imp 19601 89
* 1 3119
+ 19603 17
= 142 19604
imp 19605 89
all 19606
imp 19607 89
imp 19608 89
imp 19602 19609
imp 19610 89
= 7 3119
imp 19612 89
all 19613
imp 19614 89
+ 19603 5
= 142 19616
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
imp 19615 19621
imp 19622 89
imp 19623 119
imp 19611 19624
all 19625
= 621 571
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 569 19631
imp 19632 89
= 621 721
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
imp 720 19638
imp 19639 89
imp 19640 119
imp 19633 19641
all 19642
all 19643
all 19644
spec 734 5 2996
spec 19645 1 19646
spec 732 0 19647
spec 19626 17 19648
spec 19598 51 19649
mp 966 19650 2996
mp 265 19651 2996
intro 19652
mp 966 2996 2996
intro 19654
intro 19655
mp 968 2996 19656
intro 19657
dne 19658
mp 966 19653 19659
intro 19660
mp 954 2996 2996
intro 19662
intro 19663
mp 968 2996 19664
intro 19665
dne 19666
mp 954 19661 19667
intro 19668
mp 969 2996 2996
intro 19670
intro 19671
mp 971 2996 19672
intro 19673
dne 19674
mp 969 19669 19675
intro 19676
mp 971 2996 19548
intro 19678
dne 19679
mp 265 19677 19680
intro 19681
mp 972 19682 2996
mp 12492 2996 19683
intro 19684
gen 19685
mp 974 2996 19686
intro 19687
dne 19688
mp 1984 2996 19689
intro 19690
gen 19691
mp 977 2996 19692
intro 19693
dne 19694
intro 19695
gen 19696
gen 19697
mp 982 19572 19698
intro 19699
s 13445
+ 19701 1
= 19702 10943
imp 19703 89
all 19704
imp 19705 89
+ 10948 13445
= 17 19707
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
imp 19706 19712
imp 19713 89
imp 19714 89
imp 18745 19715
imp 19716 89
imp 19717 89
imp 265 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
s 13543
+ 19727 1
= 19728 10878
imp 19729 89
all 19730
imp 19731 89
+ 10883 13543
= 17 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19732 19738
imp 19739 89
imp 19740 89
imp 18914 19741
imp 19742 89
imp 19743 89
imp 265 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
= 7 490
imp 19753 89
all 19754
imp 19755 89
* 1 490
+ 19757 5
= 621 19758
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 19756 19763
imp 19764 89
imp 19765 284
imp 10872 19766
all 19767
all 19768
imp 19769 89
imp 19740 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
all 19776
imp 637 284
imp 10817 19778
all 19779
all 19780
imp 19781 89
imp 10836 19782
imp 19783 89
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
= 827 796
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
imp 793 19795
imp 19796 89
imp 19797 284
imp 787 19798
all 19799
all 19800
imp 19801 89
imp 783 19802
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
all 19810
all 19811
spec 819 5 2996
spec 19812 1 19813
spec 817 412 19814
spec 19790 1765 19815
* 621 794
s 19817
+ 19818 1
= 19819 10823
imp 19820 89
all 19821
imp 19822 89
+ 10828 19817
= 17 19824
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 19823 19829
imp 19830 89
imp 19831 89
imp 18989 19832
imp 19833 89
imp 19834 89
imp 265 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
all 19841
imp 19842 89
imp 17218 2301
all 19844
all 19845
* 628 827
s 19847
+ 19848 1
= 19849 17224
imp 19850 89
all 19851
imp 19852 89
+ 17229 19847
= 17 19854
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
imp 19853 19859
imp 19860 89
imp 19861 89
imp 19846 19862
imp 19863 89
imp 19864 89
imp 265 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
= 127 258
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 256 19878
imp 19879 89
= 285 1274
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
imp 1273 19885
imp 19886 89
imp 19152 19887
imp 10817 19888
all 19889
all 19890
= 127 19824
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
imp 19823 19896
imp 19897 89
imp 19898 89
imp 19891 19899
imp 19900 89
imp 19901 89
imp 19880 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
spec 19871 5 2996
spec 19905 1 2996
= 250 3119
imp 19910 89
all 19911
imp 19912 89
+ 19603 51
= 142 19914
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 19913 19919
imp 19920 89
= 328 893
imp 19922 89
all 19923
imp 19924 89
= 328 1313
imp 19926 89
all 19927
imp 19928 89
= 7 3208
imp 19930 89
all 19931
imp 19932 89
* 1 3208
+ 19934 5
= 285 19935
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
imp 19933 19940
imp 19941 89
imp 19942 19596
imp 19929 19943
spec 19768 0 2996
spec 19944 51 19945
spec 356 285 2996
mp 19925 19946 19947
mp 19921 19948 2996
mp 265 2996 19949
= 5 628
imp 19951 89
* 289 285
s 19953
= 1119 19954
imp 19955 89
all 19956
imp 19957 89
* 1 19954
+ 19959 1117
= 621 19960
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
imp 19958 19965
imp 19966 89
= 12539 3508
imp 19968 89
all 19969
imp 19970 89
= 1966 4773
imp 19972 89
all 19973
imp 19974 89
* 1965 621
s 19976
= 7 19977
imp 19978 89
all 19979
imp 19980 89
* 1 19977
+ 19982 5
= 628 19983
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 19981 19988
imp 19989 89
* 1965 142
s 19991
= 7 19992
imp 19993 89
all 19994
imp 19995 89
* 1 19992
+ 19997 5
= 285 19998
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
imp 19996 20003
imp 20004 89
imp 19990 20005
imp 19975 20006
imp 803 19765
imp 17218 20008
all 20009
spec 20010 6 2996
spec 20007 15912 20011
= 1966 6
imp 20013 89
all 20014
imp 20015 89
imp 3036 20016
spec 190 6 2996
spec 20017 628 20018
mp 1197 20019 2996
mp 19971 20012 20020
* 412 621
s 20022
= 7 20023
imp 20024 89
all 20025
imp 20026 89
* 1 20023
+ 20028 5
= 628 20029
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 20027 20034
imp 20035 89
= 1269 19977
imp 20037 89
all 20038
imp 20039 89
+ 19982 1267
= 628 20041
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
imp 20040 20046
imp 20047 89
imp 20036 20048
imp 14599 20049
* 289 628
s 20051
= 2288 20052
imp 20053 89
all 20054
imp 20055 89
* 1 20052
+ 20057 2286
= 794 20058
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 20056 20063
imp 20064 89
imp 803 20065
imp 3504 20066
all 20067
spec 20068 5 2996
spec 20050 1 20069
mp 1197 20070 2996
all 20010
imp 17262 837
all 20073
all 20074
= 769 4773
imp 20076 89
all 20077
imp 20078 89
imp 728 20036
imp 20079 20080
imp 20075 20081
s 2626
= 184 20083
imp 20084 89
all 20085
imp 20086 89
* 183 827
s 20088
= 7 20089
imp 20090 89
all 20091
imp 20092 89
* 1 20089
+ 20094 5
= 1266 20095
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 20093 20100
imp 20101 89
imp 20102 803
imp 20087 20103
all 20104
all 20105
imp 19765 803
imp 17218 20107
imp 20106 20108
all 20109
* 183 1266
s 20111
= 7 20112
imp 20113 89
all 20114
imp 20115 89
* 1 20112
+ 20117 5
= 2285 20118
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
imp 20116 20123
imp 20124 89
imp 20125 836
imp 620 20126
all 20127
all 20128
imp 637 836
imp 844 20130
imp 20129 20131
all 20132
all 20133
* 183 2285
s 20135
= 7 20136
imp 20137 89
all 20138
imp 20139 89
* 1 20136
+ 20141 5
= 2626 20142
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 20140 20147
imp 20148 89
= 1266 630
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
imp 627 20154
imp 20155 89
imp 20149 20156
imp 620 20157
all 20158
all 20159
= 794 747
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 745 20165
imp 20166 89
imp 20167 20102
imp 844 20168
imp 20160 20169
all 20170
all 20171
all 20172
* 183 2626
s 20174
= 7 20175
imp 20176 89
all 20177
imp 20178 89
* 1 20175
+ 20180 5
= 3624 20181
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
imp 20179 20186
imp 20187 89
imp 20188 637
imp 620 20189
all 20190
all 20191
imp 851 20125
imp 844 20193
imp 20192 20194
all 20195
all 20196
all 20197
all 20198
= 3796 829
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
imp 826 20204
imp 20205 89
imp 20206 637
imp 620 20207
all 20208
all 20209
= 2626 630
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
imp 627 20215
imp 20216 89
imp 851 20217
imp 844 20218
imp 20210 20219
all 20220
all 20221
all 20222
all 20223
all 20224
spec 860 285 2996
spec 20225 142 20226
spec 20199 127 20227
spec 20173 17 20228
spec 20134 1313 20229
spec 20110 5 20230
spec 20082 1 20231
mp 20072 20232 2996
mp 10872 20233 2996
mp 284 20234 2996
mp 19765 20071 20235
mp 19967 20021 20236
intro 20237
= 25 794
imp 20239 89
all 20240
imp 20241 89
imp 1657 3036
imp 136 20243
spec 225 5 2996
spec 20244 628 20245
spec 5817 628 5818
mp 10872 20247 2996
mp 20242 20246 20248
mp 19952 20249 2996
mp 1197 20238 20250
mp 1131 2996 20251
intro 20252
* 17 1266
s 20254
+ 20255 1
* 12605 142
s 20257
= 20256 20258
imp 20259 89
all 20260
imp 20261 89
* 1 20258
+ 20263 20254
= 285 20264
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
imp 20262 20269
imp 20270 89
subst 1445 5 628 2996 3279
* 17266 142
s 20273
= 1269 20274
imp 20275 89
all 20276
imp 20277 89
* 1 20274
+ 20279 1267
= 285 20280
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 20278 20285
imp 20286 89
* 3508 127
s 20288
= 7 20289
imp 20290 89
all 20291
imp 20292 89
* 1 20289
+ 20294 5
= 142 20295
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 20293 20300
imp 20301 89
= 14868 20289
imp 20303 89
all 20304
imp 20305 89
+ 20294 628
= 142 20307
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
imp 20306 20312
imp 20313 89
+ 3508 1
* 4773 142
s 20316
= 20315 20317
imp 20318 89
all 20319
imp 20320 89
* 1 20317
+ 20322 794
= 285 20323
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 20321 20328
imp 20329 89
= 7 20317
imp 20331 89
all 20332
imp 20333 89
+ 20322 5
= 285 20335
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
imp 20334 20340
imp 20341 89
imp 20342 14899
imp 20330 20343
* 6817 285
s 20345
= 184 20346
imp 20347 89
all 20348
imp 20349 89
* 1 20346
+ 20351 17
= 621 20352
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
imp 20350 20357
imp 20358 89
= 7 20346
imp 20360 89
all 20361
imp 20362 89
+ 20351 5
= 621 20364
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
imp 20363 20369
imp 20370 89
imp 20371 119
imp 20359 20372
all 20373
= 184 20023
imp 20375 89
all 20376
imp 20377 89
+ 20028 17
= 628 20379
imp 20380 89
all 20381
imp 20382 89
imp 20383 89
imp 20378 20384
imp 20385 89
imp 20036 119
imp 20386 20387
all 20388
all 20389
= 794 571
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 569 20395
imp 20396 89
= 794 721
imp 20398 89
all 20399
imp 20400 89
imp 20401 89
imp 720 20402
imp 20403 89
imp 20404 119
imp 20397 20405
all 20406
all 20407
all 20408
spec 734 127 2996
spec 20409 17 20410
spec 20390 628 20411
spec 20374 621 20412
spec 20344 1 20413
* 3508 285
s 20415
= 14868 20416
imp 20417 89
all 20418
imp 20419 89
* 1 20416
+ 20421 628
= 621 20422
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
imp 20420 20427
imp 20428 89
= 20315 3508
imp 20430 89
all 20431
imp 20432 89
+ 4773 1
= 20434 4773
imp 20435 89
all 20436
imp 20437 89
* 4773 621
s 20439
= 7 20440
imp 20441 89
all 20442
imp 20443 89
* 1 20440
+ 20445 5
= 628 20446
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
imp 20444 20451
imp 20452 89
imp 20453 20342
imp 20438 20454
spec 20010 628 2996
spec 20455 621 20456
spec 107 1313 2996
mp 20433 20457 20458
mp 20429 20459 2996
mp 20314 20414 20460
= 184 534
imp 20462 89
all 20463
imp 20464 89
* 1 534
+ 20466 17
= 285 20467
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
imp 20465 20472
imp 20473 89
subst 20474 5 628 2996 2996
mp 20302 20461 20475
subst 20287 621 1 20476 2996
subst 20271 628 5 20272 20477
mp 1131 2996 20478
intro 20479
mp 19952 20253 20480
intro 20481
dne 20482
intro 20483
intro 20484
gen 20485
gen 20486
mp 18914 2996 20487
mp 19740 20488 2996
intro 20489
mp 19743 19950 20490
intro 20491
mp 19746 19909 20492
intro 20493
mp 19907 19908 20494
intro 20495
intro 20496
mp 19769 2996 2996
intro 20498
intro 20499
mp 19771 2996 20500
intro 20501
dne 20502
mp 19769 20497 20503
intro 20504
mp 19740 2996 2996
intro 20506
intro 20507
mp 19771 2996 20508
intro 20509
dne 20510
mp 19740 20505 20511
intro 20512
mp 19772 20513 2996
mp 19873 2996 20514
intro 20515
gen 20516
mp 19774 2996 20517
intro 20518
dne 20519
mp 19843 2996 20520
intro 20521
gen 20522
mp 19777 19816 20523
intro 20524
dne 20525
intro 20526
mp 783 2996 2996
intro 20528
intro 20529
mp 882 2996 20530
intro 20531
dne 20532
mp 783 20527 20533
intro 20534
mp 880 2996 2996
intro 20536
intro 20537
mp 882 2996 20538
intro 20539
dne 20540
mp 880 20535 20541
intro 20542
mp 883 2996 2996
intro 20544
intro 20545
mp 885 2996 20546
intro 20547
dne 20548
mp 883 20543 20549
intro 20550
mp 885 2996 19548
intro 20552
dne 20553
mp 265 20551 20554
intro 20555
mp 886 20556 2996
mp 19752 2996 20557
intro 20558
gen 20559
mp 888 2996 20560
intro 20561
dne 20562
mp 19726 2996 20563
intro 20564
gen 20565
mp 891 2996 20566
intro 20567
dne 20568
intro 20569
gen 20570
gen 20571
gen 20572
mp 935 19700 20573
intro 20574
* 412 628
s 20576
= 7 20577
imp 20578 89
all 20579
imp 20580 89
* 1 20577
+ 20582 5
= 794 20583
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
imp 20581 20588
imp 20589 89
imp 20590 89
all 20591
imp 836 89
all 20593
imp 20594 89
= 1266 277
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 275 20600
imp 20601 89
imp 20602 89
all 20603
imp 20604 89
all 20605
spec 449 621 2996
spec 20606 285 20607
spec 20595 5 20608
= 184 20577
imp 20610 89
all 20611
imp 20612 89
+ 20582 17
= 794 20614
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
imp 20613 20619
imp 20620 89
* 322 794
s 20622
= 7 20623
imp 20624 89
all 20625
imp 20626 89
* 1 20623
+ 20628 5
= 827 20629
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
imp 20627 20634
imp 20635 89
* 322 621
s 20637
= 184 20638
imp 20639 89
all 20640
imp 20641 89
* 1 20638
+ 20643 17
= 628 20644
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 20642 20649
imp 20650 89
= 7 20638
imp 20652 89
all 20653
imp 20654 89
+ 20643 5
= 628 20656
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
imp 20655 20661
imp 20662 89
imp 20663 119
imp 20651 20664
* 667 628
s 20666
= 184 20667
imp 20668 89
all 20669
imp 20670 89
* 1 20667
+ 20672 17
= 794 20673
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 20671 20678
imp 20679 89
= 7 20667
imp 20681 89
all 20682
imp 20683 89
+ 20672 5
= 794 20685
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
imp 20684 20690
imp 20691 89
imp 20692 119
imp 20680 20693
all 20694
* 412 794
s 20696
= 184 20697
imp 20698 89
all 20699
imp 20700 89
* 1 20697
+ 20702 17
= 827 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20701 20708
imp 20709 89
= 7 20697
imp 20711 89
all 20712
imp 20713 89
+ 20702 5
= 827 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
imp 20722 119
imp 20710 20723
all 20724
all 20725
= 1266 571
imp 20727 89
all 20728
imp 20729 89
imp 20730 89
imp 569 20731
imp 20732 89
= 1266 721
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
imp 720 20738
imp 20739 89
imp 20740 119
imp 20733 20741
all 20742
all 20743
all 20744
spec 734 285 2996
spec 20745 142 20746
spec 20726 17 20747
spec 20695 1 20748
spec 20665 5 20749
= 323 285
imp 20751 89
all 20752
imp 20753 89
imp 20636 20663
imp 20754 20755
imp 787 20103
all 20757
spec 20758 17 2996
spec 20756 1 20759
mp 12328 20760 2996
mp 20590 20761 2996
mp 19270 20750 20762
mp 19436 20763 2996
subst 20636 1 5 20764 2996
mp 20621 2996 20765
intro 20766
gen 20767
mp 20592 20609 20768
intro 20769
dne 20770
intro 20771
intro 20772
intro 20773
gen 20774
gen 20775
gen 20776
gen 20777
gen 20778
gen 20779
gen 20780
mp 861 20575 20781
intro 20782
imp 477 397
imp 361 20784
all 20785
+ 285 17
+ 20787 1
= 20788 5
imp 20789 89
all 20790
imp 20791 89
imp 20792 89
imp 20786 20793
imp 20794 89
imp 20795 89
imp 361 20796
imp 20797 89
imp 20798 89
all 20799
+ 621 127
+ 20801 1
= 20802 5
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 400 20807
imp 20808 89
imp 20809 89
imp 361 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
spec 410 128 2996
spec 20815 5 20816
imp 836 284
imp 1010 20818
all 20819
all 20820
imp 20821 89
imp 1080 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 803 754
imp 787 20831
all 20832
all 20833
imp 20834 89
all 20835
imp 9635 397
imp 361 20837
all 20838
imp 836 754
imp 1010 20840
all 20841
all 20842
imp 20843 89
all 20844
imp 20845 89
imp 14773 20846
imp 20839 20847
imp 361 20848
imp 20102 754
imp 620 20850
all 20851
all 20852
imp 20853 89
all 20854
imp 20855 89
imp 9712 20856
imp 400 20857
imp 361 20858
all 20859
= 2285 630
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 627 20865
imp 20866 89
imp 20867 754
imp 620 20868
all 20869
all 20870
imp 20871 89
all 20872
imp 20873 89
imp 19315 20874
imp 400 20875
imp 361 20876
all 20877
all 20878
spec 767 142 2996
spec 20879 127 20880
spec 20860 17 20881
spec 20849 1 20882
mp 361 20883 2996
mp 20786 20884 2996
= 2164 20787
imp 20886 89
all 20887
imp 20888 89
= 2277 20801
imp 20890 89
all 20891
imp 20892 89
imp 20806 14773
imp 20893 20894
imp 123 9712
imp 8938 20896
all 20897
spec 140 142 2996
spec 20898 16281 20899
spec 20895 1 20900
= 16281 16281
spec 20887 5 2996
refl 16281
law 20904
mp 20902 20903 20905
intro 20906
mp 20889 20901 20907
mp 20792 20908 2996
mp 8781 20885 20909
= 8550 1202
imp 20911 89
all 20912
imp 20913 89
+ 1207 285
= 17 20915
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
imp 20914 20920
imp 20921 89
imp 20102 284
imp 1197 20923
all 20924
all 20925
imp 20926 89
imp 20922 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
* 667 127
s 20936
= 323 20937
imp 20938 89
all 20939
imp 20940 89
* 1 20937
+ 20942 142
= 5 20943
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
imp 20941 20948
imp 20949 89
= 142 19758
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 19756 20955
imp 20956 89
= 127 19758
imp 20958 89
all 20959
imp 20960 89
imp 20961 89
imp 19756 20962
imp 20963 89
imp 20957 20964
imp 1010 20965
all 20966
all 20967
imp 20968 89
imp 20950 20969
imp 20970 89
imp 20971 89
all 20972
imp 9635 525
imp 361 20974
all 20975
imp 14777 606
imp 361 20977
all 20978
* 893 142
s 20980
= 184 20981
imp 20982 89
all 20983
imp 20984 89
* 1 20981
+ 20986 17
= 5 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 20985 20992
imp 20993 89
= 285 630
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
imp 627 20999
imp 21000 89
imp 21001 644
imp 1197 21002
all 21003
all 21004
imp 21005 89
imp 20994 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
imp 393 21011
imp 20979 21012
imp 602 21013
imp 393 481
imp 361 21015
all 21016
= 5 19429
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
imp 19428 21022
imp 21023 89
= 621 796
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
imp 793 21029
imp 21030 89
= 127 796
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 793 21036
imp 21037 89
imp 21031 21038
imp 620 21039
all 21040
all 21041
imp 21042 89
imp 21024 21043
imp 21044 89
imp 21045 89
all 21046
imp 21047 89
imp 477 21048
imp 21017 21049
imp 473 21050
all 21051
spec 660 1 2996
spec 659 5 21053
spec 21052 127 21054
spec 21014 17 21055
mp 332 21056 2996
mp 20976 21057 2996
= 20802 17
imp 21059 89
all 21060
imp 21061 89
= 128 20801
imp 21063 89
all 21064
imp 21065 89
+ 628 142
= 143 21067
imp 21068 89
all 21069
imp 21070 89
+ 21067 1
= 21072 5
imp 21073 89
all 21074
imp 21075 89
imp 21076 739
imp 21071 21077
spec 13131 20787 13132
spec 21078 5 21079
+ 17 285
= 21081 20787
spec 21064 285 2996
spec 15939 285 15940
mp 21082 21083 21084
intro 21085
mp 21066 21080 21086
mp 21062 21087 2996
mp 132 21058 21088
= 11748 1315
imp 21090 89
all 21091
imp 21092 89
+ 1320 621
= 17 21094
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
imp 21093 21099
imp 21100 89
imp 20125 284
imp 1309 21102
all 21103
all 21104
imp 21105 89
imp 21101 21106
imp 21107 89
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
spec 21112 1 2996
imp 836 20964
imp 1010 21116
all 21117
all 21118
imp 21119 89
imp 20950 21120
imp 21121 89
spec 20930 17 2996
mp 20950 2996 2996
= 285 20029
imp 21125 89
all 21126
imp 21127 89
imp 21128 89
imp 20027 21129
imp 21130 89
= 142 20029
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 20027 21136
imp 21137 89
imp 21131 21138
imp 14575 21139
= 285 796
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
imp 793 21145
imp 21146 89
imp 21031 21147
imp 1309 21148
all 21149
spec 21150 5 2996
spec 21140 1 21151
mp 1010 21152 2996
* 412 827
s 21154
= 7 21155
imp 21156 89
all 21157
imp 21158 89
* 1 21155
+ 21160 5
= 1266 21161
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
imp 21159 21166
imp 21167 89
imp 21168 21131
imp 14575 21169
imp 20125 21031
imp 1309 21171
all 21172
spec 21173 5 2996
spec 21170 1 21174
mp 1010 21175 2996
mp 836 21176 2996
mp 20957 21153 21177
intro 21178
intro 21179
gen 21180
gen 21181
mp 21119 21124 21182
intro 21183
mp 21122 21123 21184
intro 21185
mp 20932 21115 21186
intro 21187
intro 21188
mp 20968 2996 2996
intro 21190
intro 21191
mp 20970 2996 21192
intro 21193
dne 21194
mp 20968 21189 21195
intro 21196
intro 21124
intro 21198
mp 20970 2996 21199
intro 21200
dne 21201
mp 20950 21197 21202
intro 21203
mp 20971 21204 2996
mp 21114 2996 21205
intro 21206
gen 21207
mp 20973 21089 21208
intro 21209
dne 21210
mp 20935 2996 21211
intro 21212
gen 21213
mp 20836 20910 21214
intro 21215
dne 21216
intro 21217
mp 20792 2996 2996
intro 21219
intro 21220
mp 20794 2996 21221
intro 21222
dne 21223
mp 20792 21218 21224
intro 21225
mp 20786 2996 2996
intro 21227
intro 21228
mp 20794 2996 21229
intro 21230
dne 21231
mp 20786 21226 21232
intro 21233
mp 20795 2996 2996
intro 21235
intro 21236
mp 20797 2996 21237
intro 21238
dne 21239
mp 20795 21234 21240
intro 21241
mp 361 2996 2996
intro 21243
intro 21244
mp 20797 2996 21245
intro 21246
dne 21247
mp 361 21242 21248
intro 21249
mp 20798 21250 2996
mp 20830 2996 21251
intro 21252
gen 21253
mp 20800 20817 21254
intro 21255
dne 21256
gen 21257
gen 21258
gen 21259
gen 21260
mp 820 20783 21261
intro 21262
imp 803 20964
imp 1699 21264
all 21265
all 21266
imp 21267 89
all 21268
imp 21269 89
imp 393 21270
all 21271
spec 21271 5 2996
mp 3227 21273 3298
intro 21274
= 184 322
imp 21276 89
all 21277
imp 21278 89
imp 21279 21264
all 21280
all 21281
imp 21282 89
all 21283
imp 21284 89
imp 532 21285
imp 21271 21286
all 21287
imp 269 755
all 21289
all 21290
imp 21291 89
all 21292
imp 21293 89
imp 3268 21294
ind 21271
= 0 277
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 275 21301
imp 21302 89
imp 19765 21303
imp 269 21304
all 21305
all 21306
spec 21292 0 2996
= 769 0
imp 21309 89
all 21310
imp 21311 89
imp 112 3036
imp 21312 21313
spec 3141 0 3142
spec 21314 5 21315
mp 269 21316 2996
mp 3268 21317 3275
mp 12385 12386 21318
intro 21319
dne 21320
intro 21321
intro 21322
gen 21323
gen 21324
mp 21307 21308 21325
intro 21326
intro 21327
mp 21295 21296 21328
mp 393 2996 2996
= 184 667
imp 21331 89
all 21332
imp 21333 89
imp 836 644
imp 21334 21335
all 21336
all 21337
imp 21338 89
all 21339
imp 21340 89
imp 20036 89
all 21342
imp 803 89
all 21344
imp 21345 89
= 827 277
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 275 21351
imp 21352 89
imp 21353 89
all 21354
imp 21355 89
all 21356
spec 449 285 2996
spec 21357 142 21358
spec 21346 5 21359
imp 20102 21038
imp 897 21361
all 21362
all 21363
imp 21364 89
all 21365
imp 21366 89
* 322 285
s 21368
= 184 21369
imp 21370 89
all 21371
imp 21372 89
* 1 21369
+ 21374 17
= 5 21375
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
imp 21373 21380
imp 21381 89
imp 21147 21038
imp 787 21383
all 21384
all 21385
imp 21386 89
imp 21382 21387
imp 21388 89
imp 21389 89
all 21390
imp 9635 1750
imp 361 21392
all 21393
* 667 621
s 21395
= 184 21396
imp 21397 89
all 21398
imp 21399 89
* 1 21396
+ 21401 17
= 5 21402
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
imp 21400 21407
imp 21408 89
= 621 829
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
imp 826 21414
imp 21415 89
= 127 829
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
imp 826 21421
imp 21422 89
imp 21416 21423
imp 1010 21424
all 21425
all 21426
imp 21427 89
imp 21409 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
imp 9635 21433
imp 21394 21434
imp 13951 21435
imp 393 2889
imp 361 21437
all 21438
= 5 20614
imp 21440 89
all 21441
imp 21442 89
imp 21443 89
imp 20613 21444
imp 21445 89
= 628 20095
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 20093 21451
imp 21452 89
= 127 20095
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
imp 20093 21458
imp 21459 89
imp 21453 21460
imp 620 21461
all 21462
all 21463
imp 21464 89
imp 21446 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 14777 21470
imp 21439 21471
imp 13980 21472
all 21473
= 794 630
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 627 21479
imp 21480 89
imp 21481 644
imp 620 21482
all 21483
all 21484
imp 21485 89
imp 616 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 393 21491
imp 609 21492
imp 602 21493
all 21494
all 21495
spec 660 5 2996
spec 21496 127 21497
spec 21474 17 21498
spec 21436 1 21499
mp 473 21500 2996
= 8 628
imp 21502 89
all 21503
imp 21504 89
imp 21505 1750
imp 361 21506
spec 21507 1 2996
mp 361 21508 2996
= 143 621
imp 21510 89
all 21511
imp 21512 89
imp 8781 123
imp 13881 21514
spec 140 1 2996
spec 139 127 21516
spec 21515 285 21517
mp 477 21518 2996
mp 21513 21519 2996
mp 14777 21509 21520
intro 21521
intro 21522
gen 21523
mp 484 21501 21524
= 2619 142
imp 21526 89
all 21527
imp 21528 89
imp 19315 123
imp 20242 21530
spec 139 621 21516
spec 21531 127 21532
* 322 628
s 21534
= 7 21535
imp 21536 89
all 21537
imp 21538 89
* 1 21535
+ 21540 5
= 794 21541
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
imp 21539 21546
imp 21547 89
= 8 794
imp 21549 89
all 21550
imp 21551 89
imp 21548 21552
= 8 827
imp 21554 89
all 21555
imp 21556 89
imp 836 21557
all 21558
= 8 1266
imp 21560 89
all 21561
imp 21562 89
imp 20602 21563
all 21564
all 21565
spec 665 621 2996
spec 21566 285 21567
spec 21559 17 21568
spec 21553 1 21569
mp 20036 21570 2996
mp 21505 21533 21571
mp 21529 21572 2996
mp 477 21525 21573
imp 20125 21423
imp 10934 21575
all 21576
all 21577
imp 21578 89
all 21579
imp 21580 89
spec 21579 1 2996
= 5 285
imp 21583 89
= 769 628
imp 21585 89
all 21586
imp 21587 89
= 621 20715
imp 21589 89
all 21590
imp 21591 89
imp 21592 89
imp 20714 21593
imp 21594 89
= 142 20715
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 20714 21600
imp 21601 89
imp 21595 21602
imp 21588 21603
= 285 20095
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
imp 20093 21609
imp 21610 89
imp 21453 21611
imp 1197 21612
all 21613
spec 21614 5 2996
spec 21604 1 21615
mp 787 21616 2996
* 412 1266
s 21618
= 7 21619
imp 21620 89
all 21621
imp 21622 89
* 1 21619
+ 21624 5
= 2285 21625
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
imp 21623 21630
imp 21631 89
imp 21632 21595
imp 21588 21633
imp 20149 21453
imp 1197 21635
all 21636
spec 21637 5 2996
spec 21634 1 21638
mp 787 21639 2996
mp 20102 21640 2996
mp 21147 21617 21641
intro 21642
spec 20244 285 20245
spec 5817 285 5818
mp 897 21645 2996
mp 13886 21644 21646
mp 21584 21647 2996
mp 787 21643 21648
mp 21038 2996 21649
intro 21650
* 6 794
s 21652
= 184 21653
imp 21654 89
all 21655
imp 21656 89
* 1 21653
+ 21658 17
= 142 21659
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
imp 21657 21664
imp 21665 89
subst 1445 5 285 2996 3279
* 893 827
s 21668
= 7 21669
imp 21670 89
all 21671
imp 21672 89
* 1 21669
+ 21674 5
= 1266 21675
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
imp 21673 21680
imp 21681 89
* 1313 794
s 21683
= 7 21684
imp 21685 89
all 21686
imp 21687 89
* 1 21684
+ 21689 5
= 142 21690
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 21688 21695
imp 21696 89
= 323 21669
imp 21698 89
all 21699
imp 21700 89
+ 21674 142
= 1266 21702
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
imp 21701 21707
imp 21708 89
* 1313 1266
s 21710
= 8550 21711
imp 21712 89
all 21713
imp 21714 89
* 1 21711
+ 21716 285
= 2285 21717
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
imp 21715 21722
imp 21723 89
= 7 21711
imp 21725 89
all 21726
imp 21727 89
+ 21716 5
= 2285 21729
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
imp 21728 21734
imp 21735 89
imp 21736 3311
imp 21724 21737
* 3508 2285
s 21739
= 184 21740
imp 21741 89
all 21742
imp 21743 89
* 1 21740
+ 21745 17
= 2626 21746
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 21744 21751
imp 21752 89
= 7 21740
imp 21754 89
all 21755
imp 21756 89
+ 21745 5
= 2626 21758
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
imp 21757 21763
imp 21764 89
imp 21765 119
imp 21753 21766
all 21767
* 412 2626
s 21769
= 184 21770
imp 21771 89
all 21772
imp 21773 89
* 1 21770
+ 21775 17
= 3624 21776
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 21774 21781
imp 21782 89
= 7 21770
imp 21784 89
all 21785
imp 21786 89
+ 21775 5
= 3624 21788
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
imp 21787 21793
imp 21794 89
imp 21795 119
imp 21783 21796
all 21797
all 21798
= 3796 571
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 569 21804
imp 21805 89
= 3796 721
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 720 21811
imp 21812 89
imp 21813 119
imp 21806 21814
all 21815
all 21816
all 21817
spec 734 827 2996
spec 21818 794 21819
spec 21799 285 21820
spec 21768 127 21821
spec 21738 1 21822
mp 21709 21823 2996
mp 21682 21824 2996
subst 21697 127 1 21825 2996
intro 21826
* 6 1266
s 21828
= 184 21829
imp 21830 89
all 21831
imp 21832 89
* 1 21829
+ 21834 17
= 2285 21835
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
imp 21833 21840
imp 21841 89
refl 285
law 21843
subst 2890 285 5 21667 21844
subst 21842 5 285 21845 2996
mp 21682 21827 21846
subst 21666 285 5 21667 21847
mp 21038 2996 21848
intro 21849
mp 21584 21651 21850
intro 21851
dne 21852
intro 21853
intro 21854
gen 21855
gen 21856
mp 21364 21582 21857
intro 21858
intro 21859
mp 21386 2996 2996
intro 21861
intro 21862
mp 21388 2996 21863
intro 21864
dne 21865
mp 21386 21860 21866
intro 21867
mp 21382 2996 2996
intro 21869
intro 21870
mp 21388 2996 21871
intro 21872
dne 21873
mp 21382 21868 21874
intro 21875
mp 21389 21876 2996
mp 21581 2996 21877
intro 21878
gen 21879
mp 21391 21574 21880
intro 21881
dne 21882
mp 21367 2996 21883
intro 21884
gen 21885
mp 21343 21360 21886
intro 21887
dne 21888
mp 21341 2996 21889
intro 21890
gen 21891
mp 21269 21330 21892
intro 21893
dne 21894
intro 21895
imp 201 123
imp 12663 21897
spec 139 208 21516
spec 21898 17 21899
spec 117 1 2996
mp 117 21900 21901
mp 532 21902 2996
mp 393 21896 21903
intro 21904
intro 21905
gen 21906
mp 21288 21329 21907
mp 21272 21275 21908
intro 21909
intro 21910
intro 21911
gen 21912
gen 21913
gen 21914
gen 21915
mp 768 21263 21916
intro 21917
+ 579 5
= 21919 285
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
imp 720 21924
imp 21925 89
+ 579 17
= 21927 285
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
imp 569 21932
imp 21933 89
= 769 21369
imp 21935 89
all 21936
imp 21937 89
* 21369 1
+ 21939 127
= 21940 621
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 21938 21945
imp 21946 89
= 7 21369
imp 21948 89
all 21949
imp 21950 89
+ 21939 5
= 21952 621
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
imp 21951 21957
imp 21958 89
imp 21959 1656
imp 21947 21960
* 21396 1
+ 21962 17
= 21963 628
imp 21964 89
all 21965
imp 21966 89
imp 21967 89
imp 21400 21968
imp 21969 89
= 7 21396
imp 21971 89
all 21972
imp 21973 89
+ 21962 5
= 21975 628
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
imp 21974 21980
imp 21981 89
imp 21982 119
imp 21970 21983
all 21984
= 691 794
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
imp 690 21990
imp 21991 89
= 418 794
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 416 21997
imp 21998 89
imp 21999 119
imp 21992 22000
all 22001
all 22002
spec 710 142 2996
spec 22003 270 22004
spec 21985 5 22005
spec 21961 1 22006
+ 21374 5
= 621 22008
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
imp 21951 22013
imp 22014 89
imp 22015 21959
* 623 1
+ 22017 5
= 22018 628
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
imp 627 22023
imp 22024 89
imp 637 22025
all 22026
= 794 277
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
imp 275 22032
imp 22033 89
= 432 794
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
imp 275 22039
imp 22040 89
imp 22034 22041
all 22042
all 22043
spec 715 142 2996
spec 22044 127 22045
spec 22027 17 22046
spec 22016 5 22047
mp 578 22048 2996
mp 21934 22007 22049
spec 22016 1 22047
mp 728 22051 2996
mp 21926 22050 22052
intro 22053
intro 22054
gen 22055
gen 22056
gen 22057
gen 22058
gen 22059
mp 735 21918 22060
intro 22061
mp 275 2996 2996
intro 22063
intro 22064
mp 283 2996 22065
intro 22066
dne 22067
mp 275 2996 22068
mp 281 2996 2996
intro 22070
intro 22071
mp 283 2996 22072
intro 22073
dne 22074
spec 21929 1 2996
* 537 5
+ 22077 17
= 22078 1
subst 3385 142 277 2996 14902
= 22078 42
= 579 570
spec 66 271 2996
spec 22082 1 22083
refl 432
law 22085
subst 22081 431 276 22084 22086
subst 22079 277 142 22080 22087
mp 433 22076 22088
intro 22089
mp 21931 2996 22090
intro 22091
gen 22092
mp 280 22075 22093
intro 22094
dne 22095
mp 436 22069 22096
intro 22097
intro 22098
gen 22099
gen 22100
gen 22101
gen 22102
mp 716 22062 22103
intro 22104
imp 677 89
all 22106
+ 672 17
= 673 22108
= 3485 15938
imp 22110 3062
spec 14894 17 14895
spec 22111 672 22112
+ 11806 142
= 22114 1
= 621 1
* 667 1
+ 22117 127
+ 11806 127
= 22118 22119
= 769 667
imp 22121 89
all 22122
imp 22123 89
= 323 893
imp 22125 89
all 22126
imp 22127 89
+ 1030 127
= 22129 621
+ 22117 142
= 22131 621
imp 22132 219
imp 22130 22133
imp 22128 22134
= 8550 1313
imp 22136 89
all 22137
imp 22138 89
+ 1201 142
= 22140 628
* 893 1
+ 22142 285
= 22143 628
imp 22144 219
imp 22141 22145
imp 22139 22146
all 22147
= 11748 3508
imp 22149 89
all 22150
imp 22151 89
+ 1314 285
= 22153 794
* 1313 1
+ 22155 17
= 22156 794
imp 22157 219
imp 22154 22158
imp 22152 22159
all 22160
all 22161
= 323 4773
imp 22163 89
all 22164
imp 22165 89
+ 3509 127
= 22167 827
* 3508 1
+ 22169 17
= 22170 827
imp 22171 219
imp 22168 22172
imp 22166 22173
all 22174
all 22175
all 22176
all 14824
spec 685 285 2996
spec 22178 142 22179
spec 22177 17 22180
spec 22162 127 22181
spec 22148 1 22182
spec 22135 5 22183
mp 22124 22184 2996
mp 677 22185 2996
mp 674 22186 2996
mp 123 13049 22187
= 8550 893
imp 22189 89
all 22190
imp 22191 89
= 22114 621
= 22118 621
imp 22194 393
imp 22193 22195
imp 22192 22196
= 11748 1313
imp 22198 89
all 22199
imp 22200 89
+ 1201 285
= 22202 628
+ 22142 142
= 22204 628
imp 22205 219
imp 22203 22206
imp 22201 22207
all 22208
= 14868 3508
imp 22210 89
all 22211
imp 22212 89
+ 1314 621
= 22214 794
imp 22215 22158
imp 22213 22216
all 22217
all 22218
spec 22177 127 22180
spec 22219 17 22220
spec 22209 5 22221
spec 22197 1 22222
mp 671 22223 2996
mp 674 22224 2996
mp 677 22225 2996
mp 219 22188 22226
subst 1445 5 1 22227 3279
subst 1877 1 5 22228 3313
refl 22108
law 22230
subst 22120 5 1 22229 22231
= 1 22129
refl 676
law 22234
subst 22233 676 285 2996 22235
subst 22116 676 22108 22232 22236
subst 22115 285 22108 22237 2996
mp 22109 22113 22238
mp 3058 2996 22239
intro 22240
gen 22241
mp 22107 2996 22242
intro 22243
dne 22244
mp 37 2996 22245
intro 22246
gen 22247
mp 694 2996 22248
intro 22249
dne 22250
intro 22251
mp 702 2996 2996
intro 22253
intro 22254
mp 704 2996 22255
intro 22256
dne 22257
mp 702 22252 22258
intro 22259
mp 416 2996 2996
intro 22261
intro 22262
mp 704 2996 22263
intro 22264
dne 22265
mp 416 22260 22266
intro 22267
mp 705 22268 2996
intro 22269
mp 695 2996 2996
intro 22271
intro 22272
mp 697 2996 22273
intro 22274
dne 22275
mp 695 22270 22276
intro 22277
intro 16921
intro 22279
mp 697 2996 22280
intro 22281
dne 22282
mp 690 22278 22283
intro 22284
mp 698 22285 2996
intro 22286
intro 22287
gen 22288
gen 22289
gen 22290
gen 22291
mp 711 22105 22292
intro 22293
s 22114
+ 22295 1
= 22296 22114
imp 22297 89
all 22298
imp 22299 89
spec 196 673 2996
+ 22129 1
= 22302 22114
imp 22303 89
all 22304
imp 22305 89
= 22296 22129
imp 22307 89
all 22308
imp 22309 89
+ 19474 285
s 22311
+ 22312 1
+ 11819 142
= 22313 22314
imp 22315 89
all 22316
imp 22317 89
+ 22314 1
= 22319 5
imp 22320 89
all 22321
imp 22322 89
= 22313 5
imp 22324 89
all 22325
imp 22326 89
imp 22323 22327
imp 22318 22328
* 1313 142
+ 22330 621
s 22331
+ 22332 1
= 22333 17
imp 22334 89
all 22335
imp 22336 89
= 22333 5
imp 22338 89
all 22339
imp 22340 89
imp 123 22341
imp 22337 22342
all 22343
s 673
spec 140 22345 2996
spec 22344 676 22346
spec 22329 673 22347
+ 11806 667
+ 22349 1
= 22350 22129
imp 22351 89
all 22352
imp 22353 89
= 22296 22349
imp 22355 89
all 22356
imp 22357 89
+ 19474 893
= 22313 22359
imp 22360 89
all 22361
imp 22362 89
+ 22359 1
= 22364 5
imp 22365 89
all 22366
imp 22367 89
imp 22368 22327
imp 22363 22369
+ 672 322
spec 22344 22371 22346
spec 22370 676 22372
+ 11806 322
+ 22374 1
= 22375 22349
imp 22376 89
all 22377
imp 22378 89
= 22296 22374
imp 22380 89
all 22381
imp 22382 89
+ 19474 667
= 22313 22384
imp 22385 89
all 22386
imp 22387 89
+ 22384 1
= 22389 5
imp 22390 89
all 22391
imp 22392 89
imp 22393 22327
imp 22388 22394
+ 672 412
spec 22344 22396 22346
spec 22395 22371 22397
= 22345 22396
= 22295 1
imp 22400 22327
spec 125 22345 2996
spec 22401 22396 22402
= 1 22374
addS 672 127
law 22405
refl 22396
law 22407
subst 22404 22396 22345 22406 22408
mp 22399 22403 22409
mp 22383 22398 22410
= 11807 11806
imp 22412 89
all 22413
imp 22414 89
+ 19474 1
= 22416 19474
imp 22417 89
all 22418
imp 22419 89
+ 19474 5
= 22389 22421
imp 22422 89
all 22423
imp 22424 89
imp 11745 22425
imp 22420 22426
+ 22330 1
= 22428 22330
imp 22429 89
all 22430
imp 22431 89
+ 22330 17
+ 22433 1
+ 22330 5
= 22434 22435
imp 22436 89
all 22437
imp 22438 89
imp 123 22439
imp 22432 22440
all 22441
+ 20415 1
= 22443 127
imp 22444 89
all 22445
imp 22446 89
+ 20415 17
+ 22448 1
= 22449 150
imp 22450 89
all 22451
imp 22452 89
imp 123 22453
imp 22447 22454
all 22455
all 22456
spec 159 672 2996
spec 22457 672 22458
spec 22442 412 22459
spec 22427 322 22460
spec 107 672 2996
mp 22415 22461 22462
mp 671 22463 2996
mp 22379 22411 22464
mp 22358 22373 22465
+ 1030 1
= 22467 22129
imp 22468 89
all 22469
imp 22470 89
= 22350 1030
imp 22472 89
all 22473
imp 22474 89
= 22364 11819
imp 22476 89
all 22477
imp 22478 89
= 11820 5
imp 22480 89
all 22481
imp 22482 89
imp 22483 22368
imp 22479 22484
+ 22330 1313
+ 22486 1
= 22487 17
imp 22488 89
all 22489
imp 22490 89
= 22487 5
imp 22492 89
all 22493
imp 22494 89
imp 123 22495
imp 22491 22496
all 22497
spec 140 22371 2996
spec 22498 675 22499
spec 22485 676 22500
* 667 183
+ 22502 1
= 22503 1030
imp 22504 89
all 22505
imp 22506 89
= 22350 22502
imp 22508 89
all 22509
imp 22510 89
* 893 412
= 22364 22512
imp 22513 89
all 22514
imp 22515 89
+ 22512 1
= 22517 5
imp 22518 89
all 22519
imp 22520 89
imp 22521 22368
imp 22516 22522
* 322 6
spec 22498 22524 22499
spec 22523 675 22525
= 22371 22524
= 22349 1
imp 22528 22368
spec 125 22371 2996
spec 22529 22524 22530
= 1 22502
mulS 322 5
law 22533
refl 22524
law 22535
subst 22532 22524 22371 22534 22536
mp 22527 22531 22537
mp 22511 22526 22538
= 22517 1201
imp 22540 89
all 22541
imp 22542 89
imp 3036 22543
imp 19473 22544
= 14868 1313
imp 22546 89
all 22547
imp 22548 89
* 1313 17
+ 22550 1
= 22551 1314
imp 22552 89
all 22553
imp 22554 89
imp 123 22555
imp 22549 22556
all 22557
= 20315 127
imp 22559 89
all 22560
imp 22561 89
* 3508 17
+ 22563 1
= 22564 163
imp 22565 89
all 22566
imp 22567 89
imp 123 22568
imp 22562 22569
all 22570
all 22571
spec 172 322 2996
spec 22572 322 22573
spec 22558 6 22574
spec 22545 1 22575
mp 19469 22576 19507
mp 201 22577 2996
mp 22507 22539 22578
mp 22475 22501 22579
= 676 676
spec 22469 17 2996
mp 22581 22582 22235
intro 22583
mp 22471 22580 22584
mp 22354 22466 22585
mp 22310 22348 22586
= 676 673
= 22129 1
imp 22589 22323
spec 125 676 2996
spec 22590 673 22591
= 1 22114
refl 673
law 22594
subst 22593 673 285 2996 22595
subst 22589 285 673 22596 2996
mp 22588 22592 22597
mp 22306 22587 22598
mp 22300 22301 22599
intro 22600
mp 201 22601 12870
intro 22602
dne 22603
intro 22604
intro 22605
intro 22606
gen 22607
gen 22608
gen 22609
gen 22610
gen 22611
gen 22612
mp 686 22294 22613
intro 22614
+ 5 276
= 22616 142
spec 13879 276 2996
* 5 537
+ 17 22619
= 22620 1
spec 3154 276 3155
subst 22621 277 142 22080 22622
mp 22617 22618 22623
intro 22624
mp 13881 2996 22625
intro 22626
gen 22627
mp 280 22075 22628
intro 22629
dne 22630
intro 22631
gen 22632
gen 22633
gen 22634
gen 22635
mp 666 22615 22636
intro 22637
s 14848
* 22639 1
* 21369 17
s 22641
= 22640 22642
imp 22643 89
all 22644
imp 22645 89
imp 1608 22646
all 22647
imp 22648 89
all 22649
imp 219 481
imp 361 22651
all 22652
* 6 621
s 22654
* 22655 1
* 20023 17
s 22657
= 22656 22658
imp 22659 89
all 22660
imp 22661 89
imp 532 22662
all 22663
imp 22664 89
all 22665
imp 22666 89
imp 22653 22667
imp 473 22668
spec 551 17 2996
spec 22669 5 22670
mp 602 22671 2996
mp 609 22672 2996
+ 21374 127
= 5 22674
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 21938 22679
imp 22680 89
imp 803 21038
imp 787 22682
all 22683
all 22684
imp 22685 89
imp 22681 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
s 22077
* 536 285
+ 22693 17
* 22692 22694
+ 285 22695
= 22696 571
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 569 22701
imp 22702 89
* 21396 127
s 22704
* 21395 628
+ 22706 142
* 22705 22707
+ 628 22708
= 22709 630
imp 22710 89
all 22711
imp 22712 89
imp 22713 89
imp 627 22714
imp 22715 89
imp 637 22716
imp 620 22717
all 22718
all 22719
imp 22720 89
imp 22703 22721
imp 22722 89
s 431
* 270 142
+ 22725 5
* 22724 22726
+ 142 22727
spec 22689 22728 2996
= 25 536
imp 22730 89
all 22731
imp 22732 89
spec 11919 270 11920
= 143 536
imp 22735 89
all 22736
imp 22737 89
imp 8781 136
imp 9804 22739
imp 123 739
imp 1346 22741
all 22742
spec 140 5 2996
spec 22743 127 22744
spec 22740 270 22745
mp 9631 22746 2996
+ 3207 1
= 22748 536
imp 22749 89
all 22750
imp 22751 89
= 143 3207
imp 22753 89
all 22754
imp 22755 89
* 51 285
= 2164 22757
imp 22758 89
all 22759
imp 22760 89
+ 22757 1
= 22762 5
imp 22763 89
all 22764
imp 22765 89
imp 22766 8781
imp 22761 22767
imp 123 14773
imp 8906 22769
all 22770
spec 140 127 2996
spec 22771 3118 22772
spec 22768 270 22773
= 127 3118
spec 16513 3118 16514
= 1 3207
spec 56 127 2996
refl 3118
law 22779
subst 22777 3118 127 22778 22780
mp 22775 22776 22781
mp 22756 22774 22782
= 22762 672
imp 22784 89
all 22785
imp 22786 89
imp 8781 22787
imp 14733 22788
= 328 667
imp 22790 89
all 22791
imp 22792 89
+ 3107 1
= 22794 1030
imp 22795 89
all 22796
imp 22797 89
imp 123 22798
imp 22793 22799
all 22800
= 22794 163
imp 22802 89
all 22803
imp 22804 89
imp 123 22805
imp 602 22806
all 22807
all 22808
spec 172 51 2996
spec 22809 183 22810
spec 22801 127 22811
spec 22789 127 22812
spec 356 17 2996
mp 14729 22813 22814
spec 107 127 2996
mp 12165 22815 22816
mp 22752 22783 22817
mp 22738 22747 22818
mp 22733 22734 22819
mp 569 2996 22820
* 1 22726
+ 22822 142
* 22823 271
+ 22824 5
= 22728 22825
spec 22698 22823 2996
s 579
* 22828 22694
+ 285 22829
* 1 22694
+ 22831 285
* 22832 537
+ 22833 17
= 22830 22834
s 21939
* 21368 621
+ 22837 5
* 22836 22838
+ 621 22839
* 1 22838
+ 22841 621
* 22842 21369
+ 22843 5
= 22840 22844
all 22845
s 21962
* 21395 17
+ 22848 5
* 22847 22849
+ 17 22850
* 1 22849
+ 22852 17
* 22853 21396
+ 22854 5
= 22851 22855
all 22856
all 22857
spec 564 270 2996
spec 22858 142 22859
spec 22846 5 22860
spec 22835 1 22861
mp 22826 22827 22862
intro 22863
mp 22700 22821 22864
intro 22865
mp 22703 2996 22866
= 22017 22708
imp 22868 89
all 22869
imp 22870 89
* 20577 1
= 22872 5
imp 22873 89
all 22874
imp 22875 89
+ 794 5
= 22877 20614
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 20613 22882
imp 22883 89
imp 22876 22884
imp 20621 22885
+ 22837 127
* 22642 22887
= 184 20623
imp 22889 89
all 22890
imp 22891 89
+ 20628 17
= 827 22893
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 22892 22898
imp 22899 89
* 20623 1
= 22901 5
imp 22902 89
all 22903
imp 22904 89
+ 827 5
= 22906 22893
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
imp 22892 22911
imp 22912 89
imp 22905 22913
imp 22900 22914
all 22915
= 184 21155
imp 22917 89
all 22918
imp 22919 89
+ 21160 17
= 1266 22921
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
imp 22920 22926
imp 22927 89
* 21155 1
= 22929 5
imp 22930 89
all 22931
imp 22932 89
+ 1266 5
= 22934 22921
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
imp 22920 22939
imp 22940 89
imp 22933 22941
imp 22928 22942
all 22943
all 22944
= 2285 571
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 569 22950
imp 22951 89
+ 2285 5
= 22953 571
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
imp 569 22958
imp 22959 89
imp 583 22960
imp 22952 22961
all 22962
all 22963
all 22964
spec 597 621 2996
spec 22965 285 22966
spec 22945 5 22967
spec 22916 1 22968
spec 22886 22888 22969
mp 637 22970 2996
= 22017 22705
imp 22972 89
all 22973
imp 22974 89
* 893 628
s 22976
* 22977 142
s 22978
= 22872 22979
imp 22980 89
all 22981
imp 22982 89
* 22979 5
= 22872 22984
imp 22985 89
all 22986
imp 22987 89
imp 22983 22988
= 22901 17
imp 22990 89
all 22991
imp 22992 89
= 22901 69
imp 22994 89
all 22995
imp 22996 89
imp 22993 22997
all 22998
spec 381 22639 2996
spec 22999 22642 23000
spec 22989 22887 23001
* 6 628
s 23003
* 23004 1
= 23005 22979
imp 23006 89
all 23007
imp 23008 89
imp 3104 23009
spec 23010 5 2996
mp 620 23011 2996
mp 22975 23002 23012
mp 22871 22971 23013
intro 23014
intro 23015
gen 23016
gen 23017
mp 22720 22867 23018
intro 23019
mp 22723 22729 23020
intro 23021
mp 22691 2996 23022
intro 23023
gen 23024
mp 22650 22673 23025
intro 23026
dne 23027
intro 23028
intro 23029
intro 23030
gen 23031
gen 23032
gen 23033
gen 23034
mp 661 22638 23035
intro 23036
mp 569 2996 2996
intro 23038
intro 23039
mp 577 2996 23040
intro 23041
dne 23042
mp 569 2996 23043
mp 575 2996 2996
intro 23045
intro 23046
mp 577 2996 23047
intro 23048
dne 23049
= 6884 22674
imp 23051 89
all 23052
imp 23053 89
= 21939 17
imp 23055 89
all 23056
+ 628 127
+ 21401 142
= 23058 23059
imp 23060 89
all 23061
imp 23062 89
* 8 21369
+ 23064 127
= 6884 23065
spec 23061 8 2996
* 18 21396
+ 23068 142
= 15938 23069
* 5 21369
+ 23071 127
subst 2610 621 23072 2996 4521
* 17 21396
+ 23074 142
+ 23075 1
= 23076 23069
* 21396 5
= 1 23078
refl 21939
law 23080
subst 23079 21939 17 2996 23081
subst 1425 17 21939 23082 11975
+ 23075 23078
= 23084 1
* 1 13518
* 5 13518
+ 286 127
+ 23087 23088
+ 5 23089
+ 14955 23090
+ 23086 23091
+ 1 23092
= 1 23069
= 23069 1
+ 23087 286
+ 5 23096
+ 14955 23097
+ 23086 23098
+ 1 23099
+ 23100 127
* 5 13580
* 17 13580
+ 23103 15539
+ 17 23104
+ 936 23105
+ 23102 23106
+ 5 23107
+ 23108 142
= 23109 1
+ 23099 127
+ 1 23111
+ 23107 142
+ 5 23113
= 23114 8
= 23113 1
+ 23098 127
+ 23086 23117
+ 23106 142
+ 23102 23119
+ 23102 1
= 23120 23121
= 23119 1
+ 23097 127
+ 14955 23124
+ 23105 142
+ 936 23126
+ 936 1
= 23127 23128
= 23126 1
+ 23096 127
+ 5 23131
+ 23104 142
+ 17 23133
= 23134 25
+ 23104 1
+ 15539 1
+ 23103 23137
= 23136 23138
* 621 628
* 127 23140
+ 23141 5
+ 23142 1
+ 23141 8
= 23143 23144
all 23145
spec 23 23087 2996
spec 23146 286 23147
spec 23139 127 23148
refl 23132
law 23150
subst 23135 23131 23089 23149 23151
+ 23105 1
+ 17 23136
= 23153 23154
+ 127 8
= 174 23156
all 23157
spec 23 5 2996
spec 23158 23096 23159
spec 23155 127 23160
subst 23130 23132 23090 23152 23161
refl 23125
law 23163
subst 23129 23124 23090 23162 23164
+ 23106 1
+ 936 23153
= 23166 23167
+ 15661 5
+ 23169 1
+ 15661 8
= 23170 23171
all 23172
spec 23 14955 2996
spec 23173 23097 23174
spec 23168 127 23175
subst 23123 23125 23091 23165 23176
refl 23118
law 23178
subst 23122 23117 23091 23177 23179
+ 23107 1
+ 23102 23166
= 23181 23182
* 17 23140
+ 23184 5
+ 23185 1
+ 23184 8
= 23186 23187
all 23188
spec 23 23086 2996
spec 23189 23098 23190
spec 23183 127 23191
subst 23116 23118 23092 23180 23192
refl 23112
law 23194
subst 23115 23111 23092 23193 23195
+ 23108 1
+ 5 23181
= 23197 23198
spec 23 1 2996
spec 22 23099 23200
spec 23199 127 23201
subst 23110 23112 23093 23196 23202
= 23069 3485
= 23068 1
+ 13518 285
+ 51 23206
* 13 23207
+ 13580 621
+ 51 23209
* 16348 23210
= 23211 1
+ 23086 14955
+ 1 23213
+ 23214 23097
+ 23102 936
+ 5 23216
+ 23217 23105
= 23218 1
+ 23213 23097
+ 1 23220
+ 23216 23105
+ 5 23222
= 23223 8
+ 23216 1
+ 23102 23128
= 23225 23226
spec 23189 14955 23190
spec 23227 23097 23228
refl 23221
law 23230
subst 23224 23220 23099 23229 23231
+ 23217 1
+ 5 23225
= 23233 23234
spec 22 23213 23200
spec 23235 23097 23236
subst 23219 23221 23100 23232 23237
* 1 23207
* 5 23207
+ 23239 23240
* 5 23210
* 17 23210
+ 23242 23243
= 23244 1
+ 23214 23240
+ 23217 23243
= 23247 23233
= 23243 1
* 5 23206
+ 12731 23250
* 17 23209
+ 13287 23252
= 23253 1
+ 5 23250
+ 17 23252
= 23256 25
+ 13580 1
* 17 23258
+ 23103 70
= 23259 23260
* 127 8
+ 163 370
= 23262 23263
all 23264
spec 74 5 2996
spec 23265 13518 23266
spec 23261 285 23267
refl 23255
law 23269
subst 23257 23250 23096 23268 23270
+ 1 23252
= 23253 23272
refl 23251
law 23274
subst 23273 12731 5 11989 23275
subst 23254 23255 23097 23271 23276
* 17 328
+ 13287 70
= 23278 23279
spec 23265 51 23266
spec 23280 23206 23281
subst 23249 23251 23097 23277 23282
refl 23246
law 23284
subst 23248 23240 23097 23283 23285
+ 1 23243
= 23244 23287
= 23242 1
* 1 23206
+ 52 23290
* 5 23209
+ 12731 23292
= 23293 1
+ 1 23290
+ 5 23292
= 23296 8
* 5 23258
+ 23102 59
= 23298 23299
spec 73 13518 12742
spec 23300 285 23301
refl 23295
law 23303
subst 23297 23290 23213 23302 23304
+ 1 23292
= 23293 23306
refl 23291
law 23308
subst 23307 52 1 12735 23309
subst 23294 23295 23214 23305 23310
spec 12741 23206 12743
subst 23289 23291 23214 23311 23312
refl 23241
law 23314
subst 23288 23239 23214 23313 23315
subst 23245 23246 23215 23286 23316
* 16348 1
+ 59 70
= 23318 23319
spec 80 1 2996
spec 79 5 23321
spec 23320 23207 23322
subst 23212 23241 23215 23317 23323
subst 23212 23215 23100 23238 23324
* 13 21369
* 16348 21396
= 23327 23318
= 21396 1
+ 23206 51
+ 23209 51
= 23331 1
+ 51 285
+ 13518 23333
+ 13580 328
+ 51 23258
= 23335 23336
+ 23140 8
+ 23140 1
+ 5 23339
= 23338 23340
all 23341
spec 34 13518 2996
spec 23342 51 23343
spec 23337 285 23344
+ 13518 18437
+ 621 51
+ 13580 23347
= 23348 23258
spec 16009 51 16010
refl 23346
law 23351
subst 23349 18437 23333 23350 23352
+ 23209 1
+ 13580 2277
= 23354 23355
+ 23140 5
+ 23357 1
= 23358 23338
all 23359
spec 23 13518 2996
spec 23360 285 23361
spec 23356 51 23362
subst 23332 23346 23334 23353 23363
subst 23332 23334 23207 23345 23364
s 23206
= 1 23331
+ 23206 0
s 23368
+ 23209 0
s 23370
= 23371 208
add0 23206
law 23373
refl 23369
law 23375
subst 23372 23368 23206 23374 23376
addS 23206 0
law 23378
subst 23332 23369 23366 23377 23379
refl 23330
law 23381
subst 23367 23330 23366 23380 23382
= 21396 208
= 21395 1
* 18423 285
* 23333 621
= 23387 1
+ 285 13518
spec 16009 13518 16010
+ 22757 13518
* 51 621
+ 23392 13580
+ 1 13580
= 23393 23394
spec 56 285 2996
refl 23391
law 23397
subst 23395 22757 285 23396 23398
* 23333 1
+ 55 1300
= 23400 23401
spec 11599 142 11600
spec 23402 285 23403
subst 23388 23391 23389 23399 23404
subst 23388 23389 23206 23390 23405
= 21395 10969
= 667 1
= 1 18437
= 18437 1
+ 142 0
s 23411
= 18055 208
add0 142
law 23414
refl 23412
law 23416
subst 23413 23411 142 23415 23417
addS 142 0
law 23419
subst 23410 23412 322 23418 23420
refl 18435
law 23422
subst 23409 18435 322 23421 23423
subst 23408 18435 18423 18440 23424
refl 21368
law 23426
subst 23407 322 18423 23425 23427
subst 23385 23386 23206 23406 23428
refl 21369
law 23430
subst 23384 21368 23206 23429 23431
subst 23329 23366 23330 23383 23432
subst 23329 23330 23207 23365 23433
refl 23326
law 23435
subst 23328 21369 23207 23434 23436
= 23068 21401
refl 23064
law 23439
subst 23438 8 13 16374 23440
subst 23205 23326 23208 23437 23441
subst 23205 23208 23100 23325 23442
refl 23065
law 23444
subst 23204 23064 23100 23443 23445
subst 23095 23101 23093 23203 23446
subst 23094 23065 23093 23447 23445
+ 23090 23214
+ 15539 142
+ 23103 23450
+ 17 23451
+ 23452 23217
= 23453 1
+ 14955 23089
+ 23086 23455
+ 1 23456
+ 5 23457
+ 936 23451
+ 23102 23459
+ 5 23460
+ 17 23461
= 23462 1
+ 5 23456
+ 1 23464
+ 17 23460
+ 5 23466
= 23467 8
= 23466 1
+ 5 23455
+ 23086 23470
+ 17 23459
+ 23102 23472
= 23473 23121
+ 17 23128
+ 936 25
= 23475 23476
+ 5 128
= 23156 23478
all 23479
spec 34 5 2996
spec 23480 14955 23481
spec 23477 23089 23482
refl 23471
law 23484
subst 23474 23470 23091 23483 23485
+ 17 23121
+ 23102 25
= 23487 23488
spec 23480 23086 23481
spec 23489 23455 23490
subst 23469 23471 23092 23486 23491
refl 23465
law 23493
subst 23468 23464 23092 23492 23494
spec 23480 1 23481
spec 32 23456 23496
subst 23463 23465 23093 23495 23497
+ 23089 23214
+ 5 23499
+ 23451 23217
+ 17 23501
= 23502 25
= 23501 1
+ 14955 23088
+ 23086 23505
+ 1 23506
+ 23087 23507
+ 936 23450
+ 23102 23509
+ 5 23510
+ 23103 23511
= 23512 1
+ 23087 23506
+ 1 23514
+ 23103 23510
+ 5 23516
= 23517 8
= 23516 1
+ 23087 23505
+ 23086 23520
+ 23103 23509
+ 23102 23522
= 23523 23121
+ 23103 23128
+ 23103 1
+ 936 23526
= 23525 23527
+ 23141 1
+ 5 23529
= 23144 23530
all 23531
spec 34 23087 2996
spec 23532 14955 23533
spec 23528 23088 23534
refl 23521
law 23536
subst 23524 23520 23455 23535 23537
+ 23103 23121
+ 23102 23526
= 23539 23540
spec 23532 23086 23533
spec 23541 23505 23542
subst 23519 23521 23456 23538 23543
refl 23515
law 23545
subst 23518 23514 23456 23544 23546
+ 23103 8
+ 5 23526
= 23548 23549
spec 23532 1 23533
spec 23550 23506 23551
subst 23513 23515 23457 23547 23552
+ 23088 23214
+ 23087 23554
+ 23450 23217
+ 23103 23556
= 23557 23526
= 23556 1
+ 14955 127
+ 23086 23560
+ 1 23561
+ 286 23562
+ 936 142
+ 23102 23564
+ 5 23565
+ 15539 23566
= 23567 1
+ 286 23561
+ 1 23569
+ 15539 23565
+ 5 23571
= 23572 8
= 23571 1
+ 286 23560
+ 23086 23575
+ 15539 23564
+ 23102 23577
= 23578 23121
+ 15539 23128
+ 936 23137
= 23580 23581
+ 15589 8
+ 15589 1
+ 5 23584
= 23583 23585
all 23586
spec 34 286 2996
spec 23587 14955 23588
spec 23582 127 23589
refl 23576
law 23591
subst 23579 23575 23505 23590 23592
+ 15539 23121
+ 23102 23137
= 23594 23595
spec 23587 23086 23588
spec 23596 23560 23597
subst 23574 23576 23506 23593 23598
refl 23570
law 23600
subst 23573 23569 23506 23599 23601
+ 15539 8
+ 5 23137
= 23603 23604
spec 23587 1 23588
spec 23605 23561 23606
subst 23568 23570 23507 23602 23607
+ 127 23214
+ 286 23609
+ 142 23217
+ 15539 23611
= 23612 23137
= 23611 1
+ 127 23213
+ 1 23615
+ 142 23216
+ 5 23617
= 23618 8
= 23617 1
+ 127 14955
+ 23086 23621
+ 142 936
+ 23102 23623
= 23624 23121
spec 15547 14955 15548
refl 23622
law 23627
subst 23625 23621 23560 23626 23628
+ 142 23121
+ 23102 143
= 23630 23631
+ 285 8
+ 5 2164
= 23633 23634
all 23635
spec 34 127 2996
spec 23636 23086 23637
spec 23632 14955 23638
subst 23620 23622 23561 23629 23639
refl 23616
law 23641
subst 23619 23615 23561 23640 23642
spec 23636 1 23637
spec 18430 23213 23644
subst 23614 23616 23562 23643 23645
refl 23610
law 23647
subst 23613 23609 23562 23646 23648
+ 23450 1
+ 15539 143
= 23650 23651
+ 15589 5
+ 23653 1
= 23654 23583
all 23655
spec 23 286 2996
spec 23656 127 23657
spec 23652 23214 23658
subst 23559 23610 23563 23649 23659
subst 23559 23563 23507 23608 23660
refl 23555
law 23662
subst 23558 23554 23507 23661 23663
+ 23451 1
+ 23103 23650
= 23665 23666
spec 23146 23088 23147
spec 23667 23214 23668
subst 23504 23555 23508 23664 23669
subst 23504 23508 23457 23553 23670
refl 23500
law 23672
subst 23503 23499 23457 23671 23673
+ 23452 1
+ 17 23665
= 23675 23676
spec 23158 23089 23159
spec 23677 23214 23678
subst 23454 23500 23458 23674 23679
subst 23454 23458 23093 23498 23680
+ 23090 21939
+ 23452 23078
= 23683 23675
= 23078 1
* 23207 1
* 23210 5
= 23687 1
* 23206 1
+ 55 23689
* 23209 5
+ 251 23691
= 23692 1
+ 1 23689
+ 5 23691
= 23695 8
= 23691 1
+ 17614 1300
* 13580 5
+ 23699 10754
= 23700 1
+ 23086 1300
+ 23102 10754
= 23703 23121
= 2328 10969
spec 66 285 2996
spec 23705 1 23706
refl 23702
law 23708
subst 23704 1300 14955 23707 23709
= 23700 16657
= 23699 1
* 142 14955
* 285 936
= 23714 1
* 7860 285
* 286 1
* 5 1300
= 23717 23718
spec 85 142 7828
spec 23719 285 23720
* 1546 285
* 1512 621
= 23723 10969
spec 17584 1 17585
refl 23722
law 23726
subst 23724 1546 7860 23725 23727
= 1 23723
spec 18703 1 18704
spec 7887 285 23730
subst 23729 23722 23713 23731 23727
subst 23715 23722 23716 23728 23732
subst 23715 23716 23086 23721 23733
* 285 10754
= 23735 1300
refl 17615
law 23737
subst 23736 1300 14955 23707 23738
* 13580 1
* 285 2328
= 23740 23741
spec 18703 285 18704
spec 23742 1 23743
subst 23712 17615 23713 23739 23744
subst 23712 23713 23086 23734 23745
refl 23698
law 23747
subst 23711 17614 23086 23746 23748
subst 23701 23702 23213 23710 23749
* 23209 1
+ 23740 2328
= 23751 23752
* 23357 1
* 23140 1
+ 23755 59
= 23754 23756
all 23757
spec 80 13518 2996
spec 23758 285 23759
spec 23753 1 23760
subst 23697 23698 23213 23750 23761
refl 23694
law 23763
subst 23696 23689 23213 23762 23764
+ 1 23691
= 23692 23766
refl 23690
law 23768
subst 23767 55 1 10643 23769
subst 23693 23694 23214 23765 23770
* 23210 1
+ 55 23751
= 23772 23773
spec 11599 23206 11600
spec 23774 1 23775
subst 23688 23690 23214 23771 23776
= 23078 64
subst 23778 21369 23207 23434 23081
subst 23685 23686 23214 23777 23779
refl 23682
law 23781
subst 23684 21939 23214 23780 23782
+ 1 23078
= 23084 23784
= 23075 1
= 23075 3485
= 23074 1
= 23074 70
refl 23071
law 23790
subst 23789 21369 23207 23434 23791
subst 23788 23240 23097 23283 23792
refl 23072
law 23794
subst 23787 23071 23097 23793 23795
subst 23786 23124 23090 23162 23796
+ 23072 21939
refl 23798
law 23799
subst 23785 23072 23090 23797 23800
subst 23085 23682 23449 23783 23801
subst 23085 23449 23093 23681 23802
subst 23085 23093 23065 23448 23803
subst 23077 21939 17 23083 23804
subst 23070 23072 621 23073 23805
mp 23066 23067 23806
intro 23807
mp 23063 2996 23808
intro 23809
gen 23810
mp 23057 2996 23811
intro 23812
dne 23813
mp 23054 2996 23814
intro 23815
gen 23816
mp 574 23050 23817
intro 23818
dne 23819
mp 588 23044 23820
intro 23821
intro 23822
intro 23823
gen 23824
gen 23825
gen 23826
gen 23827
gen 23828
mp 598 23037 23829
intro 23830
* 770 1641
+ 127 23832
= 23833 1
* 17 12003
* 1 23835
+ 17 1770
+ 5 23837
+ 23836 23838
+ 7817 23839
+ 7808 23840
+ 64 23841
* 5 1641
+ 23843 127
* 23844 322
+ 23845 17
= 1 23846
= 23846 1
+ 23836 23837
+ 7817 23849
+ 7808 23850
+ 64 23851
+ 23852 5
* 5 1765
* 127 12047
* 5 23855
+ 127 7819
+ 23856 23857
+ 7820 23858
+ 23854 23859
+ 7824 23860
+ 23861 17
= 23862 1
+ 23851 5
+ 64 23864
+ 23860 17
+ 7824 23866
+ 7824 1
= 23867 23868
= 23866 1
+ 23850 5
+ 7808 23871
+ 23859 17
+ 23854 23873
+ 23854 1
= 23874 23875
= 23873 1
+ 23849 5
+ 7817 23878
+ 23858 17
+ 7820 23880
+ 7820 1
= 23881 23882
= 23880 1
+ 23837 5
+ 23836 23885
+ 23857 17
+ 23856 23887
+ 23856 1
= 23888 23889
= 23887 1
+ 5 1770
+ 17 23892
+ 127 25
+ 17 128
= 23894 23895
spec 18431 5 18432
spec 23896 1770 23897
+ 1770 5
+ 17 23899
+ 7819 17
+ 127 23901
= 23902 128
+ 7819 1
+ 1 7819
= 23904 23905
spec 15 1770 2996
spec 23906 5 23907
refl 23900
law 23909
subst 23903 23899 23892 23908 23910
+ 23857 1
+ 127 23904
= 23912 23913
spec 18448 1770 18449
spec 23914 5 23915
subst 23891 23900 23893 23911 23916
subst 23891 23893 23838 23898 23917
refl 23886
law 23919
subst 23890 23885 23838 23918 23920
+ 23858 1
+ 23856 23912
= 23922 23923
* 142 12142
* 17 23925
+ 23926 5
+ 23927 1
+ 23926 8
= 23928 23929
all 23930
spec 23 23836 2996
spec 23931 23837 23932
spec 23924 5 23933
subst 23884 23886 23839 23921 23934
refl 23879
law 23936
subst 23883 23878 23839 23935 23937
+ 23859 1
+ 7820 23922
= 23939 23940
* 17 13518
+ 23942 5
+ 23943 1
+ 23942 8
= 23944 23945
all 23946
spec 23 7817 2996
spec 23947 23849 23948
spec 23941 5 23949
subst 23877 23879 23840 23938 23950
refl 23872
law 23952
subst 23876 23871 23840 23951 23953
+ 23860 1
+ 23854 23939
= 23955 23956
* 17 901
+ 23958 5
+ 23959 1
+ 23958 8
= 23960 23961
all 23962
spec 23 7808 2996
spec 23963 23850 23964
spec 23957 5 23965
subst 23870 23872 23841 23954 23966
refl 23865
law 23968
subst 23869 23864 23841 23967 23969
+ 23861 1
+ 7824 23955
= 23971 23972
+ 23899 1
+ 1770 8
= 23974 23975
all 23976
spec 23 64 2996
spec 23977 23851 23978
spec 23973 5 23979
subst 23863 23865 23842 23970 23980
= 23846 42
= 23845 1
+ 7817 17
+ 64 23984
* 23985 18381
+ 7820 127
+ 7824 23987
* 23988 18423
= 23989 1
+ 64 7808
+ 23991 23850
+ 7824 23854
+ 23993 1
+ 7824 23875
= 23994 23995
spec 23977 7808 23978
spec 23996 23850 23997
* 64 18381
* 23984 18381
+ 23999 24000
* 7824 18423
* 23987 18423
+ 24002 24003
= 24004 1
+ 23991 24000
+ 23993 24003
= 24007 23994
= 24003 1
+ 7817 23836
+ 24010 23837
+ 7820 23856
+ 24012 1
+ 7820 23889
= 24013 24014
spec 23947 23836 23948
spec 24015 23837 24016
* 7817 18381
* 17 18381
+ 24018 24019
* 7820 18423
* 127 18423
+ 24021 24022
= 24023 1
+ 24010 24019
+ 24012 24022
= 24026 24013
= 24022 1
+ 13287 1770
* 127 51
+ 24030 7819
= 24031 23905
refl 24029
law 24033
subst 24032 13287 17 13288 24034
* 127 328
+ 24030 370
= 24036 24037
* 142 8
+ 1544 1546
= 24039 24040
all 24041
spec 74 17 2996
spec 24042 51 24043
spec 24038 127 24044
subst 24028 24029 23837 24035 24045
refl 24025
law 24047
subst 24027 24019 23837 24046 24048
+ 1 24022
= 24023 24050
= 24021 1
* 7817 51
* 7817 127
+ 24053 24054
* 7820 51
* 7820 142
+ 24056 24057
= 24058 1
+ 7817 24054
+ 7820 24057
= 24061 23882
= 24057 1
* 1770 127
* 1 24064
* 7819 142
* 5 24066
= 24067 59
spec 13760 127 13761
refl 24065
law 24070
subst 24068 24064 23835 24069 24071
* 7820 1
* 5 13758
= 24073 24074
spec 85 1770 7828
spec 24075 127 24076
subst 24063 24065 23836 24072 24077
refl 24060
law 24079
subst 24062 24054 23836 24078 24080
+ 1 24057
= 24058 24082
spec 53 7817 2996
refl 24055
law 24085
subst 24083 24053 7817 24084 24086
subst 24059 24060 24010 24081 24087
* 7820 328
+ 24056 24073
= 24089 24090
* 23942 8
* 23942 5
* 23942 1
+ 24093 24094
= 24092 24095
all 24096
spec 74 7817 2996
spec 24097 51 24098
spec 24091 127 24099
subst 24052 24055 24010 24088 24100
refl 24020
law 24102
subst 24051 24018 24010 24101 24103
subst 24024 24025 24011 24049 24104
* 23987 1
+ 24073 370
= 24106 24107
* 23943 1
+ 24094 59
= 24109 24110
all 24111
spec 80 7817 2996
spec 24112 17 24113
spec 24108 18381 24114
subst 24009 24020 24011 24105 24115
subst 24009 24011 23850 24017 24116
refl 24006
law 24118
subst 24008 24000 23850 24117 24119
+ 1 24003
= 24004 24121
= 24002 1
* 64 51
* 64 127
+ 24124 24125
* 7824 51
* 7824 142
+ 24127 24128
= 24129 1
+ 64 24125
+ 7824 24128
= 24132 23868
spec 7827 127 7829
refl 24131
law 24135
subst 24133 24125 7808 24134 24136
+ 1 24128
= 24129 24138
spec 53 64 2996
refl 24126
law 24141
subst 24139 24124 64 24140 24142
subst 24130 24131 23991 24137 24143
* 7824 328
+ 24127 7825
= 24145 24146
* 1770 8
* 1770 5
+ 24149 13726
= 24148 24150
all 24151
spec 74 64 2996
spec 24152 51 24153
spec 24147 127 24154
subst 24123 24126 23991 24144 24155
refl 24001
law 24157
subst 24122 23999 23991 24156 24158
subst 24005 24006 23992 24120 24159
* 23988 1
+ 7825 24106
= 24161 24162
* 23899 1
+ 13726 59
= 24164 24165
all 24166
spec 80 64 2996
spec 24167 23984 24168
spec 24163 18381 24169
subst 23990 24001 23992 24160 24170
subst 23990 23992 23852 23998 24171
* 23985 412
* 23988 322
= 24174 24161
= 322 1
spec 15547 51 15548
= 1 18435
= 18435 1
= 23412 208
refl 18403
law 24181
subst 24180 14288 127 14290 24182
addS 127 0
law 24184
subst 24179 18403 412 24183 24185
refl 18400
law 24187
subst 24178 18400 412 24186 24188
subst 24176 18400 18381 24177 24189
refl 24173
law 24191
subst 24175 412 18381 24190 24192
* 1 322
= 23845 24194
= 23844 1
+ 64 7817
+ 24197 17
+ 7824 7820
+ 24199 1
+ 7824 23882
= 24200 24201
spec 23977 7817 23978
spec 24202 17 24203
= 23844 15938
= 23843 1
* 1 23892
* 5 25
+ 7824 59
= 24208 24209
spec 73 5 12742
spec 24210 1770 24211
= 23843 59
= 1641 1
= 1641 42
refl 554
law 24216
subst 24215 462 1770 7863 24217
subst 24214 23899 23892 23908 24218
refl 557
law 24220
subst 24213 554 23892 24219 24221
subst 24206 24207 24197 24212 24222
refl 558
law 24224
subst 24205 557 24197 24223 24225
subst 24196 24198 23985 24204 24226
refl 559
law 24228
subst 24195 558 23985 24227 24229
subst 23983 24173 23986 24193 24230
subst 23983 23986 23852 24172 24231
refl 560
law 24233
subst 23982 559 23852 24232 24234
subst 23848 23853 23842 23981 24235
subst 23847 560 23842 24236 24234
+ 23836 23892
+ 7817 24238
+ 7808 24239
+ 64 24240
+ 17 24241
+ 17 7819
+ 23856 24243
+ 7820 24244
+ 23854 24245
+ 7824 24246
+ 127 24247
= 24248 1
+ 17 24240
+ 64 24250
+ 127 24246
+ 7824 24252
= 24253 23868
= 24252 1
+ 17 24239
+ 7808 24256
+ 127 24245
+ 23854 24258
= 24259 23875
= 24258 1
+ 17 24238
+ 7817 24262
+ 127 24244
+ 7820 24264
= 24265 23882
= 24264 1
+ 23836 23893
+ 127 24243
+ 23856 24269
= 24270 23889
refl 24268
law 24272
subst 24271 23893 23838 23898 24273
+ 127 23889
+ 23856 128
= 24275 24276
spec 18431 23836 18432
spec 24277 23892 24278
subst 24267 24268 23839 24274 24279
refl 24263
law 24281
subst 24266 24262 23839 24280 24282
+ 127 23882
+ 7820 128
= 24284 24285
spec 18431 7817 18432
spec 24286 24238 24287
subst 24261 24263 23840 24283 24288
refl 24257
law 24290
subst 24260 24256 23840 24289 24291
+ 127 23875
+ 23854 128
= 24293 24294
spec 18431 7808 18432
spec 24295 24239 24296
subst 24255 24257 23841 24292 24297
refl 24251
law 24299
subst 24254 24250 23841 24298 24300
+ 127 23868
+ 7824 128
= 24302 24303
spec 18431 64 18432
spec 24304 24240 24305
subst 24249 24251 23842 24301 24306
= 23833 128
= 23832 1
+ 1 1057
+ 51 24310
* 24311 23892
+ 5 7868
+ 51 24313
* 24314 24243
= 24315 1
+ 7808 24010
+ 64 24317
+ 23892 24318
+ 23854 24012
+ 7824 24320
+ 24243 24321
= 24322 1
+ 23836 1770
+ 7817 24324
+ 7808 24325
+ 64 24326
+ 5 24327
+ 23856 7819
+ 7820 24329
+ 23854 24330
+ 7824 24331
+ 17 24332
= 24333 1
+ 5 24326
+ 64 24335
+ 17 24331
+ 7824 24337
= 24338 23868
= 24337 1
+ 5 24325
+ 7808 24341
+ 17 24330
+ 23854 24343
= 24344 23875
= 24343 1
+ 5 24324
+ 7817 24347
+ 17 24329
+ 7820 24349
= 24350 23882
+ 17 23889
+ 23856 25
= 24352 24353
spec 23480 23836 23481
spec 24354 1770 24355
refl 24348
law 24357
subst 24351 24347 24238 24356 24358
+ 17 23882
+ 7820 25
= 24360 24361
spec 23480 7817 23481
spec 24362 24324 24363
subst 24346 24348 24239 24359 24364
refl 24342
law 24366
subst 24345 24341 24239 24365 24367
+ 17 23875
+ 23854 25
= 24369 24370
spec 23480 7808 23481
spec 24371 24325 24372
subst 24340 24342 24240 24368 24373
refl 24336
law 24375
subst 24339 24335 24240 24374 24376
+ 17 23868
+ 7824 25
= 24378 24379
spec 23480 64 23481
spec 24380 24326 24381
subst 24334 24336 24241 24377 24382
+ 1770 24318
+ 5 24384
+ 7819 24321
+ 17 24386
= 24387 25
= 24386 1
+ 1770 24317
+ 64 24390
+ 7819 24320
+ 7824 24392
= 24393 23868
= 24392 1
+ 1770 24010
+ 7808 24396
+ 7819 24012
+ 23854 24398
= 24399 23875
= 24398 1
+ 1770 23836
+ 7817 24402
+ 7819 23856
+ 7820 24404
= 24405 23882
spec 23906 23836 23907
refl 24403
law 24408
subst 24406 24402 24324 24407 24409
+ 7819 23882
+ 7820 23904
= 24411 24412
+ 13518 8
+ 13518 1
+ 5 24415
= 24414 24416
all 24417
spec 34 1770 2996
spec 24418 7817 24419
spec 24413 23836 24420
subst 24401 24403 24325 24410 24421
refl 24397
law 24423
subst 24400 24396 24325 24422 24424
+ 7819 23875
+ 23854 23904
= 24426 24427
spec 24418 7808 24419
spec 24428 24010 24429
subst 24395 24397 24326 24425 24430
refl 24391
law 24432
subst 24394 24390 24326 24431 24433
+ 7819 23868
+ 7824 23904
= 24435 24436
spec 24418 64 24419
spec 24437 24317 24438
subst 24389 24391 24327 24434 24439
refl 24385
law 24441
subst 24388 24384 24327 24440 24442
+ 24243 1
+ 17 23904
= 24444 24445
spec 23158 1770 23159
spec 24446 24318 24447
subst 24323 24385 24328 24443 24448
subst 24323 24328 24241 24383 24449
* 51 23892
* 24310 23892
+ 24451 24452
* 51 24243
* 24313 24243
+ 24454 24455
= 24456 1
+ 23892 24452
+ 24243 24455
= 24459 24444
= 24455 1
+ 7808 23836
+ 24197 24462
+ 23854 23856
+ 24199 24464
= 24465 1
+ 7817 24462
+ 64 24467
+ 7820 24464
+ 7824 24469
= 24470 23868
+ 7820 23875
+ 23854 23882
= 24472 24473
+ 23942 1
+ 5 24475
= 23945 24476
all 24477
spec 34 7817 2996
spec 24478 7808 24479
spec 24474 23836 24480
refl 24468
law 24482
subst 24471 24467 24317 24481 24483
spec 24202 24462 24203
subst 24466 24468 24318 24484 24485
* 1057 23892
+ 24207 24487
* 5 24243
* 7868 24243
+ 24489 24490
= 24491 1
+ 24197 24487
+ 24199 24490
= 24494 24200
= 24490 1
* 1057 5
* 1057 1770
+ 24497 24498
* 7868 17
* 7868 7819
+ 24500 24501
= 24502 1
+ 7808 24498
+ 23854 24501
= 24505 23875
= 24501 1
* 127 1770
* 1 24508
* 142 7819
* 5 24510
= 24511 59
= 24510 1
* 462 127
* 1640 142
= 24515 7860
refl 24514
law 24517
subst 24516 462 1770 7863 24518
= 1 24515
* 142 370
= 13707 24521
spec 7888 17 7889
spec 24522 127 24523
subst 24520 24514 24508 24524 24518
subst 24513 24514 24064 24519 24525
subst 24513 24064 23835 24069 24526
refl 24509
law 24528
subst 24512 24508 23835 24527 24529
spec 7871 1770 7872
subst 24507 24509 23836 24530 24531
refl 24504
law 24533
subst 24506 24498 23836 24532 24534
+ 1 24501
= 24502 24536
= 24500 1
* 5 161
= 24539 59
refl 6645
law 24541
subst 24540 163 7798 17596 24542
spec 7871 5 7872
subst 24538 6645 7808 24543 24544
refl 24499
law 24546
subst 24537 24497 7808 24545 24547
subst 24503 24504 24462 24535 24548
* 7868 25
+ 24500 7869
= 24550 24551
* 1760 8
* 1760 5
* 1760 1
+ 24554 24555
= 24553 24556
all 24557
spec 74 1057 2996
spec 24558 5 24559
spec 24552 1770 24560
subst 24496 24499 24462 24549 24561
refl 24493
law 24563
subst 24495 24487 24462 24562 24564
+ 1 24490
= 24491 24566
refl 24488
law 24568
subst 24567 24207 24197 24212 24569
subst 24492 24493 24463 24565 24570
* 24313 1
+ 59 7869
= 24572 24573
spec 79 1057 23321
spec 24574 23892 24575
subst 24461 24488 24463 24571 24576
subst 24461 24463 24318 24486 24577
refl 24458
law 24579
subst 24460 24452 24318 24578 24580
+ 1 24455
= 24456 24582
= 24454 1
* 51 1770
+ 251 24585
* 51 7819
+ 3107 24587
= 24588 1
+ 5 24585
+ 17 24587
= 24591 25
spec 56 1770 2996
refl 24590
law 24594
subst 24592 24585 1770 24593 24595
+ 1 24587
= 24588 24597
refl 24586
law 24599
subst 24598 251 5 3177 24600
subst 24589 24590 23892 24596 24601
* 51 25
+ 3107 55
= 24603 24604
spec 11579 5 11580
spec 24605 1770 24606
subst 24584 24586 23892 24602 24607
refl 24453
law 24609
subst 24583 24451 23892 24608 24610
subst 24457 24458 24319 24581 24611
* 24314 1
+ 55 24572
= 24613 24614
spec 11599 24310 11600
spec 24615 23892 24616
subst 24316 24453 24319 24612 24617
subst 24316 24319 24241 24450 24618
* 24311 554
* 24314 1641
= 24621 24613
refl 24620
law 24623
subst 24622 554 23892 24219 24624
* 1 1641
= 23832 24626
= 770 1
+ 24310 51
+ 24313 51
= 24630 1
+ 51 1057
+ 1 24632
+ 5 328
= 24634 11547
spec 34 1 2996
spec 33 51 24636
spec 24635 1057 24637
+ 1057 51
+ 1 24639
+ 7868 51
+ 5 24641
= 24642 8
+ 7868 1
+ 1 7868
= 24644 24645
spec 15 1057 2996
spec 24646 51 24647
refl 24640
law 24649
subst 24643 24639 24632 24648 24650
+ 24313 1
+ 5 24644
= 24652 24653
spec 22 1057 23200
spec 24654 51 24655
subst 24631 24640 24633 24651 24656
subst 24631 24633 24311 24638 24657
s 24310
= 1 24630
+ 24310 0
s 24661
+ 24313 0
s 24663
= 24664 208
add0 24310
law 24666
refl 24662
law 24668
subst 24665 24661 24310 24667 24669
addS 24310 0
law 24671
subst 24631 24662 24659 24670 24672
refl 24629
law 24674
subst 24660 24629 24659 24673 24675
= 770 208
= 672 1
* 18381 1
* 18423 5
= 24680 1
+ 55 370
+ 251 1544
= 24683 1
+ 1 370
+ 5 1544
= 24686 8
refl 24685
law 24688
subst 24687 370 1057 7877 24689
+ 1 1544
= 24683 24691
refl 24682
law 24693
subst 24692 55 1 10643 24694
subst 24684 24685 24310 24690 24695
* 18423 1
+ 55 1546
= 24697 24698
spec 11599 127 11600
spec 24699 1 24700
subst 24681 24682 24310 24696 24701
= 672 64
refl 417
law 24704
subst 24703 412 18381 24190 24705
subst 24678 24679 24310 24702 24706
refl 553
law 24708
subst 24677 417 24310 24707 24709
subst 24628 24659 24629 24676 24710
subst 24628 24629 24311 24658 24711
refl 555
law 24713
subst 24627 553 24311 24712 24714
subst 24309 24620 24312 24625 24715
subst 24309 24312 24241 24619 24716
refl 556
law 24718
subst 24308 555 24241 24717 24719
subst 23834 24242 23842 24307 24720
subst 23834 23842 560 24237 24721
gen 24722
gen 24723
gen 24724
gen 24725
mp 565 23831 24726
intro 24727
imp 532 22646
all 24729
imp 24730 89
all 24731
imp 24732 89
imp 219 24733
all 24734
spec 24734 1 2996
mp 107 24736 10791
intro 24737
imp 416 22646
all 24739
imp 24740 89
all 24741
imp 24742 89
imp 349 24743
imp 24734 24744
all 24745
imp 3022 543
all 24747
imp 24748 89
all 24749
imp 24750 89
imp 112 24751
ind 24734
s 14782
* 24754 1
* 271 0
s 24756
= 24755 24757
imp 24758 89
all 24759
imp 24760 89
imp 3022 24761
all 24762
spec 24749 0 2996
mp 24763 24764 3050
intro 24765
intro 24766
mp 24752 24753 24767
spec 21898 5 21899
mp 117 24769 21901
mp 349 24770 2996
mp 219 2996 24771
* 21396 17
s 24773
= 22656 24774
imp 24775 89
all 24776
imp 24777 89
imp 13894 24778
all 24779
imp 24780 89
all 24781
imp 24782 89
* 493 5
= 24784 22836
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
* 623 5
= 24791 22847
imp 24792 89
all 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
imp 1608 24798
imp 12165 24799
imp 21394 24800
imp 13951 24801
imp 14777 2889
imp 361 24803
all 24804
* 789 5
s 22872
= 24806 24807
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
imp 349 24814
imp 13881 24815
imp 24805 24816
imp 13980 24817
all 24818
imp 477 2609
imp 361 24820
all 24821
* 822 5
* 20697 1
s 24824
= 24823 24825
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
imp 349 24832
imp 488 24833
imp 24822 24834
imp 7509 24835
all 24836
all 24837
spec 509 127 2996
spec 24838 17 24839
spec 24819 17 24840
spec 24802 5 24841
mp 473 24842 2996
mp 484 24843 2996
mp 12161 24844 12201
mp 844 24845 2996
* 22977 17
s 24847
= 23005 24848
imp 24849 89
all 24850
imp 24851 89
imp 16905 24852
all 24853
imp 24854 89
all 24855
imp 24856 89
= 7 893
imp 24858 89
all 24859
imp 24860 89
* 21653 1
* 21684 17
s 24863
= 24862 24864
imp 24865 89
all 24866
imp 24867 89
imp 24861 24868
all 24869
imp 24870 89
all 24871
imp 24872 89
* 142 24848
+ 24874 17
* 22977 24875
s 24876
= 23005 24877
imp 24878 89
all 24879
imp 24880 89
imp 16905 24881
all 24882
* 17 22836
+ 24884 1
spec 24871 24885 2996
* 822 1
= 24887 5
imp 24888 89
all 24889
imp 24890 89
s 23078
* 22705 24892
* 127 24892
+ 24894 5
* 21396 24895
s 24896
= 1 24877
* 22977 1
s 24899
* 142 24900
+ 24901 1
* 22977 24902
s 24903
* 22979 24900
= 24904 24905
* 21684 1
s 24907
* 5 24908
+ 24909 1
* 21684 24910
s 24911
* 21684 5
s 24913
* 24914 24908
= 24912 24915
all 24916
spec 520 21396 2996
spec 24917 127 24918
spec 24906 5 24919
refl 24897
law 24921
subst 24898 24897 24893 24920 24922
imp 2548 89
* 22979 24848
= 23005 24925
imp 24926 89
all 24927
imp 24928 89
* 21684 285
s 24930
= 24887 24931
imp 24932 89
all 24933
imp 24934 89
* 24931 5
= 24887 24936
imp 24937 89
all 24938
imp 24939 89
imp 24935 24940
= 22929 17
imp 24942 89
all 24943
imp 24944 89
= 22929 69
imp 24946 89
all 24947
imp 24948 89
imp 24945 24949
all 24950
* 208 621
s 24952
spec 381 24953 2996
spec 24951 22705 24954
spec 24941 24892 24955
= 24862 24931
imp 24957 89
all 24958
imp 24959 89
imp 3104 24960
spec 24961 1 2996
spec 224 142 12937
spec 246 142 13895
mp 16905 24964 2996
mp 9635 24963 24965
mp 24924 24966 2996
mp 1649 24962 24967
mp 23009 24956 24968
mp 24929 2996 24969
intro 24970
* 21684 127
s 24972
* 24931 24973
= 24862 24974
imp 24975 89
all 24976
imp 24977 89
subst 1877 1 142 2996 3313
* 893 794
s 24980
* 24981 1
= 24982 5
imp 24983 89
all 24984
imp 24985 89
* 24892 22705
= 1 24925
* 22979 1
* 1 22979
= 24989 24990
spec 66 22705 2996
spec 24991 24892 24992
refl 24893
law 24994
subst 24988 24893 24987 24993 24995
* 20667 1
= 24997 24848
imp 24998 89
all 24999
imp 25000 89
= 24982 24973
imp 25002 89
all 25003
imp 25004 89
* 24973 5
= 24982 25006
imp 25007 89
all 25008
imp 25009 89
imp 25005 25010
* 1313 827
s 25012
* 25013 1
= 25014 17
imp 25015 89
all 25016
imp 25017 89
= 25014 69
imp 25019 89
all 25020
imp 25021 89
imp 25018 25022
all 25023
spec 381 20638 2996
spec 25024 24892 25025
spec 25011 22705 25026
* 20638 17
= 25028 24892
spec 24999 17 2996
mp 25029 25030 2996
intro 25031
mp 25001 25027 25032
subst 24986 24987 24893 24996 25033
subst 24978 142 1 24979 25034
mp 24929 2996 25035
intro 25036
mp 24924 24971 25037
intro 25038
dne 25039
subst 24891 24893 24897 24923 25040
intro 25041
gen 25042
mp 24883 24886 25043
intro 25044
mp 24873 2996 25045
intro 25046
gen 25047
mp 24787 2996 25048
intro 25049
dne 25050
mp 24857 2996 25051
intro 25052
gen 25053
mp 24790 24846 25054
intro 25055
dne 25056
mp 24783 2996 25057
intro 25058
gen 25059
mp 24732 24772 25060
intro 25061
dne 25062
intro 25063
intro 25064
gen 25065
mp 24746 24768 25066
mp 24735 24738 25067
intro 25068
intro 25069
gen 25070
gen 25071
mp 552 24728 25072
intro 25073
s 163
* 17 25075
+ 25076 5
* 127 25077
s 25078
= 25079 1
* 5 2013
* 1 25081
+ 2198 7824
+ 25082 25083
+ 51 25084
s 462
* 25086 25075
= 1 25087
= 25087 1
+ 51 7824
+ 51 2198
* 25090 25091
+ 51 1770
+ 51 7798
* 25093 25094
= 25095 1
+ 25082 7824
+ 25091 25097
* 5 23835
+ 25099 1770
+ 25094 25100
= 25101 1
+ 2198 25097
+ 51 25103
+ 7798 25100
+ 51 25105
= 25106 328
+ 25099 1
+ 7798 25108
+ 7798 1
+ 25099 25110
= 25109 25111
+ 1765 8
+ 1765 1
+ 5 25114
= 25113 25115
all 25116
spec 34 2198 2996
spec 25117 25082 25118
spec 25112 7824 25119
refl 25104
law 25121
subst 25107 25103 25084 25120 25122
+ 25094 1
+ 51 25110
= 25124 25125
spec 11549 2198 11550
spec 25126 25097 25127
subst 25102 25104 25085 25123 25128
* 51 25091
* 7824 25091
+ 25130 25131
* 51 25094
* 1770 25094
+ 25133 25134
= 25135 1
+ 25091 25131
+ 25094 25134
= 25138 25124
= 25134 1
+ 7824 25082
+ 1770 1
+ 1 1770
= 25142 25143
spec 15 7824 2996
spec 25144 25082 25145
* 7824 2198
+ 24127 25147
* 1770 51
* 1770 7798
+ 25149 25150
= 25151 1
+ 7824 25147
+ 1770 25150
= 25154 25142
= 25150 1
* 1 2013
* 5 25157
* 5 12003
* 17 25159
= 25160 1
* 64 2013
spec 7827 2013 7829
* 59 2013
* 69 12003
* 1 12003
= 25165 25166
refl 25164
law 25168
subst 25167 59 64 7837 25169
= 1 25165
spec 84 2013 7847
subst 25171 25164 25158 25172 25169
subst 25161 25164 25162 25170 25173
subst 25161 25162 25082 25163 25174
* 17 2198
* 5 25176
* 127 7798
* 17 25178
= 25179 70
= 25178 1
* 2198 17
spec 13735 17 13736
* 70 17
* 163 127
= 25185 1057
refl 25184
law 25187
subst 25186 70 2198 13373 25188
= 1 25185
spec 7844 17 13747
subst 25190 25184 25176 25191 25188
subst 25181 25184 25182 25189 25192
subst 25181 25182 25157 25183 25193
refl 25177
law 25195
subst 25180 25176 25157 25194 25196
spec 15665 2198 15666
subst 25156 25177 25158 25197 25198
subst 25156 25158 25082 25175 25199
refl 25153
law 25201
subst 25155 25147 25082 25200 25202
+ 1 25150
= 25151 25204
spec 53 7824 2996
refl 25148
law 25207
subst 25205 24127 7824 25206 25208
subst 25152 25153 25141 25203 25209
* 1770 328
+ 25149 13726
= 25211 25212
* 7819 8
+ 13727 13758
= 25214 25215
all 25216
spec 74 7824 2996
spec 25217 51 25218
spec 25213 2198 25219
subst 25140 25148 25141 25210 25220
subst 25140 25141 25097 25146 25221
refl 25137
law 25223
subst 25139 25131 25097 25222 25224
+ 1 25134
= 25135 25226
= 25133 1
* 51 2198
+ 1921 25229
* 51 7798
+ 1921 25231
= 25232 1
+ 51 25229
+ 51 25231
= 25235 328
spec 56 2198 2996
refl 25234
law 25238
subst 25236 25229 2198 25237 25239
+ 1 25231
= 25232 25241
refl 25230
law 25243
subst 25242 1921 51 11563 25244
subst 25233 25234 25091 25240 25245
spec 11575 2198 11581
subst 25228 25230 25091 25246 25247
refl 25132
law 25249
subst 25227 25130 25091 25248 25250
subst 25136 25137 25098 25225 25251
* 25093 1
+ 55 13726
= 25253 25254
spec 11599 7824 11600
spec 25255 25091 25256
subst 25096 25132 25098 25252 25257
subst 25096 25098 25085 25129 25258
* 25090 511
* 25093 25075
= 25261 25253
= 25075 1
+ 2198 51
+ 1 7798
= 25110 25265
spec 15 2198 2996
spec 25266 51 25267
s 2198
+ 7798 51
= 1 25270
= 25270 1
+ 2198 0
s 25273
+ 7798 0
s 25275
= 25276 208
add0 2198
law 25278
refl 25274
law 25280
subst 25277 25273 2198 25279 25281
addS 2198 0
law 25283
subst 25272 25274 25269 25282 25284
refl 25264
law 25286
subst 25271 25264 25269 25285 25287
= 25075 208
refl 511
law 25290
subst 25289 70 2198 13373 25291
subst 25263 25269 25264 25288 25292
subst 25263 25264 25091 25268 25293
refl 25260
law 25295
subst 25262 511 25091 25294 25296
* 1 25075
= 25087 25298
= 25086 1
+ 7824 51
spec 25144 51 25145
s 7824
+ 1770 51
= 1 25304
= 25304 1
+ 7824 0
s 25307
+ 1770 0
s 25309
= 25310 208
add0 7824
law 25312
refl 25308
law 25314
subst 25311 25307 7824 25313 25315
addS 7824 0
law 25317
subst 25306 25308 25303 25316 25318
refl 25301
law 25320
subst 25305 25301 25303 25319 25321
= 25086 208
refl 516
law 25324
subst 25323 69 7824 13262 25325
subst 25300 25303 25301 25322 25326
subst 25300 25301 25090 25302 25327
refl 517
law 25329
subst 25299 516 25090 25328 25330
subst 25089 25260 25092 25297 25331
subst 25089 25092 25085 25259 25332
subst 25088 517 25085 25333 25330
+ 25084 51
+ 7798 1770
+ 25099 25336
+ 25337 51
= 25338 1
+ 51 25083
+ 25082 25340
+ 25099 328
+ 51 25108
= 25342 25343
* 17 23855
+ 25345 8
+ 25345 1
+ 5 25347
= 25346 25348
all 25349
spec 34 25082 2996
spec 25350 51 25351
spec 25344 25083 25352
+ 25083 51
+ 25082 25354
+ 25336 51
+ 25099 25356
= 25357 25108
= 25356 1
+ 2198 25090
+ 7798 328
= 25361 25125
spec 25117 51 25118
spec 25362 7824 25363
+ 2198 25301
+ 7798 25304
= 25366 25110
refl 25365
law 25368
subst 25367 25301 25090 25302 25369
+ 25336 1
+ 7798 25142
= 25371 25372
+ 1765 5
+ 25374 1
= 25375 25113
all 25376
spec 23 2198 2996
spec 25377 7824 25378
spec 25373 51 25379
subst 25359 25365 25360 25370 25380
subst 25359 25360 25340 25364 25381
refl 25355
law 25383
subst 25358 25354 25340 25382 25384
+ 25337 1
+ 25099 25371
= 25386 25387
+ 25345 5
+ 25389 1
= 25390 25346
all 25391
spec 23 25082 2996
spec 25392 25083 25393
spec 25388 51 25394
subst 25339 25355 25341 25385 25395
subst 25339 25341 25085 25353 25396
s 25084
= 1 25338
+ 25084 0
s 25400
+ 25337 0
s 25402
= 25403 208
add0 25084
law 25405
refl 25401
law 25407
subst 25404 25400 25084 25406 25408
addS 25084 0
law 25410
subst 25339 25401 25398 25409 25411
refl 25335
law 25413
subst 25399 25335 25398 25412 25414
= 25079 208
= 25078 1
* 1 7824
+ 25418 5
+ 1 25419
* 17 25420
+ 7814 17
+ 5 25422
* 127 25423
= 25424 1
* 17 25419
+ 70 25426
* 127 25422
+ 163 25428
= 25429 1
+ 2198 25426
+ 7798 25428
= 25432 25110
= 25428 1
* 17 25418
+ 25435 69
* 127 7814
+ 25437 462
= 25438 1
+ 25082 69
+ 25099 462
= 25441 25108
refl 25440
law 25443
subst 25442 69 7824 13262 25444
+ 1 462
= 25438 25446
= 25437 1
* 17 7824
* 1 25449
* 5 24508
= 25451 59
= 24508 1
* 7824 17
spec 15665 17 15666
* 69 17
= 24514 1057
refl 25456
law 25458
subst 25457 69 7824 13262 25459
= 1 24514
spec 15675 17 15676
subst 25461 25456 25449 25462 25459
subst 25453 25456 25454 25460 25463
subst 25453 25454 25081 25455 25464
refl 25450
law 25466
subst 25452 25449 25081 25465 25467
* 2198 7824
spec 13735 7824 13736
* 70 7824
* 163 1770
= 25472 7817
refl 25471
law 25474
subst 25473 70 2198 13373 25475
= 1 25472
spec 7844 7824 13747
subst 25477 25471 25435 25478 25475
subst 25448 25471 25469 25476 25479
subst 25448 25469 25450 25470 25480
subst 25448 25450 25082 25468 25481
refl 25436
law 25483
subst 25447 25435 25082 25482 25484
subst 25439 25440 25097 25445 25485
+ 7814 1
* 127 25487
+ 25437 370
= 25488 25489
spec 24042 25418 24043
spec 25490 5 25491
subst 25434 25436 25097 25486 25492
refl 25431
law 25494
subst 25433 25426 25097 25493 25495
+ 1 25428
= 25429 25497
refl 25427
law 25499
subst 25498 70 2198 13373 25500
subst 25430 25431 25103 25496 25501
spec 24042 1 24043
spec 23264 25419 25503
subst 25425 25427 25103 25502 25504
subst 25425 25103 25084 25120 25505
= 25078 370
= 25077 1
+ 25419 1
+ 25422 5
= 25510 1
+ 25418 13
+ 7814 8
+ 5 25487
= 25513 25514
* 17 7819
+ 25516 8
+ 25516 1
+ 5 25518
= 25517 25519
all 25520
spec 34 25418 2996
spec 25521 1 25522
spec 25515 5 25523
+ 25418 8
+ 7814 18
= 25526 25487
refl 25525
law 25528
subst 25527 8 13 16374 25529
+ 25422 1
+ 7814 25
= 25531 25532
+ 25516 5
+ 25534 1
= 25535 25517
all 25536
spec 23 25418 2996
spec 25537 5 25538
spec 25533 1 25539
subst 25511 25525 25512 25530 25540
subst 25511 25512 25420 25524 25541
= 25077 13
= 25076 1
* 5 25091
* 17 25094
= 25546 1
+ 5 25418
spec 3154 25418 3155
* 5 2198
+ 12731 25550
* 17 7798
+ 13287 25552
= 25553 1
+ 5 25550
+ 17 25552
= 25556 25
= 25552 1
* 64 17
spec 7827 17 7829
* 59 17
* 69 127
= 25562 1057
refl 25561
law 25564
subst 25563 59 64 7837 25565
= 1 25562
spec 84 17 7847
subst 25567 25561 25550 25568 25565
subst 25558 25561 25559 25566 25569
subst 25558 25559 25418 25560 25570
refl 25555
law 25572
subst 25557 25550 25418 25571 25573
+ 1 25552
= 25553 25575
refl 25551
law 25577
subst 25576 12731 5 11989 25578
subst 25554 25555 25548 25574 25579
spec 23280 2198 23281
subst 25547 25551 25548 25580 25581
subst 25547 25548 25419 25549 25582
= 25076 70
refl 512
law 25585
subst 25584 511 25091 25294 25586
subst 25544 25545 25419 25583 25587
refl 513
law 25589
subst 25543 512 25419 25588 25590
subst 25508 25509 25420 25542 25591
refl 514
law 25593
subst 25507 513 25420 25592 25594
subst 25417 25421 25084 25506 25595
refl 515
law 25597
subst 25416 514 25084 25596 25598
subst 25080 25398 25335 25415 25599
subst 25080 25335 25085 25397 25600
subst 25080 25085 517 25334 25601
gen 25602
gen 25603
gen 25604
mp 521 25074 25605
intro 25606
* 20023 5
* 20638 1
s 25609
= 25608 25610
imp 25611 89
all 25612
imp 25613 89
imp 25614 89
all 25615
imp 25616 89
= 58 285
imp 25618 89
all 25619
spec 21393 208 2996
spec 356 1 2996
mp 356 25621 25622
spec 13902 127 13903
+ 208 5
= 25625 17
spec 530 5 2996
+ 6 17
= 25628 1
+ 51 13
+ 183 5
= 1 25631
= 25631 1
+ 18379 5
= 25634 1
+ 51 18
= 25636 328
refl 11547
law 25638
subst 25637 8 13 16374 25639
+ 18379 1
+ 51 25
= 25641 25642
spec 11549 5 11550
spec 25643 1 25644
subst 25635 11547 25630 25640 25645
= 25631 13
refl 7
law 25648
subst 25647 6 3150 3184 25649
subst 25633 11546 25630 25646 25650
subst 25632 7 25630 25651 25649
+ 328 5
spec 11548 5 12718
= 25628 42
refl 25625
law 25656
subst 25655 208 328 10720 25657
subst 25629 25653 25630 25654 25658
subst 25629 25630 7 25652 25659
subst 25629 7 17 2996 25660
mp 25626 25627 25661
intro 25662
mp 532 25624 25663
mp 12066 25664 2996
mp 1608 25623 25665
* 21535 5
s 24997
= 25667 25668
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
all 25673
imp 25674 89
* 20023 1
* 20022 20022
* 20022 25677
s 25678
= 25676 25679
imp 25680 89
all 25681
= 328 20022
imp 25683 89
all 25684
imp 25685 89
spec 460 489 2996
= 328 672
imp 25688 89
all 25689
imp 25690 89
imp 361 25691
imp 14733 25692
spec 368 183 2996
spec 25693 285 25694
mp 14729 25695 22814
mp 13980 25696 2996
mp 25686 25687 25697
* 667 794
s 25699
* 25700 5
s 24982
= 25701 25702
imp 25703 89
all 25704
imp 25705 89
imp 25706 89
all 25707
imp 25708 89
* 322 21534
* 12338 25710
+ 25711 5
* 21535 25712
= 25713 25668
imp 25714 89
all 25715
imp 25716 89
* 412 20022
* 14808 25718
+ 25719 1
spec 25707 25720 2996
* 20023 25720
* 20638 25719
s 25723
= 25722 25724
spec 25715 25719 2996
= 25713 1
* 20023 25719
+ 25728 25676
* 21535 25711
+ 25730 25667
= 25731 1
+ 25728 25679
* 21534 21534
* 21534 25734
s 25735
+ 25730 25736
= 25737 1
* 622 25719
s 25739
+ 25728 25740
* 20576 25711
s 25742
+ 25730 25743
= 25744 1
+ 20023 622
* 25746 25719
s 25747
+ 21535 20576
* 25749 25711
s 25750
* 1 25711
s 25752
= 25751 25753
= 1 20667
= 20667 1
+ 412 183
* 25757 621
s 25758
+ 322 412
* 25760 628
s 25761
= 25762 1
+ 20022 622
s 25764
= 1 25749
+ 21535 1
+ 21534 1
s 25768
= 25767 25769
spec 11 20022 2996
spec 25770 622 25771
refl 25746
law 25773
subst 25766 25746 25765 25772 25774
= 25762 208
* 25760 1
+ 675 417
= 25777 25778
+ 667 5
* 25780 1
+ 22117 59
= 25781 25782
all 25783
spec 80 412 2996
spec 25784 183 25785
spec 25779 621 25786
refl 25759
law 25788
subst 25776 25758 25764 25787 25789
subst 25763 25765 25746 25775 25790
s 11071
= 20667 25792
+ 412 17
s 25794
= 1 25760
addS 412 17
law 25797
refl 25757
law 25799
subst 25796 25757 25795 25798 25800
= 667 208
+ 322 127
= 1 25803
refl 25794
law 25805
subst 25804 25794 142 2996 25806
refl 322
law 25808
subst 25802 142 25794 25807 25809
subst 23408 25795 25757 25801 25810
refl 20638
law 25812
subst 25793 322 25757 25811 25813
subst 25756 25759 25746 25791 25814
subst 25755 20638 25746 25815 25813
refl 25748
law 25817
subst 25754 25746 20638 25816 25818
+ 25728 25739
s 25820
+ 25730 25742
s 25822
= 25823 208
= 1 25750
* 25749 1
* 21535 1
* 20576 1
+ 25827 25828
= 25826 25829
+ 25700 5
* 25831 1
* 25700 1
+ 25833 59
= 25832 25834
all 25835
spec 80 20023 2996
spec 25836 622 25837
spec 25830 25719 25838
refl 25747
law 25840
subst 25825 25747 25820 25839 25841
refl 25821
law 25843
subst 25824 25820 25747 25842 25844
addS 25728 25739
law 25846
subst 25745 25821 25748 25845 25847
subst 25745 25748 25724 25819 25848
+ 25730 208
= 25737 25850
= 1 25742
= 25742 1
* 183 14808
* 621 25718
* 25854 25855
* 628 25710
* 1 25857
= 25858 25735
* 412 12338
= 1 25860
= 25860 1
* 412 14794
* 322 12329
= 25864 675
refl 25863
law 25866
subst 25865 14794 621 2996 25867
+ 7814 7798
+ 7824 25869
+ 5 25870
= 1 25864
= 25864 1
+ 5 7824
* 18381 25874
* 18423 23837
= 25876 1
+ 25874 25869
+ 23837 1
+ 17 25142
= 25879 25880
spec 23158 7824 23159
spec 25881 25869 25882
* 51 25874
* 127 25874
+ 25884 25885
* 51 23837
* 142 23837
+ 25887 25888
= 25889 1
+ 25874 25885
+ 23837 25888
= 25892 25879
= 25888 1
+ 7798 7814
+ 1 1765
= 25114 25896
spec 15 7798 2996
spec 25897 7814 25898
* 127 7824
+ 163 25900
* 142 1770
+ 161 25902
= 25903 1
+ 7798 25900
+ 1765 25902
= 25906 25114
= 25902 1
* 5 462
* 17 1640
= 25910 70
refl 25909
law 25912
subst 25911 462 1770 7863 25913
* 7798 17
spec 7901 17 7902
* 163 17
* 161 127
= 25918 1057
refl 25917
law 25920
subst 25919 163 7798 17596 25921
= 1 25918
spec 17602 17 17603
subst 25923 25917 25900 25924 25921
subst 25908 25917 25915 25922 25925
subst 25908 25915 25909 25916 25926
subst 25908 25909 7814 25914 25927
refl 25905
law 25929
subst 25907 25900 7814 25928 25930
+ 1 25902
= 25903 25932
refl 25901
law 25934
subst 25933 163 7798 17596 25935
subst 25904 25905 25895 25931 25936
* 142 25
+ 161 1546
= 25938 25939
* 285 8
+ 1512 1300
= 25941 25942
all 25943
spec 74 127 2996
spec 25944 5 25945
spec 25940 7824 25946
subst 25894 25901 25895 25937 25947
subst 25894 25895 25869 25899 25948
refl 25891
law 25950
subst 25893 25885 25869 25949 25951
+ 1 25888
= 25889 25953
= 25887 1
* 51 7824
+ 251 25956
+ 3107 24585
= 25958 1
+ 5 25956
+ 17 24585
= 25961 25
spec 56 7824 2996
refl 25960
law 25964
subst 25962 25956 7824 25963 25965
+ 1 24585
= 25958 25967
refl 25957
law 25969
subst 25968 251 5 3177 25970
subst 25959 25960 25874 25966 25971
spec 24605 7824 24606
subst 25955 25957 25874 25972 25973
refl 25886
law 25975
subst 25954 25884 25874 25974 25976
subst 25890 25891 25878 25952 25977
spec 24699 25874 24700
subst 25877 25886 25878 25978 25979
subst 25877 25878 25871 25883 25980
* 18381 14794
* 18423 12329
= 25983 24697
= 12329 1
* 18379 5
* 18381 17
= 25987 1
+ 251 69
+ 3107 462
= 25990 1
+ 5 69
+ 17 462
= 25993 25
refl 25992
law 25995
subst 25994 69 7824 13262 25996
= 25990 25446
refl 25989
law 25999
subst 25998 251 5 3177 26000
subst 25991 25992 25874 25997 26001
= 24679 24682
spec 11599 17 11600
spec 26003 5 26004
subst 25988 25989 25874 26002 26005
= 12329 2198
refl 14794
law 26008
subst 26007 183 18379 18414 26009
subst 25985 25986 25874 26006 26010
refl 25982
law 26012
subst 25984 14794 25874 26011 26013
* 1 12329
= 25864 26015
subst 26016 412 18381 24190 25867
subst 25873 25982 25875 26014 26017
subst 25873 25875 25871 25981 26018
subst 25872 25863 25871 26019 25867
+ 5 7798
* 18379 26021
+ 17 1765
* 18381 26023
= 26024 1
+ 7824 7814
+ 26021 26026
+ 1770 25516
+ 26023 26028
= 26029 1
+ 7798 26026
+ 5 26031
+ 1765 26028
+ 17 26033
= 26034 25
= 26033 1
+ 7824 25895
+ 1765 25516
+ 1770 26038
= 26039 25142
refl 26037
law 26041
subst 26040 25895 25869 25899 26042
+ 1765 25142
+ 1770 25114
= 26044 26045
+ 901 8
+ 901 1
+ 5 26048
= 26047 26049
all 26050
spec 34 7798 2996
spec 26051 7824 26052
spec 26046 7814 26053
subst 26036 26037 25870 26043 26054
refl 26032
law 26056
subst 26035 26031 25870 26055 26057
+ 26023 1
+ 17 25114
= 26059 26060
spec 23158 7798 23159
spec 26061 26026 26062
subst 26030 26032 25871 26058 26063
* 51 26021
* 17 26021
+ 26065 26066
* 51 26023
* 127 26023
+ 26068 26069
= 26070 1
+ 26021 26066
+ 26023 26069
= 26073 26059
= 26069 1
+ 69 25552
* 127 1765
+ 462 26077
= 26078 1
+ 7824 25552
+ 1770 26077
= 26081 25142
= 26077 1
* 7824 127
spec 15665 127 15666
* 462 142
= 26086 7860
refl 25562
law 26088
subst 26087 69 7824 13262 26089
= 1 26086
spec 15675 127 15676
subst 26091 25562 25552 26092 26089
subst 26083 25562 26084 26090 26093
subst 26083 26084 7814 26085 26094
refl 26080
law 26096
subst 26082 25552 7814 26095 26097
+ 1 26077
= 26078 26099
refl 26076
law 26101
subst 26100 69 7824 13262 26102
subst 26079 26080 26026 26098 26103
* 127 25
+ 462 370
= 26105 26106
spec 24042 5 24043
spec 26107 7798 26108
subst 26075 26076 26026 26104 26109
refl 26072
law 26111
subst 26074 26066 26026 26110 26112
+ 1 26069
= 26070 26114
= 26068 1
+ 251 25231
* 51 1765
+ 3107 26118
= 26119 1
+ 5 25231
+ 17 26118
= 26122 25
spec 56 7798 2996
refl 26121
law 26125
subst 26123 25231 7798 26124 26126
+ 1 26118
= 26119 26128
refl 26117
law 26130
subst 26129 251 5 3177 26131
subst 26120 26121 26021 26127 26132
spec 24605 7798 24606
subst 26116 26117 26021 26133 26134
refl 26067
law 26136
subst 26115 26065 26021 26135 26137
subst 26071 26072 26027 26113 26138
spec 26003 26021 26004
subst 26025 26067 26027 26139 26140
subst 26025 26027 25871 26064 26141
* 18379 14808
* 18381 12338
= 26144 24679
= 12338 1
* 18381 5
* 18423 17
= 26148 1
+ 251 163
+ 3107 161
= 26151 1
+ 5 163
+ 17 161
= 26154 25
refl 26153
law 26156
subst 26155 163 7798 17596 26157
+ 1 161
= 26151 26159
refl 26150
law 26161
subst 26160 251 5 3177 26162
subst 26152 26153 26021 26158 26163
spec 24699 5 24700
subst 26149 26150 26021 26164 26165
= 12338 2198
refl 14808
law 26168
subst 26167 412 18381 24190 26169
subst 26146 26147 26021 26166 26170
refl 26143
law 26172
subst 26145 14808 26021 26171 26173
* 1 12338
= 25860 26175
refl 25854
law 26177
subst 26176 183 18379 18414 26178
subst 25862 26143 26022 26174 26179
subst 25862 26022 25871 26142 26180
subst 25862 25871 25863 26020 26181
subst 25862 25863 20022 25868 26182
subst 25861 25854 20022 26183 26178
* 21534 1
= 26185 25735
= 1 25857
= 25857 1
* 621 412
* 26189 20022
* 628 322
* 26191 21534
* 1 21534
= 26192 26193
spec 11072 412 11073
refl 26190
law 26196
subst 26194 26189 20022 26195 26197
= 1 26192
* 26191 1
* 628 675
= 26200 26201
spec 11099 412 11100
spec 26202 20022 26203
subst 26199 26190 25855 26204 26197
subst 26188 26190 25677 26198 26205
refl 25855
law 26207
subst 26187 25855 25677 26206 26208
refl 25678
law 26210
subst 26186 25677 25855 26209 26211
subst 25859 20022 25854 26184 26212
* 12338 1
* 20576 26214
* 25860 2664
= 26215 26216
* 20622 59
* 672 3668
= 26218 26219
all 26220
* 11806 59
* 1030 70
= 26222 26223
all 26224
all 26225
spec 468 183 2996
spec 26226 621 26227
spec 26221 14808 26228
spec 26217 25718 26229
subst 25853 25856 25678 26213 26230
refl 25739
law 26232
subst 25852 25739 25678 26231 26233
refl 25733
law 26235
subst 25851 25678 25739 26234 26236
subst 25738 25741 25724 25849 26237
+ 25730 1
= 25731 26239
refl 25729
law 26241
subst 26240 25676 25679 2996 26242
subst 25732 25733 25724 26238 26243
+ 25711 1
* 21535 26245
+ 25730 25827
= 26246 26247
* 25700 8
+ 25701 25833
= 26249 26250
all 26251
spec 74 20023 2996
spec 26252 25719 26253
spec 26248 1 26254
subst 25727 25729 25724 26244 26255
mp 25725 25726 26256
intro 26257
mp 25717 25721 26258
intro 26259
mp 25709 2996 26260
intro 26261
gen 26262
mp 25682 25698 26263
intro 26264
dne 26265
mp 25675 2996 26266
intro 26267
gen 26268
mp 25620 25666 26269
intro 26270
dne 26271
mp 25617 2996 26272
intro 26273
gen 26274
mp 348 2996 26275
intro 26276
dne 26277
intro 26278
intro 26279
intro 26280
intro 26281
gen 26282
gen 26283
gen 26284
gen 26285
mp 510 25607 26286
intro 26287
* 1640 69
= 26289 1
* 127 83
* 127 69
* 142 26292
= 26293 1
* 127 7826
* 161 163
= 1 26296
spec 17602 70 17603
refl 464
law 26299
subst 26297 464 26295 26298 26300
= 26293 1546
= 26292 1
* 17 163
= 1 26304
= 26304 1
= 26304 70
refl 7826
law 26308
subst 26307 70 2198 13373 26309
subst 26306 25550 25418 25571 26310
subst 26305 7826 25418 26311 26309
* 17 64
= 25900 1
= 25909 59
refl 2760
law 26316
subst 26315 69 7824 13262 26317
* 2198 5
spec 13735 5 13736
* 70 5
= 25917 2198
refl 26321
law 26323
subst 26322 70 2198 13373 26324
= 1 25917
spec 7844 5 13747
subst 26326 26321 26313 26327 26324
subst 26314 26321 26319 26325 26328
subst 26314 26319 2760 26320 26329
subst 26314 2760 25418 26318 26330
= 26292 370
refl 83
law 26333
subst 26332 59 64 7837 26334
subst 26303 26313 25418 26331 26335
subst 26303 25418 7826 26312 26336
refl 26291
law 26338
subst 26302 83 7826 26337 26339
subst 26294 26295 464 26301 26340
spec 24522 59 24523
subst 26290 26291 464 26341 26342
gen 26343
gen 26344
gen 26345
gen 26346
mp 469 26288 26347
intro 26348
* 17 2013
s 26350
= 14797 26351
imp 26352 89
all 26353
imp 26354 89
s 59
* 6 26356
= 26357 455
spec 26353 26356 2996
s 64
* 208 26360
* 1 11792
s 26362
= 26361 26363
* 6 5
s 26365
* 12605 26366
= 26367 1
+ 11792 26362
+ 11792 26369
+ 11792 26370
+ 1 26371
+ 1 26372
+ 1 26373
+ 51 26374
+ 51 26375
* 208 12285
s 26377
* 6 1935
s 26379
= 1 26380
= 26380 1
+ 26375 51
+ 453 454
+ 453 26384
+ 453 26385
+ 5 26386
+ 5 26387
+ 5 26388
+ 51 26389
+ 26390 51
= 26391 1
+ 26374 51
+ 51 26393
+ 26389 51
+ 51 26395
= 26396 328
= 26395 1
+ 51 26373
+ 1 26399
spec 24635 26373 24637
+ 26373 51
+ 1 26402
+ 26388 51
+ 5 26404
= 26405 8
= 26404 1
+ 51 26372
+ 1 26408
spec 24635 26372 24637
+ 26372 51
+ 1 26411
+ 26387 51
+ 5 26413
= 26414 8
= 26413 1
+ 51 26371
+ 1 26417
spec 24635 26371 24637
+ 26371 51
+ 1 26420
+ 26386 51
+ 5 26422
= 26423 8
= 26422 1
+ 51 26370
+ 11792 26426
+ 453 328
= 26428 12827
spec 12818 51 12819
spec 26429 26370 26430
+ 26370 51
+ 11792 26432
+ 26385 51
+ 453 26434
= 26435 1941
= 26434 1
+ 51 26369
+ 11792 26438
spec 26429 26369 26430
+ 26369 51
+ 11792 26441
+ 26384 51
+ 453 26443
= 26444 1941
= 26443 1
+ 51 26362
+ 11792 26447
spec 26429 26362 26430
+ 26362 51
+ 11792 26450
+ 454 51
+ 453 26452
= 26453 1941
+ 454 1
+ 1 454
= 26455 26456
spec 15 26362 2996
spec 26457 51 26458
refl 26451
law 26460
subst 26454 26450 26447 26459 26461
+ 26384 1
+ 453 26455
= 26463 26464
+ 2013 5
+ 26466 1
= 26467 12815
all 26468
spec 23 11792 2996
spec 26469 26362 26470
spec 26465 51 26471
subst 26446 26451 26448 26462 26472
subst 26446 26448 26438 26449 26473
refl 26442
law 26475
subst 26445 26441 26438 26474 26476
+ 26385 1
+ 453 26463
= 26478 26479
spec 26469 26369 26470
spec 26480 51 26481
subst 26437 26442 26439 26477 26482
subst 26437 26439 26426 26440 26483
refl 26433
law 26485
subst 26436 26432 26426 26484 26486
+ 26386 1
+ 453 26478
= 26488 26489
spec 26469 26370 26470
spec 26490 51 26491
subst 26425 26433 26427 26487 26492
subst 26425 26427 26417 26431 26493
refl 26421
law 26495
subst 26424 26420 26417 26494 26496
+ 26387 1
+ 5 26488
= 26498 26499
spec 22 26371 23200
spec 26500 51 26501
subst 26416 26421 26418 26497 26502
subst 26416 26418 26408 26419 26503
refl 26412
law 26505
subst 26415 26411 26408 26504 26506
+ 26388 1
+ 5 26498
= 26508 26509
spec 22 26372 23200
spec 26510 51 26511
subst 26407 26412 26409 26507 26512
subst 26407 26409 26399 26410 26513
refl 26403
law 26515
subst 26406 26402 26399 26514 26516
+ 26389 1
+ 5 26508
= 26518 26519
spec 22 26373 23200
spec 26520 51 26521
subst 26398 26403 26400 26517 26522
subst 26398 26400 26375 26401 26523
refl 26394
law 26525
subst 26397 26393 26375 26524 26526
+ 26390 1
+ 51 26518
= 26528 26529
spec 11549 26374 11550
spec 26530 51 26531
subst 26392 26394 26376 26527 26532
s 26375
= 1 26391
+ 26375 0
s 26536
+ 26390 0
s 26538
= 26539 208
add0 26375
law 26541
refl 26537
law 26543
subst 26540 26536 26375 26542 26544
addS 26375 0
law 26546
subst 26392 26537 26534 26545 26547
refl 26383
law 26549
subst 26535 26383 26534 26548 26550
= 26380 208
= 26379 1
* 328 12712
+ 5 453
+ 5 26555
+ 51 26556
* 3150 26557
= 26558 1
+ 1 26370
+ 12712 26560
+ 5 26385
+ 26557 26562
= 26563 1
+ 12711 26560
+ 51 26565
+ 26556 26562
+ 51 26567
= 26568 328
= 26567 1
+ 12710 26560
+ 1 26571
+ 26555 26562
+ 5 26573
= 26574 8
= 26573 1
+ 11792 26560
+ 1 26577
+ 453 26562
+ 5 26579
= 26580 8
spec 12814 26370 12820
refl 26578
law 26583
subst 26581 26577 26372 26582 26584
+ 26555 1
= 26586 12813
spec 22 11792 23200
spec 26587 26560 26588
subst 26576 26578 26373 26585 26589
refl 26572
law 26591
subst 26575 26571 26373 26590 26592
+ 26556 1
+ 5 26586
= 26594 26595
spec 22 12710 23200
spec 26596 26560 26597
subst 26570 26572 26374 26593 26598
refl 26566
law 26600
subst 26569 26565 26374 26599 26601
+ 26557 1
+ 51 26594
= 26603 26604
spec 11549 12711 11550
spec 26605 26560 26606
subst 26564 26566 26375 26602 26607
* 51 12712
* 1 12712
+ 26609 26610
* 51 26557
* 5 26557
+ 26612 26613
= 26614 1
+ 12712 26610
+ 26557 26613
= 26617 26603
= 26613 1
* 1 12711
+ 52 26620
* 5 26556
+ 12731 26622
= 26623 1
+ 1 26620
+ 5 26622
= 26626 8
= 26622 1
* 1 12710
+ 11792 26629
* 5 26555
+ 453 26631
= 26632 1941
* 5 8
+ 453 59
= 26634 26635
spec 73 1 12742
spec 26636 11792 26637
refl 26630
law 26639
subst 26633 26629 26369 26638 26640
spec 26636 12710 26637
subst 26628 26630 26370 26641 26642
refl 26625
law 26644
subst 26627 26620 26370 26643 26645
+ 1 26622
= 26623 26647
refl 26621
law 26649
subst 26648 52 1 12735 26650
subst 26624 26625 26560 26646 26651
spec 12741 12711 12743
subst 26619 26621 26560 26652 26653
refl 26616
law 26655
subst 26618 26610 26560 26654 26656
+ 1 26613
= 26614 26658
= 26612 1
* 51 12711
+ 1921 26661
* 51 26556
+ 1921 26663
= 26664 1
+ 51 26661
+ 51 26663
= 26667 328
= 26663 1
* 51 12710
+ 55 26670
* 51 26555
+ 251 26672
= 26673 1
+ 1 26670
+ 5 26672
= 26676 8
= 26672 1
* 51 11792
+ 55 26679
* 51 453
+ 251 26681
= 26682 1
+ 1 26679
+ 5 26681
= 26685 8
spec 56 11792 2996
refl 26684
law 26688
subst 26686 26679 11792 26687 26689
+ 1 26681
= 26682 26691
refl 26680
law 26693
subst 26692 55 1 10643 26694
subst 26683 26684 12710 26690 26695
spec 11579 1 11580
spec 11578 11792 26697
subst 26678 26680 12710 26696 26698
refl 26675
law 26700
subst 26677 26670 12710 26699 26701
+ 1 26672
= 26673 26703
refl 26671
law 26705
subst 26704 55 1 10643 26706
subst 26674 26675 12711 26702 26707
spec 11578 12710 26697
subst 26669 26671 12711 26708 26709
refl 26666
law 26711
subst 26668 26661 12711 26710 26712
+ 1 26663
= 26664 26714
refl 26662
law 26716
subst 26715 1921 51 11563 26717
subst 26665 26666 12712 26713 26718
spec 11575 12711 11581
subst 26660 26662 12712 26719 26720
refl 26611
law 26722
subst 26659 26609 12712 26721 26723
subst 26615 26616 26561 26657 26724
spec 11598 12712 12772
subst 26559 26611 26561 26725 26726
subst 26559 26561 26375 26608 26727
* 328 12285
* 3150 1935
= 26730 11596
refl 26729
law 26732
subst 26731 12285 12712 12788 26733
* 1 1935
= 26379 26735
refl 26377
law 26737
subst 26736 208 328 10720 26738
subst 26553 26729 26554 26734 26739
subst 26553 26554 26375 26728 26740
refl 26378
law 26742
subst 26552 26377 26375 26741 26743
subst 26382 26534 26383 26551 26744
subst 26382 26383 26376 26533 26745
subst 26381 26378 26376 26746 26743
+ 51 12710
* 11544 26748
+ 51 3150
+ 51 26555
* 26750 26751
= 26752 1
+ 1 26560
+ 51 26754
+ 26748 26755
+ 5 26562
+ 51 26757
+ 26751 26758
= 26759 1
+ 12710 26755
+ 51 26761
+ 26555 26758
+ 51 26763
= 26764 328
= 26763 1
+ 11792 26755
+ 1 26767
+ 453 26758
+ 5 26769
= 26770 8
= 26769 1
+ 11792 26754
+ 51 26773
+ 453 26757
+ 51 26775
= 26776 328
= 26775 1
spec 12814 26560 12820
subst 26778 26578 26373 26585 26779
refl 26774
law 26781
subst 26777 26773 26373 26780 26782
spec 26429 26754 26430
subst 26772 26774 26399 26783 26784
refl 26768
law 26786
subst 26771 26767 26399 26785 26787
spec 26587 26755 26588
subst 26766 26768 26400 26788 26789
subst 26766 26400 26375 26401 26790
refl 26762
law 26792
subst 26765 26761 26375 26791 26793
+ 26751 1
+ 51 26586
= 26795 26796
spec 11549 12710 11550
spec 26797 26755 26798
subst 26760 26762 26376 26794 26799
* 51 26748
* 328 26748
+ 26801 26802
* 51 26751
* 3150 26751
+ 26804 26805
= 26806 1
+ 26748 26802
+ 26751 26805
= 26809 26795
= 26805 1
+ 1 26369
+ 26748 26812
+ 5 26384
+ 26751 26814
= 26815 1
+ 12710 26812
+ 51 26817
+ 26555 26814
+ 51 26819
= 26820 328
= 26819 1
+ 11792 26812
+ 1 26823
+ 453 26814
+ 5 26825
= 26826 8
spec 12814 26369 12820
refl 26824
law 26829
subst 26827 26823 26560 26828 26830
spec 26587 26812 26588
subst 26822 26824 26754 26831 26832
refl 26818
law 26834
subst 26821 26817 26754 26833 26835
spec 26797 26812 26798
subst 26816 26818 26755 26836 26837
* 1 26748
+ 26801 26839
* 5 26751
+ 26804 26841
= 26842 1
+ 26748 26839
+ 26751 26841
= 26845 26795
= 26841 1
+ 52 26629
+ 12731 26631
= 26849 1
+ 1 26629
+ 5 26631
= 26852 8
refl 26851
law 26854
subst 26853 26629 26369 26638 26855
+ 1 26631
= 26849 26857
refl 26848
law 26859
subst 26858 52 1 12735 26860
subst 26850 26851 26812 26856 26861
spec 12741 12710 12743
subst 26847 26848 26812 26862 26863
refl 26844
law 26865
subst 26846 26839 26812 26864 26866
+ 1 26841
= 26842 26868
= 26804 1
+ 1921 26670
+ 1921 26672
= 26872 1
+ 51 26670
+ 51 26672
= 26875 328
refl 26874
law 26877
subst 26876 26670 12710 26699 26878
= 26872 26703
refl 26871
law 26881
subst 26880 1921 51 11563 26882
subst 26873 26874 26748 26879 26883
spec 11575 12710 11581
subst 26870 26871 26748 26884 26885
refl 26840
law 26887
subst 26869 26801 26748 26886 26888
subst 26843 26844 26813 26867 26889
spec 11598 26748 12772
subst 26811 26840 26813 26890 26891
subst 26811 26813 26755 26838 26892
refl 26808
law 26894
subst 26810 26802 26755 26893 26895
+ 1 26805
= 26806 26897
refl 26803
law 26899
subst 26898 26801 26748 26886 26900
subst 26807 26808 26756 26896 26901
* 26750 1
+ 55 11596
= 26903 26904
spec 11599 328 11600
spec 26905 26748 26906
subst 26753 26803 26756 26902 26907
subst 26753 26756 26376 26800 26908
* 208 1
s 26910
* 11544 26911
* 26750 26366
= 26913 26903
= 26366 1
+ 12710 51
+ 26555 51
= 26917 1
+ 1 12790
spec 24635 11792 24637
+ 1 12835
+ 5 12837
= 26922 8
refl 26921
law 26924
subst 26923 12835 12790 12836 26925
spec 26587 51 26588
subst 26918 26921 26919 26926 26927
subst 26918 26919 26748 26920 26928
s 12710
= 1 26917
+ 12710 0
s 26932
+ 26555 0
s 26934
= 26935 208
add0 12710
law 26937
refl 26933
law 26939
subst 26936 26932 12710 26938 26940
addS 12710 0
law 26942
subst 26918 26933 26930 26941 26943
refl 26916
law 26945
subst 26931 26916 26930 26944 26946
= 26366 208
= 26365 1
* 328 1
* 3150 5
= 26951 1
+ 55 11792
+ 251 453
= 26954 12733
refl 26953
law 26956
subst 26955 55 1 10643 26957
spec 11598 1 12772
subst 26952 26953 12710 26958 26959
= 26365 64
refl 26910
law 26962
subst 26961 208 328 10720 26963
subst 26949 26950 12710 26960 26964
refl 26911
law 26966
subst 26948 26910 12710 26965 26967
subst 26915 26930 26916 26947 26968
subst 26915 26916 26748 26929 26969
refl 26912
law 26971
subst 26914 26911 26748 26970 26972
* 1 26366
= 26367 26974
s 208
= 12605 1
+ 328 51
+ 3150 51
= 26979 1
+ 51 10694
+ 51 3153
= 26982 328
refl 26981
law 26984
subst 26983 10694 328 10696 26985
spec 11548 51 12718
subst 26980 26981 11544 26986 26987
s 328
= 1 26979
+ 328 0
s 26991
+ 3150 0
s 26993
= 26994 208
add0 328
law 26996
refl 26992
law 26998
subst 26995 26991 328 26997 26999
addS 328 0
law 27001
subst 26980 26992 26989 27000 27002
refl 26978
law 27004
subst 26990 26978 26989 27003 27005
= 12605 208
refl 26976
law 27008
subst 27007 208 328 10720 27009
subst 26977 26989 26978 27006 27010
subst 26977 26978 11544 26988 27011
* 26976 26911
refl 27013
law 27014
subst 26975 26976 11544 27012 27015
subst 26368 26912 26749 26973 27016
subst 26368 26749 26376 26909 27017
subst 26368 26376 26378 26747 27018
subst 26364 208 5 16878 27019
mp 26358 26359 27020
intro 27021
mp 26355 2996 27022
intro 27023
gen 27024
mp 211 16871 27025
intro 27026
dne 27027
intro 27028
gen 27029
mp 461 26349 27030
intro 27031
spec 213 1 2996
mp 207 27033 15049
intro 27034
gen 27035
mp 452 27032 27036
intro 27037
imp 439 89
all 27039
= 21919 17
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
imp 720 27045
imp 27046 89
imp 27047 89
all 27048
imp 27049 89
* 208 5
spec 429 27051 2996
spec 27050 17 27052
imp 728 89
all 27054
imp 27055 89
spec 27054 1 2996
imp 21926 728
* 490 1
+ 27059 5
= 27060 621
imp 27061 89
all 27062
imp 27063 89
imp 27064 89
imp 19756 27065
imp 27066 89
imp 27067 19765
all 27068
= 432 628
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 275 27074
imp 27075 89
= 628 277
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
imp 275 27081
imp 27082 89
imp 27076 27083
all 27084
all 27085
spec 443 127 2996
spec 27086 17 27087
spec 27069 5 27088
spec 27058 1 27089
mp 439 27090 2996
mp 284 27057 27091
intro 27092
mp 27056 2996 27093
intro 27094
gen 27095
mp 27040 27053 27096
intro 27097
dne 27098
gen 27099
gen 27100
gen 27101
mp 450 27038 27102
intro 27103
mp 438 2996 22065
intro 27105
dne 27106
mp 275 2996 27107
mp 436 2996 2996
intro 27109
intro 27110
mp 438 2996 27111
intro 27112
dne 27113
spec 573 1 2996
= 1 22078
subst 27116 432 142 2996 22086
subst 3063 432 277 22087 27117
mp 278 27115 27118
intro 27119
mp 575 2996 27120
intro 27121
gen 27122
mp 435 27114 27123
intro 27124
dne 27125
mp 281 27108 27126
intro 27127
intro 27128
gen 27129
gen 27130
gen 27131
gen 27132
mp 444 27104 27133
intro 27134
= 418 183
imp 27136 89
all 27137
imp 27138 89
imp 27139 89
imp 416 27140
imp 27141 89
imp 27142 89
all 27143
imp 27144 89
imp 428 27145
all 27146
= 16879 0
imp 27148 89
all 27149
imp 27150 89
imp 27151 89
imp 3008 27152
imp 27153 89
imp 27154 89
all 27155
imp 27156 89
ind 428
+ 58 0
= 27159 0
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 356 27164
imp 27165 89
spec 27155 0 2996
mp 356 2996 25622
* 208 0
+ 27169 0
= 27170 0
spec 27161 0 2996
* 6 0
+ 27173 0
= 27174 1
mul0 208
law 27176
add0 27169
law 27178
subst 27175 27169 0 27177 27179
mp 27171 27172 27180
intro 27181
mp 27163 27168 27182
intro 27183
mp 27166 27167 27184
intro 27185
mp 27157 27158 27186
+ 675 5
= 27188 412
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
imp 13894 27193
imp 27194 89
imp 27195 89
all 27196
imp 27197 89
mp 422 2996 2996
intro 27199
intro 27200
mp 424 2996 27201
intro 27202
dne 27203
+ 22117 5
= 27205 322
imp 27206 89
all 27207
imp 27208 89
imp 27209 89
imp 16905 27210
imp 27211 89
imp 27212 89
all 27213
imp 27214 89
= 6 412
imp 27216 89
= 12539 322
imp 27218 89
all 27219
imp 27220 89
+ 675 183
= 27222 412
imp 27223 89
all 27224
imp 27225 89
imp 27226 89
imp 27221 27227
imp 27228 89
spec 27213 6 2996
imp 3146 89
imp 27231 12635
imp 3036 27232
spec 225 6 2996
spec 27233 412 27234
mp 21279 27235 2996
mp 27217 27236 2996
mp 27221 2996 27237
+ 417 6
= 27239 183
spec 27224 1 2996
+ 672 183
= 27242 1
s 418
s 22108
= 27245 208
refl 27244
law 27247
subst 27246 418 17 2996 27248
addS 417 5
law 27250
subst 27243 27244 183 27249 27251
mp 27240 27241 27252
intro 27253
mp 27226 27238 27254
intro 27255
mp 27229 27230 27256
intro 27257
mp 27215 2996 27258
intro 27259
+ 675 0
= 27261 412
imp 27262 89
all 27263
imp 27264 89
imp 27265 89
imp 14733 27266
imp 27267 89
spec 27213 0 2996
spec 356 127 2996
mp 14733 2996 27270
* 412 208
+ 27272 0
= 27273 183
spec 27263 208 2996
+ 22524 0
= 27276 1
+ 417 412
= 22371 1
+ 64 1
+ 64 183
= 27280 27281
= 1 322
= 1 183
refl 6
law 27285
subst 27284 6 412 2996 27286
refl 412
law 27288
subst 27283 412 6 27287 27289
+ 58 6
refl 27291
law 27292
subst 27282 6 412 27290 27293
subst 27279 27239 183 27252 27294
mulS 412 1
law 27296
add0 27272
law 27298
subst 27277 27272 27278 27297 27299
subst 27277 27278 183 27295 27300
mp 27274 27275 27301
intro 27302
mp 27265 27271 27303
intro 27304
mp 27268 27269 27305
intro 27306
mp 27215 2996 27307
intro 27308
mp 27217 27260 27309
intro 27310
dne 27311
mp 27215 2996 27312
intro 27313
gen 27314
mp 421 27204 27315
intro 27316
dne 27317
intro 27318
mp 424 2996 22263
intro 27320
dne 27321
mp 416 27319 27322
mp 27198 2996 27323
intro 27324
gen 27325
mp 427 2996 27326
intro 27327
dne 27328
intro 27329
gen 27330
mp 27147 27187 27331
gen 27332
mp 430 27135 27333
intro 27334
imp 12640 397
imp 361 27336
all 27337
imp 27338 401
imp 27339 89
imp 27340 89
imp 361 27341
imp 27342 89
imp 27343 89
all 27344
imp 27345 89
imp 409 27346
all 27347
imp 1398 397
imp 361 27349
all 27350
imp 27351 215
imp 27352 89
imp 27353 89
imp 361 27354
imp 27355 89
imp 27356 89
all 27357
imp 27358 89
ind 409
= 59 183
imp 27361 89
all 27362
imp 27363 89
imp 1398 27364
imp 361 27365
all 27366
imp 117 89
imp 27367 27368
imp 27369 89
imp 27370 89
imp 356 27371
imp 27372 89
spec 27357 208 2996
= 328 0
imp 27375 89
all 27376
imp 27377 89
spec 196 0 2996
spec 4497 1 4498
spec 4496 0 27380
mp 361 27381 2996
mp 1398 27382 2996
mp 27378 27379 27383
intro 27384
dne 27385
intro 27386
intro 27387
gen 27388
mp 27367 2996 27389
mp 117 27390 21901
intro 27391
mp 27370 27168 27392
intro 27393
mp 27373 27374 27394
intro 27395
mp 27359 27360 27396
= 8 322
imp 27398 89
all 27399
imp 27400 89
imp 27401 397
imp 361 27402
all 27403
imp 27404 12097
imp 27405 89
imp 27406 89
imp 361 27407
imp 27408 89
imp 27409 89
all 27410
imp 27411 89
* 5 183
= 328 27413
imp 27414 89
all 27415
imp 27416 89
* 17 412
= 59 27418
imp 27419 89
all 27420
imp 27421 89
imp 12640 27422
imp 361 27423
all 27424
= 128 27413
imp 27426 89
all 27427
imp 27428 89
imp 27429 89
imp 27425 27430
imp 27431 89
imp 27432 89
imp 27417 27433
imp 27434 89
spec 27410 12782 2996
spec 368 1 2996
spec 367 6 27437
mp 361 27438 2996
spec 356 5 2996
mp 15068 27439 27440
mp 27417 2996 27441
imp 27284 89
spec 13272 183 13274
imp 477 525
imp 361 27445
spec 27446 1 2996
mp 361 27447 2996
spec 246 17 13895
spec 224 183 12937
mp 12640 27450 2996
mp 27443 27451 2996
mp 416 27449 27452
mp 393 27448 27453
mp 397 27444 27454
mp 27422 2996 27455
intro 27456
= 64 27413
spec 27420 5 2996
= 2198 27418
subst 1877 1 183 2996 3313
* 1 412
= 417 27462
spec 66 183 2996
spec 27463 5 27464
subst 27460 183 1 27461 27465
mp 27458 27459 27466
intro 27467
mp 27422 2996 27468
intro 27469
mp 27443 27457 27470
intro 27471
dne 27472
intro 27473
intro 27474
gen 27475
mp 27425 2996 27476
= 8 27413
imp 27478 89
all 27479
imp 27480 89
spec 13131 1 13132
spec 22742 12782 27482
mp 136 27483 2996
spec 388 1 2996
spec 387 6 27485
mp 15068 27486 27440
mp 27481 27484 27487
mp 27429 27477 27488
intro 27489
mp 27432 27442 27490
intro 27491
mp 27435 27436 27492
intro 27493
intro 27494
mp 136 2996 2996
intro 27496
intro 27497
mp 402 2996 27498
intro 27499
dne 27500
mp 136 27495 27501
intro 27502
mp 400 2996 2996
intro 27504
intro 27505
mp 402 2996 27506
intro 27507
dne 27508
mp 400 27503 27509
intro 27510
mp 403 2996 2996
intro 27512
intro 27513
mp 405 2996 27514
intro 27515
dne 27516
mp 403 27511 27517
intro 27518
mp 405 2996 21245
intro 27520
dne 27521
mp 361 27519 27522
intro 27523
mp 406 27524 2996
mp 27412 2996 27525
intro 27526
gen 27527
mp 408 2996 27528
intro 27529
dne 27530
intro 27531
gen 27532
mp 27348 27397 27533
gen 27534
mp 411 27335 27535
intro 27536
+ 13287 1
= 27538 69
imp 27539 89
all 27540
imp 27541 89
= 25 13287
imp 27543 89
all 27544
imp 27545 89
= 128 24030
imp 27547 89
all 27548
imp 27549 89
+ 24030 1
= 27551 5
imp 27552 89
all 27553
imp 27554 89
imp 27555 136
imp 27550 27556
spec 22743 12731 22744
spec 27557 59 27558
= 5 12731
imp 1656 136
spec 125 5 2996
spec 27561 12731 27562
= 1 13287
refl 12731
law 27565
subst 27564 12731 5 11989 27566
mp 27560 27563 27567
mp 27546 27559 27568
= 27551 163
imp 27570 89
all 27571
imp 27572 89
imp 361 27573
imp 12161 27574
= 162 1544
imp 27576 89
all 27577
imp 27578 89
imp 123 27579
imp 12165 27580
all 27581
spec 12091 5 12092
spec 27582 51 27583
spec 27575 1 27584
mp 3227 27585 3298
mp 361 27586 2996
mp 27542 27569 27587
intro 27588
gen 27589
gen 27590
mp 389 27537 27591
intro 27592
= 1546 462
imp 27594 89
all 27595
imp 27596 89
* 127 64
= 27598 69
spec 27595 64 2996
* 142 7824
= 27601 1
* 370 5
* 1544 17
= 27604 2198
refl 27603
law 27606
subst 27605 370 17 2996 27607
= 1 27604
spec 7884 5 7890
subst 27609 27603 27598 27610 27607
subst 27602 27603 69 27608 27611
mp 27599 27600 27612
intro 27613
mp 27597 2996 27614
intro 27615
gen 27616
mp 373 2996 27617
intro 27618
dne 27619
intro 27620
gen 27621
gen 27622
gen 27623
mp 382 27593 27624
intro 27625
+ 1921 1
= 27627 69
imp 27628 89
all 27629
imp 27630 89
= 27627 5
imp 27632 89
all 27633
imp 27634 89
imp 27635 361
imp 1925 27636
spec 4497 1921 4498
spec 27637 59 27638
= 51 1921
imp 11322 361
spec 125 51 2996
spec 27641 1921 27642
mp 27640 27643 12900
mp 1925 27639 27644
= 27627 163
imp 27646 89
all 27647
imp 27648 89
imp 361 27649
imp 602 27650
= 22794 1544
imp 27652 89
all 27653
imp 27654 89
imp 123 27655
imp 473 27656
all 27657
spec 22809 5 22810
spec 27658 51 27659
spec 27651 1 27660
mp 332 27661 2996
mp 361 27662 2996
mp 27631 27645 27663
intro 27664
intro 27665
gen 27666
gen 27667
mp 369 27626 27668
intro 27669
gen 15074
mp 357 27670 27671
intro 27672
mp 219 12938 16637
spec 27561 1 27562
subst 1877 1 5 2996 3313
mp 119 27675 27676
mp 123 2996 27677
intro 27678
mp 1885 27674 27679
intro 27680
gen 27681
gen 27682
mp 352 27673 27683
intro 27684
= 334 12338
imp 27686 89
all 27687
imp 27688 89
= 1157 20936
imp 27690 89
all 27691
imp 27692 89
+ 20936 1
= 27694 5
imp 27695 89
all 27696
imp 27697 89
= 1157 5
imp 27699 89
all 27700
imp 27701 89
imp 27698 27702
imp 27693 27703
= 18246 17
imp 27705 89
all 27706
imp 27707 89
= 18246 5
imp 27709 89
all 27710
imp 27711 89
imp 123 27712
imp 27708 27713
all 27714
spec 140 25075 2996
spec 27715 14808 27716
spec 27704 70 27717
+ 161 51
+ 27719 1
= 27720 12338
imp 27721 89
all 27722
imp 27723 89
= 334 27719
imp 27725 89
all 27726
imp 27727 89
+ 1155 51
= 1157 27729
imp 27730 89
all 27731
imp 27732 89
+ 27729 1
= 27734 5
imp 27735 89
all 27736
imp 27737 89
imp 27738 27702
imp 27733 27739
+ 163 51
spec 27715 27741 27716
spec 27740 14808 27742
= 25075 27741
= 333 1
imp 27745 27702
spec 125 25075 2996
spec 27746 27741 27747
= 1 27719
= 27719 1
spec 25897 51 25898
= 27719 10694
refl 27741
law 27753
subst 27752 163 7798 17596 27754
subst 27750 25270 25094 27751 27755
subst 27749 27741 25094 27756 27754
s 7798
+ 1765 51
= 1 27759
= 27759 1
+ 1765 0
s 27762
= 27763 208
add0 7798
law 27765
refl 25276
law 27767
subst 27764 25275 7798 27766 27768
addS 7798 0
law 27770
subst 27761 25276 27758 27769 27771
refl 25270
law 27773
subst 27760 25270 27758 27772 27774
= 333 208
refl 25075
law 27777
subst 27776 163 7798 17596 27778
subst 27745 27758 25270 27775 27779
subst 27745 25270 25094 27751 27780
subst 27745 25094 27741 27757 27781
mp 27744 27748 27782
mp 27728 27743 27783
+ 161 17
+ 27785 1
= 27786 12338
imp 27787 89
all 27788
imp 27789 89
= 27720 27785
imp 27791 89
all 27792
imp 27793 89
+ 1155 127
= 27734 27795
imp 27796 89
all 27797
imp 27798 89
+ 27795 1
= 27800 5
imp 27801 89
all 27802
imp 27803 89
imp 27804 27738
imp 27799 27805
+ 18244 51
+ 27807 1
= 27808 17
imp 27809 89
all 27810
imp 27811 89
= 27808 5
imp 27813 89
all 27814
imp 27815 89
imp 123 27816
imp 27812 27817
all 27818
+ 163 5
spec 140 27741 2996
spec 27819 27820 27821
spec 27806 14808 27822
= 162 161
imp 27824 89
all 27825
imp 27826 89
+ 1155 1
= 27828 1155
imp 27829 89
all 27830
imp 27831 89
+ 1155 5
= 27734 27833
imp 27834 89
all 27835
imp 27836 89
imp 361 27837
imp 27832 27838
+ 18244 1
= 27840 18244
imp 27841 89
all 27842
imp 27843 89
+ 18244 17
+ 27845 1
+ 18244 5
= 27846 27847
imp 27848 89
all 27849
imp 27850 89
imp 123 27851
imp 27844 27852
all 27853
* 628 285
+ 27855 1
= 27856 127
imp 27857 89
all 27858
imp 27859 89
+ 27855 17
+ 27861 1
= 27862 150
imp 27863 89
all 27864
imp 27865 89
imp 123 27866
imp 27860 27867
all 27868
all 27869
spec 159 163 2996
spec 27870 163 27871
spec 27854 51 27872
spec 27839 5 27873
spec 107 163 2996
mp 27827 27874 27875
mp 332 27876 2996
mp 27794 27823 27877
= 27820 14808
= 27785 1
imp 27880 27804
spec 125 27820 2996
spec 27881 14808 27882
= 1 12338
subst 27884 14808 26021 26171 26169
+ 7798 5
spec 25897 5 25898
= 27785 42
refl 27820
law 27889
subst 27888 163 7798 17596 27890
subst 27880 27886 26021 27887 27891
subst 27880 26021 14808 27885 27892
mp 27879 27883 27893
mp 27790 27878 27894
mp 27724 27784 27895
mp 27689 27718 27896
= 8550 142
imp 27898 89
all 27899
imp 27900 89
= 27694 1544
imp 27902 89
all 27903
imp 27904 89
imp 136 27905
imp 27901 27906
= 11748 285
imp 27908 89
all 27909
imp 27910 89
= 11820 1512
imp 27912 89
all 27913
imp 27914 89
imp 123 27915
imp 27911 27916
all 27917
= 22551 163
imp 27919 89
all 27920
imp 27921 89
imp 123 27922
imp 17257 27923
all 27924
all 27925
spec 172 412 2996
spec 27926 17 27927
spec 27918 5 27928
spec 27907 1 27929
mp 327 27930 2996
mp 123 27931 2996
mp 12343 27897 27932
intro 27933
intro 27934
intro 27935
gen 27936
gen 27937
gen 27938
gen 27939
mp 345 27685 27940
intro 27941
= 51 258
imp 27943 89
all 27944
imp 27945 89
imp 27946 89
imp 256 27947
imp 27948 89
= 51 277
imp 27950 89
all 27951
imp 27952 89
imp 27953 89
imp 275 27954
imp 27955 89
s 7868
+ 27957 1
= 27958 291
imp 27959 89
all 27960
imp 27961 89
+ 296 7868
= 51 27963
imp 27964 89
all 27965
imp 27966 89
imp 27967 89
imp 27962 27968
imp 27969 89
imp 27956 27970
imp 269 27971
all 27972
all 27973
imp 27949 89
imp 27974 27975
imp 27976 89
imp 27977 89
imp 27949 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
spec 318 51 2996
s 1921
= 250 27985
imp 27986 89
all 27987
imp 27988 89
* 1 27985
+ 27990 51
= 51 27991
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
imp 27989 27996
imp 27997 89
* 183 51
s 27999
= 7 28000
imp 28001 89
all 28002
imp 28003 89
* 1 28000
+ 28005 5
= 51 28006
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
imp 28004 28011
imp 28012 89
+ 27758 1
* 289 51
s 28015
= 28014 28016
imp 28017 89
all 28018
imp 28019 89
* 1 28016
+ 28021 7798
= 51 28022
imp 28023 89
all 28024
imp 28025 89
imp 28026 89
imp 28020 28027
imp 28028 89
imp 28013 28029
imp 269 28030
all 28031
all 28032
imp 27998 89
imp 28033 28034
imp 28035 89
imp 28036 89
imp 27998 28037
imp 28038 89
spec 27981 51 2996
= 11496 27985
spec 27987 0 2996
= 1 27985
= 27985 1
= 27985 208
refl 27985
law 28046
subst 28045 1921 51 11563 28047
subst 28044 249 11500 11516 28048
subst 28043 27985 11500 28049 28047
subst 11499 11500 27985 28050 11527
mp 28041 28042 28051
intro 28052
mp 27989 2996 28053
* 0 27985
+ 28055 51
= 51 28056
spec 27993 0 2996
= 1 28056
= 28056 1
+ 0 51
spec 3 51 2996
= 28056 10694
= 28055 1
* 0 11500
spec 49 11500 2996
= 28055 48
refl 28055
law 28068
subst 28067 27985 11500 28049 28069
subst 28064 28065 0 28066 28070
refl 28056
law 28072
subst 28063 28055 0 28071 28073
subst 28060 28061 51 28062 28074
subst 28059 28056 51 28075 28073
mp 28057 28058 28076
intro 28077
mp 27995 28054 28078
intro 28079
mp 27998 2996 28080
mp 28033 2996 21325
mp 27998 28082 28080
intro 28083
mp 28036 28081 28084
intro 28085
mp 28039 28040 28086
intro 28087
mp 27983 27984 28088
intro 28089
gen 28090
mp 321 27942 28091
intro 28092
+ 3157 1
= 28094 3153
imp 28095 89
all 28096
imp 28097 89
= 16411 18
imp 28099 89
all 28100
imp 28101 89
imp 28102 1346
all 28103
spec 181 5 2996
spec 28104 1 28105
spec 179 51 28106
= 184 3153
imp 28108 89
all 28109
imp 28110 89
= 28094 183
imp 28112 89
all 28113
imp 28114 89
+ 18400 1
= 28116 412
imp 28117 89
all 28118
imp 28119 89
= 28116 5
imp 28121 89
all 28122
imp 28123 89
imp 3036 28124
imp 28120 28125
+ 18435 1
= 28127 17
imp 28128 89
all 28129
imp 28130 89
= 28127 5
imp 28132 89
all 28133
imp 28134 89
imp 123 28135
imp 28131 28136
all 28137
spec 140 3153 2996
spec 28138 6 28139
spec 28126 10694 28140
= 3153 6
imp 3159 28124
spec 125 3153 2996
spec 28143 6 28144
subst 27284 6 3150 3184 27286
subst 3159 3150 6 28146 3156
mp 28142 28145 28147
mp 28115 28141 28148
= 7 3153
imp 28150 89
all 28151
imp 28152 89
spec 11916 10694 11917
mp 188 28154 2996
= 208 10694
spec 10689 10694 10690
subst 10697 10694 328 10696 10711
subst 10688 328 10694 28158 10720
mp 28156 28157 28159
mp 28153 28155 28160
mp 28111 28149 28161
mp 28098 28107 28162
intro 28163
gen 28164
gen 28165
mp 248 28093 28166
intro 28167
= 236 235
= 235 17567
imp 28170 13946
imp 12066 28171
= 17567 236
imp 28173 1655
imp 1346 28174
all 28175
spec 241 5 2996
spec 28176 17 28177
spec 28172 1 28178
mp 488 28179 12101
* 127 6
= 1 28181
refl 235
law 28183
subst 28182 235 236 2996 28184
mp 28169 28180 28185
subst 1445 5 17 28186 3279
mp 37 2996 28187
intro 28188
= 17567 235
imp 28190 3058
imp 147 28191
* 142 208
= 28193 236
imp 28194 8343
imp 9831 28195
all 28196
spec 241 17 2996
spec 28197 5 28198
spec 28192 1 28199
mp 132 28200 2996
mp 237 28201 2996
mp 37 2996 28202
intro 28203
mp 12096 28189 28204
intro 28205
dne 28206
intro 28207
gen 28208
gen 28209
gen 28210
mp 245 28168 28211
intro 28212
= 12782 0
= 142 143
= 1 23411
refl 14288
law 28217
subst 28216 14288 127 14290 28218
subst 28215 0 1 3314 28219
subst 3311 128 17 2996 28220
intro 28221
= 27280 0
= 23868 0
imp 28224 206
spec 233 64 2996
spec 28225 1 28226
+ 7824 5
= 28228 1
= 1 27413
mulS 1 5
law 28231
refl 12782
law 28233
subst 28230 12782 27280 28232 28234
subst 28229 12782 0 2996 28235
mp 28223 28227 28236
mp 206 28222 28237
intro 28238
+ 28181 12782
+ 28181 0
= 28240 28241
+ 1 27413
= 28243 10699
= 27413 0
imp 28244 28245
+ 1 27418
= 28247 13
= 27418 5
imp 28248 28249
all 28250
spec 46 12782 2996
spec 28251 0 28252
spec 28246 28181 28253
* 142 183
+ 28255 27413
= 28256 1
* 128 6
* 16281 183
= 28259 1
* 17 6
* 127 183
= 28262 1
+ 28255 0
= 1 28264
add0 28181
law 28266
refl 28241
law 28268
subst 28265 28241 28181 28267 28269
= 1 28255
refl 28181
law 28272
subst 28271 28181 28261 2996 28273
subst 28263 28181 28241 28270 28274
* 1 183
= 28259 28276
refl 28258
law 28278
subst 28277 128 17 2996 28279
subst 28260 28261 28241 28275 28280
+ 7798 127
+ 64 28282
+ 1 28283
= 1 28259
* 15938 3150
+ 5 142
* 28287 18379
= 28288 1
+ 1 64
+ 28290 28282
+ 25874 1
+ 5 23868
= 28292 28293
spec 22 64 23200
spec 28294 28282 28295
* 1 3150
* 127 3150
+ 28297 28298
* 5 18379
* 142 18379
+ 28300 28301
= 28302 1
+ 28290 28298
+ 25874 28301
= 28305 28292
= 28301 1
+ 127 7798
spec 15547 7798 15548
+ 24030 163
+ 13319 161
= 28311 1
+ 127 163
+ 142 161
= 28314 143
refl 28313
law 28316
subst 28315 163 7798 17596 28317
= 28311 26159
spec 53 127 2996
refl 28310
law 28321
subst 28319 24030 127 28320 28322
subst 28312 28313 28308 28318 28323
* 142 328
+ 13319 1546
= 28325 28326
spec 25944 51 25945
spec 28327 5 28328
subst 28307 28310 28308 28324 28329
subst 28307 28308 28282 28309 28330
refl 28304
law 28332
subst 28306 28298 28282 28331 28333
+ 1 28301
= 28302 28335
= 28300 1
+ 52 64
+ 12731 7824
+ 1 7824
= 28339 28340
refl 28338
law 28342
subst 28341 52 1 12735 28343
spec 12741 5 12743
subst 28337 28338 28290 28344 28345
refl 28299
law 28347
subst 28336 28297 28290 28346 28348
subst 28303 28304 28291 28334 28349
* 28287 1
+ 59 1546
= 28351 28352
spec 79 127 23321
spec 28353 3150 28354
subst 28289 28299 28291 28350 28355
subst 28289 28291 28284 28296 28356
* 15938 6
* 28287 183
= 28359 28351
refl 28358
law 28361
subst 28360 6 3150 3184 28362
spec 15547 1 15548
subst 28277 128 15938 28364 28279
subst 28260 28358 28286 28363 28365
subst 28260 28286 28284 28357 28366
subst 28285 28258 28284 28367 28279
+ 28282 28290
+ 1765 142
+ 28370 25874
= 28371 1
+ 64 127
+ 1 28373
+ 7798 28374
+ 7824 142
+ 5 28376
+ 1765 28377
= 28378 1
+ 7798 28373
+ 1 28380
+ 1765 28376
+ 5 28382
= 28383 8
+ 1765 23868
+ 7824 25114
= 28385 28386
spec 26051 64 26052
spec 28387 127 28388
refl 28381
law 28390
subst 28384 28380 28283 28389 28391
spec 26051 1 26052
spec 25116 28373 28393
subst 28379 28381 28284 28392 28394
+ 127 28290
+ 7798 28396
+ 142 25874
+ 1765 28398
= 28399 25114
= 28398 1
+ 127 64
+ 1 28402
+ 142 7824
+ 5 28404
= 28405 8
spec 15547 64 15548
refl 28403
law 28408
subst 28406 28402 28373 28407 28409
spec 18430 64 23644
subst 28401 28403 28374 28410 28411
refl 28397
law 28413
subst 28400 28396 28374 28412 28414
+ 28370 1
+ 1765 143
= 28416 28417
+ 901 5
+ 28419 1
= 28420 26047
all 28421
spec 23 7798 2996
spec 28422 127 28423
spec 28418 28290 28424
subst 28372 28397 28375 28415 28425
subst 28372 28375 28284 28395 28426
+ 28282 12782
+ 28370 27413
= 28429 28416
= 27413 1
= 27413 59
subst 28432 6 3150 3184 28234
subst 28431 28297 28290 28346 28433
refl 28428
law 28435
subst 28430 12782 28290 28434 28436
= 28256 28243
= 28255 1
= 28255 1546
subst 28440 6 3150 3184 28273
subst 28439 28298 28282 28331 28441
refl 28240
law 28443
subst 28438 28181 28282 28442 28444
subst 28257 28428 28369 28437 28445
subst 28257 28369 28284 28427 28446
subst 28257 28284 28258 28368 28447
subst 28257 28258 28241 28281 28448
mp 28242 28254 28449
mp 28214 28239 28450
mp 3058 2996 28451
intro 28452
gen 28453
mp 131 2996 28454
intro 28455
dne 28456
intro 28457
intro 28458
gen 28459
gen 28460
gen 28461
mp 242 28213 28462
intro 28463
+ 5 208
= 28465 0
= 208 0
imp 28466 28467
imp 232 28468
all 28469
= 10699 0
imp 28471 2247
ind 232
mp 28472 28473 9576
= 9 0
nz 8
law 28476
s 18
= 28478 1
+ 17 6
= 1 28480
addS 5 1
law 28482
refl 28465
law 28484
subst 28481 28465 9 28483 28485
subst 28479 28465 0 2996 28486
mp 28475 28477 28487
intro 28488
dne 28489
intro 28490
intro 28491
gen 28492
mp 28470 28474 28493
gen 28494
mp 234 28464 28495
intro 28496
spec 3141 1 3142
spec 3038 5 28498
spec 20244 1 20245
mp 123 28500 2996
mp 202 28501 2996
mp 201 28499 28502
mp 219 28503 2996
mp 12385 12386 28504
intro 28505
dne 28506
intro 28507
intro 28508
gen 28509
gen 28510
mp 230 28497 28511
intro 28512
mp 207 27033 2996
spec 325 1 2996
+ 322 5
= 28516 1
= 1 148
refl 150
law 28519
subst 28518 150 17 2996 28520
subst 1425 17 150 28521 11975
= 28516 143
+ 51 15938
+ 127 208
+ 142 6
= 1 28526
= 28526 1
+ 142 3150
= 28529 1
+ 51 16281
= 28531 328
refl 18426
law 28533
subst 28532 128 15938 28364 28534
+ 142 328
+ 51 143
= 28536 28537
spec 23636 51 23637
spec 28538 1 28539
subst 28530 18426 28524 28535 28540
= 28526 143
refl 28525
law 28543
subst 28542 208 328 10720 28544
subst 28528 18425 28524 28541 28545
subst 28527 28525 28524 28546 28544
+ 18381 1
+ 18423 5
= 28549 1
+ 18423 1
= 28551 28537
spec 11549 127 11550
spec 28552 1 28553
subst 28550 18426 28524 28535 28554
= 28516 13
refl 769
law 28557
subst 28556 412 18381 24190 28558
subst 28517 28548 28524 28555 28559
subst 28517 28524 28525 28547 28560
subst 28523 208 5 16878 28561
subst 28517 150 17 28522 28562
mp 3029 28515 28563
intro 28564
mp 327 2996 28565
intro 28566
gen 28567
mp 211 28514 28568
intro 28569
dne 28570
mp 3032 2996 28571
intro 28572
= 127 128
subst 28574 0 1 3314 18162
subst 5455 25 5 2996 28575
mp 37 2996 28576
intro 28577
dne 28578
mp 3032 2996 28579
intro 28580
mp 207 28573 28581
intro 28582
dne 28583
mp 3032 2996 28584
intro 28585
gen 28586
mp 122 2996 28587
intro 28588
dne 28589
intro 28590
intro 28591
gen 28592
gen 28593
mp 226 28513 28594
intro 28595
= 8 183
imp 28597 89
all 28598
imp 28599 89
imp 1929 28600
all 28601
imp 221 28602
all 28603
imp 112 89
imp 28605 1398
all 28606
ind 221
mp 112 2996 3044
intro 28609
dne 28610
intro 28611
gen 28612
mp 28607 28608 28613
spec 190 1 2996
spec 189 17 28615
spec 12098 1 2996
imp 739 14757
spec 190 17 2996
spec 28618 1 28619
mp 136 28620 2996
subst 3138 208 5 16878 28621
mp 3032 2996 28622
intro 28623
mp 401 28617 28624
mp 393 28616 28625
subst 27401 208 5 16878 28626
mp 13811 2996 28627
intro 28628
gen 28629
mp 211 28514 28630
intro 28631
dne 28632
mp 28600 2996 28633
intro 28634
spec 112 6 2996
subst 12640 0 1 3314 28636
mp 28600 2996 28637
intro 28638
mp 207 28635 28639
intro 28640
dne 28641
intro 28642
gen 28643
intro 28644
gen 28645
mp 28604 28614 28646
mp 222 28596 28647
intro 28648
imp 28467 89
= 6 208
imp 28651 89
all 28652
imp 28653 89
imp 28650 28654
imp 213 28655
all 28656
= 0 208
imp 28658 89
all 28659
imp 28660 89
imp 2256 28661
ind 213
dne 10116
intro 28664
mp 28662 28663 28665
= 208 208
spec 28652 1 2996
refl 208
law 28669
mp 28667 28668 28670
intro 28671
intro 28672
intro 28673
gen 28674
mp 28657 28666 28675
mp 214 28649 28676
intro 28677
mp 201 28499 2996
spec 124 5 5888
subst 1445 5 1 2996 3279
mp 1877 28680 28681
mp 219 28679 28682
mp 12385 12386 28683
intro 28684
intro 28685
gen 28686
gen 28687
mp 205 28678 28688
intro 28689
nz 1
law 28691
= 28465 3160
+ 1 6
= 28694 10699
= 6 0
imp 28695 28696
+ 1 183
= 28698 13
= 183 5
imp 28699 28700
all 28701
spec 46 208 2996
spec 28702 0 28703
spec 28697 5 28704
= 28480 1
= 1 3162
refl 3160
law 28708
subst 28707 3160 5 3166 28709
subst 25633 5 3160 28710 2996
+ 17 3150
= 28712 1
+ 17 328
= 28714 25642
spec 23480 51 23481
spec 28715 1 28716
subst 28713 11547 25630 25640 28717
= 28480 25
subst 28719 208 328 10720 28485
subst 28706 24634 25630 28718 28720
subst 28706 25630 7 25652 28721
subst 28706 7 3160 28711 28722
mp 28693 28705 28723
mp 28467 28692 28724
mp 89 2996 28725
intro 28726
gen 28727
mp 194 2996 28728
intro 28729
dne 28730
intro 28731
gen 28732
mp 197 28690 28733
intro 28734
spec 11912 1 2996
+ 412 5
= 28737 208
= 1 150
refl 25
law 28740
subst 28739 25 5 2996 28741
subst 1445 5 25 28742 3279
= 28737 1
+ 51 42
s 25
s 150
= 1 28747
= 28747 1
+ 42 51
+ 15903 51
= 28751 1
+ 1 18379
spec 24635 17 24637
+ 1 3157
+ 5 18400
= 28756 8
refl 28755
law 28758
subst 28757 3157 18379 18399 28759
+ 15903 1
= 28761 23478
spec 22 17 23200
spec 28762 51 28763
subst 28752 28755 28753 28760 28764
subst 28752 28753 28745 28754 28765
s 42
= 1 28751
+ 42 0
s 28769
+ 15903 0
s 28771
= 28772 208
add0 42
law 28774
refl 28770
law 28776
subst 28773 28769 42 28775 28777
addS 42 0
law 28779
subst 28752 28770 28767 28778 28780
refl 28750
law 28782
subst 28768 28750 28767 28781 28783
= 28747 208
refl 28746
law 28786
subst 28785 25 42 15941 28787
subst 28749 28767 28750 28784 28788
subst 28749 28750 28745 28766 28789
subst 28748 28746 28745 28790 28787
+ 18381 5
= 28792 1
+ 51 150
= 28794 328
refl 25642
law 28796
subst 28795 25 42 15941 28797
= 28548 18426
spec 11549 17 11550
spec 28799 1 28800
subst 28793 25642 28745 28798 28801
= 28737 13
refl 184
law 28804
subst 28803 183 18379 18414 28805
subst 28744 25641 28745 28802 28806
subst 28744 28745 28746 28791 28807
subst 28738 25 5 28743 28808
mp 185 28736 28809
intro 28810
mp 11914 2996 28811
intro 28812
gen 28813
mp 122 2996 28814
intro 28815
dne 28816
intro 28817
gen 28818
gen 28819
mp 191 28735 28820
intro 28821
spec 145 1 2996
+ 128 5
= 28824 18
= 16411 128
= 16281 127
imp 28826 28827
= 20788 8
= 20787 5
imp 28829 28830
all 28831
spec 40 128 2996
spec 28832 17 28833
spec 28828 5 28834
+ 16281 17
= 28836 1
+ 1 15903
+ 148 5
= 1 28839
= 28839 1
+ 3481 5
= 28842 1
+ 5 15938
spec 32 127 23496
+ 17 16281
= 28846 25
refl 23478
law 28848
subst 28847 128 15938 28364 28849
+ 3481 1
+ 17 143
= 28851 28852
spec 23158 127 23159
spec 28853 1 28854
subst 28843 23478 28844 28850 28855
subst 28843 28844 28838 28845 28856
= 28839 13
refl 174
law 28859
subst 28858 150 15903 16225 28860
subst 28841 28761 28838 28857 28861
subst 28840 174 28838 28862 28860
+ 15938 5
+ 28287 17
= 28865 1
+ 1 150
+ 5 148
= 28868 8
refl 28867
law 28870
subst 28869 150 15903 16225 28871
+ 28287 1
= 28873 18429
spec 22 127 23200
spec 28874 5 28875
subst 28866 28867 28838 28872 28876
= 28836 42
refl 28824
law 28879
subst 28878 128 15938 28364 28880
subst 28837 28864 28838 28877 28881
subst 28837 28838 174 28863 28882
subst 28837 174 18 2996 28883
mp 28825 28835 28884
mp 129 28823 28885
intro 28886
mp 147 2996 28887
intro 28888
gen 28889
mp 177 2996 28890
intro 28891
dne 28892
intro 28893
gen 28894
gen 28895
gen 28896
mp 182 28822 28897
intro 28898
= 27828 161
imp 28900 89
all 28901
imp 28902 89
= 27840 1155
imp 28904 89
all 28905
imp 28906 89
+ 7798 1546
+ 1155 28908
= 28909 161
spec 28905 28908 2996
+ 1765 64
+ 18244 28912
= 28913 1057
= 1 6884
refl 584
law 28916
subst 28915 584 142 2996 28917
subst 3385 142 584 28918 14902
* 6884 5
+ 1765 28920
+ 18244 28921
* 6884 1
= 28922 28923
= 1 16281
refl 128
law 28926
subst 28925 128 17 2996 28927
subst 1425 17 128 28928 11975
= 28922 1
+ 7798 901
+ 14955 28931
+ 64 28932
* 584 128
* 6884 16281
= 1 28935
= 28935 1
+ 5 285
* 28938 15938
+ 17 621
* 28940 28287
= 28941 1
+ 64 7798
+ 14955 901
+ 28943 28944
+ 7824 1765
+ 936 13445
+ 28946 28947
= 28948 1
+ 7798 28944
+ 64 28950
+ 1765 28947
+ 7824 28952
= 28953 23868
+ 1765 23128
+ 936 25114
= 28955 28956
spec 26051 14955 26052
spec 28957 901 28958
refl 28951
law 28960
subst 28954 28950 28932 28959 28961
+ 28946 1
= 28963 28386
spec 23977 7798 23978
spec 28964 28944 28965
subst 28949 28951 28933 28962 28966
* 5 15938
* 285 15938
+ 28968 28969
* 17 28287
* 621 28287
+ 28971 28972
= 28973 1
+ 28943 28969
+ 28946 28972
= 28976 28963
= 28972 1
+ 1300 1155
+ 10754 18244
= 28980 1
+ 14955 1155
+ 936 18244
= 28983 23128
spec 23705 127 23706
refl 28982
law 28986
subst 28984 1155 901 28985 28987
+ 1 18244
= 28980 28989
refl 28979
law 28991
subst 28990 1300 14955 23707 28992
subst 28981 28982 28944 28988 28993
* 621 8
+ 10754 2328
= 28995 28996
spec 16688 1 16689
spec 28997 127 28998
subst 28978 28979 28944 28994 28999
refl 28975
law 29001
subst 28977 28969 28944 29000 29002
+ 1 28972
= 28973 29004
= 28971 1
+ 59 7798
+ 69 1765
= 29008 25896
refl 29007
law 29010
subst 29009 59 64 7837 29011
spec 23265 1 23266
spec 72 127 29013
subst 29006 29007 28943 29012 29014
refl 28970
law 29016
subst 29005 28968 28943 29015 29017
subst 28974 28975 28945 29003 29018
* 28940 1
+ 70 2328
= 29020 29021
* 150 1
+ 370 59
= 29023 29024
all 29025
spec 80 5 2996
spec 29026 285 29027
spec 29022 15938 29028
subst 28942 28970 28945 29019 29029
subst 28942 28945 28933 28967 29030
* 28938 128
* 28940 16281
= 29033 29020
refl 29032
law 29035
subst 29034 128 15938 28364 29036
* 1 16281
= 28935 29038
spec 16009 5 16010
refl 28934
law 29041
subst 29039 584 28938 29040 29042
subst 28937 29032 28939 29037 29043
subst 28937 28939 28933 29031 29044
subst 28936 28934 28933 29045 29042
+ 14955 7798
+ 64 29047
+ 901 29048
+ 936 1765
+ 7824 29050
+ 13445 29051
= 29052 1
+ 901 29047
+ 64 29054
+ 13445 29050
+ 7824 29056
= 29057 23868
= 29056 1
+ 901 7798
+ 14955 29060
+ 13445 1765
+ 936 29062
= 29063 23128
+ 13445 1
+ 1 13445
= 29065 29066
spec 15 901 2996
spec 29067 7798 29068
refl 29061
law 29070
subst 29064 29060 28931 29069 29071
+ 13445 23128
+ 936 29065
= 29073 29074
+ 13543 8
+ 13543 1
+ 5 29077
= 29076 29078
all 29079
spec 34 901 2996
spec 29080 14955 29081
spec 29075 7798 29082
subst 29059 29061 28932 29072 29083
refl 29055
law 29085
subst 29058 29054 28932 29084 29086
+ 13445 23868
+ 7824 29065
= 29088 29089
spec 29080 64 29081
spec 29090 29047 29091
subst 29053 29055 28933 29087 29092
* 584 1
+ 7798 29094
+ 901 29095
+ 13445 28921
= 29097 29065
= 28921 1
+ 64 14955
+ 7798 29100
+ 7824 936
+ 1765 29102
= 29103 1
+ 7798 14955
+ 64 29105
+ 1765 936
+ 7824 29107
= 29108 23868
spec 25897 14955 25898
refl 29106
law 29111
subst 29109 29105 29047 29110 29112
spec 28387 14955 28388
subst 29104 29106 29048 29113 29114
= 28921 25114
= 28920 1
* 28938 1
* 28940 5
= 29119 1
+ 59 1300
+ 69 10754
= 29122 1
+ 64 1300
+ 7824 10754
= 29125 23868
refl 29124
law 29127
subst 29126 1300 14955 23707 29128
= 29122 16657
refl 29121
law 29131
subst 29130 59 64 7837 29132
subst 29123 29124 29100 29129 29133
spec 29022 1 29028
subst 29120 29121 29100 29134 29135
= 28920 64
refl 29094
law 29138
subst 29137 584 28938 29040 29139
subst 29117 29118 29100 29136 29140
refl 29095
law 29142
subst 29116 29094 29100 29141 29143
subst 29099 29101 29048 29115 29144
refl 29096
law 29146
subst 29098 29095 29048 29145 29147
+ 1 28921
= 28922 29149
+ 1155 29095
refl 29151
law 29152
subst 29150 1155 901 28985 29153
subst 28930 29096 29049 29148 29154
subst 28930 29049 28933 29093 29155
subst 28930 28933 28934 29046 29156
subst 28924 128 17 28929 29157
subst 28914 584 142 28919 29158
mp 28910 28911 29159
intro 29160
mp 28907 2996 29161
intro 29162
gen 29163
mp 131 2996 29164
intro 29165
dne 29166
mp 28903 2996 29167
intro 29168
gen 29169
mp 146 2996 29170
intro 29171
dne 29172
intro 29173
intro 29174
gen 29175
gen 29176
gen 29177
gen 29178
mp 173 28899 29179
intro 29180
+ 18372 1
= 29182 148
imp 29183 89
all 29184
imp 29185 89
+ 1158 1
= 29187 18372
imp 29188 89
all 29189
imp 29190 89
+ 18372 8
= 29192 148
spec 29189 8 2996
+ 1158 18
= 29195 15938
+ 6884 1
= 29195 29197
= 29195 1
+ 5 3497
+ 1 29200
+ 584 128
+ 6884 16281
= 1 29203
= 29203 1
+ 28938 15938
+ 28940 28287
= 29207 1
+ 1 3497
+ 5 29209
spec 32 3497 23496
+ 285 15938
+ 5 29212
+ 621 28287
+ 17 29214
= 29215 25
= 29214 1
+ 1 18372
+ 5 1158
= 29219 8
spec 16009 127 16010
refl 29218
law 29222
subst 29220 18372 3497 29221 29223
+ 628 8
+ 5 2619
= 29225 29226
all 29227
spec 34 285 2996
spec 29228 1 29229
spec 15894 127 29230
subst 29217 29218 29209 29224 29231
refl 29213
law 29233
subst 29216 29212 29209 29232 29234
+ 28940 1
+ 17 2277
= 29236 29237
spec 23158 285 23159
spec 29238 15938 29239
subst 29208 29213 29210 29235 29240
subst 29208 29210 29201 29211 29241
+ 28938 128
+ 28940 16281
= 29244 29236
refl 29243
law 29246
subst 29245 128 15938 28364 29247
+ 1 16281
= 29203 29249
refl 29202
law 29251
subst 29250 584 28938 29040 29252
subst 29205 29243 29206 29248 29253
subst 29205 29206 29201 29242 29254
subst 29204 29202 29201 29255 29252
+ 3497 13
+ 142 621
+ 29258 16348
= 29259 1
+ 1 28938
+ 127 29261
+ 5 28940
+ 142 29263
= 29264 1
+ 127 28938
+ 1 29266
+ 142 28940
+ 5 29268
= 29269 8
+ 142 25
= 29271 28852
spec 23636 5 23637
spec 29272 285 29273
refl 29267
law 29275
subst 29270 29266 29200 29274 29276
spec 18430 28938 23644
subst 29265 29267 29201 29277 29278
+ 285 13
+ 127 29280
+ 621 16348
+ 142 29282
= 29283 143
= 29282 1
+ 1 584
+ 5 6884
= 29287 8
refl 29286
law 29289
subst 29288 584 28938 29040 29290
spec 15894 5 29230
subst 29285 29286 29261 29291 29292
refl 29281
law 29294
subst 29284 29280 29261 29293 29295
+ 29258 1
+ 142 2277
= 29297 29298
= 16422 23633
all 29300
spec 23 127 2996
spec 29301 285 29302
spec 29299 13 29303
subst 29260 29281 29262 29296 29304
subst 29260 29262 29201 29279 29305
+ 3497 8
+ 29258 18
= 29308 29297
refl 29307
law 29310
subst 29309 8 13 16374 29311
+ 1 18
= 29195 29313
refl 29192
law 29315
subst 29314 18372 3497 29221 29316
subst 29199 29307 29257 29312 29317
subst 29199 29257 29201 29306 29318
subst 29199 29201 29202 29256 29319
subst 29198 128 17 28929 29320
subst 29196 584 142 28919 29321
mp 29193 29194 29322
intro 29323
mp 29191 2996 29324
intro 29325
gen 29326
mp 131 2996 29327
intro 29328
dne 29329
mp 29186 2996 29330
intro 29331
gen 29332
mp 146 2996 29333
intro 29334
dne 29335
intro 29336
intro 29337
gen 29338
gen 29339
gen 29340
gen 29341
mp 160 29181 29342
intro 29343
= 18428 17
spec 8887 8 2996
+ 285 18
= 29347 1
= 29347 13
= 1 20787
subst 29350 16281 127 2996 20905
subst 2548 127 16281 29351 11119
+ 1 28287
+ 20787 5
= 1 29354
= 29354 1
+ 21081 5
= 29357 1
+ 5 3485
spec 32 142 23496
+ 17 584
= 29361 25
spec 15652 1 15653
refl 18429
law 29364
subst 29362 143 3485 29363 29365
+ 21081 1
+ 17 2164
= 29367 29368
spec 23158 142 23159
spec 29369 1 29370
subst 29358 18429 29359 29366 29371
subst 29358 29359 29353 29360 29372
= 29354 13
spec 15652 5 15653
refl 16411
law 29376
subst 29374 16281 28287 29375 29377
subst 29356 28873 29353 29373 29378
subst 29355 16411 29353 29379 29377
+ 142 13
+ 285 16348
= 29382 1
+ 5 20787
= 29384 8
refl 29249
law 29386
subst 29385 16281 28287 29375 29387
spec 15895 1 15896
spec 23635 5 29389
subst 29383 29249 29353 29388 29390
= 29347 2164
refl 18428
law 29393
subst 29392 8 13 16374 29394
subst 29348 29381 29353 29391 29395
subst 29348 29353 16411 29380 29396
subst 29349 16281 127 29352 29397
subst 29348 128 17 28929 29398
mp 29345 29346 29399
intro 29400
mp 8889 2996 29401
intro 29402
gen 29403
mp 131 2996 29404
intro 29405
dne 29406
mp 1346 2996 29407
intro 29408
gen 29409
mp 131 2996 29410
intro 29411
dne 29412
intro 29413
intro 29414
gen 29415
gen 29416
gen 29417
mp 141 29344 29418
intro 29419
= 3160 1
spec 121 0 2996
= 3162 1
subst 29423 5 1 2996 3166
mp 29421 29422 29424
intro 29425
intro 29426
gen 29427
gen 29428
mp 126 29420 29429
intro 29430
= 10694 208
spec 115 51 2996
= 1 6
subst 29434 208 328 10720 28670
subst 10698 328 208 29435 10696
mp 29432 29433 29436
intro 29437
gen 29438
mp 118 29431 29439
intro 29440
spec 110 1 2996
mp 3 29442 14478
intro 29443
gen 29444
mp 113 29441 29445
intro 29446
= 10699 1
spec 105 0 2996
mp 29448 29449 10703
intro 29450
gen 29451
mp 108 29447 29452
intro 29453
* 1 0
= 29455 0
spec 100 0 2996
mul0 1
law 29458
mp 29456 29457 29459
intro 29460
gen 29461
mp 103 29454 29462
intro 29463
spec 95 1 2996
mp 56 29465 10643
intro 29466
gen 29467
mp 98 29464 29468
intro 29469
spec 90 51 2996
mp 53 29471 12735
intro 29472
gen 29473
mp 93 29470 29474
intro 29475
* 69 208
* 17 236
= 29477 29478
imp 84 29479
all 29480
* 59 0
* 5 29455
= 29482 29483
ind 84
* 69 0
= 29486 1
= 13151 70
= 1 15033
refl 29455
law 29490
subst 29489 29455 0 29459 29491
refl 15033
law 29493
subst 29488 0 29455 29492 29494
= 1 13151
mul0 5
law 29497
subst 29496 15033 0 29498 29494
subst 3269 15033 29483 29495 29499
mul0 59
law 29501
subst 29487 0 29483 29500 29502
mp 29484 29485 29503
* 462 6
= 29505 1
+ 82 69
* 462 5
+ 29508 462
= 29509 1
+ 83 69
+ 26292 462
= 29512 1
+ 59 5
* 17 29514
+ 69 17
* 127 29516
= 29517 370
= 1 28261
mulS 5 1
law 29520
refl 236
law 29522
subst 29519 236 29514 29521 29523
refl 29515
law 29525
subst 29518 29514 236 29524 29526
= 1 29517
* 127 1411
+ 26292 370
= 29529 29530
spec 24042 59 24043
spec 29531 5 29532
subst 29528 29515 29511 29533 29526
subst 29513 29515 29478 29527 29534
= 29509 25446
refl 29507
law 29537
subst 29536 82 83 2996 29538
subst 29510 29511 29478 29535 29539
mulS 69 1
law 29541
subst 29506 29507 29478 29540 29542
intro 29543
gen 29544
mp 29481 29504 29545
gen 29546
gen 29547
mp 87 29476 29548
intro 29549
* 2717 5
= 29551 1
* 1 18
* 5 2717
= 29554 1
+ 2198 64
+ 7798 7824
= 29557 1
+ 70 64
+ 163 7824
= 29560 13110
spec 66 1 2996
spec 65 5 29562
refl 29559
law 29564
subst 29561 64 59 29563 29565
= 29557 28340
spec 65 17 29562
refl 29556
law 29569
subst 29567 2198 70 29568 29570
subst 29558 29559 77 29566 29571
* 5 128
+ 7798 59
= 29573 29574
spec 73 17 12742
spec 29575 5 29576
subst 29555 29556 77 29572 29577
* 2717 1
* 1 2717
= 29579 29580
spec 66 18 2996
spec 29581 1 29582
subst 29552 29553 77 29578 29583
gen 29584
gen 29585
gen 29586
mp 81 29550 29587
intro 29588
* 17 28465
+ 69 235
= 29590 29591
imp 72 29592
all 29593
* 5 10699
+ 59 15033
= 29595 29596
ind 72
* 17 3160
= 29599 1
= 69 1
+ 59 0
+ 69 0
= 29603 1411
refl 29602
law 29605
subst 29604 0 15033 29499 29606
= 1 29603
add0 59
law 29609
subst 29608 29602 59 29610 29606
subst 29601 29602 29596 29607 29611
= 29599 70
refl 29595
law 29614
subst 29613 10699 1 10703 29615
subst 29600 59 29596 29612 29616
mp 29597 29598 29617
* 127 28480
= 29619 1
* 17 9
* 127 28478
= 29622 1
+ 68 17
* 127 18
+ 29625 127
= 29626 1
+ 71 17
+ 462 163
+ 29629 127
= 29630 1
+ 70 17
+ 69 29632
+ 163 127
+ 462 29634
= 29635 1609
mulS 17 1
law 29637
subst 28182 235 29632 29638 28184
refl 29633
law 29640
subst 29636 29632 235 29639 29641
+ 29629 1
+ 462 13110
= 29643 29644
+ 14529 1
+ 1640 8
= 29646 29647
all 29648
spec 23 69 2996
spec 29649 70 29650
spec 29645 17 29651
subst 29631 29633 29591 29642 29652
= 29626 15938
refl 29624
law 29655
subst 29654 68 71 2996 29656
subst 29627 29628 29591 29653 29657
mulS 17 8
law 29659
subst 29623 29624 29591 29658 29660
= 29619 370
refl 29590
law 29663
subst 29662 28465 9 28483 29664
subst 29620 29621 29591 29661 29665
intro 29666
gen 29667
mp 29594 29618 29668
gen 29669
gen 29670
mp 75 29589 29671
intro 29672
= 236 27051
imp 65 29674
all 29675
= 29455 48
ind 65
= 15033 1
subst 13095 48 0 13093 13097
subst 29679 0 48 29680 29459
mp 29677 29678 29681
= 28261 1
= 29516 1
+ 64 5
* 6 17
= 1 29686
spec 62 1 2996
spec 61 5 29688
refl 27051
law 29690
subst 29687 27051 29685 29689 29691
= 29516 42
refl 29514
law 29694
subst 29693 59 64 2996 29695
subst 29684 29685 27051 29692 29696
subst 29683 29514 27051 29697 29521
intro 29698
gen 29699
mp 29676 29682 29700
gen 29701
mp 67 29673 29702
intro 29703
* 6 208
+ 236 208
= 29705 29706
imp 61 29707
all 29708
+ 29455 0
= 27169 29710
ind 61
= 27173 1
+ 15033 0
= 1 29714
add0 29455
law 29716
refl 29710
law 29718
subst 29715 29710 29455 29717 29719
subst 3269 29455 29710 29720 29492
subst 29713 0 29710 29721 27177
mp 29711 29712 29722
* 183 6
= 29724 1
+ 14794 183
= 29726 1
+ 60 6
+ 69 5
+ 29729 183
= 29730 1
+ 60 5
s 29732
+ 29729 17
s 29734
= 29735 1
+ 29514 1
s 29737
+ 29516 5
s 29739
= 29740 1
+ 29514 208
+ 29516 6
= 29743 28694
refl 29742
law 29745
subst 29744 29514 236 29524 29746
= 1 29743
addS 29514 1
law 29749
subst 29748 29742 29738 29750 29746
subst 29741 29742 29706 29747 29751
= 29735 208
+ 29729 1
+ 1411 5
= 29754 29755
+ 554 1
+ 1609 5
= 29757 29758
all 29759
spec 29 59 2996
spec 29760 1 29761
spec 29756 5 29762
refl 29733
law 29764
subst 29753 29732 29737 29763 29765
subst 29736 29738 29706 29752 29766
addS 60 5
law 29768
subst 29731 29733 29706 29767 29769
= 29726 28698
subst 29771 58 60 2996 27293
subst 29727 29728 29706 29770 29772
mulS 6 1
law 29774
subst 29725 27291 29706 29773 29775
intro 29776
gen 29777
mp 29709 29723 29778
gen 29779
mp 63 29704 29780
intro 29781
* 51 208
= 29783 208
imp 56 29784
all 29785
* 51 0
= 29787 0
ind 56
mul0 51
law 29790
mp 29788 29789 29791
* 51 6
= 29793 1
+ 55 51
+ 251 51
= 29796 1
+ 55 0
s 29798
+ 251 0
s 29800
= 29801 1
subst 10713 55 1 2996 10715
= 29801 208
add0 55
law 29805
refl 29799
law 29807
subst 29804 29798 55 29806 29808
subst 29802 10684 208 29803 29809
addS 55 0
law 29811
subst 29797 29799 208 29810 29812
mulS 51 1
law 29814
subst 29794 29795 208 29813 29815
intro 29816
gen 29817
mp 29786 29792 29818
mp 57 29782 29819
intro 29820
= 12731 1
+ 29455 1
+ 15033 5
= 29824 1
= 29824 13
refl 29823
law 29827
subst 29826 29455 0 29459 29828
subst 29825 2 1 14478 29829
mulS 1 0
law 29831
subst 29822 29823 1 29830 29832
gen 29833
mp 54 29821 29834
intro 29835
* 0 208
= 29837 0
imp 49 29838
all 29839
= 1915 0
ind 49
mp 29841 29842 12886
* 0 6
= 29844 1
+ 48 0
+ 13094 0
= 29847 1
add0 48
law 29849
subst 29848 48 0 2996 29850
mulS 0 1
law 29852
subst 29845 29846 0 29851 29853
intro 29854
gen 29855
mp 29840 29843 29856
mp 50 29836 29857
intro 29858
= 128 25
imp 29860 3058
= 143 8
imp 29862 8343
all 29863
spec 40 17 2996
spec 29864 5 29865
spec 29861 1 29866
= 150 1
= 15903 1
spec 14 5 10695
subst 29869 13 8 29870 2996
subst 29868 42 8 29871 15941
mp 36 29867 29872
intro 29873
gen 29874
gen 29875
gen 29876
mp 47 29859 29877
intro 29878
+ 17 208
= 29880 28465
imp 29881 37
imp 38 29882
all 29883
= 3160 10699
imp 29885 119
ind 38
subst 29423 10699 1 10703 2996
subst 1656 3160 1 29888 28710
intro 29889
mp 29886 29887 29890
= 28746 9
inj 25 8
law 29893
+ 127 6
= 29895 1
subst 29896 28465 9 28483 2996
= 1 29895
addS 17 1
law 29899
refl 29880
law 29901
subst 29898 29880 28746 29900 29902
subst 28749 29880 9 29897 29903
mp 29892 29894 29904
mp 36 2996 29905
intro 29906
intro 29907
gen 29908
mp 29884 29891 29909
gen 29910
gen 29911
mp 41 29879 29912
intro 29913
+ 127 18
= 29915 1
+ 2717 5
= 29917 1
+ 16348 1
+ 3482 1
= 29920 23895
spec 23158 17 23159
spec 29921 1 29922
= 29917 13
spec 15939 5 15940
refl 19
law 29926
subst 29924 18 16348 29925 29927
subst 29918 29919 31 29923 29928
= 1 29917
+ 2717 1
= 29931 23894
spec 18448 5 18449
spec 29932 1 29933
subst 29930 19 20 29934 29927
subst 29916 19 31 29929 29935
gen 29936
gen 29937
gen 29938
mp 35 29914 29939
intro 29940
+ 17 13
+ 150 17
= 1 29943
spec 18448 1 18449
spec 23157 5 29945
refl 26
law 29947
subst 29944 26 29942 29946 29948
= 29915 128
refl 20
law 29951
subst 29950 8 13 16374 29952
subst 29916 29942 26 29949 29953
subst 29918 20 26 29954 29934
gen 29955
gen 29956
gen 29957
mp 30 29941 29958
intro 29959
+ 18 208
+ 17 28465
= 29961 29962
imp 21 29963
all 29964
+ 8 0
+ 5 10699
= 29966 29967
ind 21
+ 18 0
= 29970 1
= 18 25
= 1 3160
refl 10699
law 29974
subst 29973 10699 1 10703 29975
subst 29972 1 10699 29976 5974
add0 8
law 29978
subst 29971 8 29967 29977 29979
mp 29968 29969 29980
+ 2717 6
= 29982 1
s 19
s 29917
= 29985 1
s 20
s 29915
= 29988 1
+ 17 9
+ 127 28478
= 29991 128
refl 29990
law 29993
subst 29992 9 28465 28486 29994
= 1 29991
addS 17 8
law 29997
subst 29996 29990 29987 29998 29994
subst 29989 29990 29962 29995 29999
= 29985 208
refl 29984
law 30002
subst 30001 19 20 2996 30003
subst 29986 29987 29962 30000 30004
addS 18 1
law 30006
subst 29983 29984 29962 30005 30007
intro 30008
gen 30009
mp 29965 29981 30010
gen 30011
gen 30012
mp 24 29960 30013
intro 30014
= 28465 25625
imp 14 30016
all 30017
= 10699 2
ind 14
= 1 16412
refl 2
law 30022
subst 30021 2 1 14478 30023
subst 29421 1 2 30024 10703
mp 30019 30020 30025
s 13
= 1 25628
spec 11 1 2996
spec 10 5 30029
subst 30028 25625 30027 30030 25657
= 28478 208
refl 9
law 30033
subst 30032 8 13 2996 30034
subst 28479 30027 25625 30031 30035
subst 28706 9 25625 30036 28483
intro 30037
gen 30038
mp 30018 30026 30039
gen 30040
mp 16 30015 30041
intro 30042
+ 6 208
s 28465
= 30044 30045
imp 10 30046
all 30047
+ 208 0
= 30049 10700
ind 10
+ 6 0
= 30052 1
subst 28651 1 10699 29976 28670
add0 208
law 30055
subst 30053 208 10700 30054 30056
mp 30050 30051 30057
+ 183 6
= 30059 1
s 7
s 25631
= 30062 1
s 9
s 28478
= 30065 208
refl 30064
law 30067
subst 30066 9 28465 28486 30068
= 30062 208
refl 30061
law 30071
subst 30070 7 9 2996 30072
subst 30063 30064 30045 30069 30073
addS 6 1
law 30075
subst 30060 30061 30045 30074 30076
intro 30077
gen 30078
mp 30048 30058 30079
gen 30080
mp 12 30043 30081
intro 30082
+ 0 208
= 30084 208
imp 3 30085
all 30086
= 12883 0
ind 3
mp 30088 30089 5970
+ 0 6
= 30091 1
s 2
s 16412
= 30094 208
refl 30093
law 30096
subst 30095 2 1 2996 30097
addS 0 1
law 30099
subst 30092 30093 208 30098 30100
intro 30101
gen 30102
mp 30087 30090 30103
mp 4 30083 30104"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (n3 = n4))))))) → (n0 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n4 = 0))) → (n3 = n4))))))) → (n0 = n1)))))) :=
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
