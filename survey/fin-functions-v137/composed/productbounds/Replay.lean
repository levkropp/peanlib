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
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
s 0
+ 7 2
v n10
s 9
= 8 10
bot
imp 11 12
all 13
imp 14 12
s 1
+ 16 2
v n3
* 7 18
s 19
= 17 20
imp 21 12
all 22
imp 23 12
v n4
* 2 20
+ 26 1
= 25 27
imp 28 12
all 29
imp 30 12
imp 31 12
imp 24 32
imp 33 12
z
s 35
s 36
+ 37 2
* 36 1
s 39
= 38 40
imp 41 12
all 42
imp 43 12
* 2 40
+ 45 36
= 0 46
imp 47 12
all 48
imp 49 12
imp 50 12
imp 44 51
imp 52 12
v n8
= 8 54
imp 55 12
all 56
imp 57 12
v n17
* 1 59
s 60
+ 61 2
s 7
* 63 18
s 64
= 62 65
imp 66 12
all 67
imp 68 12
* 2 65
+ 70 60
= 25 71
imp 72 12
all 73
imp 74 12
imp 75 12
imp 69 76
imp 77 12
imp 34 78
imp 58 79
all 80
all 81
s 25
+ 83 2
v n6
s 85
* 86 1
s 87
= 84 88
imp 89 12
all 90
imp 91 12
* 2 88
+ 93 25
= 0 94
imp 95 12
all 96
imp 97 12
imp 98 12
imp 92 99
imp 100 12
imp 101 12
imp 82 102
imp 103 12
imp 104 12
imp 53 105
imp 106 12
imp 107 12
all 108
imp 109 12
imp 110 12
all 111
imp 112 12
+ 36 2
= 114 0
imp 115 12
all 116
imp 117 12
= 114 1
imp 118 119
+ 0 2
= 121 36
imp 122 12
all 123
imp 124 12
= 2 35
imp 125 126
imp 127 12
imp 120 128
imp 129 12
+ 36 35
* 131 131
+ 132 36
+ 35 133
* 134 134
+ 135 35
+ 18 136
* 137 137
+ 138 18
+ 36 139
* 140 140
+ 141 36
+ 2 142
* 143 143
+ 144 2
= 0 145
imp 146 12
imp 130 147
imp 148 12
imp 149 12
imp 113 150
imp 151 12
imp 152 12
all 153
imp 154 12
imp 155 12
all 156
imp 157 12
imp 34 158
imp 15 159
all 160
all 161
imp 162 12
imp 6 163
imp 164 12
imp 165 12
all 166
imp 167 12
imp 168 12
all 169
imp 170 12
* 36 0
s 172
= 17 173
imp 174 12
all 175
imp 176 12
* 2 173
+ 178 1
= 18 179
imp 180 12
all 181
imp 182 12
imp 183 12
imp 177 184
imp 185 12
s 18
+ 187 2
= 188 54
imp 189 12
all 190
imp 191 12
v n5
* 187 193
s 194
= 8 195
imp 196 12
all 197
imp 198 12
* 2 195
+ 200 0
= 85 201
imp 202 12
all 203
imp 204 12
imp 205 12
imp 199 206
imp 207 12
s 187
* 209 193
s 210
= 17 211
imp 212 12
all 213
imp 214 12
* 2 211
+ 216 1
= 85 217
imp 218 12
all 219
imp 220 12
imp 221 12
imp 215 222
imp 223 12
+ 18 0
* 225 225
+ 226 18
= 193 227
= 25 5
v n15
s 230
= 8 231
imp 232 12
all 233
imp 234 12
v n9
s 236
= 38 237
imp 238 12
all 239
imp 240 12
* 1 2
= 242 10
imp 243 12
all 244
imp 245 12
= 2 36
imp 247 12
= 2 237
imp 248 249
imp 246 250
all 251
imp 252 12
imp 241 253
imp 254 12
* 237 2
= 256 230
imp 257 12
all 258
imp 259 12
= 256 0
imp 261 12
all 262
imp 263 12
imp 264 12
imp 260 265
imp 266 12
imp 267 12
imp 255 268
imp 269 12
v n21
s 271
v n12
* 272 273
v n14
= 274 275
v n11
v n7
+ 54 278
* 279 279
+ 280 54
+ 236 281
* 282 282
+ 283 236
+ 9 284
* 285 285
+ 286 9
+ 277 287
* 288 288
+ 289 277
+ 273 290
* 291 291
+ 292 273
s 293
+ 294 2
v n18
* 231 296
s 297
= 295 298
imp 299 12
all 300
imp 301 12
v n19
* 2 298
+ 304 293
= 303 305
imp 306 12
all 307
imp 308 12
imp 309 12
imp 302 310
imp 311 12
+ 0 1
* 313 313
+ 314 0
+ 18 315
* 316 316
+ 317 18
+ 25 318
* 319 319
+ 320 25
+ 193 321
* 322 322
+ 323 193
+ 85 324
* 325 325
+ 326 85
s 327
+ 328 2
v n13
s 330
* 331 296
s 332
= 329 333
imp 334 12
all 335
imp 336 12
* 2 333
+ 338 327
= 303 339
imp 340 12
all 341
imp 342 12
imp 343 12
imp 337 344
imp 345 12
* 277 25
* 9 193
+ 236 0
+ 54 18
+ 278 2
+ 85 1
+ 351 352
* 353 353
+ 354 351
+ 350 355
* 356 356
+ 357 350
+ 349 358
* 359 359
+ 360 349
+ 348 361
* 362 362
+ 363 348
+ 347 364
* 365 365
+ 366 347
= 330 367
imp 368 12
imp 346 369
imp 370 12
imp 371 12
imp 312 372
imp 373 12
imp 374 12
imp 276 375
imp 376 12
imp 377 12
all 378
imp 379 12
imp 380 12
all 381
imp 382 12
imp 383 12
all 384
imp 385 12
imp 386 12
all 387
imp 388 12
imp 389 12
all 390
imp 391 12
imp 392 12
all 393
imp 394 12
imp 395 12
all 396
imp 397 12
imp 398 12
all 399
imp 400 12
imp 401 12
all 402
imp 403 12
imp 404 12
all 405
imp 406 12
imp 407 12
all 408
imp 409 12
imp 410 12
all 411
imp 412 12
imp 413 12
all 414
imp 415 12
imp 270 416
imp 270 12
* 7 193
s 419
= 17 420
imp 421 12
all 422
imp 423 12
* 2 420
+ 425 1
= 85 426
imp 427 12
all 428
imp 429 12
imp 430 12
imp 424 431
imp 432 12
+ 0 5
* 434 434
+ 435 0
+ 18 436
* 437 437
+ 438 18
+ 25 439
* 440 440
+ 441 25
+ 193 442
* 443 443
+ 444 193
= 85 445
imp 446 12
all 447
imp 448 12
imp 449 12
all 450
imp 451 12
imp 452 12
all 453
imp 454 12
imp 455 12
all 456
imp 457 12
imp 458 12
all 459
imp 460 12
imp 461 12
all 462
imp 463 12
imp 464 12
imp 433 465
imp 466 12
imp 418 467
imp 468 12
imp 417 469
imp 470 12
imp 34 471
imp 235 472
all 473
all 474
imp 475 12
imp 229 476
imp 477 12
imp 478 12
imp 228 479
imp 480 12
imp 481 12
all 482
imp 483 12
imp 484 12
all 485
imp 486 12
imp 487 12
all 488
imp 489 12
imp 490 12
all 491
imp 492 12
imp 224 493
imp 208 494
imp 192 495
all 496
all 497
all 498
s 193
* 500 0
s 501
= 84 502
imp 503 12
all 504
imp 505 12
* 2 502
+ 507 25
= 18 508
imp 509 12
all 510
imp 511 12
imp 512 12
imp 506 513
imp 514 12
= 193 5
imp 34 464
imp 15 517
all 518
all 519
imp 520 12
imp 516 521
imp 522 12
imp 523 12
all 524
imp 525 12
imp 526 12
all 527
imp 528 12
imp 529 12
imp 515 530
imp 531 12
imp 532 12
imp 499 533
imp 534 12
imp 535 12
imp 186 536
imp 537 12
imp 538 12
imp 171 539
imp 540 12
imp 541 12
all 542
imp 543 12
imp 544 12
all 545
imp 546 12
imp 547 12
all 548
imp 549 12
imp 550 12
all 551
imp 552 12
all 553
all 554
all 555
s 273
= 8 557
imp 558 12
all 559
imp 560 12
* 1 303
s 562
+ 563 2
= 564 65
imp 565 12
all 566
imp 567 12
+ 70 562
= 25 569
imp 570 12
all 571
imp 572 12
imp 573 12
imp 568 574
imp 575 12
imp 34 576
imp 58 577
all 578
all 579
imp 580 102
imp 581 12
imp 582 12
imp 53 583
imp 584 12
imp 585 12
all 586
imp 587 12
imp 588 12
all 589
imp 590 12
imp 591 150
imp 592 12
imp 593 12
all 594
imp 595 12
imp 596 12
all 597
imp 598 12
imp 34 599
imp 561 600
all 601
all 602
imp 603 12
imp 516 604
imp 605 12
imp 606 12
all 607
imp 608 12
imp 609 12
all 610
imp 611 12
* 36 193
s 613
= 84 614
imp 615 12
all 616
imp 617 12
* 2 614
+ 619 25
= 85 620
imp 621 12
all 622
imp 623 12
imp 624 12
imp 618 625
imp 626 12
= 188 9
imp 628 12
all 629
imp 630 12
* 187 54
s 632
= 8 633
imp 634 12
all 635
imp 636 12
* 2 633
+ 638 0
= 236 639
imp 640 12
all 641
imp 642 12
imp 643 12
imp 637 644
imp 645 12
* 209 54
s 647
= 17 648
imp 649 12
all 650
imp 651 12
* 2 648
+ 653 1
= 236 654
imp 655 12
all 656
imp 657 12
imp 658 12
imp 652 659
imp 660 12
s 59
= 8 662
imp 663 12
all 664
imp 665 12
= 256 59
imp 667 12
all 668
imp 669 12
imp 670 265
imp 671 12
imp 672 12
imp 255 673
imp 674 12
imp 675 416
imp 675 12
imp 677 467
imp 678 12
imp 676 679
imp 680 12
imp 34 681
imp 666 682
all 683
all 684
imp 685 12
imp 229 686
imp 687 12
imp 688 12
imp 228 689
imp 690 12
imp 691 12
all 692
imp 693 12
imp 694 12
all 695
imp 696 12
imp 697 12
all 698
imp 699 12
imp 700 12
all 701
imp 702 12
imp 661 703
imp 646 704
imp 631 705
all 706
all 707
all 708
s 278
* 710 193
s 711
= 188 712
imp 713 12
all 714
imp 715 12
* 2 712
+ 717 18
= 85 718
imp 719 12
all 720
imp 721 12
imp 722 12
imp 716 723
imp 724 12
imp 561 517
all 726
all 727
imp 728 12
imp 229 729
imp 730 12
imp 731 12
all 732
imp 733 12
imp 734 12
all 735
imp 736 12
imp 737 12
imp 725 738
imp 739 12
imp 740 12
imp 709 741
imp 742 12
imp 743 12
imp 627 744
imp 745 12
imp 746 12
imp 612 747
imp 748 12
= 8 710
imp 750 12
all 751
imp 752 12
s 54
= 17 754
imp 755 12
all 756
imp 757 12
s 315
+ 759 2
* 10 330
s 761
= 760 762
imp 763 12
all 764
imp 765 12
* 2 762
+ 767 315
= 275 768
imp 769 12
all 770
imp 771 12
imp 772 12
imp 766 773
imp 774 12
+ 25 18
* 776 776
+ 777 25
+ 193 778
* 779 779
+ 780 193
+ 85 781
* 782 782
+ 783 85
+ 278 784
* 785 785
+ 786 278
+ 54 787
* 788 788
+ 789 54
s 790
+ 791 2
* 237 1
s 793
= 792 794
imp 795 12
all 796
imp 797 12
* 2 794
+ 799 790
= 0 800
imp 801 12
all 802
imp 803 12
imp 804 12
imp 798 805
imp 806 12
imp 807 12
imp 775 808
imp 809 12
imp 810 12
all 811
imp 812 12
imp 813 12
all 814
imp 815 12
imp 816 12
all 817
imp 818 12
imp 819 12
all 820
imp 821 12
imp 822 12
all 823
imp 824 12
imp 825 12
all 826
imp 827 12
imp 828 12
all 829
imp 830 12
imp 831 12
all 832
imp 833 12
imp 758 834
imp 753 835
imp 749 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
v n16
s 847
* 848 59
s 849
= 760 850
imp 851 12
all 852
imp 853 12
* 2 850
+ 855 315
= 296 856
imp 857 12
all 858
imp 859 12
imp 860 12
imp 854 861
imp 862 12
+ 9 236
* 864 864
+ 865 9
+ 277 866
* 867 867
+ 868 277
+ 273 869
* 870 870
+ 871 273
+ 330 872
* 873 873
+ 874 330
+ 275 875
* 876 876
+ 877 275
s 878
+ 879 2
* 231 1
s 881
= 880 882
imp 883 12
all 884
imp 885 12
* 2 882
+ 887 878
= 0 888
imp 889 12
all 890
imp 891 12
imp 892 12
imp 886 893
imp 894 12
imp 895 12
imp 863 896
imp 897 12
imp 898 12
all 899
imp 900 12
imp 901 12
all 902
imp 903 12
= 792 882
imp 905 12
all 906
imp 907 12
+ 887 790
= 0 909
imp 910 12
all 911
imp 912 12
imp 913 12
imp 908 914
imp 915 12
imp 916 12
imp 863 917
imp 918 12
imp 919 12
all 920
imp 921 12
imp 922 12
all 923
imp 924 12
= 277 193
= 9 25
= 236 18
= 54 0
= 278 1
= 85 2
imp 931 12
imp 930 932
imp 933 12
imp 934 12
imp 929 935
imp 936 12
imp 937 12
imp 928 938
imp 939 12
imp 940 12
imp 927 941
imp 942 12
imp 943 12
imp 926 944
imp 945 12
imp 925 946
imp 904 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
all 963
= 8 754
imp 965 12
all 966
imp 967 12
* 36 278
s 969
= 760 970
imp 971 12
all 972
imp 973 12
* 2 970
+ 975 315
= 54 976
imp 977 12
all 978
imp 979 12
imp 980 12
imp 974 981
imp 982 12
* 83 1
s 984
= 188 985
imp 986 12
all 987
imp 988 12
* 2 985
+ 990 18
= 0 991
imp 992 12
all 993
imp 994 12
imp 995 12
imp 989 996
imp 997 12
imp 998 12
imp 983 999
imp 1000 12
imp 1001 12
all 1002
imp 1003 12
imp 1004 12
all 1005
imp 1006 12
* 1 230
s 1008
+ 1009 2
= 1010 65
imp 1011 12
all 1012
imp 1013 12
+ 70 1008
= 25 1015
imp 1016 12
all 1017
imp 1018 12
imp 1019 12
imp 1014 1020
imp 1021 12
imp 34 1022
imp 58 1023
all 1024
all 1025
imp 1026 102
imp 1027 12
imp 1028 12
imp 53 1029
imp 1030 12
imp 1031 12
all 1032
imp 1033 12
imp 1034 12
all 1035
imp 1036 12
imp 1037 150
imp 1038 12
imp 1039 12
all 1040
imp 1041 12
imp 1042 12
all 1043
imp 1044 12
imp 1007 1045
imp 968 1046
imp 749 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
= 85 5
= 8 331
imp 1059 12
all 1060
imp 1061 12
v n20
* 1 1063
s 1064
+ 1065 2
= 1066 65
imp 1067 12
all 1068
imp 1069 12
+ 70 1064
= 25 1071
imp 1072 12
all 1073
imp 1074 12
imp 1075 12
imp 1070 1076
imp 1077 12
imp 34 1078
imp 58 1079
all 1080
all 1081
imp 1082 102
imp 1083 12
imp 1084 12
imp 53 1085
imp 1086 12
imp 1087 12
all 1088
imp 1089 12
imp 1090 12
all 1091
imp 1092 12
imp 1093 150
imp 1094 12
imp 1095 12
all 1096
imp 1097 12
imp 1098 12
all 1099
imp 1100 12
imp 34 1101
imp 1062 1102
all 1103
all 1104
imp 1105 12
imp 1058 1106
imp 1107 12
imp 1108 12
all 1109
imp 1110 12
imp 1111 12
all 1112
imp 1113 12
+ 500 2
* 36 85
s 1116
= 1115 1117
imp 1118 12
all 1119
imp 1120 12
* 2 1117
+ 1122 193
= 278 1123
imp 1124 12
all 1125
imp 1126 12
imp 1127 12
imp 1121 1128
imp 1129 12
= 188 277
imp 1131 12
all 1132
imp 1133 12
* 187 236
s 1135
= 8 1136
imp 1137 12
all 1138
imp 1139 12
* 2 1136
+ 1141 0
= 9 1142
imp 1143 12
all 1144
imp 1145 12
imp 1146 12
imp 1140 1147
imp 1148 12
* 209 236
s 1150
= 17 1151
imp 1152 12
all 1153
imp 1154 12
* 2 1151
+ 1156 1
= 9 1157
imp 1158 12
all 1159
imp 1160 12
imp 1161 12
imp 1155 1162
imp 1163 12
s 296
= 8 1165
imp 1166 12
all 1167
imp 1168 12
= 256 296
imp 1170 12
all 1171
imp 1172 12
imp 1173 265
imp 1174 12
imp 1175 12
imp 255 1176
imp 1177 12
imp 1178 416
imp 1178 12
imp 1180 467
imp 1181 12
imp 1179 1182
imp 1183 12
imp 34 1184
imp 1169 1185
all 1186
all 1187
imp 1188 12
imp 229 1189
imp 1190 12
imp 1191 12
imp 228 1192
imp 1193 12
imp 1194 12
all 1195
imp 1196 12
imp 1197 12
all 1198
imp 1199 12
imp 1200 12
all 1201
imp 1202 12
imp 1203 12
all 1204
imp 1205 12
imp 1164 1206
imp 1149 1207
imp 1134 1208
all 1209
all 1210
all 1211
* 754 85
s 1213
= 84 1214
imp 1215 12
all 1216
imp 1217 12
* 2 1214
+ 1219 25
= 278 1220
imp 1221 12
all 1222
imp 1223 12
imp 1224 12
imp 1218 1225
imp 1226 12
imp 1062 517
all 1228
all 1229
imp 1230 12
imp 516 1231
imp 1232 12
imp 1233 12
all 1234
imp 1235 12
imp 1236 12
all 1237
imp 1238 12
imp 1239 12
imp 1227 1240
imp 1241 12
imp 1242 12
imp 1212 1243
imp 1244 12
imp 1245 12
imp 1130 1246
imp 1247 12
imp 1248 12
imp 1114 1249
imp 1250 12
= 8 237
imp 1252 12
all 1253
imp 1254 12
s 500
* 1256 54
s 1257
= 760 1258
imp 1259 12
all 1260
imp 1261 12
* 2 1258
+ 1263 315
= 236 1264
imp 1265 12
all 1266
imp 1267 12
imp 1268 12
imp 1262 1269
imp 1270 12
imp 1271 999
imp 1272 12
imp 1273 12
all 1274
imp 1275 12
imp 1276 12
all 1277
imp 1278 12
= 38 187
imp 1280 12
all 1281
imp 1282 12
= 242 83
imp 1284 12
all 1285
imp 1286 12
= 2 187
imp 248 1288
imp 1287 1289
all 1290
imp 1291 12
imp 1283 1292
imp 1293 12
* 187 2
= 1295 236
imp 1296 12
all 1297
imp 1298 12
= 1295 0
imp 1300 12
all 1301
imp 1302 12
imp 1303 12
imp 1299 1304
imp 1305 12
imp 1306 12
imp 1294 1307
imp 1308 12
* 231 273
= 1310 275
* 1165 271
s 1312
= 760 1313
imp 1314 12
all 1315
imp 1316 12
v n22
* 2 1313
+ 1319 315
= 1318 1320
imp 1321 12
all 1322
imp 1323 12
imp 1324 12
imp 1317 1325
imp 1326 12
* 662 1
s 1328
= 880 1329
imp 1330 12
all 1331
imp 1332 12
* 2 1329
+ 1334 878
= 0 1335
imp 1336 12
all 1337
imp 1338 12
imp 1339 12
imp 1333 1340
imp 1341 12
imp 1342 12
imp 1327 1343
imp 1344 12
imp 1345 12
all 1346
imp 1347 12
imp 1348 12
all 1349
imp 1350 12
imp 1327 917
imp 1352 12
imp 1353 12
all 1354
imp 1355 12
imp 1356 12
all 1357
imp 1358 12
imp 1359 369
imp 1360 12
imp 1361 12
imp 1351 1362
imp 1363 12
imp 1364 12
imp 1311 1365
imp 1366 12
imp 1367 12
all 1368
imp 1369 12
imp 1370 12
all 1371
imp 1372 12
imp 1373 12
all 1374
imp 1375 12
imp 1376 12
all 1377
imp 1378 12
imp 1379 12
all 1380
imp 1381 12
imp 1382 12
all 1383
imp 1384 12
imp 1385 12
all 1386
imp 1387 12
imp 1388 12
all 1389
imp 1390 12
imp 1391 12
all 1392
imp 1393 12
imp 1394 12
all 1395
imp 1396 12
imp 1397 12
all 1398
imp 1399 12
imp 1400 12
all 1401
imp 1402 12
imp 1403 12
all 1404
imp 1405 12
imp 1309 1406
imp 1309 12
* 500 54
s 1409
= 760 1410
imp 1411 12
all 1412
imp 1413 12
* 2 1410
+ 1415 315
= 236 1416
imp 1417 12
all 1418
imp 1419 12
imp 1420 12
imp 1414 1421
imp 1422 12
imp 1423 999
imp 1424 12
imp 1425 12
all 1426
imp 1427 12
imp 1428 12
all 1429
imp 1430 12
imp 1431 465
imp 1432 12
imp 1408 1433
imp 1434 12
imp 1407 1435
imp 1436 12
imp 1279 1437
imp 1255 1438
imp 192 1439
imp 1251 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
imp 1451 12
imp 1057 1452
imp 1453 12
imp 1454 12
imp 964 1455
imp 1456 12
imp 1457 12
imp 846 1458
imp 1459 12
imp 1460 12
imp 556 1461
imp 1462 12
= 18 5
imp 1464 163
imp 1465 12
imp 1466 12
all 1467
imp 1468 12
imp 1469 12
all 1470
imp 1471 12
* 36 18
s 1473
= 8 1474
imp 1475 12
all 1476
imp 1477 12
* 2 1474
+ 1479 0
= 25 1480
imp 1481 12
all 1482
imp 1483 12
imp 1484 12
imp 1478 1485
imp 1486 12
* 187 85
s 1488
= 8 1489
imp 1490 12
all 1491
imp 1492 12
* 2 1489
+ 1494 0
= 278 1495
imp 1496 12
all 1497
imp 1498 12
imp 1499 12
imp 1493 1500
imp 1501 12
* 209 85
s 1503
= 17 1504
imp 1505 12
all 1506
imp 1507 12
* 2 1504
+ 1509 1
= 278 1510
imp 1511 12
all 1512
imp 1513 12
imp 1514 12
imp 1508 1515
imp 1516 12
imp 1517 493
imp 1502 1518
imp 192 1519
all 1520
all 1521
all 1522
* 500 18
s 1524
= 17 1525
imp 1526 12
all 1527
imp 1528 12
* 2 1525
+ 1530 1
= 25 1531
imp 1532 12
all 1533
imp 1534 12
imp 1535 12
imp 1529 1536
imp 1537 12
imp 6 521
imp 1539 12
imp 1540 12
all 1541
imp 1542 12
imp 1543 12
all 1544
imp 1545 12
imp 1546 12
imp 1538 1547
imp 1548 12
imp 1549 12
imp 1523 1550
imp 1551 12
imp 1552 12
imp 1487 1553
imp 1554 12
imp 1555 12
imp 1472 1556
imp 1557 12
= 38 278
imp 1559 12
all 1560
imp 1561 12
+ 754 2
= 1563 331
imp 1564 12
all 1565
imp 1566 12
= 114 278
imp 1568 12
all 1569
imp 1570 12
+ 710 2
s 275
= 1572 1573
imp 1574 12
all 1575
imp 1576 12
= 114 85
imp 1578 12
all 1579
imp 1580 12
= 114 193
imp 1582 12
all 1583
imp 1584 12
= 8 273
imp 1586 12
all 1587
imp 1588 12
v n23
* 1 1590
s 1591
+ 1592 2
= 1593 65
imp 1594 12
all 1595
imp 1596 12
+ 70 1591
= 25 1598
imp 1599 12
all 1600
imp 1601 12
imp 1602 12
imp 1597 1603
imp 1604 12
imp 34 1605
imp 1589 1606
all 1607
all 1608
+ 86 2
* 10 1
s 1611
= 1610 1612
imp 1613 12
all 1614
imp 1615 12
* 2 1612
+ 1617 85
= 0 1618
imp 1619 12
all 1620
imp 1621 12
imp 1622 12
imp 1616 1623
imp 1624 12
imp 1625 12
imp 1609 1626
imp 1627 12
imp 1628 12
imp 53 1629
imp 1630 12
imp 1631 12
all 1632
imp 1633 12
imp 1634 12
all 1635
imp 1636 12
= 8 277
imp 1638 12
all 1639
imp 1640 12
imp 1641 1606
all 1642
all 1643
= 1115 794
imp 1645 12
all 1646
imp 1647 12
+ 799 193
= 0 1649
imp 1650 12
all 1651
imp 1652 12
imp 1653 12
imp 1648 1654
imp 1655 12
imp 1656 12
imp 1644 1657
imp 1658 12
imp 1659 12
imp 53 1660
imp 1661 12
imp 1662 12
all 1663
imp 1664 12
imp 1665 12
all 1666
imp 1667 12
= 8 9
imp 1669 12
all 1670
imp 1671 12
* 1 37
s 1673
+ 1674 2
= 1675 65
imp 1676 12
all 1677
imp 1678 12
+ 70 1673
= 25 1680
imp 1681 12
all 1682
imp 1683 12
imp 1684 12
imp 1679 1685
imp 1686 12
imp 34 1687
imp 1672 1688
all 1689
all 1690
* 754 1
s 1692
= 84 1693
imp 1694 12
all 1695
imp 1696 12
* 2 1693
+ 1698 25
= 0 1699
imp 1700 12
all 1701
imp 1702 12
imp 1703 12
imp 1697 1704
imp 1705 12
imp 1706 12
imp 1691 1707
imp 1708 12
imp 1709 12
imp 53 1710
imp 1711 12
imp 1712 12
all 1713
imp 1714 12
imp 1715 12
all 1716
imp 1717 12
= 8 236
imp 1719 12
all 1720
imp 1721 12
imp 1722 1688
all 1723
all 1724
* 710 1
s 1726
= 188 1727
imp 1728 12
all 1729
imp 1730 12
* 2 1727
+ 1732 18
= 0 1733
imp 1734 12
all 1735
imp 1736 12
imp 1737 12
imp 1731 1738
imp 1739 12
imp 1740 12
imp 1725 1741
imp 1742 12
imp 1743 12
imp 53 1744
imp 1745 12
imp 1746 12
all 1747
imp 1748 12
imp 1749 12
all 1750
imp 1751 12
+ 9 2
= 1753 25
imp 1754 12
all 1755
imp 1756 12
+ 25 2
* 9 0
= 1758 1759
imp 1760 12
all 1761
imp 1762 12
+ 236 2
= 1764 18
imp 1765 12
all 1766
imp 1767 12
+ 18 2
* 236 1
= 1769 1770
imp 1771 12
all 1772
imp 1773 12
imp 1774 12
imp 1768 1775
imp 1776 12
imp 1777 12
imp 1763 1778
imp 1779 12
imp 1780 12
imp 1757 1781
imp 1782 12
imp 1752 1783
imp 1718 1784
imp 1668 1785
imp 1637 1786
all 1787
all 1788
all 1789
all 1790
imp 1791 12
imp 1585 1792
imp 1793 12
imp 1794 12
imp 1581 1795
imp 1796 12
imp 816 1797
imp 1577 1798
imp 1571 1799
imp 1567 1800
all 1801
all 1802
all 1803
all 1804
all 1805
all 1806
all 1807
all 1808
imp 1562 1809
imp 1558 1810
all 1811
all 1812
all 1813
all 1814
all 1815
all 1816
all 1817
imp 1463 1818"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 8 6
imp 105 89
all 106
imp 107 89
all 108
= 5 1
= 25 5
imp 111 89
all 112
imp 113 89
imp 110 114
all 115
all 116
v n3
+ 118 1
= 119 17
imp 120 89
all 121
imp 122 89
= 119 5
imp 124 89
all 125
imp 126 89
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 1
= 134 118
imp 135 89
all 136
imp 137 89
+ 133 17
+ 139 1
+ 118 5
= 140 141
imp 142 89
all 143
imp 144 89
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 17
+ 152 1
* 118 5
= 153 154
imp 155 89
all 156
imp 157 89
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 1
= 165 18
imp 166 89
all 167
imp 168 89
imp 169 123
all 170
all 171
all 172
s 17
+ 174 1
= 175 6
imp 176 89
all 177
imp 178 89
imp 114 179
all 180
all 181
= 7 5
imp 183 89
all 184
imp 185 89
imp 186 89
all 187
= 175 5
imp 189 89
all 190
imp 191 89
imp 110 89
imp 192 193
all 194
all 195
= 1 0
imp 197 89
s 1
= 5 199
imp 200 89
all 201
imp 202 89
imp 198 203
all 204
imp 114 89
= 8 17
imp 207 89
all 208
imp 209 89
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
+ 133 118
s 222
+ 223 1
= 224 18
imp 225 89
all 226
imp 227 89
* 222 222
+ 229 133
s 230
+ 231 1
* 18 18
+ 233 17
= 232 234
imp 235 89
all 236
imp 237 89
imp 228 238
all 239
all 240
all 241
all 242
+ 118 17
* 244 244
+ 245 118
* 8 8
+ 247 5
= 246 248
= 244 8
imp 249 250
all 251
all 252
all 253
all 254
= 118 5
= 17 1
imp 257 89
imp 256 258
imp 259 89
imp 249 260
all 261
all 262
all 263
all 264
+ 51 1
= 266 5
imp 267 89
all 268
imp 269 89
imp 270 203
all 271
= 266 6
imp 273 89
all 274
imp 275 89
all 276
s 118
= 7 278
imp 279 89
all 280
imp 281 89
* 278 1
+ 283 5
= 284 17
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
all 295
* 174 118
s 297
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 133
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
* 1 298
+ 312 5
= 133 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 302 318
imp 319 89
imp 311 320
all 321
all 322
all 323
all 324
imp 320 89
all 326
imp 327 89
all 328
all 329
all 330
= 7 17
imp 332 89
all 333
imp 334 89
imp 206 335
all 336
all 337
s 133
+ 339 1
v n5
s 341
= 340 342
imp 343 89
all 344
imp 345 89
* 339 5
+ 347 118
= 348 341
* 339 1
+ 350 17
= 351 341
imp 352 210
imp 349 353
imp 346 354
all 355
all 356
all 357
all 358
all 359
all 360
= 175 278
imp 362 89
all 363
imp 364 89
+ 283 17
= 366 133
imp 367 89
all 368
imp 369 89
imp 370 89
imp 365 371
imp 372 89
= 284 133
imp 374 89
all 375
imp 376 89
imp 377 89
imp 282 378
imp 379 89
imp 380 110
imp 373 381
all 382
all 383
all 384
all 385
imp 320 311
all 387
all 388
all 389
all 390
* 278 133
s 392
= 175 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 17
= 341 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
= 7 393
imp 407 89
all 408
imp 409 89
+ 398 5
= 341 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 410 416
imp 417 89
imp 418 110
imp 406 419
all 420
all 421
all 422
all 423
all 424
s 51
+ 426 1
* 51 5
s 428
= 427 429
imp 430 89
all 431
imp 432 89
* 1 429
+ 434 51
= 17 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
v n6
s 443
= 175 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
s 174
* 453 118
s 454
= 452 455
imp 456 89
all 457
imp 458 89
* 1 455
+ 460 450
= 133 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
imp 320 468
imp 448 469
all 470
all 471
+ 278 1
s 339
* 474 5
s 475
= 473 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 118
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 472 490
imp 491 89
imp 492 89
imp 442 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
= 175 449
imp 502 89
all 503
imp 504 89
v n8
* 5 506
s 507
+ 508 1
= 509 455
imp 510 89
all 511
imp 512 89
+ 460 507
= 133 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 513 519
imp 520 89
imp 320 521
imp 505 522
all 523
all 524
* 342 5
s 526
= 473 527
imp 528 89
all 529
imp 530 89
* 1 527
+ 532 118
= 17 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
imp 540 89
imp 525 541
imp 542 89
imp 543 89
imp 442 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
* 1 118
= 5 553
imp 554 89
imp 552 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 501 560
all 561
all 562
all 563
= 175 0
imp 565 89
all 566
imp 567 89
* 5 443
s 569
+ 570 1
= 571 455
imp 572 89
all 573
imp 574 89
+ 460 569
= 133 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 575 581
imp 582 89
imp 320 583
imp 568 584
all 585
all 586
= 473 429
imp 588 89
all 589
imp 590 89
+ 434 118
= 17 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
imp 599 89
imp 587 600
imp 601 89
imp 602 89
imp 442 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
= 1 51
imp 611 612
all 613
all 614
= 266 17
imp 616 89
all 617
imp 618 89
= 266 69
imp 620 89
all 621
imp 622 89
imp 270 623
imp 619 624
all 625
all 626
= 175 443
imp 628 89
all 629
imp 630 89
imp 631 469
all 632
all 633
s 347
= 473 635
imp 636 89
all 637
imp 638 89
* 1 635
+ 640 118
= 17 641
imp 642 89
all 643
imp 644 89
imp 645 89
imp 639 646
imp 647 89
imp 648 89
imp 634 649
imp 650 89
imp 651 89
imp 442 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 660 270
all 661
all 662
imp 270 663
all 664
= 340 527
imp 666 89
all 667
imp 668 89
+ 532 133
= 17 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 669 675
imp 676 89
imp 677 89
imp 525 678
imp 679 89
imp 680 89
imp 442 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 552 110
imp 689 690
all 691
all 692
all 693
all 694
* 118 1
= 696 17
imp 697 89
all 698
imp 699 89
= 696 69
imp 701 89
all 702
imp 703 89
imp 700 704
all 705
all 706
all 707
imp 179 114
all 709
all 710
= 25 69
imp 712 89
all 713
imp 714 89
imp 270 715
all 716
all 717
= 8 118
imp 719 89
all 720
imp 721 89
= 59 17
imp 723 89
all 724
imp 725 89
imp 722 726
imp 270 727
all 728
imp 127 89
imp 729 730
imp 731 89
imp 732 89
imp 270 733
imp 734 89
imp 735 89
all 736
imp 737 89
all 738
all 739
* 5 5
* 5 741
s 742
= 58 743
imp 744 89
all 745
imp 746 89
imp 270 747
all 748
* 118 17
* 750 59
* 154 70
= 751 752
all 753
all 754
all 755
all 756
= 266 133
imp 758 89
all 759
imp 760 89
= 8 133
imp 762 89
all 763
imp 764 89
= 59 341
imp 766 89
all 767
imp 768 89
imp 765 769
imp 270 770
all 771
= 25 118
imp 773 89
all 774
imp 775 89
* 174 341
s 777
* 778 5
* 278 341
s 780
* 781 1
s 782
= 779 783
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 335 790
imp 776 791
imp 772 792
imp 761 793
all 794
all 795
all 796
all 797
s 70
* 5 799
+ 800 1
* 17 801
s 802
s 69
* 804 799
= 803 805
all 806
all 807
all 808
= 59 118
imp 810 89
all 811
imp 812 89
imp 210 813
imp 270 814
all 815
= 7 118
imp 817 89
all 818
imp 819 89
* 6 133
s 821
* 822 1
* 393 17
s 824
= 823 825
imp 826 89
all 827
imp 828 89
imp 820 829
all 830
imp 831 89
all 832
imp 833 89
imp 816 834
imp 619 835
all 836
all 837
s 283
+ 750 5
* 839 840
+ 17 841
* 1 840
+ 843 17
* 844 278
+ 845 5
= 842 846
all 847
all 848
all 849
all 850
* 393 1
= 852 5
imp 853 89
all 854
imp 855 89
+ 341 5
= 857 399
imp 858 89
all 859
imp 860 89
imp 861 89
imp 397 862
imp 863 89
imp 856 864
imp 406 865
all 866
all 867
all 868
all 869
all 870
= 266 118
imp 872 89
all 873
imp 874 89
= 59 133
imp 876 89
all 877
imp 878 89
imp 722 879
imp 270 880
all 881
= 5 399
imp 883 89
all 884
imp 885 89
imp 886 89
imp 397 887
imp 888 89
= 175 341
imp 890 89
all 891
imp 892 89
* 174 443
s 894
= 7 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 5
= 449 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
= 118 901
imp 909 89
all 910
imp 911 89
imp 912 89
imp 899 913
imp 914 89
imp 908 915
imp 893 916
all 917
all 918
imp 919 89
imp 889 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 722 925
imp 882 926
imp 875 927
all 928
all 929
all 930
all 931
imp 320 765
all 933
all 934
all 935
all 936
= 134 5
imp 938 89
all 939
imp 940 89
* 174 133
s 942
= 7 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 5
= 118 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 908 956
imp 893 957
all 958
all 959
imp 960 89
all 961
imp 962 89
imp 941 963
imp 729 964
imp 270 965
all 966
all 967
all 968
all 969
* 174 449
s 971
= 7 972
imp 973 89
all 974
imp 975 89
* 1 972
+ 977 5
= 506 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 976 983
imp 984 89
imp 985 320
imp 631 986
all 987
all 988
imp 989 89
imp 648 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
all 998
all 999
all 1000
all 1001
* 174 506
s 1003
= 7 1004
imp 1005 89
all 1006
imp 1007 89
v n9
* 1 1004
+ 1010 5
= 1009 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1008 1016
imp 1017 89
imp 1018 908
imp 893 1019
all 1020
all 1021
= 175 118
imp 1023 89
all 1024
imp 1025 89
= 341 949
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 947 1031
imp 1032 89
imp 1033 908
imp 1026 1034
imp 1022 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
* 118 341
s 1044
+ 1045 1
= 1046 476
imp 1047 89
all 1048
imp 1049 89
+ 481 1044
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 1058 89
imp 472 1059
imp 1060 89
imp 1061 89
imp 442 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 660 1070
all 1071
all 1072
all 1073
* 5 341
s 1075
+ 1076 1
= 1077 455
imp 1078 89
all 1079
imp 1080 89
+ 460 1075
= 133 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 320 1089
imp 568 1090
all 1091
all 1092
imp 442 89
imp 1093 1094
imp 1095 89
imp 1096 89
imp 442 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
all 1105
= 175 51
imp 1107 89
all 1108
imp 1109 89
imp 1110 1090
all 1111
all 1112
* 426 5
s 1114
= 473 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 118
= 17 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
imp 1128 89
imp 1113 1129
imp 1130 89
imp 1131 89
imp 442 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
all 1140
imp 660 89
all 1142
imp 1143 89
all 1144
all 1145
* 5 1009
s 1147
+ 1148 1
= 1149 455
imp 1150 89
all 1151
imp 1152 89
+ 460 1147
= 133 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1153 1159
imp 1160 89
imp 320 1161
imp 631 1162
all 1163
all 1164
imp 1165 649
imp 1166 89
imp 1167 89
imp 442 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
+ 506 443
= 175 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 1162
all 1182
all 1183
* 341 118
s 1185
+ 1186 1
+ 443 133
s 1188
* 1189 5
s 1190
= 1187 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 1185
= 17 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1204 89
imp 1184 1205
imp 1206 89
imp 1207 89
imp 442 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1176 1216
all 1217
all 1218
imp 660 1219
all 1220
all 1221
all 1222
= 17 248
v n10
s 1225
= 175 1226
imp 1227 89
all 1228
imp 1229 89
= 175 506
imp 1231 89
all 1232
imp 1233 89
v n17
* 5 1235
s 1236
+ 1237 1
= 1238 455
imp 1239 89
all 1240
imp 1241 89
+ 460 1236
= 133 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 320 1250
imp 1234 1251
all 1252
all 1253
* 444 5
s 1255
= 340 1256
imp 1257 89
all 1258
imp 1259 89
* 1 1256
+ 1261 133
= 17 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
imp 1269 89
imp 1254 1270
imp 1271 89
imp 1272 89
imp 442 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 619 267
= 25 51
imp 1283 89
all 1284
imp 1285 89
imp 1286 197
imp 1287 89
imp 1282 1288
imp 1289 89
+ 51 0
* 1291 1291
+ 1292 51
+ 0 1293
* 1294 1294
+ 1295 0
+ 118 1296
* 1297 1297
+ 1298 118
+ 51 1299
* 1300 1300
+ 1301 51
+ 1 1302
* 1303 1303
+ 1304 1
= 17 1305
imp 1306 89
imp 1290 1307
imp 1308 89
imp 1309 89
imp 1281 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 320 1318
imp 1230 1319
all 1320
all 1321
imp 1322 89
imp 1224 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
* 51 17
s 1332
= 7 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 5
= 118 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
= 473 506
imp 1347 89
all 1348
imp 1349 89
= 175 781
imp 1351 89
all 1352
imp 1353 89
* 1 781
+ 1355 17
= 443 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
s 278
* 1364 341
s 1365
= 7 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 5
= 443 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
= 341 246
= 133 248
v n15
s 1382
= 175 1383
imp 1384 89
all 1385
imp 1386 89
s 1009
= 427 1388
imp 1389 89
all 1390
imp 1391 89
= 59 1226
imp 1393 89
all 1394
imp 1395 89
imp 612 89
= 1 1388
imp 1397 1398
imp 1396 1399
all 1400
imp 1401 89
imp 1392 1402
imp 1403 89
* 1388 1
= 1405 1382
imp 1406 89
all 1407
imp 1408 89
= 1405 17
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1409 1414
imp 1415 89
imp 1416 89
imp 1404 1417
imp 1418 89
v n21
s 1420
v n12
* 1421 1422
v n14
= 1423 1424
v n11
+ 506 449
* 1427 1427
+ 1428 506
+ 1009 1429
* 1430 1430
+ 1431 1009
+ 1225 1432
* 1433 1433
+ 1434 1225
+ 1426 1435
* 1436 1436
+ 1437 1426
+ 1422 1438
* 1439 1439
+ 1440 1422
s 1441
+ 1442 1
v n18
* 1383 1444
s 1445
= 1443 1446
imp 1447 89
all 1448
imp 1449 89
v n19
* 1 1446
+ 1452 1441
= 1451 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1450 1458
imp 1459 89
+ 118 234
* 1461 1461
+ 1462 118
+ 133 1463
* 1464 1464
+ 1465 133
+ 341 1466
* 1467 1467
+ 1468 341
+ 443 1469
* 1470 1470
+ 1471 443
s 1472
+ 1473 1
v n13
s 1475
* 1476 1444
s 1477
= 1474 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 1472
= 1451 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
* 1426 133
* 1225 341
+ 1009 17
+ 506 118
+ 449 1
+ 443 5
+ 1496 1497
* 1498 1498
+ 1499 1496
+ 1495 1500
* 1501 1501
+ 1502 1495
+ 1494 1503
* 1504 1504
+ 1505 1494
+ 1493 1506
* 1507 1507
+ 1508 1493
+ 1492 1509
* 1510 1510
+ 1511 1492
= 1475 1512
imp 1513 89
imp 1491 1514
imp 1515 89
imp 1516 89
imp 1460 1517
imp 1518 89
imp 1519 89
imp 1425 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1419 1561
imp 1419 89
= 7 778
imp 1564 89
all 1565
imp 1566 89
* 1 778
+ 1568 5
= 443 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
+ 17 248
* 1577 1577
+ 1578 17
+ 118 1579
* 1580 1580
+ 1581 118
+ 133 1582
* 1583 1583
+ 1584 133
+ 341 1585
* 1586 1586
+ 1587 341
= 443 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1576 1608
imp 1609 89
imp 1563 1610
imp 1611 89
imp 1562 1612
imp 1613 89
imp 320 1614
imp 1387 1615
all 1616
all 1617
imp 1618 89
imp 1381 1619
imp 1620 89
imp 1621 89
imp 1380 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1379 1636
imp 1363 1637
imp 1350 1638
all 1639
all 1640
all 1641
* 342 17
s 1643
= 340 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 133
= 118 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
= 341 248
imp 320 1607
imp 1230 1659
all 1660
all 1661
imp 1662 89
imp 1658 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1657 1672
imp 1673 89
imp 1674 89
imp 1642 1675
imp 1676 89
imp 1677 89
imp 1346 1678
imp 1679 89
imp 1680 89
imp 1331 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
all 1695
all 1696
all 1697
s 1422
= 175 1699
imp 1700 89
all 1701
imp 1702 89
* 5 1451
s 1704
+ 1705 1
= 1706 455
imp 1707 89
all 1708
imp 1709 89
+ 460 1704
= 133 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
imp 320 1718
imp 1234 1719
all 1720
all 1721
imp 1722 1270
imp 1723 89
imp 1724 89
imp 442 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 1310
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 320 1741
imp 1703 1742
all 1743
all 1744
imp 1745 89
imp 1658 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
* 51 341
s 1755
= 340 1756
imp 1757 89
all 1758
imp 1759 89
* 1 1756
+ 1761 133
= 443 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1760 1767
imp 1768 89
= 473 1225
imp 1770 89
all 1771
imp 1772 89
* 278 506
s 1774
= 175 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 17
= 1009 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
* 1364 506
s 1789
= 7 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 5
= 1009 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
s 1235
= 175 1804
imp 1805 89
all 1806
imp 1807 89
= 1405 1235
imp 1809 89
all 1810
imp 1811 89
imp 1812 1414
imp 1813 89
imp 1814 89
imp 1404 1815
imp 1816 89
imp 1817 1561
imp 1817 89
imp 1819 1610
imp 1820 89
imp 1818 1821
imp 1822 89
imp 320 1823
imp 1808 1824
all 1825
all 1826
imp 1827 89
imp 1381 1828
imp 1829 89
imp 1830 89
imp 1380 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1803 1845
imp 1788 1846
imp 1773 1847
all 1848
all 1849
all 1850
s 449
* 1852 341
s 1853
= 473 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 118
= 443 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
imp 1703 1659
all 1868
all 1869
imp 1870 89
imp 1381 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1867 1880
imp 1881 89
imp 1882 89
imp 1851 1883
imp 1884 89
imp 1885 89
imp 1769 1886
imp 1887 89
imp 1888 89
imp 1754 1889
imp 1890 89
= 175 1852
imp 1892 89
all 1893
imp 1894 89
s 506
= 7 1896
imp 1897 89
all 1898
imp 1899 89
s 234
+ 1901 1
* 1226 1475
s 1903
= 1902 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 234
= 1424 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
+ 341 230
* 1918 1918
+ 1919 341
+ 443 1920
* 1921 1921
+ 1922 443
+ 449 1923
* 1924 1924
+ 1925 449
+ 506 1926
* 1927 1927
+ 1928 506
s 1929
+ 1930 1
* 1388 5
s 1932
= 1931 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 1929
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1917 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1900 1973
imp 1895 1974
imp 1891 1975
all 1976
all 1977
all 1978
all 1979
all 1980
all 1981
all 1982
all 1983
all 1984
v n16
s 1986
* 1987 1235
s 1988
= 1902 1989
imp 1990 89
all 1991
imp 1992 89
* 1 1989
+ 1994 234
= 1444 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1993 2000
imp 2001 89
+ 1225 1009
* 2003 2003
+ 2004 1225
+ 1426 2005
* 2006 2006
+ 2007 1426
+ 1422 2008
* 2009 2009
+ 2010 1422
+ 1475 2011
* 2012 2012
+ 2013 1475
+ 1424 2014
* 2015 2015
+ 2016 1424
s 2017
+ 2018 1
* 1383 5
s 2020
= 2019 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 2017
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
imp 2034 89
imp 2002 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
= 1931 2021
imp 2044 89
all 2045
imp 2046 89
+ 2026 1929
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 89
imp 2002 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
= 1426 341
= 1225 133
= 1009 118
= 506 17
= 449 5
= 443 1
imp 2070 89
imp 2069 2071
imp 2072 89
imp 2073 89
imp 2068 2074
imp 2075 89
imp 2076 89
imp 2067 2077
imp 2078 89
imp 2079 89
imp 2066 2080
imp 2081 89
imp 2082 89
imp 2065 2083
imp 2084 89
imp 2064 2085
imp 2043 2086
all 2087
all 2088
all 2089
all 2090
all 2091
all 2092
all 2093
all 2094
all 2095
all 2096
all 2097
all 2098
all 2099
all 2100
all 2101
all 2102
= 175 1896
imp 2104 89
all 2105
imp 2106 89
* 51 449
s 2108
= 1902 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 234
= 506 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
imp 2122 649
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
* 5 1382
s 2131
+ 2132 1
= 2133 455
imp 2134 89
all 2135
imp 2136 89
+ 460 2131
= 133 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2137 2143
imp 2144 89
imp 320 2145
imp 1234 2146
all 2147
all 2148
imp 2149 1270
imp 2150 89
imp 2151 89
imp 442 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 1310
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2130 2168
imp 2107 2169
imp 1891 2170
all 2171
all 2172
all 2173
all 2174
all 2175
all 2176
all 2177
all 2178
all 2179
= 443 248
= 175 1476
imp 2182 89
all 2183
imp 2184 89
v n20
* 5 2186
s 2187
+ 2188 1
= 2189 455
imp 2190 89
all 2191
imp 2192 89
+ 460 2187
= 133 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
imp 320 2201
imp 1234 2202
all 2203
all 2204
imp 2205 1270
imp 2206 89
imp 2207 89
imp 442 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 1310
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 320 2224
imp 2185 2225
all 2226
all 2227
imp 2228 89
imp 2181 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
+ 342 1
* 51 443
s 2239
= 2238 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 341
= 449 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
= 473 1426
imp 2254 89
all 2255
imp 2256 89
* 278 1009
s 2258
= 175 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 17
= 1225 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
* 1364 1009
s 2273
= 7 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 5
= 1225 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
s 1444
= 175 2288
imp 2289 89
all 2290
imp 2291 89
= 1405 1444
imp 2293 89
all 2294
imp 2295 89
imp 2296 1414
imp 2297 89
imp 2298 89
imp 1404 2299
imp 2300 89
imp 2301 1561
imp 2301 89
imp 2303 1610
imp 2304 89
imp 2302 2305
imp 2306 89
imp 320 2307
imp 2292 2308
all 2309
all 2310
imp 2311 89
imp 1381 2312
imp 2313 89
imp 2314 89
imp 1380 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2287 2329
imp 2272 2330
imp 2257 2331
all 2332
all 2333
all 2334
* 1896 443
s 2336
= 340 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 133
= 449 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
imp 2185 1659
all 2351
all 2352
imp 2353 89
imp 1658 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2350 2363
imp 2364 89
imp 2365 89
imp 2335 2366
imp 2367 89
imp 2368 89
imp 2253 2369
imp 2370 89
imp 2371 89
imp 2237 2372
imp 2373 89
= 175 1388
imp 2375 89
all 2376
imp 2377 89
s 342
* 2379 506
s 2380
= 1902 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 234
= 1009 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 2394 649
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
= 427 278
imp 2403 89
all 2404
imp 2405 89
= 59 339
imp 2407 89
all 2408
imp 2409 89
= 1 278
imp 1397 2411
imp 2410 2412
all 2413
imp 2414 89
imp 2406 2415
imp 2416 89
= 283 1009
imp 2418 89
all 2419
imp 2420 89
= 283 17
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2421 2426
imp 2427 89
imp 2428 89
imp 2417 2429
imp 2430 89
* 1383 1422
= 2432 1424
* 2288 1420
s 2434
= 1902 2435
imp 2436 89
all 2437
imp 2438 89
v n22
* 1 2435
+ 2441 234
= 2440 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2439 2447
imp 2448 89
* 1804 5
s 2450
= 2019 2451
imp 2452 89
all 2453
imp 2454 89
* 1 2451
+ 2456 2017
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
imp 2464 89
imp 2449 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2449 2056
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 1514
imp 2482 89
imp 2483 89
imp 2473 2484
imp 2485 89
imp 2486 89
imp 2433 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2431 2528
imp 2431 89
* 342 506
s 2531
= 1902 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 234
= 1009 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2545 649
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 1608
imp 2554 89
imp 2530 2555
imp 2556 89
imp 2529 2557
imp 2558 89
imp 2402 2559
imp 2378 2560
imp 1350 2561
imp 2374 2562
all 2563
all 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
all 2572
imp 2573 89
imp 2180 2574
imp 2575 89
imp 2576 89
imp 2103 2577
imp 2578 89
imp 2579 89
imp 1985 2580
imp 2581 89
imp 2582 89
imp 1698 2583
imp 2584 89
imp 2585 2171
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
all 2592
all 2593
all 2594
imp 660 127
imp 619 2596
imp 875 2597
all 2598
all 2599
all 2600
= 427 133
imp 2602 89
all 2603
imp 2604 89
= 25 1114
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 210 2610
imp 2611 89
imp 2612 89
imp 270 2613
imp 2614 89
imp 1290 2615
imp 689 2616
imp 875 2617
imp 2605 2618
all 2619
all 2620
all 2621
all 2622
imp 2585 2563
all 2624
all 2625
all 2626
all 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
= 5 70
imp 2635 270
imp 619 2636
all 2637
all 2638
all 2639
imp 2635 210
imp 875 2641
all 2642
all 2643
all 2644
= 118 248
imp 2646 1323
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
* 51 118
s 2655
= 175 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 17
= 133 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
* 278 443
s 2670
= 175 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 17
= 449 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
* 1364 443
s 2685
= 7 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 5
= 449 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
imp 2699 1636
imp 2684 2700
imp 1350 2701
all 2702
all 2703
all 2704
* 342 118
s 2706
= 7 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 5
= 133 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
imp 1224 1663
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2720 2729
imp 2730 89
imp 2731 89
imp 2705 2732
imp 2733 89
imp 2734 89
imp 2669 2735
imp 2736 89
imp 2737 89
imp 2654 2738
imp 2739 89
= 427 449
imp 2741 89
all 2742
imp 2743 89
+ 1896 1
= 2745 1476
imp 2746 89
all 2747
imp 2748 89
= 266 449
imp 2750 89
all 2751
imp 2752 89
+ 1852 1
s 1424
= 2754 2755
imp 2756 89
all 2757
imp 2758 89
= 266 443
imp 2760 89
all 2761
imp 2762 89
= 266 341
imp 2764 89
all 2765
imp 2766 89
= 175 1422
imp 2768 89
all 2769
imp 2770 89
v n23
* 5 2772
s 2773
+ 2774 1
= 2775 455
imp 2776 89
all 2777
imp 2778 89
+ 460 2773
= 133 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 320 2787
imp 2771 2788
all 2789
all 2790
+ 444 1
* 1226 5
s 2793
= 2792 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 443
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
imp 2807 89
imp 2791 2808
imp 2809 89
imp 2810 89
imp 442 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
= 175 1426
imp 2820 89
all 2821
imp 2822 89
imp 2823 2788
all 2824
all 2825
= 2238 1933
imp 2827 89
all 2828
imp 2829 89
+ 1938 341
= 17 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2838 89
imp 2826 2839
imp 2840 89
imp 2841 89
imp 442 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
= 175 1225
imp 2851 89
all 2852
imp 2853 89
* 5 426
s 2855
+ 2856 1
= 2857 455
imp 2858 89
all 2859
imp 2860 89
+ 460 2855
= 133 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
imp 320 2869
imp 2854 2870
all 2871
all 2872
* 1896 5
s 2874
= 340 2875
imp 2876 89
all 2877
imp 2878 89
* 1 2875
+ 2880 133
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2879 2886
imp 2887 89
imp 2888 89
imp 2873 2889
imp 2890 89
imp 2891 89
imp 442 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
= 175 1009
imp 2901 89
all 2902
imp 2903 89
imp 2904 2870
all 2905
all 2906
* 1852 5
s 2908
= 473 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 118
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 2922 89
imp 2907 2923
imp 2924 89
imp 2925 89
imp 442 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
+ 1225 1
= 2935 133
imp 2936 89
all 2937
imp 2938 89
* 1225 17
= 134 2940
imp 2941 89
all 2942
imp 2943 89
+ 1009 1
= 2945 118
imp 2946 89
all 2947
imp 2948 89
* 1009 5
= 119 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 2944 2958
imp 2959 89
imp 2960 89
imp 2939 2961
imp 2962 89
imp 2934 2963
imp 2900 2964
imp 2850 2965
imp 2819 2966
all 2967
all 2968
all 2969
all 2970
imp 2971 89
imp 2767 2972
imp 2973 89
imp 2974 89
imp 2763 2975
imp 2976 89
imp 1955 2977
imp 2759 2978
imp 2753 2979
imp 2749 2980
all 2981
all 2982
all 2983
all 2984
all 2985
all 2986
all 2987
all 2988
imp 2744 2989
imp 2740 2990
imp 2585 2991
all 2992
all 2993
all 2994
all 2995
all 2996
all 2997
all 2998
s 1426
= 175 3000
imp 3001 89
all 3002
imp 3003 89
* 5 1444
s 3005
+ 3006 1
= 3007 455
imp 3008 89
all 3009
imp 3010 89
+ 460 3005
= 133 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3011 3017
imp 3018 89
imp 320 3019
imp 1234 3020
all 3021
all 3022
imp 3023 1270
imp 3024 89
imp 3025 89
imp 442 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 1310
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 320 3042
imp 3004 3043
all 3044
all 3045
imp 3046 89
imp 1381 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
* 51 133
s 3056
= 473 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 118
= 341 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
= 473 1009
imp 3071 89
all 3072
imp 3073 89
* 278 449
s 3075
= 175 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 17
= 506 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
* 1364 449
s 3090
= 7 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 5
= 506 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
= 175 1987
imp 3105 89
all 3106
imp 3107 89
= 1405 1986
imp 3109 89
all 3110
imp 3111 89
imp 3112 1414
imp 3113 89
imp 3114 89
imp 1404 3115
imp 3116 89
imp 3117 1561
imp 3117 89
imp 3119 1610
imp 3120 89
imp 3118 3121
imp 3122 89
imp 320 3123
imp 3108 3124
all 3125
all 3126
imp 3127 89
imp 1381 3128
imp 3129 89
imp 3130 89
imp 1380 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3104 3145
imp 3089 3146
imp 3074 3147
all 3148
all 3149
all 3150
* 444 133
s 3152
= 7 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 5
= 341 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
imp 3004 1659
all 3167
all 3168
imp 3169 89
imp 1224 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3166 3179
imp 3180 89
imp 3181 89
imp 3151 3182
imp 3183 89
imp 3184 89
imp 3070 3185
imp 3186 89
imp 3187 89
imp 3055 3188
imp 3189 89
= 427 506
imp 3191 89
all 3192
imp 3193 89
= 2745 2755
imp 3195 89
all 3196
imp 3197 89
= 2754 1383
imp 3199 89
all 3200
imp 3201 89
* 1226 1424
s 3203
= 1902 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 234
= 1382 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
imp 3217 1947
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
v n24
* 5 3226
s 3227
+ 3228 1
= 3229 455
imp 3230 89
all 3231
imp 3232 89
+ 460 3227
= 133 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 320 3241
imp 2771 3242
all 3243
all 3244
imp 3245 2808
imp 3246 89
imp 3247 89
imp 442 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 2823 3242
all 3257
all 3258
imp 3259 2839
imp 3260 89
imp 3261 89
imp 442 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 2965
imp 3256 3271
all 3272
all 3273
all 3274
all 3275
imp 3276 89
imp 2767 3277
imp 3278 89
imp 3279 89
imp 2763 3280
imp 3281 89
imp 3225 3282
imp 3202 3283
imp 2753 3284
imp 3198 3285
all 3286
all 3287
all 3288
all 3289
all 3290
all 3291
all 3292
all 3293
imp 3194 3294
imp 3190 3295
imp 2585 3296
imp 2646 1746
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
= 175 1756
imp 3306 89
all 3307
imp 3308 89
+ 1761 17
= 443 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3309 3315
imp 3316 89
= 7 1854
imp 3318 89
all 3319
imp 3320 89
+ 1859 5
= 443 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 1224 1871
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3329 3338
imp 3339 89
imp 3340 89
imp 1851 3341
imp 3342 89
imp 3343 89
imp 3317 3344
imp 3345 89
imp 3346 89
imp 3305 3347
imp 3348 89
= 427 1009
imp 3350 89
all 3351
imp 3352 89
= 2745 1383
imp 3354 89
all 3355
imp 3356 89
= 2754 1987
imp 3358 89
all 3359
imp 3360 89
* 1226 1382
s 3362
= 1902 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 234
= 1986 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
imp 3376 1947
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
v n25
* 5 3385
s 3386
+ 3387 1
= 3388 455
imp 3389 89
all 3390
imp 3391 89
+ 460 3386
= 133 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 320 3400
imp 2771 3401
all 3402
all 3403
imp 3404 2808
imp 3405 89
imp 3406 89
imp 442 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 2823 3401
all 3416
all 3417
imp 3418 2839
imp 3419 89
imp 3420 89
imp 442 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 2965
imp 3415 3430
all 3431
all 3432
all 3433
all 3434
imp 3435 89
imp 2767 3436
imp 3437 89
imp 3438 89
imp 2763 3439
imp 3440 89
imp 3384 3441
imp 3361 3442
imp 2753 3443
imp 3357 3444
all 3445
all 3446
all 3447
all 3448
all 3449
all 3450
all 3451
all 3452
imp 3353 3453
imp 3349 3454
imp 2585 3455
all 3456
imp 2646 2229
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
= 449 2662
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 2660 3470
imp 3471 89
= 1225 2677
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 2675 3477
imp 3478 89
= 1225 2692
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 2690 3484
imp 3485 89
imp 3486 2329
imp 3479 3487
imp 2257 3488
all 3489
all 3490
all 3491
* 1896 118
s 3493
= 7 3494
imp 3495 89
all 3496
imp 3497 89
* 1 3494
+ 3499 5
= 449 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3498 3505
imp 3506 89
imp 1224 2354
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3507 3516
imp 3517 89
imp 3518 89
imp 3492 3519
imp 3520 89
imp 3521 89
imp 3472 3522
imp 3523 89
imp 3524 89
imp 3465 3525
imp 3526 89
= 427 1225
imp 3528 89
all 3529
imp 3530 89
= 2745 1987
imp 3532 89
all 3533
imp 3534 89
= 2754 1804
imp 3536 89
all 3537
imp 3538 89
= 1235 1910
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 1908 3544
imp 3545 89
imp 3546 1947
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
v n26
* 5 3555
s 3556
+ 3557 1
= 3558 455
imp 3559 89
all 3560
imp 3561 89
+ 460 3556
= 133 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
imp 320 3570
imp 2771 3571
all 3572
all 3573
imp 3574 2808
imp 3575 89
imp 3576 89
imp 442 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 2823 3571
all 3586
all 3587
imp 3588 2839
imp 3589 89
imp 3590 89
imp 442 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 2965
imp 3585 3600
all 3601
all 3602
all 3603
all 3604
imp 3605 89
imp 2767 3606
imp 3607 89
imp 3608 89
imp 2763 3609
imp 3610 89
imp 3554 3611
imp 3539 3612
imp 2753 3613
imp 3535 3614
all 3615
all 3616
all 3617
all 3618
all 3619
all 3620
all 3621
all 3622
imp 3531 3623
imp 3527 3624
imp 2585 3625
all 3626
all 3627
= 175 2755
imp 3629 89
all 3630
imp 3631 89
* 5 1420
s 3633
+ 3634 1
= 3635 455
imp 3636 89
all 3637
imp 3638 89
+ 460 3633
= 133 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 320 3647
imp 1234 3648
all 3649
all 3650
imp 3651 1270
imp 3652 89
imp 3653 89
imp 442 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 1310
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 320 3670
imp 3632 3671
all 3672
all 3673
imp 3674 89
imp 2646 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 473 1422
imp 3684 89
all 3685
imp 3686 89
s 1451
= 175 3688
imp 3689 89
all 3690
imp 3691 89
= 1405 1451
imp 3693 89
all 3694
imp 3695 89
imp 3696 1414
imp 3697 89
imp 3698 89
imp 1404 3699
imp 3700 89
imp 3701 1561
imp 3701 89
imp 3703 1610
imp 3704 89
imp 3702 3705
imp 3706 89
imp 320 3707
imp 3692 3708
all 3709
all 3710
imp 3711 89
imp 1381 3712
imp 3713 89
imp 3714 89
imp 1380 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 2699 3729
imp 2684 3730
imp 3687 3731
all 3732
all 3733
all 3734
* 1388 118
s 3736
= 7 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 5
= 133 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3632 1659
all 3751
all 3752
imp 3753 89
imp 1224 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3750 3763
imp 3764 89
imp 3765 89
imp 3735 3766
imp 3767 89
imp 3768 89
imp 2669 3769
imp 3770 89
imp 3771 89
imp 3683 3772
imp 3773 89
= 427 1426
imp 3775 89
all 3776
imp 3777 89
= 2745 1804
imp 3779 89
all 3780
imp 3781 89
= 2754 2288
imp 3783 89
all 3784
imp 3785 89
v n27
* 5 3787
s 3788
+ 3789 1
= 3790 455
imp 3791 89
all 3792
imp 3793 89
+ 460 3788
= 133 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
imp 320 3802
imp 2771 3803
all 3804
all 3805
imp 3806 2808
imp 3807 89
imp 3808 89
imp 442 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 2823 3803
all 3818
all 3819
imp 3820 2839
imp 3821 89
imp 3822 89
imp 442 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 2965
imp 3817 3832
all 3833
all 3834
all 3835
all 3836
imp 3837 89
imp 2767 3838
imp 3839 89
imp 3840 89
imp 2763 3841
imp 3842 89
imp 1955 3843
imp 3786 3844
imp 2753 3845
imp 3782 3846
all 3847
all 3848
all 3849
all 3850
all 3851
all 3852
all 3853
all 3854
imp 3778 3855
imp 3774 3856
imp 2585 3857
all 3858
all 3859
all 3860
* 5 2440
s 3862
+ 3863 1
= 3864 455
imp 3865 89
all 3866
imp 3867 89
+ 460 3862
= 133 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
imp 320 3876
imp 1234 3877
all 3878
all 3879
imp 3880 1270
imp 3881 89
imp 3882 89
imp 442 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 1310
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 320 3899
imp 1387 3900
all 3901
all 3902
imp 3903 89
imp 2646 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
s 2186
= 175 3913
imp 3914 89
all 3915
imp 3916 89
= 1405 2186
imp 3918 89
all 3919
imp 3920 89
imp 3921 1414
imp 3922 89
imp 3923 89
imp 1404 3924
imp 3925 89
imp 3926 1561
imp 3926 89
imp 3928 1610
imp 3929 89
imp 3927 3930
imp 3931 89
imp 320 3932
imp 3917 3933
all 3934
all 3935
imp 3936 89
imp 1381 3937
imp 3938 89
imp 3939 89
imp 1380 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 2699 3954
imp 2684 3955
imp 1350 3956
all 3957
all 3958
all 3959
imp 1387 1659
all 3961
all 3962
imp 3963 89
imp 1224 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 2720 3973
imp 3974 89
imp 3975 89
imp 3960 3976
imp 3977 89
imp 3978 89
imp 2669 3979
imp 3980 89
imp 3981 89
imp 3912 3982
imp 3983 89
= 427 1422
imp 3985 89
all 3986
imp 3987 89
= 2754 3688
imp 3989 89
all 3990
imp 3991 89
v n28
* 5 3993
s 3994
+ 3995 1
= 3996 455
imp 3997 89
all 3998
imp 3999 89
+ 460 3994
= 133 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
imp 320 4008
imp 2771 4009
all 4010
all 4011
imp 4012 2808
imp 4013 89
imp 4014 89
imp 442 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 2823 4009
all 4024
all 4025
imp 4026 2839
imp 4027 89
imp 4028 89
imp 442 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 2965
imp 4023 4038
all 4039
all 4040
all 4041
all 4042
imp 4043 89
imp 2767 4044
imp 4045 89
imp 4046 89
imp 2763 4047
imp 4048 89
imp 1955 4049
imp 3992 4050
imp 2753 4051
imp 2749 4052
all 4053
all 4054
all 4055
all 4056
all 4057
all 4058
all 4059
all 4060
imp 3988 4061
imp 3984 4062
imp 2585 4063
all 4064
all 4065
all 4066
all 4067
imp 1234 2788
all 4069
all 4070
imp 4071 1270
imp 4072 89
imp 4073 89
imp 442 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 1310
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 320 4090
imp 1230 4091
all 4092
all 4093
imp 4094 89
imp 2646 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 2738
imp 4104 89
= 427 1475
imp 4106 89
all 4107
imp 4108 89
v n29
* 5 4110
s 4111
+ 4112 1
= 4113 455
imp 4114 89
all 4115
imp 4116 89
+ 460 4111
= 133 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4117 4123
imp 4124 89
imp 320 4125
imp 2771 4126
all 4127
all 4128
imp 4129 2808
imp 4130 89
imp 4131 89
imp 442 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 2823 4126
all 4141
all 4142
imp 4143 2839
imp 4144 89
imp 4145 89
imp 442 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 2965
imp 4140 4155
all 4156
all 4157
all 4158
all 4159
imp 4160 89
imp 2767 4161
imp 4162 89
imp 4163 89
imp 2763 4164
imp 4165 89
imp 1955 4166
imp 2759 4167
imp 2753 4168
imp 2749 4169
all 4170
all 4171
all 4172
all 4173
all 4174
all 4175
all 4176
all 4177
imp 4109 4178
imp 4105 4179
imp 2585 4180
all 4181
all 4182
all 4183
all 4184
all 4185
hyp
spec 2998 443 4187
spec 4186 341 4188
spec 4068 133 4189
spec 3861 118 4190
spec 3628 17 4191
spec 3457 5 4192
spec 3297 1 4193
mp 2585 4194 4187
gen 4195
gen 4196
gen 4197
gen 4198
gen 4199
gen 4200
gen 4201
intro 4202
intro 4203
s 1896
+ 4205 1
= 4206 1476
imp 4207 89
all 4208
imp 4209 89
s 1226
* 4211 1475
s 4212
= 1902 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 234
= 1424 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
imp 4226 1947
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 2977
imp 2759 4235
imp 2753 4236
imp 4210 4237
all 4238
all 4239
all 4240
all 4241
all 4242
all 4243
all 4244
imp 2988 4245
all 4246
= 266 1699
imp 4248 89
all 4249
imp 4250 89
= 2754 1476
imp 4252 89
all 4253
imp 4254 89
* 51 1422
s 4256
= 1902 4257
imp 4258 89
all 4259
imp 4260 89
* 1 4257
+ 4262 234
= 1475 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4261 4268
imp 4269 89
imp 4270 1947
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 2771 3877
all 4279
all 4280
imp 4281 2808
imp 4282 89
imp 4283 89
imp 442 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 2823 3877
all 4293
all 4294
imp 4295 2839
imp 4296 89
imp 4297 89
imp 442 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 2965
imp 4292 4307
all 4308
all 4309
all 4310
all 4311
imp 4312 89
imp 2767 4313
imp 4314 89
imp 4315 89
imp 2763 4316
imp 4317 89
imp 4278 4318
imp 4255 4319
imp 2753 4320
imp 4251 4321
all 4322
all 4323
all 4324
all 4325
all 4326
all 4327
all 4328
ind 2988
= 175 1475
imp 4331 89
all 4332
imp 4333 89
imp 4334 2202
all 4335
all 4336
* 3000 5
s 4338
= 340 4339
imp 4340 89
all 4341
imp 4342 89
* 1 4339
+ 4344 133
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4343 4350
imp 4351 89
imp 4352 89
imp 4337 4353
imp 4354 89
imp 4355 89
imp 442 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
+ 133 246
* 4365 4365
+ 4366 133
+ 341 4367
* 4368 4368
+ 4369 341
+ 443 4370
* 4371 4371
+ 4372 443
+ 449 4373
* 4374 4374
+ 4375 449
+ 506 1296
* 4377 4377
+ 4378 506
+ 51 4379
* 4380 4380
+ 4381 51
+ 1 4382
* 4383 4383
+ 4384 1
= 4376 4385
imp 4386 89
imp 1290 4387
imp 4388 89
imp 4389 89
imp 4364 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
= 1225 248
imp 1234 3242
all 4399
all 4400
imp 4401 1270
imp 4402 89
imp 4403 89
imp 442 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 1310
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 320 4420
imp 1808 4421
all 4422
all 4423
imp 4424 89
imp 4398 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
+ 1388 1
* 51 1225
s 4435
= 4434 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 1009
= 1426 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
= 473 1382
imp 4450 89
all 4451
imp 4452 89
* 278 1475
s 4454
= 175 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 17
= 1424 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
* 1364 1475
s 4469
= 7 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 5
= 1424 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
s 2440
= 175 4484
imp 4485 89
all 4486
imp 4487 89
= 1405 2440
imp 4489 89
all 4490
imp 4491 89
imp 4492 1414
imp 4493 89
imp 4494 89
imp 1404 4495
imp 4496 89
imp 4497 1561
imp 4497 89
imp 4499 1610
imp 4500 89
imp 4498 4501
imp 4502 89
imp 320 4503
imp 4488 4504
all 4505
all 4506
imp 4507 89
imp 1381 4508
imp 4509 89
imp 4510 89
imp 1380 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4483 4525
imp 4468 4526
imp 4453 4527
all 4528
all 4529
all 4530
* 1699 1225
s 4532
= 2745 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 506
= 1426 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
= 1009 248
imp 1808 1659
all 4548
all 4549
imp 4550 89
imp 4547 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4546 4560
imp 4561 89
imp 4562 89
imp 4531 4563
imp 4564 89
imp 4565 89
imp 4449 4566
imp 4567 89
imp 4568 89
imp 4433 4569
imp 4570 89
= 1426 248
imp 1234 3401
all 4573
all 4574
imp 4575 1270
imp 4576 89
imp 4577 89
imp 442 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 1310
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 320 4594
imp 2292 4595
all 4596
all 4597
imp 4598 89
imp 4572 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
+ 1226 1
* 51 1426
s 4609
= 4608 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 1225
= 1422 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
= 473 1986
imp 4624 89
all 4625
imp 4626 89
* 278 1424
s 4628
= 175 4629
imp 4630 89
all 4631
imp 4632 89
* 1 4629
+ 4634 17
= 1382 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4633 4640
imp 4641 89
* 1364 1424
s 4643
= 7 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 5
= 1382 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
s 2772
= 175 4658
imp 4659 89
all 4660
imp 4661 89
= 1405 2772
imp 4663 89
all 4664
imp 4665 89
imp 4666 1414
imp 4667 89
imp 4668 89
imp 1404 4669
imp 4670 89
imp 4671 1561
imp 4671 89
imp 4673 1610
imp 4674 89
imp 4672 4675
imp 4676 89
imp 320 4677
imp 4662 4678
all 4679
all 4680
imp 4681 89
imp 1381 4682
imp 4683 89
imp 4684 89
imp 1380 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4657 4699
imp 4642 4700
imp 4627 4701
all 4702
all 4703
all 4704
* 1476 1426
s 4706
= 4434 4707
imp 4708 89
all 4709
imp 4710 89
* 1 4707
+ 4712 1009
= 1422 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4711 4718
imp 4719 89
imp 2292 1659
all 4721
all 4722
imp 4723 89
imp 4398 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4720 4733
imp 4734 89
imp 4735 89
imp 4705 4736
imp 4737 89
imp 4738 89
imp 4623 4739
imp 4740 89
imp 4741 89
imp 4607 4742
imp 4743 89
* 51 1475
s 4745
= 1902 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 234
= 1424 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
= 473 2794
imp 4760 89
all 4761
imp 4762 89
+ 2799 118
= 17 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4763 4769
imp 4770 89
imp 4771 89
imp 4759 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
= 175 1424
imp 4781 89
all 4782
imp 4783 89
imp 4784 3648
all 4785
all 4786
* 1699 5
s 4788
= 340 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 133
= 17 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
imp 4802 89
imp 4787 4803
imp 4804 89
imp 4805 89
imp 442 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
+ 1009 1296
* 4815 4815
+ 4816 1009
+ 51 4817
* 4818 4818
+ 4819 51
+ 1 4820
* 4821 4821
+ 4822 1
= 17 4823
imp 4824 89
imp 1290 4825
imp 4826 89
imp 4827 89
imp 4814 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4780 4836
imp 3198 4837
imp 4744 4838
imp 2585 4839
= 1422 248
imp 1234 3571
all 4842
all 4843
imp 4844 1270
imp 4845 89
imp 4846 89
imp 442 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 1310
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 320 4863
imp 3692 4864
all 4865
all 4866
imp 4867 89
imp 4841 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
+ 3000 1
= 4877 4257
imp 4878 89
all 4879
imp 4880 89
+ 4262 1426
= 1475 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
= 473 1235
imp 4890 89
all 4891
imp 4892 89
* 278 1382
s 4894
= 175 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 17
= 1986 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
* 1364 1382
s 4909
= 7 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 5
= 1986 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
s 3226
= 175 4924
imp 4925 89
all 4926
imp 4927 89
= 1405 3226
imp 4929 89
all 4930
imp 4931 89
imp 4932 1414
imp 4933 89
imp 4934 89
imp 1404 4935
imp 4936 89
imp 4937 1561
imp 4937 89
imp 4939 1610
imp 4940 89
imp 4938 4941
imp 4942 89
imp 320 4943
imp 4928 4944
all 4945
all 4946
imp 4947 89
imp 1381 4948
imp 4949 89
imp 4950 89
imp 1380 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4923 4965
imp 4908 4966
imp 4893 4967
all 4968
all 4969
all 4970
* 2755 1422
s 4972
= 4608 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 1225
= 1475 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
imp 3692 1659
all 4987
all 4988
imp 4989 89
imp 4572 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4986 4999
imp 5000 89
imp 5001 89
imp 4971 5002
imp 5003 89
imp 5004 89
imp 4889 5005
imp 5006 89
imp 5007 89
imp 4876 5008
imp 5009 89
* 51 1424
s 5011
= 1902 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 234
= 1382 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
imp 5025 649
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 3899
imp 1387 5034
imp 5010 5035
imp 2585 5036
all 5037
= 1475 248
imp 1234 3803
all 5040
all 5041
imp 5042 1270
imp 5043 89
imp 5044 89
imp 442 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 1310
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 320 5061
imp 3917 5062
all 5063
all 5064
imp 5065 89
imp 5039 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
+ 1699 1
= 5075 4746
imp 5076 89
all 5077
imp 5078 89
+ 4751 1422
= 1424 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5079 5085
imp 5086 89
= 473 1444
imp 5088 89
all 5089
imp 5090 89
* 278 1986
s 5092
= 175 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 17
= 1235 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
* 1364 1986
s 5107
= 7 5108
imp 5109 89
all 5110
imp 5111 89
* 1 5108
+ 5113 5
= 1235 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5112 5119
imp 5120 89
s 3385
= 175 5122
imp 5123 89
all 5124
imp 5125 89
= 1405 3385
imp 5127 89
all 5128
imp 5129 89
imp 5130 1414
imp 5131 89
imp 5132 89
imp 1404 5133
imp 5134 89
imp 5135 1561
imp 5135 89
imp 5137 1610
imp 5138 89
imp 5136 5139
imp 5140 89
imp 320 5141
imp 5126 5142
all 5143
all 5144
imp 5145 89
imp 1381 5146
imp 5147 89
imp 5148 89
imp 1380 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5121 5163
imp 5106 5164
imp 5091 5165
all 5166
all 5167
all 5168
* 1383 1475
s 5170
= 473 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 118
= 1424 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
imp 3917 1659
all 5185
all 5186
imp 5187 89
imp 1381 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5184 5197
imp 5198 89
imp 5199 89
imp 5169 5200
imp 5201 89
imp 5202 89
imp 5087 5203
imp 5204 89
imp 5205 89
imp 5074 5206
imp 5207 89
* 51 1382
s 5209
= 1902 5210
imp 5211 89
all 5212
imp 5213 89
* 1 5210
+ 5215 234
= 1986 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5214 5221
imp 5222 89
imp 5223 649
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 4090
imp 3108 5232
imp 5208 5233
imp 2585 5234
all 5235
all 5236
= 175 1421
imp 5238 89
all 5239
imp 5240 89
imp 1234 4009
all 5242
all 5243
imp 5244 1270
imp 5245 89
imp 5246 89
imp 442 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 1310
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 320 5263
imp 5241 5264
all 5265
all 5266
imp 5267 89
imp 1658 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
= 340 5012
imp 5277 89
all 5278
imp 5279 89
+ 5017 133
= 1382 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
= 473 1451
imp 5289 89
all 5290
imp 5291 89
* 278 1235
s 5293
= 175 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 17
= 1444 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
* 1364 1235
s 5308
= 7 5309
imp 5310 89
all 5311
imp 5312 89
* 1 5309
+ 5314 5
= 1444 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5313 5320
imp 5321 89
s 3555
= 175 5323
imp 5324 89
all 5325
imp 5326 89
= 1405 3555
imp 5328 89
all 5329
imp 5330 89
imp 5331 1414
imp 5332 89
imp 5333 89
imp 1404 5334
imp 5335 89
imp 5336 1561
imp 5336 89
imp 5338 1610
imp 5339 89
imp 5337 5340
imp 5341 89
imp 320 5342
imp 5327 5343
all 5344
all 5345
imp 5346 89
imp 1381 5347
imp 5348 89
imp 5349 89
imp 1380 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5322 5364
imp 5307 5365
imp 5292 5366
all 5367
all 5368
all 5369
* 1987 1424
s 5371
= 473 5372
imp 5373 89
all 5374
imp 5375 89
* 1 5372
+ 5377 118
= 1382 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5376 5383
imp 5384 89
imp 5241 1659
all 5386
all 5387
imp 5388 89
imp 1381 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5385 5398
imp 5399 89
imp 5400 89
imp 5370 5401
imp 5402 89
imp 5403 89
imp 5288 5404
imp 5405 89
imp 5406 89
imp 5276 5407
imp 5408 89
* 51 1986
s 5410
= 1902 5411
imp 5412 89
all 5413
imp 5414 89
* 1 5411
+ 5416 234
= 1235 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5415 5422
imp 5423 89
imp 5424 649
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 4420
imp 1808 5433
imp 5409 5434
imp 2585 5435
all 5436
all 5437
all 5438
imp 1234 4126
all 5440
all 5441
imp 5442 1270
imp 5443 89
imp 5444 89
imp 442 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 1310
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 320 5461
imp 4488 5462
all 5463
all 5464
imp 5465 89
imp 1658 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
= 1986 1762
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 1760 5479
imp 5480 89
= 473 2186
imp 5482 89
all 5483
imp 5484 89
= 1451 1781
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 1779 5490
imp 5491 89
= 1451 1796
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 1794 5497
imp 5498 89
s 3787
= 175 5500
imp 5501 89
all 5502
imp 5503 89
= 1405 3787
imp 5505 89
all 5506
imp 5507 89
imp 5508 1414
imp 5509 89
imp 5510 89
imp 1404 5511
imp 5512 89
imp 5513 1561
imp 5513 89
imp 5515 1610
imp 5516 89
imp 5514 5517
imp 5518 89
imp 320 5519
imp 5504 5520
all 5521
all 5522
imp 5523 89
imp 1381 5524
imp 5525 89
imp 5526 89
imp 1380 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5499 5541
imp 5492 5542
imp 5485 5543
all 5544
all 5545
all 5546
* 1804 341
s 5548
= 473 5549
imp 5550 89
all 5551
imp 5552 89
* 1 5549
+ 5554 118
= 1986 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5553 5560
imp 5561 89
imp 4488 1659
all 5563
all 5564
imp 5565 89
imp 1381 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5562 5575
imp 5576 89
imp 5577 89
imp 5547 5578
imp 5579 89
imp 5580 89
imp 5481 5581
imp 5582 89
imp 5583 89
imp 5474 5584
imp 5585 89
= 1444 2115
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 2113 5591
imp 5592 89
imp 5593 649
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 4594
imp 2292 5602
imp 5586 5603
imp 2585 5604
all 5605
all 5606
all 5607
all 5608
v n30
* 5 5610
s 5611
+ 5612 1
= 5613 455
imp 5614 89
all 5615
imp 5616 89
+ 460 5611
= 133 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5617 5623
imp 5624 89
imp 320 5625
imp 1234 5626
all 5627
all 5628
imp 5629 1270
imp 5630 89
imp 5631 89
imp 442 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 1310
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 320 5648
imp 4662 5649
all 5650
all 5651
imp 5652 89
imp 1658 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
= 473 1420
imp 5662 89
all 5663
imp 5664 89
s 3993
= 175 5666
imp 5667 89
all 5668
imp 5669 89
= 1405 3993
imp 5671 89
all 5672
imp 5673 89
imp 5674 1414
imp 5675 89
imp 5676 89
imp 1404 5677
imp 5678 89
imp 5679 1561
imp 5679 89
imp 5681 1610
imp 5682 89
imp 5680 5683
imp 5684 89
imp 320 5685
imp 5670 5686
all 5687
all 5688
imp 5689 89
imp 1381 5690
imp 5691 89
imp 5692 89
imp 1380 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 1803 5707
imp 1788 5708
imp 5665 5709
all 5710
all 5711
all 5712
* 2288 341
s 5714
= 473 5715
imp 5716 89
all 5717
imp 5718 89
* 1 5715
+ 5720 118
= 443 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5719 5726
imp 5727 89
imp 4662 1659
all 5729
all 5730
imp 5731 89
imp 1381 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5728 5741
imp 5742 89
imp 5743 89
imp 5713 5744
imp 5745 89
imp 5746 89
imp 1769 5747
imp 5748 89
imp 5749 89
imp 5661 5750
imp 5751 89
imp 2130 4863
imp 3692 5753
imp 5752 5754
imp 2585 5755
all 5756
all 5757
all 5758
all 5759
all 5760
v n31
* 5 5762
s 5763
+ 5764 1
= 5765 455
imp 5766 89
all 5767
imp 5768 89
+ 460 5763
= 133 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
imp 320 5777
imp 1234 5778
all 5779
all 5780
imp 5781 1270
imp 5782 89
imp 5783 89
imp 442 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 1310
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 320 5800
imp 4928 5801
all 5802
all 5803
imp 5804 89
imp 1658 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
s 4110
= 175 5814
imp 5815 89
all 5816
imp 5817 89
= 1405 4110
imp 5819 89
all 5820
imp 5821 89
imp 5822 1414
imp 5823 89
imp 5824 89
imp 1404 5825
imp 5826 89
imp 5827 1561
imp 5827 89
imp 5829 1610
imp 5830 89
imp 5828 5831
imp 5832 89
imp 320 5833
imp 5818 5834
all 5835
all 5836
imp 5837 89
imp 1381 5838
imp 5839 89
imp 5840 89
imp 1380 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 1803 5855
imp 1788 5856
imp 1773 5857
all 5858
all 5859
all 5860
imp 4928 1659
all 5862
all 5863
imp 5864 89
imp 1381 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 1867 5874
imp 5875 89
imp 5876 89
imp 5861 5877
imp 5878 89
imp 5879 89
imp 1769 5880
imp 5881 89
imp 5882 89
imp 5813 5883
imp 5884 89
imp 2130 5061
imp 3917 5886
imp 5885 5887
imp 2585 5888
all 5889
all 5890
all 5891
all 5892
all 5893
all 5894
v n32
* 5 5896
s 5897
+ 5898 1
= 5899 455
imp 5900 89
all 5901
imp 5902 89
+ 460 5897
= 133 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 320 5911
imp 1234 5912
all 5913
all 5914
imp 5915 1270
imp 5916 89
imp 5917 89
imp 442 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 1310
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 320 5934
imp 1703 5935
all 5936
all 5937
imp 5938 89
imp 1658 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 1889
imp 5948 89
imp 2130 5263
imp 2107 5950
imp 5949 5951
imp 2585 5952
all 5953
all 5954
all 5955
all 5956
all 5957
all 5958
all 5959
spec 2594 1475 4187
spec 5960 1422 5961
spec 5895 1426 5962
spec 5761 1225 5963
spec 5609 1009 5964
spec 5439 506 5965
spec 5237 449 5966
spec 5038 443 5967
spec 4840 1588 5968
mp 2585 5969 4187
mp 4571 5970 4187
mp 4255 5971 4187
mp 4278 5972 4187
imp 4334 2788
all 5974
all 5975
= 2792 4339
imp 5977 89
all 5978
imp 5979 89
+ 4344 443
= 17 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 89
imp 5976 5989
imp 5990 89
imp 5991 89
imp 442 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
= 2238 2794
imp 6001 89
all 6002
imp 6003 89
+ 2799 341
= 17 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
imp 6012 89
imp 2791 6013
imp 6014 89
imp 6015 89
imp 442 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 2823 2870
all 6025
all 6026
= 340 1933
imp 6028 89
all 6029
imp 6030 89
+ 1938 133
= 17 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6031 6037
imp 6038 89
imp 6039 89
imp 6027 6040
imp 6041 89
imp 6042 89
imp 442 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
= 473 2875
imp 6052 89
all 6053
imp 6054 89
+ 2880 118
= 17 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6055 6061
imp 6062 89
imp 6063 89
imp 2873 6064
imp 6065 89
imp 6066 89
imp 442 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
+ 1426 1
= 6076 133
imp 6077 89
all 6078
imp 6079 89
* 1426 17
= 134 6081
imp 6082 89
all 6083
imp 6084 89
= 2935 118
imp 6086 89
all 6087
imp 6088 89
* 1225 5
= 119 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
imp 6097 89
imp 6085 6098
imp 6099 89
imp 6100 89
imp 6080 6101
imp 6102 89
imp 6075 6103
imp 6051 6104
imp 6024 6105
imp 6000 6106
all 6107
all 6108
all 6109
all 6110
imp 6111 89
imp 2763 6112
imp 6113 89
imp 6114 89
imp 2753 6115
imp 6116 89
= 266 506
imp 6118 89
all 6119
imp 6120 89
imp 4784 3242
all 6122
all 6123
= 2792 4789
imp 6125 89
all 6126
imp 6127 89
+ 4794 443
= 17 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6128 6134
imp 6135 89
imp 6136 89
imp 6124 6137
imp 6138 89
imp 6139 89
imp 442 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 4334 3242
all 6149
all 6150
= 2238 4339
imp 6152 89
all 6153
imp 6154 89
+ 4344 341
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6155 6161
imp 6162 89
imp 6163 89
imp 6151 6164
imp 6165 89
imp 6166 89
imp 442 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 2771 2870
all 6176
all 6177
= 340 2794
imp 6179 89
all 6180
imp 6181 89
+ 2799 133
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 6178 6191
imp 6192 89
imp 6193 89
imp 442 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
= 473 1933
imp 6203 89
all 6204
imp 6205 89
+ 1938 118
= 17 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
imp 6214 89
imp 6027 6215
imp 6216 89
imp 6217 89
imp 442 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
+ 1422 1
= 6227 133
imp 6228 89
all 6229
imp 6230 89
* 1422 17
= 134 6232
imp 6233 89
all 6234
imp 6235 89
= 6076 118
imp 6237 89
all 6238
imp 6239 89
* 1426 5
= 119 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 6240 6246
imp 6247 89
imp 6248 89
imp 6236 6249
imp 6250 89
imp 6251 89
imp 6231 6252
imp 6253 89
imp 6226 6254
imp 6202 6255
imp 6175 6256
imp 6148 6257
all 6258
all 6259
all 6260
all 6261
imp 6262 89
imp 2753 6263
imp 6264 89
imp 6265 89
imp 6121 6266
imp 6267 89
= 449 1
= 443 51
= 341 506
= 133 0
= 118 51
= 17 0
imp 6274 89
imp 6273 6275
imp 6276 89
imp 6277 89
imp 6272 6278
imp 6279 89
imp 6280 89
imp 6271 6281
imp 6282 89
imp 6283 89
imp 6270 6284
imp 6285 89
imp 6286 89
imp 6269 6287
imp 6288 89
= 1 506
refl 449
law 6291
subst 6290 449 1 4187 6292
subst 270 1 449 6293 4187
mp 6121 4187 6294
= 1 449
refl 443
law 6297
subst 6296 443 51 4187 6298
spec 92 51 4187
subst 270 51 443 6299 6300
mp 2753 4187 6301
= 118 341
= 17 51
= 5 426
= 8 341
imp 6306 89
all 6307
imp 6308 89
= 1 1422
refl 1426
law 6311
subst 6310 1426 133 4187 6312
+ 443 1
= 6314 5
imp 6315 89
all 6316
imp 6317 89
= 1 133
refl 118
law 6320
subst 6319 118 341 4187 6321
subst 6318 341 118 6322 4187
subst 6309 133 1426 6313 6323
mp 6231 4187 6324
* 1475 118
= 8 6326
imp 6327 89
all 6328
imp 6329 89
* 5 118
= 1496 6331
imp 6332 89
all 6333
imp 6334 89
* 443 5
= 1496 6336
imp 6337 89
all 6338
imp 6339 89
= 1 17
refl 5
law 6342
subst 6341 5 426 4187 6343
= 1496 5
imp 6345 89
all 6346
imp 6347 89
* 426 133
* 133 426
* 426 341
= 6351 1
+ 133 133
* 341 426
= 1 6354
= 6354 1
+ 51 51
* 133 6357
* 341 6357
= 6359 1
* 133 51
+ 6361 6361
* 341 51
+ 6363 6363
= 6364 1
+ 133 6361
+ 341 6363
+ 341 1
= 6367 6368
spec 53 133 4187
refl 6366
law 6371
subst 6369 6361 133 6370 6372
+ 1 6363
= 6364 6374
refl 6362
law 6376
subst 6375 6361 133 6370 6377
subst 6365 6366 6353 6373 6378
* 341 266
* 341 1
+ 6363 6381
= 6380 6382
* 443 8
* 443 1
+ 6336 6385
= 6384 6386
all 6387
spec 74 133 4187
spec 6388 51 6389
spec 6383 51 6390
subst 6360 6362 6353 6379 6391
= 6354 6381
= 1 6357
= 6357 1
s 1291
= 6396 199
add0 51
law 6398
refl 6396
law 6400
subst 6397 1291 51 6399 6401
addS 51 0
law 6403
subst 6395 6396 426 6402 6404
refl 6357
law 6406
subst 6394 6357 426 6405 6407
refl 6350
law 6409
subst 6393 426 6357 6408 6410
subst 6356 6358 6353 6392 6411
subst 6355 6350 6353 6412 6410
* 6357 133
* 6357 341
= 6415 1
+ 3056 3056
+ 1755 1755
= 6418 1
+ 133 3056
+ 341 1755
= 6421 6368
spec 56 133 4187
refl 6420
law 6424
subst 6422 3056 133 6423 6425
+ 1 1755
= 6418 6427
refl 6417
law 6429
subst 6428 3056 133 6423 6430
subst 6419 6420 6353 6426 6431
* 6357 1
+ 55 55
= 6433 6434
+ 51 5
* 6436 1
+ 55 59
= 6437 6438
all 6439
spec 80 51 4187
spec 6440 51 6441
spec 6435 133 6442
subst 6416 6417 6353 6432 6443
* 1 341
= 6351 6445
refl 6349
law 6447
subst 6446 426 6357 6408 6448
subst 6352 6414 6353 6444 6449
subst 6352 6353 6350 6413 6450
subst 6348 6349 6350 6451 4187
subst 6340 426 5 6344 6452
subst 6335 133 1426 6313 6453
subst 6330 341 118 6322 6454
mp 6236 4187 6455
= 1 1426
refl 1225
law 6458
subst 6457 1225 51 4187 6459
= 1 118
refl 17
law 6462
subst 6461 17 51 4187 6463
subst 270 51 17 6464 6300
subst 765 51 1225 6460 6465
mp 6240 4187 6466
= 8 6232
imp 6468 89
all 6469
imp 6470 89
* 5 17
= 266 6472
imp 6473 89
all 6474
imp 6475 89
= 266 428
imp 6477 89
all 6478
imp 6479 89
= 1 5
refl 1
law 6482
subst 6481 1 51 4187 6483
* 51 51
= 51 6485
= 51 1
imp 6487 270
spec 116 51 4187
spec 6488 6485 6489
= 1 6485
spec 56 51 4187
refl 6485
law 6493
subst 6491 6485 51 6492 6494
mp 6486 6490 6495
subst 6480 51 1 6484 6496
subst 6476 51 1225 6460 6497
subst 6471 51 17 6464 6498
mp 6245 6467 6499
intro 6500
mp 6248 6456 6501
intro 6502
mp 6251 6325 6503
intro 6504
intro 6505
imp 568 2870
all 6507
all 6508
imp 6509 600
imp 6510 89
imp 6511 89
imp 442 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 612
spec 614 426 4187
spec 6521 1 6522
imp 893 2870
all 6524
all 6525
* 278 5
s 6527
= 340 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 133
= 17 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
imp 6541 89
imp 6526 6542
imp 6543 89
imp 6544 89
imp 442 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
subst 6553 443 0 4187 4187
mp 6520 6523 6554
mp 612 6506 6555
intro 6556
imp 1110 2870
all 6558
all 6559
s 426
+ 6561 1
= 6562 1115
imp 6563 89
all 6564
imp 6565 89
+ 1120 426
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 6574 89
imp 6560 6575
imp 6576 89
imp 6577 89
imp 442 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
= 340 1115
imp 6587 89
all 6588
imp 6589 89
+ 1120 133
= 17 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6590 6596
imp 6597 89
imp 6598 89
imp 6560 6599
imp 6600 89
imp 6601 89
imp 442 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
= 2238 1115
imp 6611 89
all 6612
imp 6613 89
+ 1120 341
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6622 89
imp 6560 6623
imp 6624 89
imp 6625 89
imp 442 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6560 1129
imp 6635 89
imp 6636 89
imp 442 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 257
imp 6634 6646
imp 6645 110
imp 6610 6648
all 6649
imp 505 2870
all 6651
all 6652
imp 6653 678
imp 6654 89
imp 6655 89
imp 442 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6653 541
imp 6665 89
imp 6666 89
imp 442 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 110
imp 6664 6676
all 6677
all 6678
spec 694 426 4187
spec 6679 51 6680
spec 6650 5 6681
spec 6647 426 6682
= 2238 6528
imp 6684 89
all 6685
imp 6686 89
+ 6533 341
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 89
imp 6526 6696
imp 6697 89
imp 6698 89
imp 442 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
subst 6707 449 51 4187 4187
mp 6610 6683 6708
spec 1140 426 4187
mp 6586 6709 6710
mp 6305 6557 6711
intro 6712
imp 568 3242
all 6714
all 6715
= 2238 429
imp 6717 89
all 6718
imp 6719 89
+ 434 341
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6720 6726
imp 6727 89
imp 6728 89
imp 6716 6729
imp 6730 89
imp 6731 89
imp 442 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 568 3401
all 6741
all 6742
imp 6743 600
imp 6744 89
imp 6745 89
imp 442 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 612
spec 614 1451 4187
spec 6755 17 6756
imp 893 3401
all 6758
all 6759
= 2792 6528
imp 6761 89
all 6762
imp 6763 89
+ 6533 443
= 17 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
imp 6772 89
imp 6760 6773
imp 6774 89
imp 6775 89
imp 442 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
subst 6784 506 0 4187 4187
mp 6740 6757 6785
mp 6304 6713 6786
intro 6787
= 175 1235
imp 6789 89
all 6790
imp 6791 89
imp 6792 3242
all 6793
all 6794
= 2745 2021
imp 6796 89
all 6797
imp 6798 89
+ 2026 506
= 17 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6799 6805
imp 6806 89
imp 6807 89
imp 6795 6808
imp 6809 89
imp 6810 89
imp 442 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
= 2792 2021
imp 6820 89
all 6821
imp 6822 89
+ 2026 443
= 17 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6823 6829
imp 6830 89
imp 6831 89
imp 6795 6832
imp 6833 89
imp 6834 89
imp 442 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
= 175 1444
imp 6844 89
all 6845
imp 6846 89
imp 6847 3401
all 6848
all 6849
* 1987 5
s 6851
= 2754 6852
imp 6853 89
all 6854
imp 6855 89
* 1 6852
+ 6857 449
= 17 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
imp 6865 89
imp 6850 6866
imp 6867 89
imp 6868 89
imp 442 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
= 473 6852
imp 6878 89
all 6879
imp 6880 89
+ 6857 118
= 17 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6881 6887
imp 6888 89
imp 6889 89
imp 6850 6890
imp 6891 89
imp 6892 89
imp 442 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
= 133 1
imp 6901 6902
imp 6877 6903
= 175 1451
imp 6905 89
all 6906
imp 6907 89
imp 6908 3571
all 6909
all 6910
= 340 2451
imp 6912 89
all 6913
imp 6914 89
+ 2456 133
= 17 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 89
imp 6911 6924
imp 6925 89
imp 6926 89
imp 442 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
= 473 2451
imp 6936 89
all 6937
imp 6938 89
+ 2456 118
= 17 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6939 6945
imp 6946 89
imp 6947 89
imp 6911 6948
imp 6949 89
imp 6950 89
imp 442 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 110
imp 6935 6960
all 6961
imp 505 3803
all 6963
all 6964
imp 6965 678
imp 6966 89
imp 6967 89
imp 442 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6965 541
imp 6977 89
imp 6978 89
imp 442 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 110
imp 6976 6988
all 6989
all 6990
spec 694 1451 4187
spec 6991 1422 6992
spec 6962 118 6993
spec 6904 341 6994
= 2754 6528
imp 6996 89
all 6997
imp 6998 89
+ 6533 449
= 17 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
imp 7007 89
imp 6760 7008
imp 7009 89
imp 7010 89
imp 442 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
subst 7019 1009 1422 4187 4187
mp 6843 6995 7020
mp 6819 7021 4187
mp 6303 6788 7022
intro 7023
intro 7024
intro 7025
intro 7026
gen 7027
gen 7028
gen 7029
gen 7030
mp 6262 6302 7031
intro 7032
mp 6265 6295 7033
intro 7034
intro 7035
mp 2609 4187 4187
intro 7037
intro 7038
mp 2611 4187 7039
intro 7040
dne 7041
mp 2609 7036 7042
intro 7043
mp 210 4187 4187
intro 7045
intro 7046
mp 2611 4187 7047
intro 7048
dne 7049
mp 210 7044 7050
intro 7051
mp 2612 4187 4187
intro 7053
intro 7054
mp 2614 4187 7055
intro 7056
dne 7057
mp 2612 7052 7058
intro 7059
mp 270 4187 4187
intro 7061
intro 7062
mp 2614 4187 7063
intro 7064
dne 7065
mp 270 7060 7066
intro 7067
= 266 1009
imp 7069 89
all 7070
imp 7071 89
= 427 1986
imp 7073 89
all 7074
imp 7075 89
= 427 1235
imp 7077 89
all 7078
imp 7079 89
= 266 1225
imp 7081 89
all 7082
imp 7083 89
= 2238 4789
imp 7085 89
all 7086
imp 7087 89
+ 4794 341
= 17 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 7096 89
imp 4787 7097
imp 7098 89
imp 7099 89
imp 442 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 875 616
= 119 51
imp 7110 89
all 7111
imp 7112 89
imp 7113 197
imp 7114 89
imp 7109 7115
imp 7116 89
= 119 1114
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 722 7122
imp 7123 89
imp 7124 89
imp 270 7125
imp 7126 89
imp 7117 7127
imp 7108 7128
imp 7084 7129
imp 7080 7130
= 427 1444
imp 7132 89
all 7133
imp 7134 89
= 266 1426
imp 7136 89
all 7137
imp 7138 89
= 175 1382
imp 7140 89
all 7141
imp 7142 89
imp 7143 3877
all 7144
all 7145
* 1476 5
s 7147
= 340 7148
imp 7149 89
all 7150
imp 7151 89
* 1 7148
+ 7153 133
= 17 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7152 7159
imp 7160 89
imp 7161 89
imp 7146 7162
imp 7163 89
imp 7164 89
imp 442 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 2616
imp 7139 7174
imp 7135 7175
all 7176
= 427 1451
imp 7178 89
all 7179
imp 7180 89
imp 505 2788
all 7182
all 7183
imp 7184 678
imp 7185 89
imp 7186 89
imp 442 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 2616
imp 875 7196
imp 7181 7197
all 7198
all 7199
spec 2622 1382 4187
spec 7200 506 7201
spec 7177 5 7202
spec 7131 1 7203
mp 7076 7204 4187
mp 7072 7205 4187
mp 4364 7206 4187
mp 1290 7207 4187
mp 2615 7068 7208
intro 7209
mp 6274 4187 4187
intro 7211
intro 7212
mp 6276 4187 7213
intro 7214
dne 7215
mp 6274 7210 7216
intro 7217
mp 6273 4187 4187
intro 7219
intro 7220
mp 6276 4187 7221
intro 7222
dne 7223
mp 6273 7218 7224
intro 7225
mp 6277 4187 4187
intro 7227
intro 7228
mp 6279 4187 7229
intro 7230
dne 7231
mp 6277 7226 7232
intro 7233
mp 6272 4187 4187
intro 7235
intro 7236
mp 6279 4187 7237
intro 7238
dne 7239
mp 6272 7234 7240
intro 7241
mp 6280 4187 4187
intro 7243
intro 7244
mp 6282 4187 7245
intro 7246
dne 7247
mp 6280 7242 7248
intro 7249
mp 6271 4187 4187
intro 7251
intro 7252
mp 6282 4187 7253
intro 7254
dne 7255
mp 6271 7250 7256
intro 7257
mp 6283 4187 4187
intro 7259
intro 7260
mp 6285 4187 7261
intro 7262
dne 7263
mp 6283 7258 7264
intro 7265
mp 6270 4187 4187
intro 7267
intro 7268
mp 6285 4187 7269
intro 7270
dne 7271
mp 6270 7266 7272
intro 7273
mp 6286 4187 4187
intro 7275
intro 7276
mp 6288 4187 7277
intro 7278
dne 7279
mp 6286 7274 7280
intro 7281
mp 6269 4187 4187
intro 7283
intro 7284
mp 6288 4187 7285
intro 7286
dne 7287
mp 6269 7282 7288
intro 7289
= 4373 4382
imp 7291 89
imp 6269 7292
imp 7293 89
= 4370 4379
imp 7295 89
imp 6270 7296
imp 7297 89
= 4367 1296
imp 7299 89
imp 6271 7300
imp 7301 89
= 246 1293
imp 7303 89
imp 6272 7304
imp 7305 89
mp 6274 7219 4187
intro 7307
intro 7308
mp 6274 7309 7216
intro 7310
mp 6273 7311 7224
intro 7312
* 266 266
+ 7314 51
= 230 7315
= 133 51
= 118 1
imp 7318 89
imp 7317 7319
imp 7320 89
imp 7316 7321
+ 341 133
* 7323 7323
+ 7324 341
= 7325 248
= 341 5
imp 6902 89
imp 7327 7328
imp 7329 89
imp 7326 7330
all 7331
+ 443 17
* 7333 7333
+ 7334 443
= 7335 248
= 443 5
imp 7337 258
imp 7338 89
imp 7336 7339
all 7340
all 7341
spec 264 118 4187
spec 7342 17 7343
spec 7332 51 7344
spec 7322 0 7345
mp 7303 7346 4187
mp 6277 7313 7347
mp 6277 7235 7348
intro 7349
intro 7350
mp 7303 4187 4187
intro 7352
intro 7353
mp 7305 4187 7354
intro 7355
dne 7356
mp 7303 7351 7357
intro 7358
mp 7305 4187 7237
intro 7360
dne 7361
mp 6272 7359 7362
intro 7363
* 2 2
+ 7365 0
= 1920 7366
= 341 0
= 230 1
imp 7369 89
imp 7368 7370
imp 7371 89
imp 7367 7372
+ 443 7325
* 7374 7374
+ 7375 443
= 7376 248
= 7325 1
imp 7378 89
imp 7337 7379
imp 7380 89
imp 7377 7381
all 7382
+ 449 17
* 7384 7384
+ 7385 449
= 7386 248
imp 2069 258
imp 7388 89
imp 7387 7389
all 7390
all 7391
spec 264 133 4187
spec 7392 246 7393
spec 7383 0 7394
spec 7373 1293 7395
mp 7299 7396 4187
mp 7306 7364 7397
mp 6280 7251 7398
intro 7399
intro 7400
mp 7299 4187 4187
intro 7402
intro 7403
mp 7301 4187 7404
intro 7405
dne 7406
mp 7299 7401 7407
intro 7408
mp 7301 4187 7253
intro 7410
dne 7411
mp 6271 7409 7412
intro 7413
* 2945 2945
+ 7415 1009
= 1923 7416
= 443 1009
= 1920 1
imp 7419 89
imp 7418 7420
imp 7421 89
imp 7417 7422
+ 449 7376
* 7424 7424
+ 7425 449
= 7426 248
= 7376 1
imp 7428 89
imp 2069 7429
imp 7430 89
imp 7427 7431
all 7432
+ 506 17
* 7434 7434
+ 7435 506
= 7436 248
= 506 5
imp 7438 258
imp 7439 89
imp 7437 7440
all 7441
all 7442
spec 264 341 4187
spec 7443 4367 7444
spec 7433 506 7445
spec 7423 1296 7446
mp 7295 7447 4187
mp 7302 7414 7448
mp 6283 7267 7449
intro 7450
intro 7451
mp 7295 4187 4187
intro 7453
intro 7454
mp 7297 4187 7455
intro 7456
dne 7457
mp 7295 7452 7458
intro 7459
mp 7297 4187 7269
intro 7461
dne 7462
mp 6270 7460 7463
intro 7464
= 1926 7315
= 449 51
= 1923 1
imp 7468 89
imp 7467 7469
imp 7470 89
imp 7466 7471
+ 506 7426
* 7473 7473
+ 7474 506
= 7475 248
= 7426 1
imp 7477 89
imp 7438 7478
imp 7479 89
imp 7476 7480
all 7481
* 1494 1494
+ 7483 1009
= 7484 248
= 1009 5
imp 7486 258
imp 7487 89
imp 7485 7488
all 7489
all 7490
spec 264 443 4187
spec 7491 4370 7492
spec 7482 51 7493
spec 7472 4379 7494
mp 7291 7495 4187
mp 7298 7465 7496
mp 6286 7283 7497
intro 7498
intro 7499
mp 7291 4187 4187
intro 7501
intro 7502
mp 7293 4187 7503
intro 7504
dne 7505
mp 7291 7500 7506
intro 7507
mp 7293 4187 7285
intro 7509
dne 7510
mp 6269 7508 7511
intro 7512
= 1929 248
= 1926 1
imp 7515 89
imp 7438 7516
imp 7517 89
imp 7514 7518
+ 1009 7475
* 7520 7520
+ 7521 1009
= 7522 248
= 7475 1
imp 7524 89
imp 7486 7525
imp 7526 89
imp 7523 7527
all 7528
+ 1225 17
* 7530 7530
+ 7531 1225
= 7532 248
= 1225 5
imp 7534 258
imp 7535 89
imp 7533 7536
all 7537
all 7538
spec 264 449 4187
spec 7539 4373 7540
spec 7529 1 7541
spec 7519 4382 7542
mp 4386 7543 4187
mp 7294 7513 7544
mp 6289 7290 7545
intro 7546
mp 4386 4187 4187
intro 7548
intro 7549
mp 4388 4187 7550
intro 7551
dne 7552
mp 4386 7547 7553
intro 7554
mp 1290 4187 4187
intro 7556
intro 7557
mp 4388 4187 7558
intro 7559
dne 7560
mp 1290 7555 7561
intro 7562
mp 4389 4187 4187
intro 7564
intro 7565
mp 4391 4187 7566
intro 7567
dne 7568
mp 4389 7563 7569
intro 7570
mp 4364 4187 4187
intro 7572
intro 7573
mp 4391 4187 7574
intro 7575
dne 7576
mp 4364 7571 7577
intro 7578
mp 4392 7579 4187
mp 6268 4187 7580
intro 7581
gen 7582
mp 4394 4187 7583
intro 7584
dne 7585
mp 6117 4187 7586
intro 7587
gen 7588
mp 4397 5973 7589
intro 7590
dne 7591
intro 7592
intro 7593
intro 7594
intro 7595
gen 7596
gen 7597
gen 7598
gen 7599
gen 7600
gen 7601
gen 7602
mp 4329 4330 7603
= 427 1896
imp 7605 89
all 7606
imp 7607 89
= 59 1388
imp 7609 89
all 7610
imp 7611 89
= 1 1896
imp 1397 7613
imp 7612 7614
all 7615
imp 7616 89
imp 7608 7617
imp 7618 89
* 1896 1
= 7620 1424
imp 7621 89
all 7622
imp 7623 89
= 7620 449
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7624 7629
imp 7630 89
imp 7631 89
imp 7619 7632
imp 7633 89
* 3913 1422
= 7635 1451
* 4658 3555
s 7637
= 1902 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 234
= 3787 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
* 4484 5
s 7652
= 2019 7653
imp 7654 89
all 7655
imp 7656 89
* 1 7653
+ 7658 2017
= 17 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7657 7664
imp 7665 89
imp 7666 89
imp 7651 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7651 2056
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
+ 1424 1475
* 7684 7684
+ 7685 1424
+ 1382 7686
* 7687 7687
+ 7688 1382
+ 1986 7689
* 7690 7690
+ 7691 1986
+ 1235 7692
* 7693 7693
+ 7694 1235
+ 1444 7695
* 7696 7696
+ 7697 1444
= 7698 1512
imp 7699 89
imp 7683 7700
imp 7701 89
imp 7702 89
imp 7675 7703
imp 7704 89
imp 7705 89
imp 7636 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7634 7747
imp 7634 89
+ 449 443
* 7750 7750
+ 7751 449
+ 506 7752
* 7753 7753
+ 7754 506
+ 1009 7755
* 7756 7756
+ 7757 1009
+ 1225 7758
* 7759 7759
+ 7760 1225
+ 1426 7761
* 7762 7762
+ 7763 1426
= 7764 1588
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 1955 7784
imp 7785 89
imp 7749 7786
imp 7787 89
imp 7748 7788
imp 7789 89
= 4434 2755
imp 7791 89
all 7792
imp 7793 89
* 3000 1424
s 7795
= 1902 7796
imp 7797 89
all 7798
imp 7799 89
* 1 7796
+ 7801 234
= 1382 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7800 7807
imp 7808 89
+ 341 118
* 7810 7810
+ 7811 341
+ 443 7812
* 7813 7813
+ 7814 443
+ 449 7815
* 7816 7816
+ 7817 449
+ 506 7818
* 7819 7819
+ 7820 506
+ 1009 7821
* 7822 7822
+ 7823 1009
s 7824
+ 7825 1
= 7826 2794
imp 7827 89
all 7828
imp 7829 89
+ 2799 7824
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7830 7836
imp 7837 89
imp 7838 89
imp 7809 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 6151 5989
imp 7848 89
imp 7849 89
imp 442 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 3245 6013
imp 7859 89
imp 7860 89
imp 442 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 2934 6103
imp 6051 7870
imp 7869 7871
imp 7858 7872
all 7873
all 7874
all 7875
all 7876
imp 7877 89
imp 2763 7878
imp 7879 89
imp 7880 89
imp 2753 7881
imp 7882 89
imp 7847 7883
imp 3357 7884
imp 6121 7885
imp 7794 7886
= 4608 1383
imp 7888 89
all 7889
imp 7890 89
= 4434 1987
imp 7892 89
all 7893
imp 7894 89
* 1699 1382
s 7896
= 1902 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 234
= 1986 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
+ 449 230
* 7911 7911
+ 7912 449
+ 506 7913
* 7914 7914
+ 7915 506
+ 1009 7916
* 7917 7917
+ 7918 1009
+ 1225 7919
* 7920 7920
+ 7921 1225
s 7922
+ 7923 1
= 7924 4339
imp 7925 89
all 7926
imp 7927 89
+ 4344 7922
= 17 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7928 7934
imp 7935 89
imp 7936 89
imp 7910 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 4784 3401
all 7946
all 7947
imp 7948 6137
imp 7949 89
imp 7950 89
imp 442 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 4334 3401
all 7960
all 7961
imp 7962 6164
imp 7963 89
imp 7964 89
imp 442 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 2934 6254
imp 2900 7974
imp 7973 7975
imp 7959 7976
all 7977
all 7978
all 7979
all 7980
imp 7981 89
imp 2753 7982
imp 7983 89
imp 7984 89
imp 6121 7985
imp 7986 89
imp 7945 7987
imp 7895 7988
imp 7072 7989
imp 7891 7990
all 7991
= 4877 1987
imp 7993 89
all 7994
imp 7995 89
= 4608 1804
imp 7997 89
all 7998
imp 7999 89
* 1476 1986
s 8001
= 1902 8002
imp 8003 89
all 8004
imp 8005 89
* 1 8002
+ 8007 234
= 1235 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8006 8013
imp 8014 89
+ 1009 1920
* 8016 8016
+ 8017 1009
+ 1225 8018
* 8019 8019
+ 8020 1225
+ 1426 8021
* 8022 8022
+ 8023 1426
s 8024
+ 8025 1
= 8026 4789
imp 8027 89
all 8028
imp 8029 89
+ 4794 8024
= 17 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8030 8036
imp 8037 89
imp 8038 89
imp 8015 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 7143 3571
all 8048
all 8049
= 2792 7148
imp 8051 89
all 8052
imp 8053 89
+ 7153 443
= 17 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 8062 89
imp 8050 8063
imp 8064 89
imp 8065 89
imp 442 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
+ 1475 1
= 8075 133
imp 8076 89
all 8077
imp 8078 89
* 1475 17
= 134 8080
imp 8081 89
all 8082
imp 8083 89
= 6227 118
imp 8085 89
all 8086
imp 8087 89
* 1422 5
= 119 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 8088 8094
imp 8095 89
imp 8096 89
imp 8084 8097
imp 8098 89
imp 8099 89
imp 8079 8100
imp 8101 89
imp 2934 8102
imp 2900 8103
imp 3599 8104
imp 8074 8105
all 8106
all 8107
all 8108
all 8109
imp 8110 89
imp 6121 8111
imp 8112 89
imp 8113 89
imp 7072 8114
imp 8115 89
imp 8047 8116
imp 8000 8117
imp 7084 8118
imp 7996 8119
all 8120
all 8121
= 5075 1804
imp 8123 89
all 8124
imp 8125 89
= 4877 2288
imp 8127 89
all 8128
imp 8129 89
* 2755 1235
s 8131
= 1902 8132
imp 8133 89
all 8134
imp 8135 89
* 1 8132
+ 8137 234
= 1444 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8136 8143
imp 8144 89
+ 1426 1923
* 8146 8146
+ 8147 1426
+ 1422 8148
* 8149 8149
+ 8150 1422
s 8151
+ 8152 1
= 8153 7148
imp 8154 89
all 8155
imp 8156 89
+ 7153 8151
= 17 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8157 8163
imp 8164 89
imp 8165 89
imp 8145 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
+ 1424 1
= 8175 133
imp 8176 89
all 8177
imp 8178 89
* 1424 17
= 134 8180
imp 8181 89
all 8182
imp 8183 89
= 8075 118
imp 8185 89
all 8186
imp 8187 89
* 1475 5
= 119 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8188 8194
imp 8195 89
imp 8196 89
imp 8184 8197
imp 8198 89
imp 8199 89
imp 8179 8200
imp 8201 89
imp 2934 8202
imp 2900 8203
imp 3831 8204
imp 3817 8205
all 8206
all 8207
all 8208
all 8209
imp 8210 89
imp 7072 8211
imp 8212 89
imp 8213 89
imp 7084 8214
imp 8215 89
imp 8174 8216
imp 8130 8217
imp 7139 8218
imp 8126 8219
all 8220
all 8221
all 8222
+ 1476 1
= 8224 2288
imp 8225 89
all 8226
imp 8227 89
= 266 1422
imp 8229 89
all 8230
imp 8231 89
= 5075 3688
imp 8233 89
all 8234
imp 8235 89
= 1902 1446
imp 8237 89
all 8238
imp 8239 89
+ 1452 234
= 1451 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8240 8246
imp 8247 89
+ 1475 1926
* 8249 8249
+ 8250 1475
s 8251
+ 8252 1
* 2755 5
s 8254
= 8253 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 8251
= 17 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
imp 8268 89
imp 8248 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
+ 1382 1
= 8278 133
imp 8279 89
all 8280
imp 8281 89
* 1382 17
= 134 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 2958
imp 8288 89
imp 8289 89
imp 8282 8290
imp 8291 89
imp 2934 8292
imp 2900 8293
imp 4037 8294
imp 4023 8295
all 8296
all 8297
all 8298
all 8299
imp 8300 89
imp 2767 8301
imp 8302 89
imp 8303 89
imp 7139 8304
imp 8305 89
imp 8277 8306
imp 8236 8307
imp 8232 8308
imp 8228 8309
all 8310
all 8311
all 8312
all 8313
+ 2755 1
= 8315 3688
imp 8316 89
all 8317
imp 8318 89
= 266 1475
imp 8320 89
all 8321
imp 8322 89
= 8224 3913
imp 8324 89
all 8325
imp 8326 89
* 1987 1451
s 8328
= 1902 8329
imp 8330 89
all 8331
imp 8332 89
* 1 8329
+ 8334 234
= 2186 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8333 8340
imp 8341 89
imp 8342 2056
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 4166
imp 8327 8351
imp 8323 8352
imp 8319 8353
all 8354
all 8355
all 8356
all 8357
all 8358
+ 1383 1
= 8360 3913
imp 8361 89
all 8362
imp 8363 89
= 2754 1421
imp 8365 89
all 8366
imp 8367 89
* 1804 2186
s 8369
= 1902 8370
imp 8371 89
all 8372
imp 8373 89
* 1 8370
+ 8375 234
= 1420 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8374 8381
imp 8382 89
imp 8383 1947
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 2771 5626
all 8392
all 8393
imp 8394 2808
imp 8395 89
imp 8396 89
imp 442 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 2823 5626
all 8406
all 8407
imp 8408 2839
imp 8409 89
imp 8410 89
imp 442 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 2965
imp 8405 8420
all 8421
all 8422
all 8423
all 8424
imp 8425 89
imp 2767 8426
imp 8427 89
imp 8428 89
imp 2763 8429
imp 8430 89
imp 8391 8431
imp 8368 8432
imp 2753 8433
imp 8364 8434
all 8435
all 8436
all 8437
all 8438
all 8439
all 8440
spec 8441 443 4187
spec 8359 341 8442
spec 8314 133 8443
spec 8223 118 8444
spec 8122 17 8445
spec 7992 5 8446
spec 7887 1 8447
= 8075 1476
imp 8449 89
all 8450
imp 8451 89
= 2745 1475
imp 8453 89
all 8454
imp 8455 89
= 4434 1424
imp 8457 89
all 8458
imp 8459 89
= 8175 5
imp 8461 89
all 8462
imp 8463 89
= 4434 5
imp 8465 89
all 8466
imp 8467 89
imp 8464 8468
imp 8460 8469
= 4608 17
imp 8471 89
all 8472
imp 8473 89
= 4608 5
imp 8475 89
all 8476
imp 8477 89
imp 114 8478
imp 8474 8479
all 8480
spec 131 1852 4187
spec 8481 1422 8482
spec 8470 1699 8483
s 1388
+ 8485 1
= 8486 6
imp 8487 89
all 8488
imp 8489 89
imp 8490 8468
spec 710 1852 4187
spec 8491 1422 8492
mp 4210 8493 4187
mp 8456 8484 8494
spec 108 1422 4187
mp 8452 8495 8496
mp 2749 8448 8497
mp 2753 8498 4187
mp 2759 8499 4187
mp 1955 8500 4187
intro 8501
mp 7783 4187 4187
intro 8503
intro 8504
mp 7785 4187 8505
intro 8506
dne 8507
mp 7783 8502 8508
intro 8509
mp 1955 4187 4187
intro 8511
intro 8512
mp 7785 4187 8513
intro 8514
dne 8515
mp 1955 8510 8516
intro 8517
mp 7787 4187 4187
intro 8519
intro 8520
mp 7789 4187 8521
intro 8522
dne 8523
mp 7749 8524 4187
mp 7786 8518 8525
mp 2977 4187 8526
intro 8527
mp 7748 4187 4187
intro 8529
intro 8530
mp 7789 4187 8531
intro 8532
dne 8533
mp 7634 8534 4187
imp 7869 6105
imp 7858 8536
all 8537
all 8538
all 8539
all 8540
imp 8541 89
imp 2763 8542
imp 8543 89
imp 8544 89
imp 2753 8545
imp 8546 89
imp 7973 6256
imp 7959 8548
all 8549
all 8550
all 8551
all 8552
imp 8553 89
imp 2753 8554
imp 8555 89
imp 8556 89
imp 6121 8557
imp 8558 89
imp 4784 3571
all 8560
all 8561
imp 8562 7097
imp 8563 89
imp 8564 89
imp 442 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 4334 2870
all 8574
all 8575
imp 8576 4353
imp 8577 89
imp 8578 89
imp 442 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 6178 4772
imp 8588 89
imp 8589 89
imp 442 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 8102
imp 8587 8599
imp 8573 8600
imp 8074 8601
all 8602
all 8603
all 8604
all 8605
imp 8606 89
imp 6121 8607
imp 8608 89
imp 8609 89
imp 7072 8610
imp 8611 89
= 175 1986
imp 8613 89
all 8614
imp 8615 89
imp 8616 3803
all 8617
all 8618
= 2792 8255
imp 8620 89
all 8621
imp 8622 89
+ 8260 443
= 17 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8623 8629
imp 8630 89
imp 8631 89
imp 8619 8632
imp 8633 89
imp 8634 89
imp 442 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 7143 3803
all 8644
all 8645
= 2238 7148
imp 8647 89
all 8648
imp 8649 89
+ 7153 341
= 17 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
imp 8658 89
imp 8646 8659
imp 8660 89
imp 8661 89
imp 442 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 4784 2870
all 8671
all 8672
imp 8673 4803
imp 8674 89
imp 8675 89
imp 442 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
= 473 4339
imp 8685 89
all 8686
imp 8687 89
+ 4344 118
= 17 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8688 8694
imp 8695 89
imp 8696 89
imp 8576 8697
imp 8698 89
imp 8699 89
imp 442 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 8202
imp 8684 8709
imp 8670 8710
imp 8643 8711
all 8712
all 8713
all 8714
all 8715
imp 8716 89
imp 7072 8717
imp 8718 89
imp 8719 89
imp 7084 8720
imp 8721 89
imp 6792 4009
all 8723
all 8724
imp 8725 6832
imp 8726 89
imp 8727 89
imp 442 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8616 4009
all 8737
all 8738
= 2238 8255
imp 8740 89
all 8741
imp 8742 89
+ 8260 341
= 17 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8743 8749
imp 8750 89
imp 8751 89
imp 8739 8752
imp 8753 89
imp 8754 89
imp 442 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 7143 2870
all 8764
all 8765
imp 8766 7162
imp 8767 89
imp 8768 89
imp 442 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
= 473 4789
imp 8778 89
all 8779
imp 8780 89
+ 4794 118
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
imp 8789 89
imp 8673 8790
imp 8791 89
imp 8792 89
imp 442 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
= 8175 118
imp 8802 89
all 8803
imp 8804 89
* 1424 5
= 119 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8805 8811
imp 8812 89
imp 8813 89
imp 8287 8814
imp 8815 89
imp 8816 89
imp 8282 8817
imp 8818 89
imp 8801 8819
imp 8777 8820
imp 8763 8821
imp 8736 8822
all 8823
all 8824
all 8825
all 8826
imp 8827 89
imp 7084 8828
imp 8829 89
imp 8830 89
imp 7139 8831
imp 8832 89
imp 6847 4126
all 8834
all 8835
= 2792 6852
imp 8837 89
all 8838
imp 8839 89
+ 6857 443
= 17 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8840 8846
imp 8847 89
imp 8848 89
imp 8836 8849
imp 8850 89
imp 8851 89
imp 442 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 6792 4126
all 8861
all 8862
= 2238 2021
imp 8864 89
all 8865
imp 8866 89
+ 2026 341
= 17 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
imp 8875 89
imp 8863 8876
imp 8877 89
imp 8878 89
imp 442 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8616 2870
all 8888
all 8889
= 340 8255
imp 8891 89
all 8892
imp 8893 89
+ 8260 133
= 17 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8894 8900
imp 8901 89
imp 8902 89
imp 8890 8903
imp 8904 89
imp 8905 89
imp 442 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
= 473 7148
imp 8915 89
all 8916
imp 8917 89
+ 7153 118
= 17 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8918 8924
imp 8925 89
imp 8926 89
imp 8766 8927
imp 8928 89
imp 8929 89
imp 442 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
+ 1986 1
= 8939 133
imp 8940 89
all 8941
imp 8942 89
* 1986 17
= 134 8944
imp 8945 89
all 8946
imp 8947 89
= 8278 118
imp 8949 89
all 8950
imp 8951 89
* 1382 5
= 119 8953
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
imp 8952 8958
imp 8959 89
imp 8960 89
imp 8948 8961
imp 8962 89
imp 8963 89
imp 8943 8964
imp 8965 89
imp 8938 8966
imp 8914 8967
imp 8887 8968
imp 8860 8969
all 8970
all 8971
all 8972
all 8973
imp 8974 89
imp 7139 8975
imp 8976 89
imp 8977 89
imp 8232 8978
imp 8979 89
imp 6908 5626
all 8981
all 8982
= 2792 2451
imp 8984 89
all 8985
imp 8986 89
+ 2456 443
= 17 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8987 8993
imp 8994 89
imp 8995 89
imp 8983 8996
imp 8997 89
imp 8998 89
imp 442 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 6847 5626
all 9008
all 9009
= 2238 6852
imp 9011 89
all 9012
imp 9013 89
+ 6857 341
= 17 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9014 9020
imp 9021 89
imp 9022 89
imp 9010 9023
imp 9024 89
imp 9025 89
imp 442 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 6792 2870
all 9035
all 9036
= 340 2021
imp 9038 89
all 9039
imp 9040 89
+ 2026 133
= 17 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9041 9047
imp 9048 89
imp 9049 89
imp 9037 9050
imp 9051 89
imp 9052 89
imp 442 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
= 473 8255
imp 9062 89
all 9063
imp 9064 89
+ 8260 118
= 17 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9065 9071
imp 9072 89
imp 9073 89
imp 8890 9074
imp 9075 89
imp 9076 89
imp 442 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
+ 1235 1
= 9086 133
imp 9087 89
all 9088
imp 9089 89
* 1235 17
= 134 9091
imp 9092 89
all 9093
imp 9094 89
= 8939 118
imp 9096 89
all 9097
imp 9098 89
* 1986 5
= 119 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9099 9105
imp 9106 89
imp 9107 89
imp 9095 9108
imp 9109 89
imp 9110 89
imp 9090 9111
imp 9112 89
imp 9085 9113
imp 9061 9114
imp 9034 9115
imp 9007 9116
all 9117
all 9118
all 9119
all 9120
imp 9121 89
imp 8232 9122
imp 9123 89
imp 9124 89
imp 8323 9125
imp 9126 89
= 266 1424
imp 9128 89
all 9129
imp 9130 89
= 175 2186
imp 9132 89
all 9133
imp 9134 89
imp 9135 5778
all 9136
all 9137
* 2288 5
s 9139
= 2792 9140
imp 9141 89
all 9142
imp 9143 89
* 1 9140
+ 9145 443
= 17 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 9144 9151
imp 9152 89
imp 9153 89
imp 9138 9154
imp 9155 89
imp 9156 89
imp 442 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 6908 5778
all 9166
all 9167
= 2238 2451
imp 9169 89
all 9170
imp 9171 89
+ 2456 341
= 17 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9172 9178
imp 9179 89
imp 9180 89
imp 9168 9181
imp 9182 89
imp 9183 89
imp 442 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 6847 2870
all 9193
all 9194
= 340 6852
imp 9196 89
all 9197
imp 9198 89
+ 6857 133
= 17 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9199 9205
imp 9206 89
imp 9207 89
imp 9195 9208
imp 9209 89
imp 9210 89
imp 442 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
= 473 2021
imp 9220 89
all 9221
imp 9222 89
+ 2026 118
= 17 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9223 9229
imp 9230 89
imp 9231 89
imp 9037 9232
imp 9233 89
imp 9234 89
imp 442 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
+ 1444 1
= 9244 133
imp 9245 89
all 9246
imp 9247 89
* 1444 17
= 134 9249
imp 9250 89
all 9251
imp 9252 89
= 9086 118
imp 9254 89
all 9255
imp 9256 89
* 1235 5
= 119 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9257 9263
imp 9264 89
imp 9265 89
imp 9253 9266
imp 9267 89
imp 9268 89
imp 9248 9269
imp 9270 89
imp 9243 9271
imp 9219 9272
imp 9192 9273
imp 9165 9274
all 9275
all 9276
all 9277
all 9278
imp 9279 89
imp 8323 9280
imp 9281 89
imp 9282 89
imp 9131 9283
imp 9284 89
= 266 1382
imp 9286 89
all 9287
imp 9288 89
= 175 1420
imp 9290 89
all 9291
imp 9292 89
imp 9293 5912
all 9294
all 9295
* 3688 5
s 9297
= 2792 9298
imp 9299 89
all 9300
imp 9301 89
* 1 9298
+ 9303 443
= 17 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9302 9309
imp 9310 89
imp 9311 89
imp 9296 9312
imp 9313 89
imp 9314 89
imp 442 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9135 5912
all 9324
all 9325
= 2238 9140
imp 9327 89
all 9328
imp 9329 89
+ 9145 341
= 17 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9330 9336
imp 9337 89
imp 9338 89
imp 9326 9339
imp 9340 89
imp 9341 89
imp 442 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 6908 2870
all 9351
all 9352
imp 9353 6924
imp 9354 89
imp 9355 89
imp 442 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9195 6890
imp 9365 89
imp 9366 89
imp 442 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
+ 1451 1
= 9376 133
imp 9377 89
all 9378
imp 9379 89
* 1451 17
= 134 9381
imp 9382 89
all 9383
imp 9384 89
= 9244 118
imp 9386 89
all 9387
imp 9388 89
* 1444 5
= 119 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9389 9395
imp 9396 89
imp 9397 89
imp 9385 9398
imp 9399 89
imp 9400 89
imp 9380 9401
imp 9402 89
imp 9375 9403
imp 9364 9404
imp 9350 9405
imp 9323 9406
all 9407
all 9408
all 9409
all 9410
imp 9411 89
imp 9131 9412
imp 9413 89
imp 9414 89
imp 9289 9415
imp 9416 89
= 266 1986
imp 9418 89
all 9419
imp 9420 89
= 175 2440
imp 9422 89
all 9423
imp 9424 89
v n33
* 5 9426
s 9427
+ 9428 1
= 9429 455
imp 9430 89
all 9431
imp 9432 89
+ 460 9427
= 133 9434
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 9433 9439
imp 9440 89
imp 320 9441
imp 9425 9442
all 9443
all 9444
* 3913 5
s 9446
= 2792 9447
imp 9448 89
all 9449
imp 9450 89
* 1 9447
+ 9452 443
= 17 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9451 9458
imp 9459 89
imp 9460 89
imp 9445 9461
imp 9462 89
imp 9463 89
imp 442 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9293 9442
all 9473
all 9474
= 2238 9298
imp 9476 89
all 9477
imp 9478 89
+ 9303 341
= 17 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9479 9485
imp 9486 89
imp 9487 89
imp 9475 9488
imp 9489 89
imp 9490 89
imp 442 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9135 2870
all 9500
all 9501
= 340 9140
imp 9503 89
all 9504
imp 9505 89
+ 9145 133
= 17 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9506 9512
imp 9513 89
imp 9514 89
imp 9502 9515
imp 9516 89
imp 9517 89
imp 442 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9353 6948
imp 9527 89
imp 9528 89
imp 442 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
+ 2186 1
= 9538 133
imp 9539 89
all 9540
imp 9541 89
* 2186 17
= 134 9543
imp 9544 89
all 9545
imp 9546 89
= 9376 118
imp 9548 89
all 9549
imp 9550 89
* 1451 5
= 119 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9551 9557
imp 9558 89
imp 9559 89
imp 9547 9560
imp 9561 89
imp 9562 89
imp 9542 9563
imp 9564 89
imp 9537 9565
imp 9526 9566
imp 9499 9567
imp 9472 9568
all 9569
all 9570
all 9571
all 9572
imp 9573 89
imp 9289 9574
imp 9575 89
imp 9576 89
imp 9421 9577
imp 9578 89
= 266 1235
imp 9580 89
all 9581
imp 9582 89
= 175 2772
imp 9584 89
all 9585
imp 9586 89
v n34
* 5 9588
s 9589
+ 9590 1
= 9591 455
imp 9592 89
all 9593
imp 9594 89
+ 460 9589
= 133 9596
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 9595 9601
imp 9602 89
imp 320 9603
imp 9587 9604
all 9605
all 9606
* 1421 5
s 9608
= 2792 9609
imp 9610 89
all 9611
imp 9612 89
* 1 9609
+ 9614 443
= 17 9615
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 9613 9620
imp 9621 89
imp 9622 89
imp 9607 9623
imp 9624 89
imp 9625 89
imp 442 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9425 9604
all 9635
all 9636
= 2238 9447
imp 9638 89
all 9639
imp 9640 89
+ 9452 341
= 17 9642
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 9641 9647
imp 9648 89
imp 9649 89
imp 9637 9650
imp 9651 89
imp 9652 89
imp 442 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9293 2870
all 9662
all 9663
= 340 9298
imp 9665 89
all 9666
imp 9667 89
+ 9303 133
= 17 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
imp 9676 89
imp 9664 9677
imp 9678 89
imp 9679 89
imp 442 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
= 473 9140
imp 9689 89
all 9690
imp 9691 89
+ 9145 118
= 17 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
imp 9700 89
imp 9502 9701
imp 9702 89
imp 9703 89
imp 442 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
+ 1420 1
= 9713 133
imp 9714 89
all 9715
imp 9716 89
* 1420 17
= 134 9718
imp 9719 89
all 9720
imp 9721 89
= 9538 118
imp 9723 89
all 9724
imp 9725 89
* 2186 5
= 119 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9726 9732
imp 9733 89
imp 9734 89
imp 9722 9735
imp 9736 89
imp 9737 89
imp 9717 9738
imp 9739 89
imp 9712 9740
imp 9688 9741
imp 9661 9742
imp 9634 9743
all 9744
all 9745
all 9746
all 9747
imp 9748 89
imp 9421 9749
imp 9750 89
imp 9751 89
imp 9583 9752
imp 9753 89
= 266 1444
imp 9755 89
all 9756
imp 9757 89
= 175 3226
imp 9759 89
all 9760
imp 9761 89
v n35
* 5 9763
s 9764
+ 9765 1
= 9766 455
imp 9767 89
all 9768
imp 9769 89
+ 460 9764
= 133 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 9770 9776
imp 9777 89
imp 320 9778
imp 9762 9779
all 9780
all 9781
= 2792 7653
imp 9783 89
all 9784
imp 9785 89
+ 7658 443
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 9794 89
imp 9782 9795
imp 9796 89
imp 9797 89
imp 442 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9587 9779
all 9807
all 9808
= 2238 9609
imp 9810 89
all 9811
imp 9812 89
+ 9614 341
= 17 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9813 9819
imp 9820 89
imp 9821 89
imp 9809 9822
imp 9823 89
imp 9824 89
imp 442 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9425 2870
all 9834
all 9835
= 340 9447
imp 9837 89
all 9838
imp 9839 89
+ 9452 133
= 17 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9840 9846
imp 9847 89
imp 9848 89
imp 9836 9849
imp 9850 89
imp 9851 89
imp 442 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
= 473 9298
imp 9861 89
all 9862
imp 9863 89
+ 9303 118
= 17 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 89
imp 9664 9873
imp 9874 89
imp 9875 89
imp 442 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
+ 2440 1
= 9885 133
imp 9886 89
all 9887
imp 9888 89
* 2440 17
= 134 9890
imp 9891 89
all 9892
imp 9893 89
= 9713 118
imp 9895 89
all 9896
imp 9897 89
* 1420 5
= 119 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9898 9904
imp 9905 89
imp 9906 89
imp 9894 9907
imp 9908 89
imp 9909 89
imp 9889 9910
imp 9911 89
imp 9884 9912
imp 9860 9913
imp 9833 9914
imp 9806 9915
all 9916
all 9917
all 9918
all 9919
imp 9920 89
imp 9583 9921
imp 9922 89
imp 9923 89
imp 9758 9924
imp 9925 89
= 266 1451
imp 9927 89
all 9928
imp 9929 89
= 175 3385
imp 9931 89
all 9932
imp 9933 89
v n36
* 5 9935
s 9936
+ 9937 1
= 9938 455
imp 9939 89
all 9940
imp 9941 89
+ 460 9936
= 133 9943
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9942 9948
imp 9949 89
imp 320 9950
imp 9934 9951
all 9952
all 9953
* 4658 5
s 9955
= 2792 9956
imp 9957 89
all 9958
imp 9959 89
* 1 9956
+ 9961 443
= 17 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9960 9967
imp 9968 89
imp 9969 89
imp 9954 9970
imp 9971 89
imp 9972 89
imp 442 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9762 9951
all 9982
all 9983
= 2238 7653
imp 9985 89
all 9986
imp 9987 89
+ 7658 341
= 17 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9988 9994
imp 9995 89
imp 9996 89
imp 9984 9997
imp 9998 89
imp 9999 89
imp 442 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 9587 2870
all 10009
all 10010
= 340 9609
imp 10012 89
all 10013
imp 10014 89
+ 9614 133
= 17 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 10015 10021
imp 10022 89
imp 10023 89
imp 10011 10024
imp 10025 89
imp 10026 89
imp 442 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
= 473 9447
imp 10036 89
all 10037
imp 10038 89
+ 9452 118
= 17 10040
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10039 10045
imp 10046 89
imp 10047 89
imp 9836 10048
imp 10049 89
imp 10050 89
imp 442 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
+ 2772 1
= 10060 133
imp 10061 89
all 10062
imp 10063 89
* 2772 17
= 134 10065
imp 10066 89
all 10067
imp 10068 89
= 9885 118
imp 10070 89
all 10071
imp 10072 89
* 2440 5
= 119 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 10081 89
imp 10069 10082
imp 10083 89
imp 10084 89
imp 10064 10085
imp 10086 89
imp 10059 10087
imp 10035 10088
imp 10008 10089
imp 9981 10090
all 10091
all 10092
all 10093
all 10094
imp 10095 89
imp 9758 10096
imp 10097 89
imp 10098 89
imp 9930 10099
imp 10100 89
imp 6847 9951
all 10102
all 10103
imp 10104 8849
imp 10105 89
imp 10106 89
imp 442 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 6792 9951
all 10116
all 10117
imp 10118 8876
imp 10119 89
imp 10120 89
imp 442 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 8968
imp 10115 10130
all 10131
all 10132
all 10133
all 10134
imp 10135 89
imp 7139 10136
imp 10137 89
imp 10138 89
imp 8232 10139
imp 10140 89
imp 2771 9951
all 10142
all 10143
imp 10144 2808
imp 10145 89
imp 10146 89
imp 442 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 2823 9951
all 10156
all 10157
imp 10158 2839
imp 10159 89
imp 10160 89
imp 442 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 2965
imp 10155 10170
all 10171
all 10172
all 10173
all 10174
imp 10175 89
imp 2767 10176
imp 10177 89
imp 10178 89
imp 2763 10179
imp 10180 89
= 1444 1492
= 1235 1493
= 1986 1494
= 1382 1495
= 1424 1496
= 1475 1497
imp 10187 89
imp 10186 10188
imp 10189 89
imp 10190 89
imp 10185 10191
imp 10192 89
imp 10193 89
imp 10184 10194
imp 10195 89
imp 10196 89
imp 10183 10197
imp 10198 89
imp 10199 89
imp 10182 10200
imp 10201 89
= 1 1451
refl 1444
law 10204
subst 10203 1444 1492 4187 10205
= 266 8189
imp 10207 89
all 10208
imp 10209 89
imp 270 10210
imp 8323 10211
spec 626 1426 4187
spec 10212 133 10213
mp 8232 10214 4187
mp 2767 10215 4187
subst 270 1492 1444 10206 10216
mp 9930 4187 10217
= 1 1444
refl 1235
law 10220
subst 10219 1235 1493 4187 10221
= 266 8089
imp 10223 89
all 10224
imp 10225 89
imp 270 10226
imp 8232 10227
spec 626 1225 4187
spec 10228 341 10229
mp 7139 10230 4187
mp 2763 10231 4187
subst 270 1493 1235 10222 10232
mp 9758 4187 10233
v n37
* 5 10235
s 10236
+ 10237 1
= 10238 455
imp 10239 89
all 10240
imp 10241 89
+ 460 10236
= 133 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
imp 320 10250
imp 6908 10251
all 10252
all 10253
imp 10254 6948
imp 10255 89
imp 10256 89
imp 442 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
v n38
* 5 10268
s 10269
+ 10270 1
= 10271 455
imp 10272 89
all 10273
imp 10274 89
+ 460 10269
= 133 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10275 10281
imp 10282 89
imp 320 10283
imp 631 10284
all 10285
all 10286
imp 10287 649
imp 10288 89
imp 10289 89
imp 442 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
spec 1145 5762 4187
spec 10301 1475 10302
+ 3226 1
= 10304 341
imp 10305 89
all 10306
imp 10307 89
* 3226 118
= 6368 10309
imp 10310 89
all 10311
imp 10312 89
imp 10069 89
imp 10064 10314
imp 10315 89
imp 10316 89
imp 10313 10317
imp 10318 89
imp 10319 89
imp 10308 10320
imp 10321 89
imp 6908 10284
all 10323
all 10324
imp 10325 6948
imp 10326 89
imp 10327 89
imp 442 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
v n39
* 5 10339
s 10340
+ 10341 1
= 10342 455
imp 10343 89
all 10344
imp 10345 89
+ 460 10340
= 133 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10346 10352
imp 10353 89
imp 320 10354
imp 631 10355
all 10356
all 10357
imp 10358 649
imp 10359 89
imp 10360 89
imp 442 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
spec 1145 5896 4187
spec 10372 1475 10373
+ 3385 1
= 10375 443
imp 10376 89
all 10377
imp 10378 89
* 3385 133
= 6314 10380
imp 10381 89
all 10382
imp 10383 89
imp 10313 89
imp 10308 10385
imp 10386 89
imp 10387 89
imp 10384 10388
imp 10389 89
imp 10390 89
imp 10379 10391
imp 10392 89
imp 9537 89
all 10394
imp 631 2870
all 10396
all 10397
imp 10398 649
imp 10399 89
imp 10400 89
imp 442 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
spec 1145 426 4187
spec 10412 1475 10413
+ 3555 1
= 10415 449
imp 10416 89
all 10417
imp 10418 89
* 3555 341
= 1496 10420
imp 10421 89
all 10422
imp 10423 89
imp 10384 89
imp 10379 10425
imp 10426 89
imp 10427 89
imp 10424 10428
imp 10429 89
imp 10430 89
imp 10419 10431
imp 10432 89
+ 3787 1
= 10434 506
imp 10435 89
all 10436
imp 10437 89
+ 506 1
* 3787 443
= 10439 10440
imp 10441 89
all 10442
imp 10443 89
imp 10424 89
imp 10419 10445
imp 10446 89
imp 10447 89
imp 10444 10448
imp 10449 89
imp 10450 89
imp 10438 10451
imp 10452 89
v n41
* 5 10454
s 10455
+ 10456 1
= 10457 455
imp 10458 89
all 10459
imp 10460 89
+ 460 10455
= 133 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10461 10467
imp 10468 89
imp 320 10469
imp 6792 10470
all 10471
all 10472
imp 10473 9232
imp 10474 89
imp 10475 89
imp 442 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
v n42
* 5 10487
s 10488
+ 10489 1
= 10490 455
imp 10491 89
all 10492
imp 10493 89
+ 460 10488
= 133 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
imp 320 10502
imp 631 10503
all 10504
all 10505
imp 10506 649
imp 10507 89
imp 10508 89
imp 442 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
spec 1145 9763 4187
spec 10520 1426 10521
+ 3993 1
= 10523 1009
imp 10524 89
all 10525
imp 10526 89
* 3993 449
= 2945 10528
imp 10529 89
all 10530
imp 10531 89
imp 10444 89
imp 10438 10533
imp 10534 89
imp 10535 89
imp 10532 10536
imp 10537 89
imp 10538 89
imp 10527 10539
imp 10540 89
imp 6792 10503
all 10542
all 10543
imp 10544 9232
imp 10545 89
imp 10546 89
imp 442 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
v n43
* 5 10558
s 10559
+ 10560 1
= 10561 455
imp 10562 89
all 10563
imp 10564 89
+ 460 10559
= 133 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10565 10571
imp 10572 89
imp 320 10573
imp 631 10574
all 10575
all 10576
imp 10577 649
imp 10578 89
imp 10579 89
imp 442 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
spec 1145 9935 4187
spec 10591 1426 10592
+ 4110 1
= 10594 1225
imp 10595 89
all 10596
imp 10597 89
* 4110 506
= 2935 10599
imp 10600 89
all 10601
imp 10602 89
imp 10532 89
imp 10527 10604
imp 10605 89
imp 10606 89
imp 10603 10607
imp 10608 89
imp 10609 89
imp 10598 10610
imp 10611 89
imp 9243 89
all 10613
spec 10412 1426 10413
+ 5610 1
= 10616 1426
imp 10617 89
all 10618
imp 10619 89
* 5610 1009
= 6076 10621
imp 10622 89
all 10623
imp 10624 89
imp 10603 89
imp 10598 10626
imp 10627 89
imp 10628 89
imp 10625 10629
imp 10630 89
imp 10631 89
imp 10620 10632
imp 10633 89
+ 5762 1
= 10635 1422
imp 10636 89
all 10637
imp 10638 89
* 5762 1225
= 6227 10640
imp 10641 89
all 10642
imp 10643 89
imp 10625 89
imp 10620 10645
imp 10646 89
imp 10647 89
imp 10644 10648
imp 10649 89
imp 10650 89
imp 10639 10651
imp 10652 89
= 10304 506
imp 10654 89
all 10655
imp 10656 89
* 3226 443
= 10439 10658
imp 10659 89
all 10660
imp 10661 89
= 10060 449
imp 10663 89
all 10664
imp 10665 89
* 2772 341
= 1496 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 10666 10672
imp 10673 89
imp 10674 89
imp 10662 10675
imp 10676 89
imp 10677 89
imp 10657 10678
imp 10679 89
* 449 17
= 1426 10681
* 443 118
= 1225 10683
= 1009 6381
* 133 5
= 506 10686
= 8 1475
imp 10688 89
all 10689
imp 10690 89
* 2772 1986
= 1 5762
refl 5610
law 10694
subst 10693 5610 10692 4187 10695
* 3385 1444
+ 10697 1
= 10698 5
imp 10699 89
all 10700
imp 10701 89
subst 6310 1426 10681 4187 6312
= 10375 1009
imp 10704 89
all 10705
imp 10706 89
= 9244 5
imp 10708 89
all 10709
imp 10710 89
= 10698 2950
imp 10712 89
all 10713
imp 10714 89
imp 10711 10715
imp 10707 10716
= 10415 1225
imp 10718 89
all 10719
imp 10720 89
* 3555 17
+ 10722 1
= 10723 6090
imp 10724 89
all 10725
imp 10726 89
imp 114 10727
imp 10721 10728
all 10729
= 10434 118
imp 10731 89
all 10732
imp 10733 89
* 3787 17
+ 10735 1
= 10736 154
imp 10737 89
all 10738
imp 10739 89
imp 114 10740
imp 10734 10741
all 10742
all 10743
spec 163 2772 4187
spec 10744 449 10745
spec 10730 1986 10746
spec 10717 17 10747
mp 10657 10748 4187
mp 9257 10749 4187
subst 10702 10681 1426 10703 10750
subst 10691 10692 5610 10696 10751
mp 10639 4187 10752
* 5896 1426
= 8 10754
imp 10755 89
all 10756
imp 10757 89
* 1009 133
+ 10759 1
* 5 1426
= 10760 10761
imp 10762 89
all 10763
imp 10764 89
* 10697 5
= 10760 10766
imp 10767 89
all 10768
imp 10769 89
= 1 1225
refl 1009
law 10772
subst 10771 1009 6381 4187 10773
* 506 118
+ 10775 1
* 3226 1235
* 10777 6336
= 10776 10778
imp 10779 89
all 10780
imp 10781 89
= 10776 10775
imp 10783 89
all 10784
imp 10785 89
= 10760 10759
imp 10787 89
all 10788
imp 10789 89
= 10760 5
imp 10791 89
all 10792
imp 10793 89
imp 10794 10794
imp 10790 10795
* 10692 6381
+ 1493 1
= 10798 17
imp 10799 89
all 10800
imp 10801 89
= 10798 5
imp 10803 89
all 10804
imp 10805 89
imp 114 10806
imp 10802 10807
all 10808
spec 131 10681 4187
spec 10809 10681 10810
spec 10796 10797 10811
= 10681 10681
= 10775 1
imp 10814 10794
spec 116 10681 4187
spec 10815 10681 10816
refl 10681
law 10818
mp 10813 10817 10819
mp 10786 10812 10820
* 10658 9258
+ 10822 1
= 10823 10778
imp 10824 89
all 10825
imp 10826 89
= 10776 10822
imp 10828 89
all 10829
imp 10830 89
* 3385 449
* 10832 9249
= 10760 10833
imp 10834 89
all 10835
imp 10836 89
+ 10833 1
= 10838 5
imp 10839 89
all 10840
imp 10841 89
imp 10842 10794
imp 10837 10843
* 1986 1
* 10667 10845
spec 10809 10846 10810
spec 10844 10797 10847
= 2945 10832
imp 10849 89
all 10850
imp 10851 89
* 10832 5
= 10760 10853
imp 10854 89
all 10855
imp 10856 89
imp 941 10857
imp 10852 10858
* 3555 506
= 2935 10860
imp 10861 89
all 10862
imp 10863 89
+ 2940 1
* 10860 5
= 10865 10866
imp 10867 89
all 10868
imp 10869 89
imp 114 10870
imp 10864 10871
all 10872
+ 6081 1
= 10874 154
imp 10875 89
all 10876
imp 10877 89
imp 114 10878
imp 6240 10879
all 10880
all 10881
spec 163 449 4187
spec 10882 10667 10883
spec 10873 17 10884
spec 10859 10845 10885
mp 10662 10886 4187
mp 9262 10887 4187
mp 10831 10848 10888
= 10846 10797
= 10822 1
imp 10891 10842
spec 116 10846 4187
spec 10892 10797 10893
* 1986 2772
* 341 10895
* 1 10896
= 1 10778
= 10778 1
* 10895 6445
* 1235 3226
* 10901 569
= 10902 1
* 341 2772
* 1 10904
* 1986 10905
* 443 3226
* 5 10907
* 1235 10908
= 10909 1
* 1986 10904
* 1 10911
* 1235 10907
* 5 10913
= 10914 59
= 10913 1
* 341 1986
* 10917 2772
* 443 1235
* 10919 1
* 1235 1
* 443 10921
= 10920 10922
* 449 5
* 10924 1
* 449 59
= 10925 10926
all 10927
spec 86 341 4187
spec 10928 1986 10929
spec 10923 2772 10930
* 1986 341
* 10932 2772
* 1235 443
* 10934 3226
* 1 3226
= 10935 10936
* 1 1235
= 10921 10938
spec 66 1986 4187
spec 10939 341 10940
refl 10933
law 10942
subst 10937 10932 10917 10941 10943
= 1 10935
* 10934 1
* 1235 6385
= 10946 10947
* 9390 1
* 1444 59
= 10949 10950
all 10951
spec 86 1986 4187
spec 10952 341 10953
spec 10948 2772 10954
subst 10945 10933 10911 10955 10943
subst 10916 10933 10918 10944 10956
subst 10916 10918 10896 10931 10957
refl 10912
law 10959
subst 10915 10911 10896 10958 10960
* 1 1986
* 10962 10904
* 1236 1
* 5 10921
= 10964 10965
spec 86 1 4187
spec 85 1986 10967
spec 10966 10904 10968
* 10845 10904
* 9258 10907
* 1 10907
= 10971 10972
spec 10939 1 10940
refl 10970
law 10975
subst 10973 10845 10962 10974 10976
= 1 10971
* 9258 1
* 1235 59
= 10979 10980
spec 10952 1 10953
spec 10981 10904 10982
subst 10978 10970 10906 10983 10976
subst 10910 10970 10963 10977 10984
subst 10910 10963 10912 10969 10985
subst 10910 10912 10897 10961 10986
* 2772 6445
* 1986 10988
* 3226 569
* 1235 10990
= 10991 10921
= 10990 1
* 1 10667
* 5 10658
= 10995 59
* 3226 1
= 10997 10936
spec 66 2772 4187
spec 10998 341 10999
refl 10994
law 11001
subst 10996 10667 10904 11000 11002
* 1 2772
* 11004 341
* 3227 1
* 5 10997
= 11006 11007
spec 85 2772 10967
spec 11008 341 11009
* 2772 1
* 11011 341
* 3226 5
* 11013 443
* 1 443
= 11014 11015
spec 10998 1 10999
refl 11012
law 11018
subst 11016 11011 11004 11017 11019
= 1 11014
* 11013 1
* 3226 59
= 11022 11023
* 3385 5
* 11025 1
* 3385 59
= 11026 11027
all 11028
spec 86 2772 4187
spec 11029 1 11030
spec 11024 341 11031
subst 11021 11012 10988 11032 11019
subst 10993 11012 11005 11020 11033
subst 10993 11005 10994 11010 11034
subst 10993 10994 10905 11003 11035
refl 10989
law 11037
subst 10992 10988 10905 11036 11038
* 10901 1
* 1235 10997
= 11040 11041
spec 10952 2772 10953
spec 11042 6445 11043
subst 10903 10989 10906 11039 11044
subst 10903 10906 10897 10987 11045
* 10895 6381
* 10901 6336
= 11048 11040
= 6385 11015
spec 66 341 4187
spec 11050 1 11051
refl 11047
law 11053
subst 11049 6381 6445 11052 11054
* 1 6336
= 10778 11056
spec 10998 1986 10999
refl 10797
law 11059
subst 11057 10692 10895 11058 11060
subst 10899 11047 10900 11055 11061
subst 10899 10900 10897 11046 11062
subst 10898 10797 10897 11063 11060
* 10904 10962
* 10907 1236
= 11066 1
* 1 10895
* 341 11068
* 5 10901
* 443 11070
= 11071 1
* 6445 10895
* 569 1
* 5 6385
= 11074 11075
spec 85 341 10967
spec 11076 10895 11077
* 6381 10895
* 6336 10901
* 1 10901
= 11080 11081
refl 11079
law 11083
subst 11082 6381 6445 11052 11084
= 1 11080
* 6336 1
* 443 59
= 11087 11088
spec 10928 1 10929
spec 11089 10895 11090
subst 11086 11079 11069 11091 11084
subst 11072 11079 11073 11085 11092
subst 11072 11073 10897 11078 11093
* 2772 10962
* 341 11095
* 3226 1236
* 443 11097
= 11098 6385
= 11097 1
* 1 10692
* 5 10777
= 11102 59
refl 11101
law 11104
subst 11103 10692 10895 11058 11105
* 11004 1986
spec 11008 1986 11009
* 11011 1986
* 11013 1235
= 11110 10938
refl 11109
law 11112
subst 11111 11011 11004 11017 11113
= 1 11110
spec 11024 1986 11031
subst 11115 11109 11095 11116 11113
subst 11100 11109 11107 11114 11117
subst 11100 11107 11101 11108 11118
subst 11100 11101 11068 11106 11119
refl 11096
law 11121
subst 11099 11095 11068 11120 11122
* 10907 1
* 443 10997
= 11124 11125
spec 10928 2772 10929
spec 11126 10962 11127
subst 11067 11096 11069 11123 11128
subst 11067 11069 10897 11094 11129
* 10904 10845
* 10907 9258
= 11132 11124
refl 11131
law 11134
subst 11133 10845 10962 10974 11135
* 1 9258
= 10822 11137
refl 10846
law 11139
subst 11138 10667 10904 11000 11140
subst 10891 11131 11065 11136 11141
subst 10891 11065 10897 11130 11142
subst 10891 10897 10797 11064 11143
mp 10890 10894 11144
mp 10827 10889 11145
mp 10782 10821 11146
subst 10770 6381 1009 10774 11147
subst 10765 10692 5610 10696 11148
subst 10758 10681 1426 10703 11149
mp 10644 4187 11150
= 8 1422
imp 11152 89
all 11153
imp 11154 89
* 2440 1235
= 1 5610
refl 4110
law 11158
subst 11157 4110 11156 4187 11159
* 3226 1451
+ 11161 1
= 11162 5
imp 11163 89
all 11164
imp 11165 89
subst 6457 1225 10683 4187 6459
= 9376 5
imp 11168 89
all 11169
imp 11170 89
* 506 5
= 11162 11172
imp 11173 89
all 11174
imp 11175 89
imp 11171 11176
imp 10657 11177
* 3385 17
+ 11179 1
= 11180 2950
imp 11181 89
all 11182
imp 11183 89
imp 114 11184
imp 10707 11185
all 11186
= 10415 118
imp 11188 89
all 11189
imp 11190 89
= 10723 154
imp 11192 89
all 11193
imp 11194 89
imp 114 11195
imp 11191 11196
all 11197
all 11198
spec 163 2440 4187
spec 11199 443 11200
spec 11187 1235 11201
spec 11178 118 11202
mp 10666 11203 4187
mp 9248 11204 4187
subst 11166 10683 1225 11167 11205
subst 11155 11156 4110 11160 11206
mp 10620 4187 11207
= 8 10640
imp 11209 89
all 11210
imp 11211 89
* 506 341
+ 11213 1
* 5 1225
= 11214 11215
imp 11216 89
all 11217
imp 11218 89
* 11161 5
= 11214 11220
imp 11221 89
all 11222
imp 11223 89
= 1 1009
refl 506
law 11226
subst 11225 506 10686 4187 11227
* 449 133
+ 11229 1
* 2772 1444
* 341 17
* 11231 11232
= 11230 11233
imp 11234 89
all 11235
imp 11236 89
= 11230 11229
imp 11238 89
all 11239
imp 11240 89
= 11214 11213
imp 11242 89
all 11243
imp 11244 89
= 11214 5
imp 11246 89
all 11247
imp 11248 89
imp 11249 11249
imp 11245 11250
* 11156 10686
* 1009 443
+ 11253 1
= 11254 17
imp 11255 89
all 11256
imp 11257 89
= 11254 5
imp 11259 89
all 11260
imp 11261 89
imp 114 11262
imp 11258 11263
all 11264
spec 131 10683 4187
spec 11265 10683 11266
spec 11251 11252 11267
= 10683 10683
= 11229 1
imp 11270 11249
spec 116 10683 4187
spec 11271 10683 11272
refl 10683
law 11274
mp 11269 11273 11275
mp 11241 11268 11276
* 10667 9249
+ 11278 1
= 11279 11233
imp 11280 89
all 11281
imp 11282 89
= 11230 11278
imp 11284 89
all 11285
imp 11286 89
* 1451 118
* 10658 11288
= 11214 11289
imp 11290 89
all 11291
imp 11292 89
+ 11289 1
= 11294 5
imp 11295 89
all 11296
imp 11297 89
imp 11298 11249
imp 11293 11299
* 2440 133
* 11301 9258
spec 11265 11302 11266
spec 11300 11252 11303
= 6368 5
imp 11305 89
all 11306
imp 11307 89
* 10658 5
= 11214 11309
imp 11310 89
all 11311
imp 11312 89
imp 11308 11313
imp 10662 11314
* 1009 17
+ 11316 1
= 11317 10853
imp 11318 89
all 11319
imp 11320 89
imp 114 11321
imp 10852 11322
all 11323
= 10865 154
imp 11325 89
all 11326
imp 11327 89
imp 114 11328
imp 6089 11329
all 11330
all 11331
spec 163 443 4187
spec 11332 11301 11333
spec 11324 118 11334
spec 11315 9258 11335
mp 10671 11336 4187
mp 9253 11337 4187
mp 11287 11304 11338
= 11302 11252
= 11278 1
imp 11341 11298
spec 116 11302 4187
spec 11342 11252 11343
* 1235 2440
* 133 11345
* 5 11346
= 1 11233
= 11233 1
* 5 133
* 11345 11350
* 1444 2772
* 17 341
* 11352 11353
= 11354 1
* 133 2440
* 5 11356
* 1235 11357
* 17 10904
* 1444 11359
= 11360 1
* 1235 11356
* 5 11362
* 1444 10904
* 17 11364
= 11365 70
= 11364 1
* 133 1235
* 11368 2440
* 341 1444
* 11370 1
* 1444 1
* 341 11372
= 11371 11373
all 11089
spec 86 133 4187
spec 11375 1235 11376
spec 11374 2440 11377
* 1235 133
* 11379 2440
* 1444 341
* 11381 2772
= 11382 11004
* 1 1444
= 11372 11384
spec 66 1235 4187
spec 11385 133 11386
refl 11380
law 11388
subst 11383 11379 11368 11387 11389
= 1 11382
* 11381 1
* 1444 6381
= 11392 11393
* 9552 1
* 1451 59
= 11395 11396
all 11397
spec 86 1235 4187
spec 11398 133 11399
spec 11394 2440 11400
subst 11391 11380 11362 11401 11389
subst 11367 11380 11369 11390 11402
subst 11367 11369 11346 11378 11403
refl 11363
law 11405
subst 11366 11362 11346 11404 11406
* 1236 11356
* 17 1444
* 11409 1
* 17 11372
= 11410 11411
* 154 1
* 118 59
= 11413 11414
all 11415
spec 86 5 4187
spec 11416 1235 11417
spec 11412 11356 11418
* 9258 11356
* 9249 10904
= 11421 10905
spec 11385 5 11386
refl 11420
law 11424
subst 11422 9258 1236 11423 11425
= 1 11421
* 9249 1
* 1444 70
= 11428 11429
spec 11398 5 11399
spec 11430 11356 11431
subst 11427 11420 11358 11432 11425
subst 11361 11420 11408 11426 11433
subst 11361 11408 11363 11419 11434
subst 11361 11363 11347 11407 11435
* 2440 11350
* 1235 11437
* 2772 11353
* 1444 11439
= 11440 11372
= 11439 1
* 5 11301
* 17 10667
= 11444 70
= 11011 11004
spec 66 2440 4187
spec 11446 133 11447
refl 11443
law 11449
subst 11445 11301 11356 11448 11450
* 3862 133
* 17 2772
* 11453 1
* 17 11011
= 11454 11455
spec 11416 2440 11417
spec 11456 133 11457
* 10074 133
* 10065 341
= 11460 6445
spec 11446 5 11447
refl 11459
law 11463
subst 11461 10074 3862 11462 11464
= 1 11460
* 10065 1
* 2772 70
= 11467 11468
all 11024
spec 86 2440 4187
spec 11470 5 11471
spec 11469 133 11472
subst 11466 11459 11437 11473 11464
subst 11442 11459 11452 11465 11474
subst 11442 11452 11443 11458 11475
subst 11442 11443 11357 11451 11476
refl 11438
law 11478
subst 11441 11437 11357 11477 11479
* 11352 1
* 1444 11011
= 11481 11482
spec 11398 2440 11399
spec 11483 11350 11484
subst 11355 11438 11358 11480 11485
subst 11355 11358 11347 11436 11486
* 11345 10686
* 11352 11232
= 11489 11481
= 6381 6445
spec 66 133 4187
spec 11491 5 11492
refl 11488
law 11494
subst 11490 10686 11350 11493 11495
* 1 11232
= 11233 11497
spec 11446 1235 11447
refl 11252
law 11500
subst 11498 11156 11345 11499 11501
subst 11349 11488 11351 11496 11502
subst 11349 11351 11347 11487 11503
subst 11348 11252 11347 11504 11501
* 11356 1236
* 10904 11409
= 11507 1
* 5 11345
* 133 11509
* 17 11352
* 341 11511
= 11512 1
* 11350 11345
* 11353 1
* 17 6381
= 11515 11516
spec 11416 133 11417
spec 11517 11345 11518
* 10686 11345
* 11232 11352
* 1 11352
= 11521 11522
refl 11520
law 11524
subst 11523 10686 11350 11493 11525
= 1 11521
* 11232 1
* 341 70
= 11528 11529
spec 11375 5 11376
spec 11530 11345 11531
subst 11527 11520 11510 11532 11525
subst 11513 11520 11514 11526 11533
subst 11513 11514 11347 11519 11534
* 2440 1236
* 133 11536
* 2772 11409
* 341 11538
= 11539 6381
= 11538 1
* 5 11156
* 17 11231
= 11543 70
refl 11542
law 11545
subst 11544 11156 11345 11499 11546
* 3862 1235
spec 11456 1235 11457
* 10074 1235
* 10065 1444
= 11551 11384
refl 11550
law 11553
subst 11552 10074 3862 11462 11554
= 1 11551
spec 11469 1235 11472
subst 11556 11550 11536 11557 11554
subst 11541 11550 11548 11555 11558
subst 11541 11548 11542 11549 11559
subst 11541 11542 11509 11547 11560
refl 11537
law 11562
subst 11540 11536 11509 11561 11563
* 10904 1
* 341 11011
= 11565 11566
spec 11375 2440 11376
spec 11567 1236 11568
subst 11508 11537 11510 11564 11569
subst 11508 11510 11347 11535 11570
* 11356 9258
* 10904 9249
= 11573 11565
refl 11572
law 11575
subst 11574 9258 1236 11423 11576
* 1 9249
= 11278 11578
refl 11302
law 11580
subst 11579 11301 11356 11448 11581
subst 11341 11572 11506 11577 11582
subst 11341 11506 11347 11571 11583
subst 11341 11347 11252 11505 11584
mp 11340 11344 11585
mp 11283 11339 11586
mp 11237 11277 11587
subst 11224 10686 506 11228 11588
subst 11219 11156 4110 11160 11589
subst 11212 10683 1225 11167 11590
mp 10625 11208 11591
intro 11592
mp 10647 11151 11593
intro 11594
mp 10650 10753 11595
intro 11596
intro 11597
+ 2772 1444
= 175 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 2870
all 11604
all 11605
s 11229
+ 11607 1
+ 1420 1986
s 11609
* 11610 5
s 11611
= 11608 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 11229
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
imp 11625 89
imp 11606 11626
imp 11627 89
imp 11628 89
imp 442 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
= 4877 11612
imp 11638 89
all 11639
imp 11640 89
+ 11617 1426
= 17 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11641 11647
imp 11648 89
imp 11649 89
imp 11606 11650
imp 11651 89
imp 11652 89
imp 442 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
+ 3226 1451
= 175 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 2870
all 11667
all 11668
+ 2440 1235
s 11670
* 11671 5
s 11672
= 5075 11673
imp 11674 89
all 11675
imp 11676 89
* 1 11673
+ 11678 1422
= 17 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 11677 11684
imp 11685 89
imp 11686 89
imp 11669 11687
imp 11688 89
imp 11689 89
imp 442 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
= 473 11673
imp 11699 89
all 11700
imp 11701 89
+ 11678 118
= 17 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11702 11708
imp 11709 89
imp 11710 89
imp 11669 11711
imp 11712 89
imp 11713 89
imp 442 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
= 1009 1
imp 11722 11723
imp 11698 11724
+ 3385 2186
= 175 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 2870
all 11731
all 11732
s 11599
* 11734 5
s 11735
= 340 11736
imp 11737 89
all 11738
imp 11739 89
* 1 11736
+ 11741 133
= 17 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11740 11747
imp 11748 89
imp 11749 89
imp 11733 11750
imp 11751 89
imp 11752 89
imp 442 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
= 473 11736
imp 11762 89
all 11763
imp 11764 89
+ 11741 118
= 17 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11765 11771
imp 11772 89
imp 11773 89
imp 11733 11774
imp 11775 89
imp 11776 89
imp 442 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 110
imp 11761 11786
all 11787
+ 1444 1475
spec 6679 11789 6680
spec 11788 506 11790
spec 11725 10686 11791
= 5075 6528
imp 11793 89
all 11794
imp 11795 89
+ 6533 1422
= 17 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11796 11802
imp 11803 89
imp 11804 89
imp 6526 11805
imp 11806 89
imp 11807 89
imp 442 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
subst 11816 3385 11789 4187 4187
mp 11661 11792 11817
s 10775
+ 11819 1
= 11820 11673
imp 11821 89
all 11822
imp 11823 89
+ 11678 10775
= 17 11825
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 11824 11830
imp 11831 89
imp 11832 89
imp 11669 11833
imp 11834 89
imp 11835 89
imp 442 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
imp 9537 11844
+ 3385 443
= 175 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 2870
all 11851
all 11852
* 1009 118
s 11854
+ 11855 1
+ 2772 133
s 11857
* 11858 5
s 11859
= 11856 11860
imp 11861 89
all 11862
imp 11863 89
* 1 11860
+ 11865 11854
= 17 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11864 11871
imp 11872 89
imp 11873 89
imp 11853 11874
imp 11875 89
imp 11876 89
imp 442 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 10409 11885
all 11886
= 2754 9609
imp 11888 89
all 11889
imp 11890 89
+ 9614 449
= 17 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 11891 11897
imp 11898 89
imp 11899 89
imp 10011 11900
imp 11901 89
imp 11902 89
imp 442 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 9762 2870
all 11912
all 11913
= 473 7653
imp 11915 89
all 11916
imp 11917 89
+ 7658 118
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11918 11924
imp 11925 89
imp 11926 89
imp 11914 11927
imp 11928 89
imp 11929 89
imp 442 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
+ 3555 443
= 175 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 2870
all 11944
all 11945
+ 3226 133
s 11947
* 11948 5
s 11949
= 1187 11950
imp 11951 89
all 11952
imp 11953 89
* 1 11950
+ 11955 1185
= 17 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11954 11961
imp 11962 89
imp 11963 89
imp 11946 11964
imp 11965 89
imp 11966 89
imp 442 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 10409 11975
all 11976
all 11977
imp 11938 11978
imp 1181 2870
all 11980
all 11981
imp 11982 1205
imp 11983 89
imp 11984 89
imp 442 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 10409 11993
all 11994
all 11995
imp 10409 11996
all 11997
spec 1222 426 4187
spec 11998 1444 11999
spec 11979 133 12000
mp 11911 12001 4187
spec 11887 1475 12002
spec 11845 5 12003
mp 9219 12004 4187
mp 11637 11818 12005
mp 10687 11598 12006
intro 12007
+ 3226 1235
= 175 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 2870
all 12014
all 12015
+ 2440 1382
s 12017
* 12018 5
s 12019
= 11820 12020
imp 12021 89
all 12022
imp 12023 89
* 1 12020
+ 12025 10775
= 17 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12024 12031
imp 12032 89
imp 12033 89
imp 12016 12034
imp 12035 89
imp 12036 89
imp 442 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
= 5075 12020
imp 12046 89
all 12047
imp 12048 89
+ 12025 1422
= 17 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 89
imp 12016 12058
imp 12059 89
imp 12060 89
imp 442 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
+ 3385 1444
= 175 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 2870
all 12075
all 12076
+ 2772 1986
s 12078
* 12079 5
s 12080
= 8224 12081
imp 12082 89
all 12083
imp 12084 89
* 1 12081
+ 12086 1475
= 17 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 12085 12092
imp 12093 89
imp 12094 89
imp 12077 12095
imp 12096 89
imp 12097 89
imp 442 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
= 473 12081
imp 12107 89
all 12108
imp 12109 89
+ 12086 118
= 17 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12110 12116
imp 12117 89
imp 12118 89
imp 12077 12119
imp 12120 89
imp 12121 89
imp 442 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
= 1225 1
imp 12130 12131
imp 12106 12132
+ 3555 1451
= 175 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 2870
all 12139
all 12140
s 12009
* 12142 5
s 12143
= 340 12144
imp 12145 89
all 12146
imp 12147 89
* 1 12144
+ 12149 133
= 17 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
imp 12157 89
imp 12141 12158
imp 12159 89
imp 12160 89
imp 442 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
= 473 12144
imp 12170 89
all 12171
imp 12172 89
+ 12149 118
= 17 12174
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 12173 12179
imp 12180 89
imp 12181 89
imp 12141 12182
imp 12183 89
imp 12184 89
imp 442 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 110
imp 12169 12194
all 12195
+ 1451 1422
spec 6679 12197 6680
spec 12196 1009 12198
spec 12133 6381 12199
= 8224 6528
imp 12201 89
all 12202
imp 12203 89
+ 6533 1475
= 17 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
imp 12212 89
imp 6526 12213
imp 12214 89
imp 12215 89
imp 442 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
subst 12224 3555 12197 4187 4187
mp 12069 12200 12225
= 11856 12081
imp 12227 89
all 12228
imp 12229 89
+ 12086 11854
= 17 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12230 12236
imp 12237 89
imp 12238 89
imp 12077 12239
imp 12240 89
imp 12241 89
imp 442 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 9375 12250
* 1225 118
s 12252
+ 12253 1
= 12254 11950
imp 12255 89
all 12256
imp 12257 89
+ 11955 12252
= 17 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12258 12264
imp 12265 89
imp 12266 89
imp 11946 12267
imp 12268 89
imp 12269 89
imp 442 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 10409 12278
all 12279
= 2745 7653
imp 12281 89
all 12282
imp 12283 89
+ 7658 506
= 17 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12284 12290
imp 12291 89
imp 12292 89
imp 11914 12293
imp 12294 89
imp 12295 89
imp 442 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 9934 2870
all 12305
all 12306
= 473 9956
imp 12308 89
all 12309
imp 12310 89
+ 9961 118
= 17 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12311 12317
imp 12318 89
imp 12319 89
imp 12307 12320
imp 12321 89
imp 12322 89
imp 442 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
+ 3787 443
= 175 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 2870
all 12337
all 12338
+ 3385 133
s 12340
* 12341 5
s 12342
= 1187 12343
imp 12344 89
all 12345
imp 12346 89
* 1 12343
+ 12348 1185
= 17 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12347 12354
imp 12355 89
imp 12356 89
imp 12339 12357
imp 12358 89
imp 12359 89
imp 442 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 10409 12368
all 12369
all 12370
imp 12331 12371
spec 11998 1451 11999
spec 12372 341 12373
mp 12304 12374 4187
spec 12280 1422 12375
spec 12251 1 12376
mp 9243 12377 4187
mp 12045 12226 12378
mp 10685 12008 12379
intro 12380
v n44
* 5 12382
s 12383
+ 12384 1
= 12385 455
imp 12386 89
all 12387
imp 12388 89
+ 460 12383
= 133 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12389 12395
imp 12396 89
imp 320 12397
imp 11730 12398
all 12399
all 12400
s 11253
+ 12402 1
= 12403 11736
imp 12404 89
all 12405
imp 12406 89
+ 11741 11253
= 17 12408
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 12407 12413
imp 12414 89
imp 12415 89
imp 12401 12416
imp 12417 89
imp 12418 89
imp 442 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
= 8224 11736
imp 12428 89
all 12429
imp 12430 89
+ 11741 1475
= 17 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12431 12437
imp 12438 89
imp 12439 89
imp 12401 12440
imp 12441 89
imp 12442 89
imp 442 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
+ 3555 1420
= 175 12452
imp 12453 89
all 12454
imp 12455 89
v n45
* 5 12457
s 12458
+ 12459 1
= 12460 455
imp 12461 89
all 12462
imp 12463 89
+ 460 12458
= 133 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12464 12470
imp 12471 89
imp 320 12472
imp 12456 12473
all 12474
all 12475
s 11662
* 12477 5
s 12478
= 8315 12479
imp 12480 89
all 12481
imp 12482 89
* 1 12479
+ 12484 1424
= 17 12485
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
imp 12483 12490
imp 12491 89
imp 12492 89
imp 12476 12493
imp 12494 89
imp 12495 89
imp 442 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
= 473 12479
imp 12505 89
all 12506
imp 12507 89
+ 12484 118
= 17 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12508 12514
imp 12515 89
imp 12516 89
imp 12476 12517
imp 12518 89
imp 12519 89
imp 442 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
= 1426 1
imp 12528 12529
imp 12504 12530
+ 3787 2440
= 175 12532
imp 12533 89
all 12534
imp 12535 89
v n46
* 5 12537
s 12538
+ 12539 1
= 12540 455
imp 12541 89
all 12542
imp 12543 89
+ 460 12538
= 133 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12544 12550
imp 12551 89
imp 320 12552
imp 12536 12553
all 12554
all 12555
s 11726
* 12557 5
s 12558
= 340 12559
imp 12560 89
all 12561
imp 12562 89
* 1 12559
+ 12564 133
= 17 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 12563 12570
imp 12571 89
imp 12572 89
imp 12556 12573
imp 12574 89
imp 12575 89
imp 442 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
= 473 12559
imp 12585 89
all 12586
imp 12587 89
+ 12564 118
= 17 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12588 12594
imp 12595 89
imp 12596 89
imp 12556 12597
imp 12598 89
imp 12599 89
imp 442 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 110
imp 12584 12609
all 12610
v n47
* 5 12612
s 12613
+ 12614 1
= 12615 455
imp 12616 89
all 12617
imp 12618 89
+ 460 12613
= 133 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12619 12625
imp 12626 89
imp 320 12627
imp 505 12628
all 12629
all 12630
imp 12631 678
imp 12632 89
imp 12633 89
imp 442 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12631 541
imp 12643 89
imp 12644 89
imp 442 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 110
imp 12642 12654
all 12655
all 12656
+ 2186 1382
spec 694 10339 4187
spec 12657 12658 12659
spec 12611 1225 12660
spec 12531 10683 12661
imp 893 12473
all 12663
all 12664
= 8315 6528
imp 12666 89
all 12667
imp 12668 89
+ 6533 1424
= 17 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12669 12675
imp 12676 89
imp 12677 89
imp 12665 12678
imp 12679 89
imp 12680 89
imp 442 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
subst 12689 3787 12658 4187 4187
mp 12451 12662 12690
imp 9135 12398
all 12692
all 12693
imp 12694 9154
imp 12695 89
imp 12696 89
imp 442 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 9293 12473
all 12706
all 12707
imp 12708 9873
imp 12709 89
imp 12710 89
imp 442 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
= 12254 12479
imp 12720 89
all 12721
imp 12722 89
+ 12484 12252
= 17 12724
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
imp 12723 12729
imp 12730 89
imp 12731 89
imp 12476 12732
imp 12733 89
imp 12734 89
imp 442 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12719 12743
imp 631 12553
all 12745
all 12746
imp 12747 649
imp 12748 89
imp 12749 89
imp 442 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12336 12553
all 12759
all 12760
* 1426 118
s 12762
+ 12763 1
= 12764 12343
imp 12765 89
all 12766
imp 12767 89
+ 12348 12762
= 17 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12768 12774
imp 12775 89
imp 12776 89
imp 12761 12777
imp 12778 89
imp 12779 89
imp 442 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12758 12788
all 12789
imp 9934 12398
all 12791
all 12792
= 4434 9956
imp 12794 89
all 12795
imp 12796 89
+ 9961 1009
= 17 12798
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 12797 12803
imp 12804 89
imp 12805 89
imp 12793 12806
imp 12807 89
imp 12808 89
imp 442 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
= 175 3555
imp 12818 89
all 12819
imp 12820 89
imp 12821 12473
all 12822
all 12823
* 4924 5
s 12825
= 473 12826
imp 12827 89
all 12828
imp 12829 89
* 1 12826
+ 12831 118
= 17 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12830 12837
imp 12838 89
imp 12839 89
imp 12824 12840
imp 12841 89
imp 12842 89
imp 442 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 631 12628
all 12852
all 12853
imp 12854 649
imp 12855 89
imp 12856 89
imp 442 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
+ 3993 443
= 175 12866
imp 12867 89
all 12868
imp 12869 89
imp 12870 12628
all 12871
all 12872
+ 3555 133
s 12874
* 12875 5
s 12876
= 1187 12877
imp 12878 89
all 12879
imp 12880 89
* 1 12877
+ 12882 1185
= 17 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 12881 12888
imp 12889 89
imp 12890 89
imp 12873 12891
imp 12892 89
imp 12893 89
imp 442 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12865 12902
all 12903
all 12904
imp 12851 12905
v n48
* 5 12907
s 12908
+ 12909 1
= 12910 455
imp 12911 89
all 12912
imp 12913 89
+ 460 12908
= 133 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12914 12920
imp 12921 89
imp 320 12922
imp 631 12923
all 12924
all 12925
imp 12926 649
imp 12927 89
imp 12928 89
imp 442 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 1181 12923
all 12938
all 12939
imp 12940 1205
imp 12941 89
imp 12942 89
imp 442 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12937 12951
all 12952
all 12953
imp 12758 12954
all 12955
spec 1222 10339 4187
spec 12956 2186 12957
spec 12906 443 12958
mp 12817 12959 4187
spec 12790 1382 12960
spec 12744 118 12961
mp 12705 12962 4187
mp 12427 12691 12963
mp 10684 12381 12964
intro 12965
imp 12138 12398
all 12967
all 12968
s 1493
+ 12970 1
= 12971 12144
imp 12972 89
all 12973
imp 12974 89
+ 12149 1493
= 17 12976
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
imp 12975 12981
imp 12982 89
imp 12983 89
imp 12969 12984
imp 12985 89
imp 12986 89
imp 442 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
= 8315 12144
imp 12996 89
all 12997
imp 12998 89
+ 12149 1424
= 17 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12999 13005
imp 13006 89
imp 13007 89
imp 12969 13008
imp 13009 89
imp 13010 89
imp 442 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
+ 3787 2186
= 175 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 12473
all 13025
all 13026
s 12070
* 13028 5
s 13029
= 8360 13030
imp 13031 89
all 13032
imp 13033 89
* 1 13030
+ 13035 1382
= 17 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 13034 13041
imp 13042 89
imp 13043 89
imp 13027 13044
imp 13045 89
imp 13046 89
imp 442 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
= 473 13030
imp 13056 89
all 13057
imp 13058 89
+ 13035 118
= 17 13060
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 13059 13065
imp 13066 89
imp 13067 89
imp 13027 13068
imp 13069 89
imp 13070 89
imp 442 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
= 1422 1
imp 13079 13080
imp 13055 13081
+ 3993 1420
= 175 13083
imp 13084 89
all 13085
imp 13086 89
imp 13087 12553
all 13088
all 13089
s 12134
* 13091 5
s 13092
= 340 13093
imp 13094 89
all 13095
imp 13096 89
* 1 13093
+ 13098 133
= 17 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13097 13104
imp 13105 89
imp 13106 89
imp 13090 13107
imp 13108 89
imp 13109 89
imp 442 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
= 473 13093
imp 13119 89
all 13120
imp 13121 89
+ 13098 118
= 17 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13122 13128
imp 13129 89
imp 13130 89
imp 13090 13131
imp 13132 89
imp 13133 89
imp 442 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 110
imp 13118 13143
all 13144
+ 1420 1424
spec 12657 13146 12659
spec 13145 1426 13147
spec 13082 10681 13148
= 8360 6528
imp 13150 89
all 13151
imp 13152 89
+ 6533 1382
= 17 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 13153 13159
imp 13160 89
imp 13161 89
imp 12665 13162
imp 13163 89
imp 13164 89
imp 442 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
subst 13173 3993 13146 4187 4187
mp 13019 13149 13174
imp 6908 12398
all 13176
all 13177
imp 13178 9181
imp 13179 89
imp 13180 89
imp 442 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 9135 12473
all 13190
all 13191
imp 13192 9701
imp 13193 89
imp 13194 89
imp 442 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
= 12764 13030
imp 13204 89
all 13205
imp 13206 89
+ 13035 12762
= 17 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13207 13213
imp 13214 89
imp 13215 89
imp 13027 13216
imp 13217 89
imp 13218 89
imp 442 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13203 13227
imp 12870 12553
all 13229
all 13230
* 1422 118
s 13232
+ 13233 1
= 13234 12877
imp 13235 89
all 13236
imp 13237 89
+ 12882 13232
= 17 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13238 13244
imp 13245 89
imp 13246 89
imp 13231 13247
imp 13248 89
imp 13249 89
imp 442 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 12758 13258
all 13259
imp 12821 12398
all 13261
all 13262
= 4608 12826
imp 13264 89
all 13265
imp 13266 89
+ 12831 1225
= 17 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 13267 13273
imp 13274 89
imp 13275 89
imp 13263 13276
imp 13277 89
imp 13278 89
imp 442 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
= 175 3787
imp 13288 89
all 13289
imp 13290 89
imp 13291 12473
all 13292
all 13293
* 5122 5
s 13295
= 473 13296
imp 13297 89
all 13298
imp 13299 89
* 1 13296
+ 13301 118
= 17 13302
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 13300 13307
imp 13308 89
imp 13309 89
imp 13294 13310
imp 13311 89
imp 13312 89
imp 442 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
+ 4110 443
= 175 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 12628
all 13327
all 13328
+ 3787 133
s 13330
* 13331 5
s 13332
= 1187 13333
imp 13334 89
all 13335
imp 13336 89
* 1 13333
+ 13338 1185
= 17 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13337 13344
imp 13345 89
imp 13346 89
imp 13329 13347
imp 13348 89
imp 13349 89
imp 442 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 12865 13358
all 13359
all 13360
imp 13321 13361
spec 12956 1420 12957
spec 13362 449 13363
mp 13287 13364 4187
spec 13260 1424 13365
spec 13228 17 13366
mp 13189 13367 4187
mp 12995 13175 13368
mp 10682 12966 13369
intro 13370
mp 9262 4187 4187
intro 13372
intro 13373
mp 9264 4187 13374
intro 13375
dne 13376
mp 9262 13371 13377
intro 13378
mp 9257 4187 4187
intro 13380
intro 13381
mp 9264 4187 13382
intro 13383
dne 13384
mp 9257 13379 13385
intro 13386
mp 9265 4187 4187
intro 13388
intro 13389
mp 9267 4187 13390
intro 13391
dne 13392
mp 9265 13387 13393
intro 13394
mp 9253 4187 4187
intro 13396
intro 13397
mp 9267 4187 13398
intro 13399
dne 13400
mp 9253 13395 13401
intro 13402
mp 9268 4187 4187
intro 13404
intro 13405
mp 9270 4187 13406
intro 13407
dne 13408
mp 9268 13403 13409
intro 13410
mp 9248 4187 4187
intro 13412
intro 13413
mp 9270 4187 13414
intro 13415
dne 13416
mp 9248 13411 13417
intro 13418
= 2754 9298
imp 13420 89
all 13421
imp 13422 89
+ 9303 449
= 17 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 13423 13429
imp 13430 89
imp 13431 89
imp 12708 13432
imp 13433 89
imp 13434 89
imp 442 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13192 9154
imp 13444 89
imp 13445 89
imp 442 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 9353 9181
imp 13455 89
imp 13456 89
imp 442 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
= 9376 341
imp 13466 89
all 13467
imp 13468 89
= 6368 11288
imp 13470 89
all 13471
imp 13472 89
= 134 9390
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 9248 13478
imp 13479 89
imp 13480 89
imp 13473 13481
imp 13482 89
imp 13483 89
imp 13469 13484
imp 13485 89
imp 9375 13486
imp 13465 13487
imp 13454 13488
imp 13443 13489
imp 9425 12553
all 13491
all 13492
= 2745 9447
imp 13494 89
all 13495
imp 13496 89
+ 9452 506
= 17 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 13497 13503
imp 13504 89
imp 13505 89
imp 13493 13506
imp 13507 89
imp 13508 89
imp 442 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 9293 12553
all 13518
all 13519
imp 13520 13432
imp 13521 89
imp 13522 89
imp 442 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
= 9538 443
imp 13532 89
all 13533
imp 13534 89
= 6314 9543
imp 13536 89
all 13537
imp 13538 89
= 6368 9552
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13469 13544
imp 13545 89
imp 13546 89
imp 13539 13547
imp 13548 89
imp 13549 89
imp 13535 13550
imp 13551 89
imp 9537 13552
imp 9526 13553
imp 13531 13554
imp 13517 13555
all 13556
imp 9587 12628
all 13558
all 13559
= 4434 9609
imp 13561 89
all 13562
imp 13563 89
+ 9614 1009
= 17 13565
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 13564 13570
imp 13571 89
imp 13572 89
imp 13560 13573
imp 13574 89
imp 13575 89
imp 442 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 9425 12628
all 13585
all 13586
imp 13587 9650
imp 13588 89
imp 13589 89
imp 442 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
= 9713 449
imp 13599 89
all 13600
imp 13601 89
= 1496 9718
imp 13603 89
all 13604
imp 13605 89
imp 13606 9735
imp 13607 89
imp 13608 89
imp 13602 13609
imp 13610 89
imp 9712 13611
imp 9688 13612
imp 13598 13613
imp 13584 13614
all 13615
all 13616
imp 9762 12923
all 13618
all 13619
imp 13620 9795
imp 13621 89
imp 13622 89
imp 442 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 9587 12923
all 13632
all 13633
imp 13634 9822
imp 13635 89
imp 13636 89
imp 442 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 9914
imp 13631 13646
all 13647
all 13648
all 13649
spec 13650 118 4187
spec 13617 17 13651
spec 13557 5 13652
spec 13490 1 13653
mp 12705 13654 4187
mp 13189 13655 4187
mp 9219 13656 4187
mp 9243 13657 4187
mp 9271 13419 13658
intro 13659
mp 10671 4187 4187
intro 13661
intro 13662
mp 10673 4187 13663
intro 13664
dne 13665
mp 10671 13660 13666
intro 13667
mp 10666 4187 4187
intro 13669
intro 13670
mp 10673 4187 13671
intro 13672
dne 13673
mp 10666 13668 13674
intro 13675
mp 10674 4187 4187
intro 13677
intro 13678
mp 10676 4187 13679
intro 13680
dne 13681
mp 10674 13676 13682
intro 13683
mp 10662 4187 4187
intro 13685
intro 13686
mp 10676 4187 13687
intro 13688
dne 13689
mp 10662 13684 13690
intro 13691
mp 10677 4187 4187
intro 13693
intro 13694
mp 10679 4187 13695
intro 13696
dne 13697
mp 10677 13692 13698
intro 13699
mp 10657 4187 4187
intro 13701
intro 13702
mp 10679 4187 13703
intro 13704
dne 13705
mp 10657 13700 13706
intro 13707
= 4877 13296
imp 13709 89
all 13710
imp 13711 89
+ 13301 1426
= 17 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 13720 89
imp 13294 13721
imp 13722 89
imp 13723 89
imp 442 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 12824 13276
imp 13733 89
imp 13734 89
imp 442 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 12307 12806
imp 13744 89
imp 13745 89
imp 442 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
= 10439 11013
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 10657 13759
imp 13760 89
imp 13761 89
imp 10852 13762
imp 13763 89
imp 13764 89
imp 10707 13765
imp 13766 89
imp 11938 13767
imp 13754 13768
imp 13743 13769
imp 13732 13770
= 175 3993
imp 13772 89
all 13773
imp 13774 89
imp 13775 12553
all 13776
all 13777
* 5323 5
s 13779
= 5075 13780
imp 13781 89
all 13782
imp 13783 89
* 1 13780
+ 13785 1422
= 17 13786
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 13784 13791
imp 13792 89
imp 13793 89
imp 13778 13794
imp 13795 89
imp 13796 89
imp 442 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13291 12553
all 13806
all 13807
imp 13808 13721
imp 13809 89
imp 13810 89
imp 442 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 12821 2870
all 13820
all 13821
= 340 12826
imp 13823 89
all 13824
imp 13825 89
+ 12831 133
= 17 13827
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 13826 13832
imp 13833 89
imp 13834 89
imp 13822 13835
imp 13836 89
imp 13837 89
imp 442 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
= 2935 10722
imp 13847 89
all 13848
imp 13849 89
= 2945 11025
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 10707 13855
imp 13856 89
imp 13857 89
imp 13850 13858
imp 13859 89
imp 13860 89
imp 10721 13861
imp 13862 89
imp 12331 13863
imp 13846 13864
imp 13819 13865
imp 13805 13866
all 13867
= 175 4110
imp 13869 89
all 13870
imp 13871 89
imp 13872 12628
all 13873
all 13874
* 5500 5
s 13876
= 8224 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 1475
= 17 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
imp 13890 89
imp 13875 13891
imp 13892 89
imp 13893 89
imp 442 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13775 12628
all 13903
all 13904
= 2238 13780
imp 13906 89
all 13907
imp 13908 89
+ 13785 341
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13909 13915
imp 13916 89
imp 13917 89
imp 13905 13918
imp 13919 89
imp 13920 89
imp 442 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13291 2870
all 13930
all 13931
= 340 13296
imp 13933 89
all 13934
imp 13935 89
+ 13301 133
= 17 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13936 13942
imp 13943 89
imp 13944 89
imp 13932 13945
imp 13946 89
imp 13947 89
imp 442 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 13822 12840
imp 13957 89
imp 13958 89
imp 442 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
= 10434 1426
imp 13968 89
all 13969
imp 13970 89
= 6076 10735
imp 13972 89
all 13973
imp 13974 89
* 3555 5
= 119 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 11191 13981
imp 13982 89
imp 13983 89
imp 13975 13984
imp 13985 89
imp 13986 89
imp 13971 13987
imp 13988 89
imp 13967 13989
imp 13956 13990
imp 13929 13991
imp 13902 13992
all 13993
all 13994
= 175 5610
imp 13996 89
all 13997
imp 13998 89
imp 13999 12923
all 14000
all 14001
* 5666 5
s 14003
= 2792 14004
imp 14005 89
all 14006
imp 14007 89
* 1 14004
+ 14009 443
= 17 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 14008 14015
imp 14016 89
imp 14017 89
imp 14002 14018
imp 14019 89
imp 14020 89
imp 442 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 13872 12923
all 14030
all 14031
= 2238 13877
imp 14033 89
all 14034
imp 14035 89
+ 13882 341
= 17 14037
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 14036 14042
imp 14043 89
imp 14044 89
imp 14032 14045
imp 14046 89
imp 14047 89
imp 442 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 13775 2870
all 14057
all 14058
= 340 13780
imp 14060 89
all 14061
imp 14062 89
+ 13785 133
= 17 14064
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 14063 14069
imp 14070 89
imp 14071 89
imp 14059 14072
imp 14073 89
imp 14074 89
imp 442 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 13932 13310
imp 14084 89
imp 14085 89
imp 442 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
= 10523 133
imp 14095 89
all 14096
imp 14097 89
* 3993 17
= 134 14099
imp 14100 89
all 14101
imp 14102 89
* 3787 5
= 119 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 10734 14109
imp 14110 89
imp 14111 89
imp 14103 14112
imp 14113 89
imp 14114 89
imp 14098 14115
imp 14116 89
imp 14094 14117
imp 14083 14118
imp 14056 14119
imp 14029 14120
all 14121
all 14122
all 14123
spec 14124 449 4187
spec 13995 443 14125
spec 13868 341 14126
spec 13771 133 14127
mp 13287 14128 4187
mp 12817 14129 4187
mp 12304 14130 4187
mp 11911 14131 4187
mp 10680 13708 14132
mp 10653 4187 14133
intro 14134
gen 14135
mp 10614 10615 14136
intro 14137
dne 14138
mp 10634 4187 14139
intro 14140
gen 14141
mp 10614 10615 14142
intro 14143
dne 14144
mp 10612 4187 14145
intro 14146
gen 14147
mp 10557 10593 14148
intro 14149
dne 14150
mp 10541 4187 14151
intro 14152
gen 14153
mp 10486 10522 14154
intro 14155
dne 14156
mp 10453 4187 14157
intro 14158
gen 14159
mp 10395 10414 14160
intro 14161
dne 14162
mp 10433 4187 14163
intro 14164
gen 14165
mp 10395 10414 14166
intro 14167
dne 14168
mp 10393 4187 14169
intro 14170
gen 14171
mp 10338 10374 14172
intro 14173
dne 14174
mp 10322 4187 14175
intro 14176
gen 14177
mp 10267 10303 14178
intro 14179
dne 14180
intro 14181
intro 14182
intro 14183
intro 14184
gen 14185
gen 14186
gen 14187
gen 14188
mp 10095 10234 14189
intro 14190
mp 10098 10218 14191
intro 14192
intro 14193
mp 10187 4187 4187
intro 14195
intro 14196
mp 10189 4187 14197
intro 14198
dne 14199
mp 10187 14194 14200
intro 14201
mp 10186 4187 4187
intro 14203
intro 14204
mp 10189 4187 14205
intro 14206
dne 14207
mp 10186 14202 14208
intro 14209
mp 10190 4187 4187
intro 14211
intro 14212
mp 10192 4187 14213
intro 14214
dne 14215
mp 10190 14210 14216
intro 14217
mp 10185 4187 4187
intro 14219
intro 14220
mp 10192 4187 14221
intro 14222
dne 14223
mp 10185 14218 14224
intro 14225
mp 10193 4187 4187
intro 14227
intro 14228
mp 10195 4187 14229
intro 14230
dne 14231
mp 10193 14226 14232
intro 14233
mp 10184 4187 4187
intro 14235
intro 14236
mp 10195 4187 14237
intro 14238
dne 14239
mp 10184 14234 14240
intro 14241
mp 10196 4187 4187
intro 14243
intro 14244
mp 10198 4187 14245
intro 14246
dne 14247
mp 10196 14242 14248
intro 14249
mp 10183 4187 4187
intro 14251
intro 14252
mp 10198 4187 14253
intro 14254
dne 14255
mp 10183 14250 14256
intro 14257
mp 10199 4187 4187
intro 14259
intro 14260
mp 10201 4187 14261
intro 14262
dne 14263
mp 10199 14258 14264
intro 14265
mp 10182 4187 4187
intro 14267
intro 14268
mp 10201 4187 14269
intro 14270
dne 14271
mp 10182 14266 14272
intro 14273
= 7695 1509
imp 14275 89
imp 10182 14276
imp 14277 89
= 7692 1506
imp 14279 89
imp 10183 14280
imp 14281 89
= 7689 1503
imp 14283 89
imp 10184 14284
imp 14285 89
= 7686 1500
imp 14287 89
imp 10185 14288
imp 14289 89
mp 10187 14203 4187
intro 14291
intro 14292
mp 10187 14293 14200
intro 14294
mp 10186 14295 14208
intro 14296
+ 1382 1424
* 14298 14298
+ 14299 1382
+ 506 5
+ 14301 1
* 14302 14302
+ 14303 14301
= 14300 14304
= 1382 14301
= 1424 1
imp 14307 89
imp 14306 14308
imp 14309 89
imp 14305 14310
+ 1986 1382
* 14312 14312
+ 14313 1986
= 14314 248
= 1986 5
= 1382 1
imp 14317 89
imp 14316 14318
imp 14319 89
imp 14315 14320
all 14321
+ 1235 17
* 14323 14323
+ 14324 1235
= 14325 248
= 1235 5
imp 14327 258
imp 14328 89
imp 14326 14329
all 14330
all 14331
spec 264 1424 4187
spec 14332 1475 14333
spec 14322 1496 14334
spec 14311 1497 14335
mp 14287 14336 4187
mp 10190 14297 14337
mp 10190 14219 14338
intro 14339
intro 14340
mp 14287 4187 4187
intro 14342
intro 14343
mp 14289 4187 14344
intro 14345
dne 14346
mp 14287 14341 14347
intro 14348
mp 14289 4187 14221
intro 14350
dne 14351
mp 10185 14349 14352
intro 14353
+ 1986 14300
* 14355 14355
+ 14356 1986
+ 1009 133
+ 14358 1
* 14359 14359
+ 14360 14358
= 14357 14361
= 1986 14358
= 14300 1
imp 14364 89
imp 14363 14365
imp 14366 89
imp 14362 14367
+ 1235 14314
* 14369 14369
+ 14370 1235
= 14371 248
= 14314 1
imp 14373 89
imp 14327 14374
imp 14375 89
imp 14372 14376
all 14377
+ 1444 17
* 14379 14379
+ 14380 1444
= 14381 248
= 1444 5
imp 14383 258
imp 14384 89
imp 14382 14385
all 14386
all 14387
spec 264 1382 4187
spec 14388 7686 14389
spec 14378 1495 14390
spec 14368 1500 14391
mp 14283 14392 4187
mp 14290 14354 14393
mp 10193 14235 14394
intro 14395
intro 14396
mp 14283 4187 4187
intro 14398
intro 14399
mp 14285 4187 14400
intro 14401
dne 14402
mp 14283 14397 14403
intro 14404
mp 14285 4187 14237
intro 14406
dne 14407
mp 10184 14405 14408
intro 14409
+ 1235 14357
* 14411 14411
+ 14412 1235
+ 1225 118
+ 14414 1
* 14415 14415
+ 14416 14414
= 14413 14417
= 1235 14414
= 14357 1
imp 14420 89
imp 14419 14421
imp 14422 89
imp 14418 14423
+ 1444 14371
* 14425 14425
+ 14426 1444
= 14427 248
= 14371 1
imp 14429 89
imp 14383 14430
imp 14431 89
imp 14428 14432
all 14433
+ 1451 17
* 14435 14435
+ 14436 1451
= 14437 248
= 1451 5
imp 14439 258
imp 14440 89
imp 14438 14441
all 14442
all 14443
spec 264 1986 4187
spec 14444 7689 14445
spec 14434 1494 14446
spec 14424 1503 14447
mp 14279 14448 4187
mp 14286 14410 14449
mp 10196 14251 14450
intro 14451
intro 14452
mp 14279 4187 4187
intro 14454
intro 14455
mp 14281 4187 14456
intro 14457
dne 14458
mp 14279 14453 14459
intro 14460
mp 14281 4187 14253
intro 14462
dne 14463
mp 10183 14461 14464
intro 14465
+ 1444 14413
* 14467 14467
+ 14468 1444
* 1426 443
+ 14470 1
* 14471 14471
+ 14472 14470
= 14469 14473
= 1444 14470
= 14413 1
imp 14476 89
imp 14475 14477
imp 14478 89
imp 14474 14479
+ 1451 14427
* 14481 14481
+ 14482 1451
= 14483 248
= 14427 1
imp 14485 89
imp 14439 14486
imp 14487 89
imp 14484 14488
all 14489
+ 2186 17
* 14491 14491
+ 14492 2186
= 14493 248
= 2186 5
imp 14495 258
imp 14496 89
imp 14494 14497
all 14498
all 14499
spec 264 1235 4187
spec 14500 7692 14501
spec 14490 1493 14502
spec 14480 1506 14503
mp 14275 14504 4187
mp 14282 14466 14505
mp 10199 14267 14506
intro 14507
intro 14508
mp 14275 4187 4187
intro 14510
intro 14511
mp 14277 4187 14512
intro 14513
dne 14514
mp 14275 14509 14515
intro 14516
mp 14277 4187 14269
intro 14518
dne 14519
mp 10182 14517 14520
intro 14521
+ 1451 14469
* 14523 14523
+ 14524 1451
* 1422 341
+ 14526 1
* 14527 14527
+ 14528 14526
= 14525 14529
= 1451 14526
= 14469 1
imp 14532 89
imp 14531 14533
imp 14534 89
imp 14530 14535
+ 2186 14483
* 14537 14537
+ 14538 2186
= 14539 248
= 14483 1
imp 14541 89
imp 14495 14542
imp 14543 89
imp 14540 14544
all 14545
+ 1420 17
* 14547 14547
+ 14548 1420
= 14549 248
= 1420 5
imp 14551 258
imp 14552 89
imp 14550 14553
all 14554
all 14555
spec 264 1444 4187
spec 14556 7695 14557
spec 14546 1492 14558
spec 14536 1509 14559
mp 7699 14560 4187
mp 14278 14522 14561
mp 10202 14274 14562
intro 14563
mp 10175 4187 4187
intro 14565
intro 14566
mp 10177 4187 14567
intro 14568
dne 14569
mp 10175 14564 14570
intro 14571
mp 2767 4187 4187
intro 14573
intro 14574
mp 10177 4187 14575
intro 14576
dne 14577
mp 2767 14572 14578
intro 14579
mp 10178 4187 4187
intro 14581
intro 14582
mp 10180 4187 14583
intro 14584
dne 14585
mp 10178 14580 14586
intro 14587
mp 2763 4187 4187
intro 14589
intro 14590
mp 10180 4187 14591
intro 14592
dne 14593
mp 2763 14588 14594
intro 14595
= 8224 5500
imp 14597 89
all 14598
imp 14599 89
+ 1421 1
= 14601 5323
imp 14602 89
all 14603
imp 14604 89
+ 4484 1
= 14606 5500
imp 14607 89
all 14608
imp 14609 89
= 8315 5666
imp 14611 89
all 14612
imp 14613 89
* 4924 3787
s 14615
= 1902 14616
imp 14617 89
all 14618
imp 14619 89
* 1 14616
+ 14621 234
= 3993 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14620 14627
imp 14628 89
= 7826 6852
imp 14630 89
all 14631
imp 14632 89
+ 6857 7824
= 17 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14633 14639
imp 14640 89
imp 14641 89
imp 14629 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 4334 10251
all 14651
all 14652
imp 14653 5989
imp 14654 89
imp 14655 89
imp 442 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 2771 10251
all 14665
all 14666
imp 14667 6013
imp 14668 89
imp 14669 89
imp 442 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 7871
imp 14664 14679
all 14680
all 14681
all 14682
all 14683
imp 14684 89
imp 2763 14685
imp 14686 89
imp 14687 89
imp 2753 14688
imp 14689 89
imp 14650 14690
imp 14614 14691
imp 9131 14692
imp 14610 14693
+ 4658 1
= 14695 5666
imp 14696 89
all 14697
imp 14698 89
= 8360 5814
imp 14700 89
all 14701
imp 14702 89
* 5122 3993
s 14704
= 1902 14705
imp 14706 89
all 14707
imp 14708 89
* 1 14705
+ 14710 234
= 4110 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 14709 14716
imp 14717 89
= 7924 2451
imp 14719 89
all 14720
imp 14721 89
+ 2456 7922
= 17 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14730 89
imp 14718 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 4784 10284
all 14740
all 14741
imp 14742 6137
imp 14743 89
imp 14744 89
imp 442 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 4334 10284
all 14754
all 14755
imp 14756 6164
imp 14757 89
imp 14758 89
imp 442 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 7975
imp 14753 14768
all 14769
all 14770
all 14771
all 14772
imp 14773 89
imp 2753 14774
imp 14775 89
imp 14776 89
imp 6121 14777
imp 14778 89
imp 14739 14779
imp 14703 14780
imp 9289 14781
imp 14699 14782
all 14783
+ 4924 1
= 14785 5814
imp 14786 89
all 14787
imp 14788 89
+ 1987 1
s 5610
= 14790 14791
imp 14792 89
all 14793
imp 14794 89
* 5323 4110
s 14796
= 1902 14797
imp 14798 89
all 14799
imp 14800 89
* 1 14797
+ 14802 234
= 5610 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14801 14808
imp 14809 89
= 8026 9140
imp 14811 89
all 14812
imp 14813 89
+ 9145 8024
= 17 14815
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 14814 14820
imp 14821 89
imp 14822 89
imp 14810 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
imp 7143 10355
all 14832
all 14833
imp 14834 8063
imp 14835 89
imp 14836 89
imp 442 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 2823 10355
all 14846
all 14847
imp 14848 2839
imp 14849 89
imp 14850 89
imp 442 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 8104
imp 14845 14860
all 14861
all 14862
all 14863
all 14864
imp 14865 89
imp 6121 14866
imp 14867 89
imp 14868 89
imp 7072 14869
imp 14870 89
imp 14831 14871
imp 14795 14872
imp 9421 14873
imp 14789 14874
all 14875
all 14876
+ 5122 1
= 14878 14791
imp 14879 89
all 14880
imp 14881 89
+ 1804 1
s 5762
= 14883 14884
imp 14885 89
all 14886
imp 14887 89
* 5500 5610
s 14889
= 1902 14890
imp 14891 89
all 14892
imp 14893 89
* 1 14890
+ 14895 234
= 5762 14896
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
imp 14894 14901
imp 14902 89
= 8153 9298
imp 14904 89
all 14905
imp 14906 89
+ 9303 8151
= 17 14908
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
imp 14907 14913
imp 14914 89
imp 14915 89
imp 14903 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
v n40
* 5 14925
s 14926
+ 14927 1
= 14928 455
imp 14929 89
all 14930
imp 14931 89
+ 460 14926
= 133 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14932 14938
imp 14939 89
imp 320 14940
imp 2771 14941
all 14942
all 14943
imp 14944 2808
imp 14945 89
imp 14946 89
imp 442 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 2823 14941
all 14956
all 14957
imp 14958 2839
imp 14959 89
imp 14960 89
imp 442 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 8204
imp 14955 14970
all 14971
all 14972
all 14973
all 14974
imp 14975 89
imp 7072 14976
imp 14977 89
imp 14978 89
imp 7084 14979
imp 14980 89
imp 14924 14981
imp 14888 14982
imp 9583 14983
imp 14882 14984
all 14985
all 14986
all 14987
+ 5323 1
= 14989 14884
imp 14990 89
all 14991
imp 14992 89
+ 2288 1
s 5896
= 14994 14995
imp 14996 89
all 14997
imp 14998 89
* 5666 5762
s 15000
= 1902 15001
imp 15002 89
all 15003
imp 15004 89
* 1 15001
+ 15006 234
= 5896 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 15005 15012
imp 15013 89
= 8253 9447
imp 15015 89
all 15016
imp 15017 89
+ 9452 8251
= 17 15019
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 15018 15024
imp 15025 89
imp 15026 89
imp 15014 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 2771 10470
all 15036
all 15037
imp 15038 2808
imp 15039 89
imp 15040 89
imp 442 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 2823 10470
all 15050
all 15051
imp 15052 2839
imp 15053 89
imp 15054 89
imp 442 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 8294
imp 15049 15064
all 15065
all 15066
all 15067
all 15068
imp 15069 89
imp 2767 15070
imp 15071 89
imp 15072 89
imp 7139 15073
imp 15074 89
imp 15035 15075
imp 14999 15076
imp 9758 15077
imp 14993 15078
all 15079
all 15080
all 15081
all 15082
+ 5500 1
= 15084 14995
imp 15085 89
all 15086
imp 15087 89
+ 3688 1
s 9426
= 15089 15090
imp 15091 89
all 15092
imp 15093 89
* 5814 5896
s 15095
= 1902 15096
imp 15097 89
all 15098
imp 15099 89
* 1 15096
+ 15101 234
= 9426 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15100 15107
imp 15108 89
= 1931 9609
imp 15110 89
all 15111
imp 15112 89
+ 9614 1929
= 17 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15113 15119
imp 15120 89
imp 15121 89
imp 15109 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 2771 10503
all 15131
all 15132
imp 15133 2808
imp 15134 89
imp 15135 89
imp 442 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 2823 10503
all 15145
all 15146
imp 15147 2839
imp 15148 89
imp 15149 89
imp 442 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 2965
imp 15144 15159
all 15160
all 15161
all 15162
all 15163
imp 15164 89
imp 2767 15165
imp 15166 89
imp 15167 89
imp 2763 15168
imp 15169 89
imp 15130 15170
imp 15094 15171
imp 9930 15172
imp 15088 15173
all 15174
all 15175
all 15176
all 15177
all 15178
+ 5666 1
= 15180 15090
imp 15181 89
all 15182
imp 15183 89
s 9588
= 2754 15185
imp 15186 89
all 15187
imp 15188 89
* 14791 9426
s 15190
= 1902 15191
imp 15192 89
all 15193
imp 15194 89
* 1 15191
+ 15196 234
= 9588 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15195 15202
imp 15203 89
imp 15204 1947
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 2771 10574
all 15213
all 15214
imp 15215 2808
imp 15216 89
imp 15217 89
imp 442 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 2823 10574
all 15227
all 15228
imp 15229 2839
imp 15230 89
imp 15231 89
imp 442 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 2965
imp 15226 15241
all 15242
all 15243
all 15244
all 15245
imp 15246 89
imp 2767 15247
imp 15248 89
imp 15249 89
imp 2763 15250
imp 15251 89
imp 15212 15252
imp 15189 15253
imp 2753 15254
imp 15184 15255
all 15256
all 15257
all 15258
all 15259
all 15260
all 15261
spec 15262 1422 4187
spec 15179 341 15263
spec 15083 133 15264
spec 14988 118 15265
spec 14877 17 15266
spec 14784 5 15267
spec 14694 1 15268
= 10415 5323
imp 15270 89
all 15271
imp 15272 89
= 14601 3555
imp 15274 89
all 15275
imp 15276 89
= 14606 3787
imp 15278 89
all 15279
imp 15280 89
= 10434 5
imp 15282 89
all 15283
imp 15284 89
= 14606 5
imp 15286 89
all 15287
imp 15288 89
imp 15285 15289
imp 15281 15290
= 14695 17
imp 15292 89
all 15293
imp 15294 89
= 14695 5
imp 15296 89
all 15297
imp 15298 89
imp 114 15299
imp 15295 15300
all 15301
spec 131 3913 4187
spec 15302 3385 15303
spec 15291 5122 15304
s 1421
+ 15306 1
= 15307 5323
imp 15308 89
all 15309
imp 15310 89
s 4484
+ 15312 1
= 15313 6
imp 15314 89
all 15315
imp 15316 89
imp 15317 15289
spec 710 3913 4187
spec 15318 3385 15319
mp 15311 15320 4187
mp 15277 15305 15321
spec 108 3385 4187
mp 15273 15322 15323
mp 14605 15269 15324
= 1451 7635
= 266 2186
imp 15327 89
all 15328
imp 15329 89
= 266 1420
imp 15331 89
all 15332
imp 15333 89
* 1421 1
= 2186 15335
imp 15336 270
imp 15334 15337
* 4484 1
= 5 15339
imp 15340 270
imp 619 15341
all 15342
spec 2639 3913 4187
spec 15343 1451 15344
spec 15338 1422 15345
mp 15330 15346 4187
* 1421 1475
= 1 15348
refl 7635
law 15350
subst 15349 7635 1451 4187 15351
mp 15326 15347 15352
mp 8323 15325 15353
+ 3913 1
= 15355 5500
imp 15356 89
all 15357
imp 15358 89
= 8315 1421
imp 15360 89
all 15361
imp 15362 89
= 14601 5
imp 15364 89
all 15365
imp 15366 89
= 8315 5
imp 15368 89
all 15369
imp 15370 89
imp 15367 15371
imp 15363 15372
= 8360 17
imp 15374 89
all 15375
imp 15376 89
= 8360 5
imp 15378 89
all 15379
imp 15380 89
imp 114 15381
imp 15377 15382
all 15383
spec 131 1699 4187
spec 15384 3688 15385
spec 15373 5323 15386
= 8075 2186
imp 15388 89
all 15389
imp 15390 89
= 8315 6
imp 15392 89
all 15393
imp 15394 89
imp 8464 15395
spec 181 1422 4187
spec 15396 1451 15397
= 266 1421
imp 15399 89
all 15400
imp 15401 89
= 266 4484
imp 15403 89
all 15404
imp 15405 89
= 8 1420
imp 15407 89
all 15408
imp 15409 89
imp 15336 15410
imp 15406 15411
= 266 4658
imp 15413 89
all 15414
imp 15415 89
imp 15340 210
imp 15416 15417
all 15418
spec 2644 3913 4187
spec 15419 1451 15420
spec 15412 1422 15421
spec 276 2186 4187
mp 15402 15422 15423
mp 15326 15424 15352
mp 15391 15398 15425
mp 8327 15387 15426
mp 15359 15427 4187
mp 14600 15354 15428
mp 7683 15429 4187
mp 10181 14596 15430
intro 15431
mp 10135 4187 4187
intro 15433
intro 15434
mp 10137 4187 15435
intro 15436
dne 15437
mp 10135 15432 15438
intro 15439
mp 7139 4187 4187
intro 15441
intro 15442
mp 10137 4187 15443
intro 15444
dne 15445
mp 7139 15440 15446
intro 15447
mp 10138 4187 4187
intro 15449
intro 15450
mp 10140 4187 15451
intro 15452
dne 15453
mp 10138 15448 15454
intro 15455
mp 8232 4187 4187
intro 15457
intro 15458
mp 10140 4187 15459
intro 15460
dne 15461
mp 8232 15456 15462
intro 15463
= 14601 5666
imp 15465 89
all 15466
imp 15467 89
+ 1426 118
* 15469 15469
+ 15470 1426
+ 1422 15471
* 15472 15472
+ 15473 1422
+ 1475 15474
* 15475 15475
+ 15476 1475
+ 1424 15477
* 15478 15478
+ 15479 1424
+ 1382 15480
* 15481 15481
+ 15482 1382
s 15483
+ 15484 1
= 15485 9956
imp 15486 89
all 15487
imp 15488 89
+ 9961 15483
= 17 15490
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 15489 15495
imp 15496 89
imp 15497 89
imp 14629 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 10254 8996
imp 15507 89
imp 15508 89
imp 442 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 6847 10251
all 15518
all 15519
imp 15520 9023
imp 15521 89
imp 15522 89
imp 442 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 2934 9113
imp 9061 15532
imp 15531 15533
imp 15517 15534
all 15535
all 15536
all 15537
all 15538
imp 15539 89
imp 8232 15540
imp 15541 89
imp 15542 89
imp 8323 15543
imp 15544 89
imp 15506 15545
imp 15468 15546
imp 15334 15547
imp 14610 15548
= 266 2440
imp 15550 89
all 15551
imp 15552 89
= 14606 5814
imp 15554 89
all 15555
imp 15556 89
+ 1475 230
* 15558 15558
+ 15559 1475
+ 1424 15560
* 15561 15561
+ 15562 1424
+ 1382 15563
* 15564 15564
+ 15565 1382
+ 1986 15566
* 15567 15567
+ 15568 1986
s 15569
+ 15570 1
= 15571 12826
imp 15572 89
all 15573
imp 15574 89
+ 12831 15569
= 17 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15575 15581
imp 15582 89
imp 15583 89
imp 14718 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 9135 10284
all 15593
all 15594
imp 15595 9154
imp 15596 89
imp 15597 89
imp 442 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 10325 9181
imp 15607 89
imp 15608 89
imp 442 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 2934 9271
imp 2900 15618
imp 15617 15619
imp 15606 15620
all 15621
all 15622
all 15623
all 15624
imp 15625 89
imp 8323 15626
imp 15627 89
imp 15628 89
imp 9131 15629
imp 15630 89
imp 15592 15631
imp 15557 15632
imp 15553 15633
imp 14699 15634
all 15635
= 266 2772
imp 15637 89
all 15638
imp 15639 89
= 14695 14791
imp 15641 89
all 15642
imp 15643 89
+ 1382 1920
* 15645 15645
+ 15646 1382
+ 1986 15647
* 15648 15648
+ 15649 1986
+ 1235 15650
* 15651 15651
+ 15652 1235
s 15653
+ 15654 1
= 15655 13296
imp 15656 89
all 15657
imp 15658 89
+ 13301 15653
= 17 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15659 15665
imp 15666 89
imp 15667 89
imp 14810 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 9293 10355
all 15677
all 15678
imp 15679 9312
imp 15680 89
imp 15681 89
imp 442 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 2934 9403
imp 2900 15691
imp 14859 15692
imp 15690 15693
all 15694
all 15695
all 15696
all 15697
imp 15698 89
imp 9131 15699
imp 15700 89
imp 15701 89
imp 9289 15702
imp 15703 89
imp 15676 15704
imp 15644 15705
imp 15640 15706
imp 14789 15707
all 15708
all 15709
= 266 3226
imp 15711 89
all 15712
imp 15713 89
= 14785 14884
imp 15715 89
all 15716
imp 15717 89
+ 1235 1923
* 15719 15719
+ 15720 1235
+ 1444 15721
* 15722 15722
+ 15723 1444
s 15724
+ 15725 1
= 15726 13780
imp 15727 89
all 15728
imp 15729 89
+ 13785 15724
= 17 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15730 15736
imp 15737 89
imp 15738 89
imp 14903 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 2934 9565
imp 2900 15748
imp 14969 15749
imp 14955 15750
all 15751
all 15752
all 15753
all 15754
imp 15755 89
imp 9289 15756
imp 15757 89
imp 15758 89
imp 9421 15759
imp 15760 89
imp 15747 15761
imp 15718 15762
imp 15714 15763
imp 14882 15764
all 15765
all 15766
all 15767
= 266 3385
imp 15769 89
all 15770
imp 15771 89
= 14878 14995
imp 15773 89
all 15774
imp 15775 89
+ 1451 1926
* 15777 15777
+ 15778 1451
s 15779
+ 15780 1
= 15781 13877
imp 15782 89
all 15783
imp 15784 89
+ 13882 15779
= 17 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 15785 15791
imp 15792 89
imp 15793 89
imp 15014 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 9722 2958
imp 15803 89
imp 15804 89
imp 9717 15805
imp 15806 89
imp 2934 15807
imp 2900 15808
imp 15063 15809
imp 15049 15810
all 15811
all 15812
all 15813
all 15814
imp 15815 89
imp 2767 15816
imp 15817 89
imp 15818 89
imp 9583 15819
imp 15820 89
imp 15802 15821
imp 15776 15822
imp 15772 15823
imp 14993 15824
all 15825
all 15826
all 15827
all 15828
= 266 3555
imp 15830 89
all 15831
imp 15832 89
= 14989 15090
imp 15834 89
all 15835
imp 15836 89
= 1931 14004
imp 15838 89
all 15839
imp 15840 89
+ 14009 1929
= 17 15842
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 15841 15847
imp 15848 89
imp 15849 89
imp 15109 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15858 15170
imp 15837 15859
imp 15833 15860
imp 15088 15861
all 15862
all 15863
all 15864
all 15865
all 15866
spec 15262 1451 4187
spec 15867 1426 15868
spec 15829 1225 15869
spec 15768 1009 15870
spec 15710 506 15871
spec 15636 449 15872
spec 15549 443 15873
mp 14605 15874 15324
mp 15330 15875 4187
mp 15359 15876 4187
mp 7675 15877 4187
mp 10141 15464 15878
intro 15879
mp 7699 4187 4187
intro 15881
intro 15882
mp 7701 4187 15883
intro 15884
dne 15885
mp 7699 15880 15886
intro 15887
mp 7683 4187 4187
intro 15889
intro 15890
mp 7701 4187 15891
intro 15892
dne 15893
mp 7683 15888 15894
intro 15895
mp 7702 4187 4187
intro 15897
intro 15898
mp 7704 4187 15899
intro 15900
dne 15901
mp 7702 15896 15902
intro 15903
mp 7675 4187 4187
intro 15905
intro 15906
mp 7704 4187 15907
intro 15908
dne 15909
mp 7675 15904 15910
intro 15911
mp 7705 4187 4187
intro 15913
intro 15914
mp 7707 4187 15915
intro 15916
dne 15917
mp 7705 15912 15918
intro 15919
mp 7636 4187 4187
intro 15921
intro 15922
mp 7707 4187 15923
intro 15924
dne 15925
mp 7636 15920 15926
intro 15927
mp 7708 15928 4187
mp 10101 4187 15929
intro 15930
gen 15931
mp 7710 4187 15932
intro 15933
dne 15934
mp 9926 4187 15935
intro 15936
gen 15937
mp 7713 4187 15938
intro 15939
dne 15940
mp 9754 4187 15941
intro 15942
gen 15943
mp 7716 4187 15944
intro 15945
dne 15946
mp 9579 4187 15947
intro 15948
gen 15949
mp 7719 4187 15950
intro 15951
dne 15952
mp 9417 4187 15953
intro 15954
gen 15955
mp 7722 4187 15956
intro 15957
dne 15958
mp 9285 4187 15959
intro 15960
gen 15961
mp 7725 4187 15962
intro 15963
dne 15964
mp 9127 4187 15965
intro 15966
gen 15967
mp 7728 4187 15968
intro 15969
dne 15970
mp 8980 4187 15971
intro 15972
gen 15973
mp 7731 4187 15974
intro 15975
dne 15976
mp 8833 4187 15977
intro 15978
gen 15979
mp 7734 4187 15980
intro 15981
dne 15982
mp 8722 4187 15983
intro 15984
gen 15985
mp 7737 4187 15986
intro 15987
dne 15988
mp 8612 4187 15989
intro 15990
gen 15991
mp 7740 4187 15992
intro 15993
dne 15994
mp 8559 4187 15995
intro 15996
gen 15997
mp 7743 4187 15998
intro 15999
dne 16000
mp 8547 4187 16001
intro 16002
gen 16003
mp 7746 8535 16004
intro 16005
dne 16006
mp 2977 4187 16007
intro 16008
mp 7749 8528 16009
intro 16010
dne 16011
intro 16012
s 3000
* 16014 1424
s 16015
= 1902 16016
imp 16017 89
all 16018
imp 16019 89
* 1 16016
+ 16021 234
= 1382 16022
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 16020 16027
imp 16028 89
imp 16029 4772
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
= 1405 506
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 1409 16042
imp 16043 89
imp 16044 89
imp 1404 16045
imp 16046 89
= 1423 2186
= 2019 9956
imp 16049 89
all 16050
imp 16051 89
+ 9961 2017
= 17 16053
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
imp 16052 16058
imp 16059 89
imp 16060 89
imp 14629 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 14629 2056
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 16077 1514
imp 16078 89
imp 16079 89
imp 16069 16080
imp 16081 89
imp 16082 89
imp 16048 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16047 16124
imp 16047 89
imp 7809 4772
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 1608
imp 16135 89
imp 16126 16136
imp 16137 89
imp 16125 16138
imp 16139 89
imp 16037 16140
imp 3357 16141
imp 8460 16142
imp 5010 16143
imp 2585 16144
= 4877 5171
imp 16146 89
all 16147
imp 16148 89
+ 5176 1426
= 1424 16150
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 16149 16155
imp 16156 89
imp 4841 5188
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16157 16166
imp 16167 89
imp 16168 89
imp 5169 16169
imp 16170 89
imp 16171 89
imp 5087 16172
imp 16173 89
imp 16174 89
imp 5074 16175
imp 16176 89
= 4608 1382
imp 16178 89
all 16179
imp 16180 89
s 1699
* 16182 1382
s 16183
= 1902 16184
imp 16185 89
all 16186
imp 16187 89
* 1 16184
+ 16189 234
= 1986 16190
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 16188 16195
imp 16196 89
imp 16197 649
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
= 427 1226
imp 16206 89
all 16207
imp 16208 89
= 59 3000
imp 16210 89
all 16211
imp 16212 89
= 1 1226
imp 1397 16214
imp 16213 16215
all 16216
imp 16217 89
imp 16209 16218
imp 16219 89
* 1226 1
= 16221 1986
imp 16222 89
all 16223
imp 16224 89
= 16221 17
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16225 16230
imp 16231 89
imp 16232 89
imp 16220 16233
imp 16234 89
* 4484 1422
= 16236 1424
imp 14718 2465
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 14718 2056
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 1514
imp 16254 89
imp 16255 89
imp 16245 16256
imp 16257 89
imp 16258 89
imp 16237 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 16235 16300
imp 16235 89
imp 7910 649
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 16310 1608
imp 16311 89
imp 16302 16312
imp 16313 89
imp 16301 16314
imp 16315 89
imp 16205 16316
imp 3108 16317
imp 16181 16318
imp 16177 16319
imp 2585 16320
all 16321
= 1424 248
imp 16323 5268
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
= 8224 5012
imp 16332 89
all 16333
imp 16334 89
+ 5017 1475
= 1382 16336
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16335 16341
imp 16342 89
= 5075 5372
imp 16344 89
all 16345
imp 16346 89
+ 5377 1422
= 1382 16348
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 16347 16353
imp 16354 89
imp 5039 5389
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
imp 16355 16364
imp 16365 89
imp 16366 89
imp 5370 16367
imp 16368 89
imp 16369 89
imp 16343 16370
imp 16371 89
imp 16372 89
imp 16331 16373
imp 16374 89
* 2379 1986
s 16376
= 1902 16377
imp 16378 89
all 16379
imp 16380 89
* 1 16377
+ 16382 234
= 1235 16383
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 16381 16388
imp 16389 89
imp 16390 649
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
= 283 1235
imp 16399 89
all 16400
imp 16401 89
imp 16402 2426
imp 16403 89
imp 16404 89
imp 2417 16405
imp 16406 89
* 2288 4110
s 16408
= 1902 16409
imp 16410 89
all 16411
imp 16412 89
* 1 16409
+ 16414 234
= 5610 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16413 16420
imp 16421 89
imp 16422 2465
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16422 2056
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 1514
imp 16439 89
imp 16440 89
imp 16430 16441
imp 16442 89
imp 16443 89
imp 2433 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 16407 16485
imp 16407 89
* 342 1986
s 16488
= 1902 16489
imp 16490 89
all 16491
imp 16492 89
* 1 16489
+ 16494 234
= 1235 16495
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 16493 16500
imp 16501 89
imp 16502 649
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 16510 1608
imp 16511 89
imp 16487 16512
imp 16513 89
imp 16486 16514
imp 16515 89
imp 16398 16516
imp 1808 16517
imp 4627 16518
imp 16375 16519
imp 2585 16520
all 16521
all 16522
= 1382 248
imp 16524 5466
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
= 8315 5210
imp 16533 89
all 16534
imp 16535 89
+ 5215 1424
= 1986 16537
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 16536 16542
imp 16543 89
* 278 1444
s 16545
= 175 16546
imp 16547 89
all 16548
imp 16549 89
* 1 16546
+ 16551 17
= 1451 16552
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 16550 16557
imp 16558 89
* 1364 1444
s 16560
= 7 16561
imp 16562 89
all 16563
imp 16564 89
* 1 16561
+ 16566 5
= 1451 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
imp 16574 5541
imp 16559 16575
imp 5485 16576
all 16577
all 16578
all 16579
* 1804 1382
s 16581
= 340 16582
imp 16583 89
all 16584
imp 16585 89
* 1 16582
+ 16587 133
= 1986 16588
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 16586 16593
imp 16594 89
imp 1658 5566
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 16595 16604
imp 16605 89
imp 16606 89
imp 16580 16607
imp 16608 89
imp 16609 89
imp 16544 16610
imp 16611 89
imp 16612 89
imp 16532 16613
imp 16614 89
* 2379 1235
s 16616
= 1902 16617
imp 16618 89
all 16619
imp 16620 89
* 1 16617
+ 16622 234
= 1444 16623
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
imp 16621 16628
imp 16629 89
imp 16630 649
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
= 283 1444
imp 16639 89
all 16640
imp 16641 89
imp 16642 2426
imp 16643 89
imp 16644 89
imp 2417 16645
imp 16646 89
* 2288 5610
s 16648
= 1902 16649
imp 16650 89
all 16651
imp 16652 89
* 1 16649
+ 16654 234
= 5762 16655
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16653 16660
imp 16661 89
imp 16662 2465
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 16662 2056
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 1514
imp 16679 89
imp 16680 89
imp 16670 16681
imp 16682 89
imp 16683 89
imp 2433 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16647 16725
imp 16647 89
* 342 1235
s 16728
= 1902 16729
imp 16730 89
all 16731
imp 16732 89
* 1 16729
+ 16734 234
= 1444 16735
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 16733 16740
imp 16741 89
imp 16742 649
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 1608
imp 16751 89
imp 16727 16752
imp 16753 89
imp 16726 16754
imp 16755 89
imp 16638 16756
imp 2292 16757
imp 4893 16758
imp 16615 16759
imp 2585 16760
all 16761
all 16762
all 16763
imp 2181 5653
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
= 2238 5411
imp 16773 89
all 16774
imp 16775 89
+ 5416 341
= 1235 16777
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 16776 16782
imp 16783 89
* 278 1451
s 16785
= 175 16786
imp 16787 89
all 16788
imp 16789 89
* 1 16786
+ 16791 17
= 2186 16792
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 16790 16797
imp 16798 89
* 1364 1451
s 16800
= 7 16801
imp 16802 89
all 16803
imp 16804 89
* 1 16801
+ 16806 5
= 2186 16807
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 16805 16812
imp 16813 89
imp 16814 5707
imp 16799 16815
imp 5665 16816
all 16817
all 16818
all 16819
* 2288 1986
s 16821
= 340 16822
imp 16823 89
all 16824
imp 16825 89
* 1 16822
+ 16827 133
= 1235 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16826 16833
imp 16834 89
imp 1658 5732
imp 16836 89
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 16835 16844
imp 16845 89
imp 16846 89
imp 16820 16847
imp 16848 89
imp 16849 89
imp 16784 16850
imp 16851 89
imp 16852 89
imp 16772 16853
imp 16854 89
* 2379 1444
s 16856
= 1902 16857
imp 16858 89
all 16859
imp 16860 89
* 1 16857
+ 16862 234
= 1451 16863
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 16861 16868
imp 16869 89
imp 16870 649
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
= 283 1451
imp 16879 89
all 16880
imp 16881 89
imp 16882 2426
imp 16883 89
imp 16884 89
imp 2417 16885
imp 16886 89
* 2288 5762
s 16888
= 1902 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 234
= 5896 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
imp 16902 2465
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 16902 2056
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 1514
imp 16919 89
imp 16920 89
imp 16910 16921
imp 16922 89
imp 16923 89
imp 2433 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16887 16965
imp 16887 89
* 342 1444
s 16968
= 1902 16969
imp 16970 89
all 16971
imp 16972 89
* 1 16969
+ 16974 234
= 1451 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 16973 16980
imp 16981 89
imp 16982 649
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16990 1608
imp 16991 89
imp 16967 16992
imp 16993 89
imp 16966 16994
imp 16995 89
imp 16878 16996
imp 3692 16997
imp 5091 16998
imp 16855 16999
imp 2585 17000
all 17001
all 17002
all 17003
all 17004
imp 2181 5805
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
= 1444 2246
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 2244 17018
imp 17019 89
= 473 2440
imp 17021 89
all 17022
imp 17023 89
= 1420 2265
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 2263 17029
imp 17030 89
= 1420 2280
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 2278 17036
imp 17037 89
imp 17038 5855
imp 17031 17039
imp 17024 17040
all 17041
all 17042
all 17043
* 3688 443
s 17045
= 340 17046
imp 17047 89
all 17048
imp 17049 89
* 1 17046
+ 17051 133
= 1444 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17050 17057
imp 17058 89
imp 1658 5865
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
imp 17059 17068
imp 17069 89
imp 17070 89
imp 17044 17071
imp 17072 89
imp 17073 89
imp 17020 17074
imp 17075 89
imp 17076 89
imp 17013 17077
imp 17078 89
= 2186 2387
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 2385 17084
imp 17085 89
imp 17086 649
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
= 283 2186
imp 17095 89
all 17096
imp 17097 89
imp 17098 2426
imp 17099 89
imp 17100 89
imp 2417 17101
imp 17102 89
= 9426 2442
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
imp 2439 17108
imp 17109 89
imp 17110 2465
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17110 2056
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 1514
imp 17127 89
imp 17128 89
imp 17118 17129
imp 17130 89
imp 17131 89
imp 2433 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17103 17173
imp 17103 89
= 2186 2538
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 2536 17180
imp 17181 89
imp 17182 649
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 1608
imp 17191 89
imp 17175 17192
imp 17193 89
imp 17174 17194
imp 17195 89
imp 17094 17196
imp 3917 17197
imp 5292 17198
imp 17079 17199
imp 2585 17200
all 17201
all 17202
all 17203
all 17204
all 17205
imp 5126 5935
all 17207
all 17208
imp 17209 89
imp 2181 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
= 473 2772
imp 17219 89
all 17220
imp 17221 89
= 175 14791
imp 17223 89
all 17224
imp 17225 89
= 1405 5610
imp 17227 89
all 17228
imp 17229 89
imp 17230 1414
imp 17231 89
imp 17232 89
imp 1404 17233
imp 17234 89
imp 17235 1561
imp 17235 89
imp 17237 1610
imp 17238 89
imp 17236 17239
imp 17240 89
imp 320 17241
imp 17226 17242
all 17243
all 17244
imp 17245 89
imp 1381 17246
imp 17247 89
imp 17248 89
imp 1380 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 2287 17263
imp 2272 17264
imp 17222 17265
all 17266
all 17267
all 17268
* 3913 443
s 17270
= 340 17271
imp 17272 89
all 17273
imp 17274 89
* 1 17271
+ 17276 133
= 449 17277
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 17275 17282
imp 17283 89
imp 5126 1659
all 17285
all 17286
imp 17287 89
imp 1658 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
imp 17284 17297
imp 17298 89
imp 17299 89
imp 17269 17300
imp 17301 89
imp 17302 89
imp 2253 17303
imp 17304 89
imp 17305 89
imp 17218 17306
imp 17307 89
= 283 1420
imp 17309 89
all 17310
imp 17311 89
imp 17312 2426
imp 17313 89
imp 17314 89
imp 2417 17315
imp 17316 89
imp 17317 2528
imp 17317 89
imp 17319 2555
imp 17320 89
imp 17318 17321
imp 17322 89
imp 2402 17323
imp 5241 17324
imp 5485 17325
imp 17308 17326
imp 2585 17327
all 17328
all 17329
all 17330
all 17331
all 17332
all 17333
imp 1234 9442
all 17335
all 17336
imp 17337 1270
imp 17338 89
imp 17339 89
imp 442 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17348 1310
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 320 17356
imp 5327 17357
all 17358
all 17359
imp 17360 89
imp 2181 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
= 175 14884
imp 17370 89
all 17371
imp 17372 89
= 1405 5762
imp 17374 89
all 17375
imp 17376 89
imp 17377 1414
imp 17378 89
imp 17379 89
imp 1404 17380
imp 17381 89
imp 17382 1561
imp 17382 89
imp 17384 1610
imp 17385 89
imp 17383 17386
imp 17387 89
imp 320 17388
imp 17373 17389
all 17390
all 17391
imp 17392 89
imp 1381 17393
imp 17394 89
imp 17395 89
imp 1380 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 2287 17410
imp 2272 17411
imp 2257 17412
all 17413
all 17414
all 17415
imp 5327 1659
all 17417
all 17418
imp 17419 89
imp 1658 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 2350 17429
imp 17430 89
imp 17431 89
imp 17416 17432
imp 17433 89
imp 17434 89
imp 2253 17435
imp 17436 89
imp 17437 89
imp 17369 17438
imp 17439 89
= 283 2440
imp 17441 89
all 17442
imp 17443 89
imp 17444 2426
imp 17445 89
imp 17446 89
imp 2417 17447
imp 17448 89
imp 17449 2528
imp 17449 89
imp 17451 2555
imp 17452 89
imp 17450 17453
imp 17454 89
imp 2402 17455
imp 4488 17456
imp 1350 17457
imp 17440 17458
imp 2585 17459
all 17460
all 17461
all 17462
all 17463
all 17464
all 17465
all 17466
imp 1234 9604
all 17468
all 17469
imp 17470 1270
imp 17471 89
imp 17472 89
imp 442 17473
imp 17474 89
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
imp 17481 1310
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 320 17489
imp 2185 17490
all 17491
all 17492
imp 17493 89
imp 2181 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 2372
imp 17503 89
imp 17504 2562
imp 2585 17505
all 17506
all 17507
all 17508
all 17509
all 17510
all 17511
all 17512
all 17513
spec 2633 1424 4187
spec 17514 1475 17515
spec 17467 1422 17516
spec 17334 1426 17517
spec 17206 1225 17518
spec 17005 1009 17519
spec 16764 506 17520
spec 16523 449 17521
spec 16322 443 17522
spec 16145 1588 17523
mp 2585 17524 4187
mp 4744 17525 4187
mp 8456 17526 8494
mp 2759 17527 4187
mp 4234 17528 4187
mp 7790 16013 17529
intro 17530
intro 17531
intro 17532
intro 17533
gen 17534
gen 17535
gen 17536
gen 17537
gen 17538
gen 17539
gen 17540
intro 17541
gen 17542
mp 4247 7604 17543
intro 17544
intro 17545
intro 17546
gen 17547
gen 17548
gen 17549
gen 17550
gen 17551
gen 17552
gen 17553
mp 2999 4204 17554
intro 17555
+ 428 1
= 17557 17
imp 17558 89
all 17559
imp 17560 89
= 8 428
imp 17562 89
all 17563
imp 17564 89
= 25 1332
imp 17566 89
all 17567
imp 17568 89
+ 1332 1
= 17570 5
imp 17571 89
all 17572
imp 17573 89
imp 17574 114
imp 17569 17575
spec 131 1 4187
spec 130 55 17577
spec 17576 5 17578
= 1 55
spec 116 1 4187
spec 115 55 17581
= 1 428
spec 56 1 4187
refl 55
law 17585
subst 17583 55 1 17584 17586
mp 17580 17582 17587
mp 17565 17579 17588
+ 154 1
= 17590 17
imp 17591 89
all 17592
imp 17593 89
= 17557 154
imp 17595 89
all 17596
imp 17597 89
= 17570 152
imp 17599 89
all 17600
imp 17601 89
= 153 5
imp 17603 89
all 17604
imp 17605 89
imp 17606 17574
imp 17602 17607
+ 2655 1
= 17609 17
imp 17610 89
all 17611
imp 17612 89
= 17609 5
imp 17614 89
all 17615
imp 17616 89
imp 114 17617
imp 17613 17618
all 17619
spec 131 55 4187
spec 17620 70 17621
spec 17608 5 17622
= 17570 10686
imp 17624 89
all 17625
imp 17626 89
imp 114 17627
imp 761 17628
* 341 5
= 17570 17630
imp 17631 89
all 17632
imp 17633 89
imp 114 17634
imp 2767 17635
all 17636
= 17570 154
imp 17638 89
all 17639
imp 17640 89
imp 114 17641
imp 875 17642
all 17643
all 17644
spec 163 51 4187
spec 17645 17 17646
spec 17637 1 17647
spec 17629 1 17648
mp 875 17649 4187
spec 92 1 4187
mp 92 17650 17651
mp 17598 17623 17652
= 70 5
= 154 1
imp 17655 17606
spec 116 70 4187
spec 17656 5 17657
subst 6341 5 70 4187 6343
mp 17654 17658 17659
mp 17594 17653 17660
mp 17561 17589 17661
intro 17662
intro 17663
gen 17664
gen 17665
gen 17666
mp 2645 17556 17667
intro 17668
= 0 1
imp 17670 89
imp 17671 270
imp 97 17672
spec 216 0 4187
spec 17673 1 17674
spec 97 1 4187
mp 97 17675 17676
= 0 5
imp 270 17671
spec 195 0 4187
spec 17679 5 17680
mp 619 17681 4187
= 696 0
subst 6481 1 0 4187 6483
mul0 17
law 17685
subst 17683 0 1 17684 17686
subst 257 70 0 17687 4187
subst 6341 5 0 17688 6343
mp 17678 17682 17689
intro 17690
refl 0
law 17692
subst 197 0 1 4187 17693
mp 197 17691 17694
intro 17695
mp 17671 17677 17696
intro 17697
intro 17698
gen 17699
gen 17700
gen 17701
mp 2640 17669 17702
intro 17703
= 449 248
imp 17705 3675
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
all 17711
imp 17712 89
= 2792 2109
imp 17714 89
all 17715
imp 17716 89
+ 2114 443
= 506 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17717 17723
imp 17724 89
* 278 1225
s 17726
= 175 17727
imp 17728 89
all 17729
imp 17730 89
* 1 17727
+ 17732 17
= 1426 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17731 17738
imp 17739 89
* 1364 1225
s 17741
= 7 17742
imp 17743 89
all 17744
imp 17745 89
* 1 17742
+ 17747 5
= 1426 17748
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
imp 17746 17753
imp 17754 89
imp 17755 3729
imp 17740 17756
imp 3687 17757
all 17758
all 17759
all 17760
* 1388 449
s 17762
= 2238 17763
imp 17764 89
all 17765
imp 17766 89
* 1 17763
+ 17768 341
= 506 17769
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
imp 17767 17774
imp 17775 89
imp 2181 3754
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
imp 17776 17785
imp 17786 89
imp 17787 89
imp 17761 17788
imp 17789 89
imp 17790 89
imp 17725 17791
imp 17792 89
imp 17793 89
imp 17713 17794
imp 17795 89
= 340 1009
imp 17797 89
all 17798
imp 17799 89
= 473 1226
imp 17801 89
all 17802
imp 17803 89
s 444
* 17805 1009
s 17806
= 1902 17807
imp 17808 89
all 17809
imp 17810 89
* 1 17807
+ 17812 234
= 1225 17813
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
imp 17811 17818
imp 17819 89
imp 17820 541
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
= 427 339
imp 17829 89
all 17830
imp 17831 89
= 59 342
imp 17833 89
all 17834
imp 17835 89
= 1 339
imp 1397 17837
imp 17836 17838
all 17839
imp 17840 89
imp 17832 17841
imp 17842 89
= 350 1225
imp 17844 89
all 17845
imp 17846 89
= 350 118
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17847 17852
imp 17853 89
imp 17854 89
imp 17843 17855
imp 17856 89
* 1987 1422
= 17858 1382
* 3688 2440
s 17860
= 1902 17861
imp 17862 89
all 17863
imp 17864 89
* 1 17861
+ 17866 234
= 2772 17867
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 17865 17872
imp 17873 89
= 2019 9140
imp 17875 89
all 17876
imp 17877 89
+ 9145 2017
= 17 17879
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
imp 17878 17884
imp 17885 89
imp 17886 89
imp 17874 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17874 2056
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 1514
imp 17904 89
imp 17905 89
imp 17895 17906
imp 17907 89
imp 17908 89
imp 17859 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 17857 17950
imp 17857 89
* 444 1009
s 17953
= 1902 17954
imp 17955 89
all 17956
imp 17957 89
* 1 17954
+ 17959 234
= 1225 17960
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 17958 17965
imp 17966 89
imp 17967 541
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 1608
imp 17976 89
imp 17952 17977
imp 17978 89
imp 17951 17979
imp 17980 89
imp 17828 17981
imp 17804 17982
imp 17800 17983
imp 17796 17984
= 506 248
imp 17986 3904
imp 17987 89
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
* 51 506
s 17995
= 2754 17996
imp 17997 89
all 17998
imp 17999 89
* 1 17996
+ 18001 449
= 1009 18002
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
imp 18000 18007
imp 18008 89
= 473 1475
imp 18010 89
all 18011
imp 18012 89
* 278 1426
s 18014
= 175 18015
imp 18016 89
all 18017
imp 18018 89
* 1 18015
+ 18020 17
= 1422 18021
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 18019 18026
imp 18027 89
* 1364 1426
s 18029
= 7 18030
imp 18031 89
all 18032
imp 18033 89
* 1 18030
+ 18035 5
= 1422 18036
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
imp 18034 18041
imp 18042 89
imp 18043 3954
imp 18028 18044
imp 18013 18045
all 18046
all 18047
all 18048
* 1226 506
s 18050
= 2792 18051
imp 18052 89
all 18053
imp 18054 89
* 1 18051
+ 18056 443
= 1009 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18055 18062
imp 18063 89
imp 17705 3964
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 18064 18073
imp 18074 89
imp 18075 89
imp 18049 18076
imp 18077 89
imp 18078 89
imp 18009 18079
imp 18080 89
imp 18081 89
imp 17994 18082
imp 18083 89
= 2238 1225
imp 18085 89
all 18086
imp 18087 89
s 1852
* 18089 1225
s 18090
= 1902 18091
imp 18092 89
all 18093
imp 18094 89
* 1 18091
+ 18096 234
= 1426 18097
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 18095 18102
imp 18103 89
imp 18104 649
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
= 427 342
imp 18113 89
all 18114
imp 18115 89
= 59 444
imp 18117 89
all 18118
imp 18119 89
= 1 342
imp 1397 18121
imp 18120 18122
all 18123
imp 18124 89
imp 18116 18125
imp 18126 89
* 342 1
= 18128 1426
imp 18129 89
all 18130
imp 18131 89
= 18128 17
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 18132 18137
imp 18138 89
imp 18139 89
imp 18127 18140
imp 18141 89
* 1804 1422
= 18143 1424
* 3913 2772
s 18145
= 1902 18146
imp 18147 89
all 18148
imp 18149 89
* 1 18146
+ 18151 234
= 3226 18152
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
imp 18150 18157
imp 18158 89
imp 18159 2465
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18159 2056
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 1514
imp 18176 89
imp 18177 89
imp 18167 18178
imp 18179 89
imp 18180 89
imp 18144 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18142 18222
imp 18142 89
* 1852 1225
s 18225
= 1902 18226
imp 18227 89
all 18228
imp 18229 89
* 1 18226
+ 18231 234
= 1426 18232
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
imp 18230 18237
imp 18238 89
imp 18239 649
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 1608
imp 18248 89
imp 18224 18249
imp 18250 89
imp 18223 18251
imp 18252 89
imp 18112 18253
imp 3004 18254
imp 18088 18255
imp 18084 18256
all 18257
imp 3108 4091
all 18259
all 18260
imp 18261 89
imp 4547 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
* 51 1009
s 18271
= 2745 18272
imp 18273 89
all 18274
imp 18275 89
* 1 18272
+ 18277 506
= 1225 18278
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 18276 18283
imp 18284 89
= 473 1424
imp 18286 89
all 18287
imp 18288 89
* 278 1422
s 18290
= 175 18291
imp 18292 89
all 18293
imp 18294 89
* 1 18291
+ 18296 17
= 1475 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 18295 18302
imp 18303 89
* 1364 1422
s 18305
= 7 18306
imp 18307 89
all 18308
imp 18309 89
* 1 18306
+ 18311 5
= 1475 18312
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
imp 18310 18317
imp 18318 89
= 1405 1420
imp 18320 89
all 18321
imp 18322 89
imp 18323 1414
imp 18324 89
imp 18325 89
imp 1404 18326
imp 18327 89
imp 18328 1561
imp 18328 89
imp 18330 1610
imp 18331 89
imp 18329 18332
imp 18333 89
imp 320 18334
imp 5241 18335
all 18336
all 18337
imp 18338 89
imp 1381 18339
imp 18340 89
imp 18341 89
imp 1380 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 18319 18356
imp 18304 18357
imp 18289 18358
all 18359
all 18360
all 18361
* 3000 1009
s 18363
= 2754 18364
imp 18365 89
all 18366
imp 18367 89
* 1 18364
+ 18369 449
= 1225 18370
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 18368 18375
imp 18376 89
imp 3108 1659
all 18378
all 18379
imp 18380 89
imp 17986 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 18377 18390
imp 18391 89
imp 18392 89
imp 18362 18393
imp 18394 89
imp 18395 89
imp 18285 18396
imp 18397 89
imp 18398 89
imp 18270 18399
imp 18400 89
* 2379 1426
s 18402
= 1902 18403
imp 18404 89
all 18405
imp 18406 89
* 1 18403
+ 18408 234
= 1422 18409
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 18407 18414
imp 18415 89
imp 18416 649
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
= 283 1422
imp 18425 89
all 18426
imp 18427 89
imp 18428 2426
imp 18429 89
imp 18430 89
imp 2417 18431
imp 18432 89
* 2288 3226
s 18434
= 1902 18435
imp 18436 89
all 18437
imp 18438 89
* 1 18435
+ 18440 234
= 3385 18441
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
imp 18439 18446
imp 18447 89
imp 18448 2465
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18448 2056
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 18464 1514
imp 18465 89
imp 18466 89
imp 18456 18467
imp 18468 89
imp 18469 89
imp 2433 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18433 18511
imp 18433 89
* 342 1426
s 18514
= 1902 18515
imp 18516 89
all 18517
imp 18518 89
* 1 18515
+ 18520 234
= 1422 18521
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
imp 18519 18526
imp 18527 89
imp 18528 649
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 18533 89
all 18534
imp 18535 89
imp 18536 1608
imp 18537 89
imp 18513 18538
imp 18539 89
imp 18512 18540
imp 18541 89
imp 18424 18542
imp 1703 18543
imp 2257 18544
imp 18401 18545
all 18546
all 18547
= 340 4533
imp 18549 89
all 18550
imp 18551 89
+ 4538 133
= 1426 18553
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 18552 18558
imp 18559 89
imp 1658 4551
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
imp 18560 18569
imp 18570 89
imp 18571 89
imp 4531 18572
imp 18573 89
imp 18574 89
imp 4449 18575
imp 18576 89
imp 18577 89
imp 4433 18578
imp 18579 89
* 2379 1422
s 18581
= 1902 18582
imp 18583 89
all 18584
imp 18585 89
* 1 18582
+ 18587 234
= 1475 18588
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
imp 18586 18593
imp 18594 89
imp 18595 649
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
= 283 1475
imp 18604 89
all 18605
imp 18606 89
imp 18607 2426
imp 18608 89
imp 18609 89
imp 2417 18610
imp 18611 89
* 2288 3385
s 18613
= 1902 18614
imp 18615 89
all 18616
imp 18617 89
* 1 18614
+ 18619 234
= 3555 18620
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
imp 18618 18625
imp 18626 89
imp 18627 2465
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
all 18633
imp 18634 89
imp 18627 2056
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 18643 1514
imp 18644 89
imp 18645 89
imp 18635 18646
imp 18647 89
imp 18648 89
imp 2433 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18612 18690
imp 18612 89
* 342 1422
s 18693
= 1902 18694
imp 18695 89
all 18696
imp 18697 89
* 1 18694
+ 18699 234
= 1475 18700
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
imp 18698 18705
imp 18706 89
imp 18707 649
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18715 1608
imp 18716 89
imp 18692 18717
imp 18718 89
imp 18691 18719
imp 18720 89
imp 18603 18721
imp 2185 18722
imp 3687 18723
imp 18580 18724
all 18725
all 18726
all 18727
imp 2181 4599
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
= 2238 4610
imp 18737 89
all 18738
imp 18739 89
+ 4615 341
= 1422 18741
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 18740 18746
imp 18747 89
= 340 4707
imp 18749 89
all 18750
imp 18751 89
+ 4712 133
= 1422 18753
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
imp 18752 18758
imp 18759 89
imp 1658 4724
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 18760 18769
imp 18770 89
imp 18771 89
imp 4705 18772
imp 18773 89
imp 18774 89
imp 18748 18775
imp 18776 89
imp 18777 89
imp 18736 18778
imp 18779 89
* 2379 1475
s 18781
= 1902 18782
imp 18783 89
all 18784
imp 18785 89
* 1 18782
+ 18787 234
= 1424 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18786 18793
imp 18794 89
imp 18795 649
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
= 283 1424
imp 18804 89
all 18805
imp 18806 89
imp 18807 2426
imp 18808 89
imp 18809 89
imp 2417 18810
imp 18811 89
* 2288 3555
s 18813
= 1902 18814
imp 18815 89
all 18816
imp 18817 89
* 1 18814
+ 18819 234
= 3787 18820
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 18818 18825
imp 18826 89
imp 18827 2465
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18827 2056
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 18843 1514
imp 18844 89
imp 18845 89
imp 18835 18846
imp 18847 89
imp 18848 89
imp 2433 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18812 18890
imp 18812 89
* 342 1475
s 18893
= 1902 18894
imp 18895 89
all 18896
imp 18897 89
* 1 18894
+ 18899 234
= 1424 18900
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
imp 18898 18905
imp 18906 89
imp 18907 649
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
imp 18914 89
imp 18915 1608
imp 18916 89
imp 18892 18917
imp 18918 89
imp 18891 18919
imp 18920 89
imp 18803 18921
imp 3632 18922
imp 18013 18923
imp 18780 18924
all 18925
all 18926
all 18927
all 18928
imp 2181 4868
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
= 1475 2246
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 2244 18942
imp 18943 89
= 1986 2265
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 2263 18949
imp 18950 89
= 1986 2280
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
imp 2278 18956
imp 18957 89
imp 18958 4965
imp 18951 18959
imp 4893 18960
all 18961
all 18962
all 18963
* 2755 443
s 18965
= 340 18966
imp 18967 89
all 18968
imp 18969 89
* 1 18966
+ 18971 133
= 1475 18972
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
imp 18970 18977
imp 18978 89
imp 1658 4990
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
imp 18979 18988
imp 18989 89
imp 18990 89
imp 18964 18991
imp 18992 89
imp 18993 89
imp 18944 18994
imp 18995 89
imp 18996 89
imp 18937 18997
imp 18998 89
= 1382 2387
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
imp 2385 19004
imp 19005 89
imp 19006 649
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
= 283 1382
imp 19015 89
all 19016
imp 19017 89
imp 19018 2426
imp 19019 89
imp 19020 89
imp 2417 19021
imp 19022 89
= 3993 2442
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
imp 2439 19028
imp 19029 89
imp 19030 2465
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19030 2056
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 1514
imp 19047 89
imp 19048 89
imp 19038 19049
imp 19050 89
imp 19051 89
imp 2433 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19023 19093
imp 19023 89
= 1382 2538
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
imp 2536 19100
imp 19101 89
imp 19102 649
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 1608
imp 19111 89
imp 19095 19112
imp 19113 89
imp 19094 19114
imp 19115 89
imp 19014 19116
imp 1387 19117
imp 18289 19118
imp 18999 19119
all 19120
all 19121
all 19122
all 19123
all 19124
imp 2181 5066
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 2287 5163
imp 2272 19134
imp 5091 19135
all 19136
all 19137
all 19138
* 1383 443
s 19140
= 340 19141
imp 19142 89
all 19143
imp 19144 89
* 1 19141
+ 19146 133
= 449 19147
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 19145 19152
imp 19153 89
imp 1658 5188
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
imp 19154 19163
imp 19164 89
imp 19165 89
imp 19139 19166
imp 19167 89
imp 19168 89
imp 2253 19169
imp 19170 89
imp 19171 89
imp 19133 19172
imp 19173 89
= 283 1986
imp 19175 89
all 19176
imp 19177 89
imp 19178 2426
imp 19179 89
imp 19180 89
imp 2417 19181
imp 19182 89
imp 19183 2528
imp 19183 89
imp 19185 2555
imp 19186 89
imp 19184 19187
imp 19188 89
imp 2402 19189
imp 3108 19190
imp 4453 19191
imp 19174 19192
all 19193
all 19194
all 19195
all 19196
all 19197
all 19198
imp 2181 5268
imp 19200 89
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 2287 5364
imp 2272 19208
imp 2257 19209
all 19210
all 19211
all 19212
imp 1658 5389
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
imp 2350 19222
imp 19223 89
imp 19224 89
imp 19213 19225
imp 19226 89
imp 19227 89
imp 2253 19228
imp 19229 89
imp 19230 89
imp 19207 19231
imp 19232 89
imp 16407 2528
imp 16487 2555
imp 19235 89
imp 19234 19236
imp 19237 89
imp 2402 19238
imp 1808 19239
imp 1350 19240
imp 19233 19241
all 19242
all 19243
all 19244
all 19245
all 19246
all 19247
all 19248
imp 2185 5462
all 19250
all 19251
imp 19252 89
imp 2181 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 19261 2372
imp 19262 89
imp 19263 2562
all 19264
all 19265
all 19266
all 19267
all 19268
all 19269
all 19270
all 19271
mp 2582 4187 4187
intro 19273
intro 19274
mp 2584 4187 19275
intro 19276
dne 19277
mp 2579 4187 4187
intro 19279
intro 19280
mp 2581 19278 19281
intro 19282
dne 19283
mp 2576 4187 4187
intro 19285
intro 19286
mp 2578 19284 19287
intro 19288
dne 19289
mp 2573 4187 4187
intro 19291
intro 19292
mp 2575 19290 19293
intro 19294
dne 19295
spec 2572 1009 19296
spec 19272 506 19297
spec 19249 449 19298
spec 19199 443 19299
spec 19125 341 19300
spec 18929 133 19301
spec 18728 118 19302
spec 18548 17 19303
spec 18258 5 19304
spec 17985 1 19305
intro 19306
gen 19307
gen 19308
gen 19309
gen 19310
gen 19311
gen 19312
gen 19313
gen 19314
gen 19315
gen 19316
mp 2634 17704 19317
intro 19318
= 427 17
imp 19320 89
all 19321
imp 19322 89
+ 6357 1
+ 5 51
= 19324 19325
imp 19326 89
all 19327
imp 19328 89
+ 6436 1
= 19330 18
imp 19331 89
all 19332
imp 19333 89
imp 19334 619
all 19335
spec 172 51 4187
spec 19336 1 19337
spec 19335 51 19338
= 427 19325
imp 19340 89
all 19341
imp 19342 89
= 19324 426
imp 19344 89
all 19345
imp 19346 89
= 427 5
imp 19348 89
all 19349
imp 19350 89
= 19324 5
imp 19352 89
all 19353
imp 19354 89
imp 19351 19355
imp 19347 19356
+ 1 51
= 19324 17
imp 19359 89
all 19360
imp 19361 89
imp 114 19355
imp 19362 19363
all 19364
spec 131 6357 4187
spec 19365 426 19366
spec 19357 19358 19367
= 6357 426
imp 6395 19355
spec 116 6357 4187
spec 19370 426 19371
= 1 426
refl 426
law 19374
subst 19373 426 6357 6408 19375
mp 19369 19372 19376
mp 19347 19368 19377
= 25 19325
imp 19379 89
all 19380
imp 19381 89
= 427 118
imp 19383 89
all 19384
imp 19385 89
imp 127 19351
imp 19386 19387
imp 114 19351
imp 19323 19389
all 19390
spec 131 426 4187
spec 19391 5 19392
spec 19388 19358 19393
mp 19323 19394 4187
= 5 19358
imp 257 127
spec 116 5 4187
spec 19397 19358 19398
= 1 19325
spec 15 1 4187
spec 14 51 19401
refl 19358
law 19403
subst 19400 19358 266 19402 19404
= 1 6436
refl 266
law 19407
subst 19406 266 5 4187 19408
subst 257 266 19358 19405 19409
mp 19396 19399 19410
mp 19382 19395 19411
mp 19343 19378 19412
mp 19329 19339 19413
mp 270 4187 19414
= 25 17
imp 19416 89
all 19417
imp 19418 89
imp 114 114
imp 19419 19420
spec 130 1 17577
spec 19421 5 19422
= 1 1
spec 115 1 17581
mp 19424 19425 6483
mp 92 19423 19426
= 25 174
imp 19428 89
all 19429
imp 19430 89
imp 192 114
imp 19431 19432
spec 130 199 17577
spec 19433 5 19434
spec 108 1 4187
mp 108 19435 19436
= 199 5
= 6 1
imp 19439 192
spec 116 199 4187
spec 19440 5 19441
= 19325 1
+ 1 0
s 19444
+ 5 0
s 19446
= 19447 199
add0 1
law 19449
refl 19445
law 19451
subst 19448 19444 1 19450 19452
addS 1 0
law 19454
subst 19443 19445 199 19453 19455
subst 19400 19358 199 19456 19404
subst 19439 19358 266 19402 19457
subst 19439 266 5 4187 19458
mp 19438 19442 19459
mp 335 19437 19460
mp 210 19427 19461
mp 210 4187 19462
= 19330 1114
imp 19464 89
all 19465
imp 19466 89
= 25 6436
imp 19468 89
all 19469
imp 19470 89
+ 51 17
= 119 19472
imp 19473 89
all 19474
imp 19475 89
+ 19472 1
= 19477 5
imp 19478 89
all 19479
imp 19480 89
imp 19481 127
imp 19476 19482
* 426 1
= 134 17
imp 19485 89
all 19486
imp 19487 89
imp 114 941
imp 19488 19489
all 19490
spec 131 5 4187
spec 19491 266 19492
spec 19483 19484 19493
= 5 266
spec 19397 266 19398
mp 19495 19496 19409
mp 19471 19494 19497
+ 5 5
+ 19499 1
= 19500 1114
imp 19501 89
all 19502
imp 19503 89
= 19330 19499
imp 19505 89
all 19506
imp 19507 89
+ 17 17
= 19477 19509
imp 19510 89
all 19511
imp 19512 89
+ 19509 1
= 19514 5
imp 19515 89
all 19516
imp 19517 89
imp 19518 19481
imp 19513 19519
+ 51 118
+ 19521 1
= 19522 17
imp 19523 89
all 19524
imp 19525 89
= 19522 5
imp 19527 89
all 19528
imp 19529 89
imp 114 19530
imp 19526 19531
all 19532
+ 1 1
spec 131 266 4187
spec 19533 19534 19535
spec 19520 19484 19536
= 19477 18
imp 19538 89
all 19539
imp 19540 89
imp 114 19541
imp 619 19542
= 19477 141
imp 19544 89
all 19545
imp 19546 89
imp 114 19547
imp 875 19548
all 19549
all 19550
spec 150 51 4187
spec 19551 1 19552
spec 19550 1 19553
spec 19543 1 19554
mp 270 19555 19414
mp 92 19556 17651
mp 19508 19537 19557
= 19534 19484
= 19499 1
imp 19560 19518
spec 116 19534 4187
spec 19561 19484 19562
= 1 1114
= 1114 1
* 6357 5
= 19566 1
+ 428 428
= 19568 1
+ 1 55
+ 5 428
= 19571 8
refl 19570
law 19573
subst 19572 55 1 17584 19574
+ 1 428
= 19568 19576
refl 6434
law 19578
subst 19577 55 1 17584 19579
subst 19569 19570 19534 19575 19580
spec 6435 1 6442
subst 19567 6434 19534 19581 19582
= 1114 64
refl 19484
law 19585
subst 19584 426 6357 6408 19586
subst 19565 6433 19534 19583 19587
subst 19564 19484 19534 19588 19586
mp 19559 19563 19589
mp 19504 19558 19590
mp 19467 19498 19591
mp 2609 19463 19592
intro 19593
mp 2612 19415 19594
intro 19595
intro 19596
mp 1282 4187 4187
intro 19598
intro 19599
mp 1289 4187 19600
intro 19601
dne 19602
= 266 426
imp 19604 89
all 19605
imp 19606 89
imp 19351 270
imp 19607 19608
imp 114 270
imp 619 19610
all 19611
spec 131 51 4187
spec 19612 426 19613
spec 19609 5 19614
spec 108 51 4187
mp 19607 19615 19616
mp 19323 19617 4187
mp 619 19603 19618
mp 267 19597 19619
intro 19620
= 427 341
imp 19622 89
all 19623
imp 19624 89
imp 11308 19351
imp 19625 19626
spec 19391 118 19392
spec 19627 5 19628
mp 2605 19629 4187
imp 1234 1162
all 19631
all 19632
= 473 1256
imp 19634 89
all 19635
imp 19636 89
+ 1261 118
= 17 19638
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 19637 19643
imp 19644 89
imp 19645 89
imp 19633 19646
imp 19647 89
imp 19648 89
imp 442 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 11308
imp 761 19658
imp 2767 19659
s 11215
+ 19661 1
= 19662 455
imp 19663 89
all 19664
imp 19665 89
+ 460 11215
= 133 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19666 19672
imp 19673 89
imp 320 19674
imp 631 19675
all 19676
all 19677
imp 19678 649
imp 19679 89
imp 19680 89
imp 442 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
imp 19689 6318
imp 619 19690
imp 2763 19691
all 19692
spec 2600 118 4187
spec 19693 17 19694
spec 19660 5 19695
spec 19609 118 19614
mp 19607 19697 19616
mp 2605 19698 4187
mp 761 19696 19699
mp 875 19700 4187
mp 689 19701 4187
mp 19488 19630 19702
mp 19323 19621 19703
intro 19704
intro 19705
intro 19706
intro 19707
gen 19708
gen 19709
gen 19710
gen 19711
mp 2623 19319 19712
intro 19713
= 17 199
imp 19715 89
all 19716
spec 271 5 4187
mp 619 19718 4187
* 1 133
= 17 19720
imp 19721 89
imp 1176 19722
imp 19723 89
imp 19724 89
all 19725
= 175 342
imp 19727 89
all 19728
imp 19729 89
imp 19730 522
all 19731
all 19732
* 1364 5
s 19734
= 340 19735
imp 19736 89
all 19737
imp 19738 89
* 1 19735
+ 19740 133
= 17 19741
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
imp 19739 19746
imp 19747 89
imp 19748 89
imp 19733 19749
imp 19750 89
imp 19751 89
imp 442 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 448 1162
all 19761
all 19762
imp 19763 490
imp 19764 89
imp 19765 89
imp 442 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 505 19675
all 19775
all 19776
imp 19777 541
imp 19778 89
imp 19779 89
imp 442 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
= 5 6445
imp 19789 89
imp 19788 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19774 19795
imp 448 19675
all 19797
all 19798
imp 19799 490
imp 19800 89
imp 19801 89
imp 442 19802
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
s 10761
+ 19811 1
= 19812 455
imp 19813 89
all 19814
imp 19815 89
+ 460 10761
= 133 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19816 19822
imp 19823 89
imp 320 19824
imp 505 19825
all 19826
all 19827
imp 19828 541
imp 19829 89
imp 19830 89
imp 442 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
= 5 11015
imp 19840 89
imp 19839 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 19810 19846
all 19847
spec 563 118 4187
spec 19848 1 19849
spec 19796 5 19850
imp 893 1162
all 19852
all 19853
imp 19854 6696
imp 19855 89
imp 19856 89
imp 442 19857
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
subst 19865 17 199 4187 4187
mp 19760 19851 19866
= 6368 118
imp 19868 89
all 19869
imp 19870 89
+ 1755 1
= 19872 118
imp 19873 89
all 19874
imp 19875 89
= 6368 1755
imp 19877 89
all 19878
imp 19879 89
= 6314 2239
imp 19881 89
all 19882
imp 19883 89
+ 2239 1
= 19885 5
imp 19886 89
all 19887
imp 19888 89
imp 19889 6318
imp 19884 19890
= 1496 17
imp 19892 89
all 19893
imp 19894 89
imp 114 6348
imp 19895 19896
all 19897
spec 131 133 4187
spec 19898 3056 19899
spec 19891 17 19900
= 133 3056
= 341 1
imp 19903 6318
spec 116 133 4187
spec 19904 3056 19905
= 1 1755
refl 3056
law 19908
subst 19907 3056 133 6423 19909
mp 19902 19906 19910
mp 19880 19901 19911
+ 1075 1
= 19913 118
imp 19914 89
all 19915
imp 19916 89
= 19872 1075
imp 19918 89
all 19919
imp 19920 89
* 17 443
= 19885 19922
imp 19923 89
all 19924
imp 19925 89
+ 19922 1
= 19927 5
imp 19928 89
all 19929
imp 19930 89
imp 19931 19889
imp 19926 19932
+ 2108 1
= 19934 17
imp 19935 89
all 19936
imp 19937 89
= 19934 5
imp 19939 89
all 19940
imp 19941 89
imp 114 19942
imp 19938 19943
all 19944
spec 131 3056 4187
spec 19945 19720 19946
spec 19933 17 19947
= 6368 341
imp 19949 89
all 19950
imp 19951 89
= 19885 69
imp 19953 89
all 19954
imp 19955 89
imp 6318 19956
imp 619 19957
spec 17645 1 17646
spec 17644 133 19959
spec 19958 133 19960
imp 19788 270
imp 631 19825
all 19963
all 19964
imp 19965 649
imp 19966 89
imp 19967 89
imp 442 19968
imp 19969 89
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
all 19974
imp 19975 89
imp 19976 270
all 19977
spec 664 133 4187
mp 2767 19979 4187
spec 19978 5 19980
spec 19962 1 19981
mp 1176 19982 4187
mp 270 19961 19983
spec 92 133 4187
mp 19952 19984 19985
mp 19921 19948 19986
= 19720 17
= 1075 1
imp 19989 19931
spec 116 19720 4187
spec 19990 17 19991
subst 6461 17 19720 4187 6463
mp 19988 19992 19993
mp 19917 19987 19994
mp 19876 19912 19995
intro 19996
mp 19721 4187 4187
intro 19998
intro 19999
mp 19723 4187 20000
intro 20001
dne 20002
mp 19721 19997 20003
intro 20004
mp 1176 4187 4187
intro 20006
intro 20007
mp 19723 4187 20008
intro 20009
dne 20010
mp 1176 20005 20011
intro 20012
mp 19724 20013 4187
mp 19871 4187 20014
intro 20015
gen 20016
mp 19726 19867 20017
intro 20018
dne 20019
mp 19488 4187 20020
intro 20021
gen 20022
mp 19717 19719 20023
intro 20024
dne 20025
intro 20026
intro 20027
intro 20028
gen 20029
gen 20030
gen 20031
mp 2601 19714 20032
intro 20033
= 473 1388
imp 20035 89
all 20036
imp 20037 89
= 1902 17996
imp 20039 89
all 20040
imp 20041 89
+ 18001 234
= 1009 20043
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
imp 20042 20048
imp 20049 89
imp 20050 541
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
* 5 1986
s 20059
+ 20060 1
= 20061 455
imp 20062 89
all 20063
imp 20064 89
+ 460 20059
= 133 20066
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20065 20071
imp 20072 89
imp 320 20073
imp 2904 20074
all 20075
all 20076
= 340 2909
imp 20078 89
all 20079
imp 20080 89
+ 2914 133
= 17 20082
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
imp 20081 20087
imp 20088 89
imp 20089 89
imp 20077 20090
imp 20091 89
imp 20092 89
imp 442 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
+ 133 1296
* 20102 20102
+ 20103 133
+ 51 20104
* 20105 20105
+ 20106 51
+ 1 20107
* 20108 20108
+ 20109 1
= 17 20110
imp 20111 89
imp 1290 20112
imp 20113 89
imp 20114 89
imp 20101 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20058 20123
imp 20038 20124
imp 2374 20125
= 1902 18272
imp 20127 89
all 20128
imp 20129 89
+ 18277 234
= 1225 20131
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
imp 20130 20136
imp 20137 89
imp 20138 649
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
imp 20146 1318
imp 1230 20147
imp 17796 20148
all 20149
= 473 18051
imp 20151 89
all 20152
imp 20153 89
+ 18056 118
= 1009 20155
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
imp 20154 20160
imp 20161 89
imp 1381 3964
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 20162 20171
imp 20172 89
imp 20173 89
imp 18049 20174
imp 20175 89
imp 20176 89
imp 18009 20177
imp 20178 89
imp 20179 89
imp 17994 20180
imp 20181 89
= 1902 4436
imp 20183 89
all 20184
imp 20185 89
+ 4441 234
= 1426 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20186 20192
imp 20193 89
imp 20194 649
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
all 20200
imp 20201 89
imp 20202 3042
imp 3004 20203
imp 20182 20204
all 20205
all 20206
imp 1658 18262
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
= 340 18272
imp 20216 89
all 20217
imp 20218 89
+ 18277 133
= 1225 20220
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
imp 20219 20225
imp 20226 89
= 473 18364
imp 20228 89
all 20229
imp 20230 89
+ 18369 118
= 1225 20232
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 20231 20237
imp 20238 89
imp 1381 18381
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 20239 20248
imp 20249 89
imp 20250 89
imp 18362 20251
imp 20252 89
imp 20253 89
imp 20227 20254
imp 20255 89
imp 20256 89
imp 20215 20257
imp 20258 89
= 1902 4610
imp 20260 89
all 20261
imp 20262 89
+ 4615 234
= 1422 20264
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
imp 20263 20269
imp 20270 89
imp 20271 649
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 1741
imp 1703 20280
imp 20259 20281
all 20282
all 20283
all 20284
imp 1658 4425
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
= 1426 1762
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 1760 20298
imp 20299 89
= 1424 1781
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
imp 1779 20305
imp 20306 89
= 1424 1796
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
imp 1794 20312
imp 20313 89
imp 20314 4525
imp 20307 20315
imp 4453 20316
all 20317
all 20318
all 20319
* 1699 341
s 20321
= 473 20322
imp 20323 89
all 20324
imp 20325 89
* 1 20322
+ 20327 118
= 1426 20328
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
imp 20326 20333
imp 20334 89
imp 1381 4551
imp 20336 89
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
imp 20335 20344
imp 20345 89
imp 20346 89
imp 20320 20347
imp 20348 89
imp 20349 89
imp 20300 20350
imp 20351 89
imp 20352 89
imp 20293 20353
imp 20354 89
= 1475 2115
imp 20356 89
all 20357
imp 20358 89
imp 20359 89
imp 2113 20360
imp 20361 89
imp 20362 649
imp 20363 89
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 2224
imp 2185 20371
imp 20355 20372
all 20373
all 20374
all 20375
all 20376
imp 1658 4599
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
imp 1803 4699
imp 1788 20386
imp 4627 20387
all 20388
all 20389
all 20390
* 1476 341
s 20392
= 473 20393
imp 20394 89
all 20395
imp 20396 89
* 1 20393
+ 20398 118
= 443 20399
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 20397 20404
imp 20405 89
imp 1381 4724
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
imp 20406 20415
imp 20416 89
imp 20417 89
imp 20391 20418
imp 20419 89
imp 20420 89
imp 1769 20421
imp 20422 89
imp 20423 89
imp 20385 20424
imp 20425 89
imp 2130 3670
imp 3632 20427
imp 20426 20428
all 20429
all 20430
all 20431
all 20432
all 20433
imp 1658 4868
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 1803 4965
imp 1788 20443
imp 1773 20444
all 20445
all 20446
all 20447
imp 1381 4990
imp 20449 89
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
imp 1867 20457
imp 20458 89
imp 20459 89
imp 20448 20460
imp 20461 89
imp 20462 89
imp 1769 20463
imp 20464 89
imp 20465 89
imp 20442 20466
imp 20467 89
imp 2130 3899
imp 1387 20469
imp 20468 20470
all 20471
all 20472
all 20473
all 20474
all 20475
all 20476
imp 1703 5062
all 20478
all 20479
imp 20480 89
imp 1658 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20489 1889
imp 20490 89
imp 2130 4090
imp 2107 20492
imp 20491 20493
all 20494
all 20495
all 20496
all 20497
all 20498
all 20499
all 20500
mp 2180 4187 4187
intro 20502
intro 20503
mp 2575 19290 20504
intro 20505
dne 20506
spec 2179 506 20507
spec 20501 449 20508
spec 20477 443 20509
spec 20434 341 20510
spec 20377 133 20511
spec 20285 118 20512
spec 20207 17 20513
spec 20150 5 20514
spec 20126 1 20515
intro 20516
gen 20517
gen 20518
gen 20519
gen 20520
gen 20521
gen 20522
gen 20523
gen 20524
gen 20525
mp 2595 20034 20526
intro 20527
+ 506 444
= 175 20529
imp 20530 89
all 20531
imp 20532 89
imp 20533 1162
all 20534
all 20535
+ 443 339
s 20537
* 20538 5
s 20539
= 1187 20540
imp 20541 89
all 20542
imp 20543 89
* 1 20540
+ 20545 1185
= 17 20546
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
imp 20544 20551
imp 20552 89
imp 20553 89
imp 20536 20554
imp 20555 89
imp 20556 89
imp 442 20557
imp 20558 89
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
imp 19774 20565
all 20566
imp 1218 20567
all 20568
imp 568 522
all 20570
all 20571
imp 20572 600
imp 20573 89
imp 20574 89
imp 442 20575
imp 20576 89
imp 20577 89
all 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
+ 449 0
= 175 20584
imp 20585 89
all 20586
imp 20587 89
imp 20588 522
all 20589
all 20590
* 133 118
s 20592
+ 20593 1
+ 341 0
s 20595
* 20596 5
s 20597
= 20594 20598
imp 20599 89
all 20600
imp 20601 89
* 1 20598
+ 20603 20592
= 17 20604
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
imp 20602 20609
imp 20610 89
imp 20611 89
imp 20591 20612
imp 20613 89
imp 20614 89
imp 442 20615
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20583 20623
all 20624
ind 1218
+ 506 0
= 175 20627
imp 20628 89
all 20629
imp 20630 89
imp 20631 1162
all 20632
all 20633
+ 443 0
s 20635
* 20636 5
s 20637
= 473 20638
imp 20639 89
all 20640
imp 20641 89
* 1 20638
+ 20643 118
= 17 20644
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 20642 20649
imp 20650 89
imp 20651 89
imp 20634 20652
imp 20653 89
imp 20654 89
imp 442 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
= 1 69
= 70 17
imp 568 1162
all 20666
all 20667
imp 20668 600
imp 20669 89
imp 20670 89
imp 442 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 20676 89
all 20677
imp 20678 89
imp 20679 612
spec 614 118 4187
spec 20680 1 20681
mp 20583 20682 4187
subst 6481 1 51 20683 6483
spec 53 5 4187
subst 20665 51 1 20684 20685
refl 59
law 20687
subst 20664 59 5 20686 20688
+ 17 0
+ 118 0
= 1 20691
add0 17
law 20693
refl 20690
law 20695
subst 20692 20690 17 20694 20696
subst 19865 17 20690 20697 4187
subst 20663 5 59 20689 20698
intro 20699
gen 20700
mp 20625 20626 20701
imp 1895 19675
all 20703
all 20704
* 2379 5
s 20706
= 473 20707
imp 20708 89
all 20709
imp 20710 89
* 1 20707
+ 20712 118
= 17 20713
imp 20714 89
all 20715
imp 20716 89
imp 20717 89
imp 20711 20718
imp 20719 89
imp 20720 89
imp 20705 20721
imp 20722 89
imp 20723 89
imp 442 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 1234 19825
all 20733
all 20734
imp 20735 19646
imp 20736 89
imp 20737 89
imp 442 20738
imp 20739 89
imp 20740 89
all 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
imp 20746 19841
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20732 20751
imp 448 19825
all 20753
all 20754
imp 20755 490
imp 20756 89
imp 20757 89
imp 442 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
* 5 1422
s 20767
+ 20768 1
= 20769 455
imp 20770 89
all 20771
imp 20772 89
+ 460 20767
= 133 20774
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
imp 20773 20779
imp 20780 89
imp 320 20781
imp 505 20782
all 20783
all 20784
imp 20785 541
imp 20786 89
imp 20787 89
imp 442 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
* 1 449
= 5 20797
imp 20798 89
imp 20796 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20766 20804
all 20805
spec 563 133 4187
spec 20806 5 20807
spec 20752 1 20808
mp 19774 20809 4187
+ 1009 1852
= 175 20811
imp 20812 89
all 20813
imp 20814 89
imp 20815 19675
all 20816
all 20817
* 443 133
s 20819
+ 20820 1
+ 449 342
s 20822
* 20823 5
s 20824
= 20821 20825
imp 20826 89
all 20827
imp 20828 89
* 1 20825
+ 20830 20819
= 17 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20829 20836
imp 20837 89
imp 20838 89
imp 20818 20839
imp 20840 89
imp 20841 89
imp 442 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
+ 1225 1896
= 175 20851
imp 20852 89
all 20853
imp 20854 89
imp 20855 19825
all 20856
all 20857
s 20529
* 20859 5
s 20860
= 473 20861
imp 20862 89
all 20863
imp 20864 89
* 1 20861
+ 20866 118
= 17 20867
imp 20868 89
all 20869
imp 20870 89
imp 20871 89
imp 20865 20872
imp 20873 89
imp 20874 89
imp 20858 20875
imp 20876 89
imp 20877 89
imp 442 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
all 20884
imp 20885 89
* 696 341
* 10686 443
= 20888 1
* 118 6445
* 133 569
* 133 1
= 20891 20892
subst 6341 5 6445 4187 6343
refl 20890
law 20895
subst 20893 6445 5 20894 20896
* 1 1044
= 1 20891
= 20891 1
* 553 341
* 11350 1
* 5 20892
= 20902 20903
spec 85 118 10967
spec 20904 341 20905
= 20888 11015
= 20892 19720
spec 66 118 4187
spec 20908 1 20909
refl 20887
law 20911
subst 20907 696 553 20910 20912
= 1 20888
* 10686 1
* 133 59
= 20915 20916
* 17630 1
* 341 59
= 20918 20919
all 20920
spec 86 118 4187
spec 20921 1 20922
spec 20917 341 20923
subst 20914 20887 20890 20924 20912
subst 20900 20887 20901 20913 20925
subst 20900 20901 20898 20906 20926
subst 20899 20890 20898 20927 20896
subst 20889 20901 20898 20906 20913
subst 20889 20898 20890 20928 20929
subst 20889 20890 154 20897 20930
imp 893 19825
all 20932
all 20933
* 11229 1009
s 20935
+ 20936 1
= 20937 6528
imp 20938 89
all 20939
imp 20940 89
+ 6533 20935
= 17 20942
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
imp 20941 20947
imp 20948 89
imp 20949 89
imp 20934 20950
imp 20951 89
imp 20952 89
imp 442 20953
imp 20954 89
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
s 139
+ 133 174
s 7810
= 20964 1
+ 17 133
+ 51 20966
+ 341 278
= 1 20968
= 20968 1
+ 133 19472
+ 341 19521
= 20972 1
+ 51 139
+ 51 7810
= 20975 266
+ 1 341
= 6368 20977
spec 15 133 4187
spec 20978 17 20979
refl 20974
law 20981
subst 20976 139 20966 20980 20982
+ 341 266
+ 51 6368
= 20984 20985
+ 443 8
+ 5 6314
= 20987 20988
all 20989
spec 34 133 4187
spec 20990 51 20991
spec 20986 17 20992
subst 20973 20974 20967 20983 20993
= 20968 6368
= 278 1
+ 17 51
+ 1 118
= 119 20998
spec 15 17 4187
spec 20999 51 21000
+ 118 51
= 1 21002
= 21002 1
s 20690
s 20691
= 21006 199
refl 21005
law 21008
subst 21007 20690 17 20694 21009
addS 17 0
law 21011
subst 21004 21005 174 21010 21012
refl 20997
law 21014
subst 21003 20997 174 21013 21015
subst 20996 20997 19472 21001 21016
refl 20963
law 21018
subst 20995 174 19472 21017 21019
subst 20970 20971 20967 20994 21020
subst 20969 20963 20967 21021 21019
+ 20966 51
+ 118 341
+ 21024 51
= 21025 1
+ 51 133
+ 17 21027
+ 118 266
+ 51 119
= 21029 21030
+ 133 8
+ 5 134
= 21032 21033
all 21034
spec 34 17 4187
spec 21035 51 21036
spec 21031 133 21037
+ 133 51
+ 17 21039
+ 341 51
+ 118 21041
= 21042 119
spec 20978 51 20979
refl 21040
law 21045
subst 21043 21039 21027 21044 21046
+ 21024 1
+ 118 6368
= 21048 21049
+ 133 5
+ 21051 1
= 21052 21032
all 21053
spec 23 17 4187
spec 21054 133 21055
spec 21050 51 21056
subst 21026 21040 21028 21047 21057
subst 21026 21028 20967 21038 21058
s 20966
= 1 21025
+ 20966 0
s 21062
+ 21024 0
s 21064
= 21065 199
add0 20966
law 21067
refl 21063
law 21069
subst 21066 21062 20966 21068 21070
addS 20966 0
law 21072
subst 21026 21063 21060 21071 21073
refl 21023
law 21075
subst 21061 21023 21060 21074 21076
= 20964 199
refl 20962
law 21079
subst 21078 139 20966 20980 21080
subst 20965 21060 21023 21077 21081
subst 20965 21023 20967 21059 21082
subst 20965 20967 20963 21022 21083
+ 1009 449
= 175 21085
imp 21086 89
all 21087
imp 21088 89
imp 21089 19675
all 21090
all 21091
s 10683
+ 21093 1
+ 449 341
s 21095
* 21096 5
s 21097
= 21094 21098
imp 21099 89
all 21100
imp 21101 89
* 1 21098
+ 21103 10683
= 17 21104
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
imp 21102 21109
imp 21110 89
imp 21111 89
imp 21092 21112
imp 21113 89
imp 21114 89
imp 442 21115
imp 21116 89
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
+ 1225 506
= 175 21124
imp 21125 89
all 21126
imp 21127 89
imp 21128 19825
all 21129
all 21130
s 1177
* 21132 5
s 21133
= 473 21134
imp 21135 89
all 21136
imp 21137 89
* 1 21134
+ 21139 118
= 17 21140
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
imp 21138 21145
imp 21146 89
imp 21147 89
imp 21131 21148
imp 21149 89
imp 21150 89
imp 442 21151
imp 21152 89
imp 21153 89
all 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
s 21124
= 175 21160
imp 21161 89
all 21162
imp 21163 89
imp 21164 19825
all 21165
all 21166
* 118 1009
s 21168
+ 21169 1
s 21132
* 21171 5
s 21172
= 21170 21173
imp 21174 89
all 21175
imp 21176 89
* 1 21173
+ 21178 21168
= 17 21179
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 21177 21184
imp 21185 89
imp 21186 89
imp 21167 21187
imp 21188 89
imp 21189 89
imp 442 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 21159 21198
imp 631 20782
all 21200
all 21201
imp 21202 649
imp 21203 89
imp 21204 89
imp 442 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
imp 448 20782
all 21214
all 21215
* 118 1225
s 21217
+ 21218 1
= 21219 476
imp 21220 89
all 21221
imp 21222 89
+ 481 21217
= 17 21224
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
imp 21223 21229
imp 21230 89
imp 21231 89
imp 21216 21232
imp 21233 89
imp 21234 89
imp 442 21235
imp 21236 89
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 21213 21243
all 21244
spec 1073 341 4187
spec 21245 139 21246
spec 21199 696 21247
* 449 118
s 21249
+ 21250 1
= 21251 21134
imp 21252 89
all 21253
imp 21254 89
+ 21139 21249
= 17 21256
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
imp 21255 21261
imp 21262 89
imp 21263 89
imp 21131 21264
imp 21265 89
imp 21266 89
imp 442 21267
imp 21268 89
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 20746 21275
spec 21276 1 4187
mp 19788 21277 4187
mp 21123 21248 21278
subst 20961 20962 20963 21084 21279
subst 20886 20887 154 20931 21280
intro 21281
mp 19789 4187 4187
intro 21283
intro 21284
mp 19791 4187 21285
intro 21286
dne 21287
mp 19789 21282 21288
intro 21289
mp 19788 4187 4187
intro 21291
intro 21292
mp 19791 4187 21293
intro 21294
dne 21295
mp 19788 21290 21296
intro 21297
mp 19792 21298 4187
mp 20850 4187 21299
intro 21300
gen 21301
mp 19794 20810 21302
intro 21303
dne 21304
intro 21305
gen 21306
intro 21307
gen 21308
mp 20569 20702 21309
intro 21310
gen 21311
gen 21312
gen 21313
mp 1223 20528 21314
intro 21315
imp 501 89
all 21317
imp 21318 89
imp 1144 21319
all 21320
imp 611 89
all 21322
imp 21323 89
ind 1144
spec 21322 51 4187
spec 1105 1 4187
mp 1105 21326 21327
intro 21328
mp 21324 21325 21329
imp 1895 522
all 21331
all 21332
imp 21333 20721
imp 21334 89
imp 21335 89
imp 442 21336
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
* 1 17
spec 21345 21348 4187
* 118 443
s 21350
+ 21351 1
= 21352 20707
imp 21353 89
all 21354
imp 21355 89
+ 20712 21350
= 17 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21356 21362
imp 21363 89
imp 21364 89
imp 21333 21365
imp 21366 89
imp 21367 89
imp 442 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
all 21374
imp 21375 89
imp 552 21376
* 118 449
s 21378
+ 21379 1
= 21380 476
imp 21381 89
all 21382
imp 21383 89
+ 481 21378
= 17 21385
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
imp 21384 21390
imp 21391 89
imp 21392 89
imp 19763 21393
imp 21394 89
imp 21395 89
imp 442 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
imp 21401 89
all 21402
imp 21403 89
imp 1176 21404
all 21405
spec 1073 17 4187
spec 21406 5 21407
spec 21377 1 21408
mp 660 21409 4187
mp 1070 21349 21410
intro 21411
mp 21347 4187 21412
intro 21413
gen 21414
mp 1143 4187 21415
intro 21416
dne 21417
intro 21418
gen 21419
mp 21321 21330 21420
gen 21421
mp 1146 21316 21422
intro 21423
imp 1110 584
all 21425
all 21426
imp 21427 1129
imp 21428 89
imp 21429 89
imp 442 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
* 118 133
s 21439
+ 21440 1
= 21441 1115
imp 21442 89
all 21443
imp 21444 89
+ 1120 21439
= 17 21446
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21445 21451
imp 21452 89
imp 21453 89
imp 21427 21454
imp 21455 89
imp 21456 89
imp 442 21457
imp 21458 89
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 611 21465
spec 1073 1 4187
spec 1072 0 21467
spec 21466 51 21468
mp 1105 21469 21327
subst 21438 55 1 17584 21470
gen 21471
mp 1141 21424 21472
intro 21473
= 51 435
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 433 21479
imp 21480 89
= 51 313
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 302 21486
imp 21487 89
s 11350
+ 21489 1
= 21490 455
imp 21491 89
all 21492
imp 21493 89
+ 460 11350
= 51 21495
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
imp 21494 21500
imp 21501 89
imp 21488 21502
imp 568 21503
all 21504
all 21505
imp 21481 89
imp 21506 21507
imp 21508 89
imp 21509 89
imp 21481 21510
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
spec 1103 51 4187
s 6485
= 427 21517
imp 21518 89
all 21519
imp 21520 89
* 1 21517
+ 21522 51
= 51 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 21521 21528
imp 21529 89
* 174 51
s 21531
= 7 21532
imp 21533 89
all 21534
imp 21535 89
* 1 21532
+ 21537 5
= 51 21538
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
imp 21536 21543
imp 21544 89
s 6331
+ 21546 1
* 453 51
s 21548
= 21547 21549
imp 21550 89
all 21551
imp 21552 89
* 1 21549
+ 21554 6331
= 51 21555
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 21553 21560
imp 21561 89
imp 21545 21562
imp 568 21563
all 21564
all 21565
imp 21530 89
imp 21566 21567
imp 21568 89
imp 21569 89
imp 21530 21570
imp 21571 89
spec 21513 51 4187
+ 426 0
= 21574 21517
spec 21519 0 4187
= 21574 1
= 1 21517
= 21517 1
= 21517 199
refl 21517
law 21581
subst 21580 6485 51 6492 21582
subst 21579 426 6357 6408 21583
subst 21578 21517 6357 21584 21582
+ 6357 0
add0 6357
law 21587
= 21574 19444
refl 21574
law 21590
subst 21589 426 6357 6408 21591
subst 21577 21586 6357 21588 21592
subst 21577 6357 21517 21585 21593
mp 21575 21576 21594
intro 21595
mp 21521 4187 21596
* 0 21517
+ 21598 51
= 51 21599
spec 21525 0 4187
= 1 21599
= 21599 1
+ 0 51
spec 3 51 4187
= 21599 19358
= 21598 1
* 0 6357
spec 49 6357 4187
= 21598 48
refl 21598
law 21611
subst 21610 21517 6357 21584 21612
subst 21607 21608 0 21609 21613
refl 21599
law 21615
subst 21606 21598 0 21614 21616
subst 21603 21604 51 21605 21617
subst 21602 21599 51 21618 21616
mp 21600 21601 21619
intro 21620
mp 21527 21597 21621
intro 21622
mp 21530 4187 21623
= 175 17
imp 21625 89
all 21626
imp 21627 89
spec 187 5 4187
= 2 17
imp 21630 89
all 21631
imp 21632 89
= 473 0
imp 21634 89
all 21635
imp 21636 89
= 473 5
imp 21638 89
all 21639
imp 21640 89
imp 97 21641
imp 21637 21642
= 340 17
imp 21644 89
all 21645
imp 21646 89
= 340 5
imp 21648 89
all 21649
imp 21650 89
imp 114 21651
imp 21647 21652
all 21653
spec 131 6 4187
spec 21654 0 21655
spec 21643 5 21656
mp 568 21657 4187
spec 97 5 4187
mp 21633 21658 21659
mp 21628 21629 21660
intro 21661
dne 21662
intro 21663
intro 21664
gen 21665
gen 21666
mp 21566 4187 21667
mp 21530 21668 21623
intro 21669
mp 21569 21624 21670
intro 21671
mp 21572 21573 21672
intro 21673
mp 21515 21516 21674
intro 21675
gen 21676
mp 1106 21474 21677
intro 21678
* 133 443
s 21680
+ 21681 1
= 21682 20707
imp 21683 89
all 21684
imp 21685 89
+ 20712 21680
= 17 21687
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
imp 21686 21692
imp 21693 89
imp 21694 89
imp 21333 21695
imp 21696 89
imp 21697 89
imp 442 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 2107 1162
all 21707
all 21708
* 341 449
s 21710
+ 21711 1
* 17805 5
s 21713
= 21712 21714
imp 21715 89
all 21716
imp 21717 89
* 1 21714
+ 21719 21710
= 17 21720
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21718 21725
imp 21726 89
imp 21727 89
imp 21709 21728
imp 21729 89
imp 21730 89
imp 442 21731
imp 21732 89
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 1576 320
imp 2107 21740
all 21741
all 21742
imp 21743 89
imp 21727 21744
imp 21745 89
imp 21746 89
all 21747
imp 21748 89
imp 21749 89
all 21750
* 18089 5
s 21752
= 473 21753
imp 21754 89
all 21755
imp 21756 89
* 1 21753
+ 21758 118
= 17 21759
imp 21760 89
all 21761
imp 21762 89
imp 21763 89
imp 21757 21764
imp 21765 89
imp 908 320
imp 2378 21767
all 21768
all 21769
imp 21770 89
imp 21766 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
* 17 133
= 1009 978
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
imp 976 21785
imp 21786 89
imp 21787 320
imp 631 21788
all 21789
all 21790
imp 21791 89
imp 648 21792
imp 21793 89
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
all 21800
all 21801
spec 1001 5 4187
spec 21802 1 21803
spec 999 278 21804
spec 21779 21780 21805
imp 2378 19675
all 21807
all 21808
* 443 506
s 21810
+ 21811 1
= 21812 21753
imp 21813 89
all 21814
imp 21815 89
+ 21758 21810
= 17 21817
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
imp 21816 21822
imp 21823 89
imp 21824 89
imp 21809 21825
imp 21826 89
imp 21827 89
imp 442 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 1230 19825
all 21837
all 21838
* 449 1009
s 21840
+ 21841 1
* 4205 5
s 21843
= 21842 21844
imp 21845 89
all 21846
imp 21847 89
* 1 21844
+ 21849 21840
= 17 21850
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 21848 21855
imp 21856 89
imp 21857 89
imp 21839 21858
imp 21859 89
imp 21860 89
imp 442 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
= 118 435
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 433 21874
imp 21875 89
= 341 313
imp 21877 89
all 21878
imp 21879 89
imp 21880 89
imp 302 21881
imp 21882 89
= 341 19667
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
imp 19666 21888
imp 21889 89
imp 21883 21890
imp 2378 21891
all 21892
all 21893
= 118 21817
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
imp 21816 21899
imp 21900 89
imp 21901 89
imp 21894 21902
imp 21903 89
imp 21904 89
imp 21876 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
spec 21867 5 4187
spec 21908 1 4187
= 427 2656
imp 21913 89
all 21914
imp 21915 89
+ 2661 51
= 133 21917
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
imp 21916 21922
imp 21923 89
= 266 444
imp 21925 89
all 21926
imp 21927 89
= 266 1852
imp 21929 89
all 21930
imp 21931 89
= 7 3057
imp 21933 89
all 21934
imp 21935 89
+ 3062 5
= 341 21937
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
imp 21936 21942
imp 21943 89
imp 21944 1346
imp 21932 21945
spec 21742 0 4187
spec 21946 51 21947
spec 276 341 4187
mp 21928 21948 21949
mp 21924 21950 4187
mp 442 4187 21951
= 5 449
imp 21953 89
* 453 341
s 21955
= 1149 21956
imp 21957 89
all 21958
imp 21959 89
* 1 21956
+ 21961 1147
= 443 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21960 21967
imp 21968 89
+ 453 1
= 21970 1896
imp 21971 89
all 21972
imp 21973 89
+ 1364 1
= 21975 1388
imp 21976 89
all 21977
imp 21978 89
* 1364 133
s 21980
= 7 21981
imp 21982 89
all 21983
imp 21984 89
* 1 21981
+ 21986 5
= 341 21987
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
imp 21985 21992
imp 21993 89
imp 2699 21994
imp 21979 21995
* 1 506
imp 985 1576
imp 1230 21998
all 21999
spec 22000 6 4187
spec 21996 21997 22001
= 21975 6
imp 22003 89
all 22004
imp 22005 89
imp 21641 22006
spec 181 6 4187
spec 22007 449 22008
mp 1234 22009 4187
mp 21974 22002 22010
= 7 2671
imp 22012 89
all 22013
imp 22014 89
+ 2676 5
= 449 22016
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
imp 22015 22021
imp 22022 89
= 19662 2686
imp 22024 89
all 22025
imp 22026 89
+ 2691 11215
= 449 22028
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
imp 22027 22033
imp 22034 89
imp 22023 22035
imp 3074 22036
* 453 449
s 22038
= 19812 22039
imp 22040 89
all 22041
imp 22042 89
* 1 22039
+ 22044 10761
= 506 22045
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 22043 22050
imp 22051 89
imp 985 22052
imp 2854 22053
all 22054
spec 22055 5 4187
spec 22037 1 22056
mp 1234 22057 4187
all 22000
imp 3004 1019
all 22060
all 22061
imp 418 22023
imp 20038 22063
imp 22062 22064
* 174 1009
s 22066
= 7 22067
imp 22068 89
all 22069
imp 22070 89
* 1 22067
+ 22072 5
= 1225 22073
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
imp 22071 22078
imp 22079 89
imp 22080 985
imp 1703 22081
all 22082
all 22083
imp 1576 985
imp 1230 22085
imp 22084 22086
all 22087
* 174 1225
s 22089
= 7 22090
imp 22091 89
all 22092
imp 22093 89
* 1 22090
+ 22095 5
= 1426 22096
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 22094 22101
imp 22102 89
imp 22103 1018
imp 893 22104
all 22105
all 22106
imp 908 1018
imp 1026 22108
imp 22107 22109
all 22110
all 22111
* 174 1426
s 22113
= 7 22114
imp 22115 89
all 22116
imp 22117 89
* 1 22114
+ 22119 5
= 1422 22120
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 22118 22125
imp 22126 89
= 1225 901
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
imp 899 22132
imp 22133 89
imp 22127 22134
imp 893 22135
all 22136
all 22137
= 506 949
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 947 22143
imp 22144 89
imp 22145 22080
imp 1026 22146
imp 22138 22147
all 22148
all 22149
all 22150
* 174 1422
s 22152
= 7 22153
imp 22154 89
all 22155
imp 22156 89
* 1 22153
+ 22158 5
= 1475 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 22157 22164
imp 22165 89
imp 22166 908
imp 893 22167
all 22168
all 22169
imp 1033 22103
imp 1026 22171
imp 22170 22172
all 22173
all 22174
all 22175
all 22176
= 1424 1011
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
imp 1008 22182
imp 22183 89
imp 22184 908
imp 893 22185
all 22186
all 22187
= 1422 901
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 899 22193
imp 22194 89
imp 1033 22195
imp 1026 22196
imp 22188 22197
all 22198
all 22199
all 22200
all 22201
all 22202
spec 1042 341 4187
spec 22203 133 22204
spec 22177 118 22205
spec 22151 17 22206
spec 22112 1852 22207
spec 22088 5 22208
spec 22065 1 22209
mp 22059 22210 4187
mp 2107 22211 4187
mp 320 22212 4187
mp 1576 22058 22213
mp 21969 22011 22214
intro 22215
= 25 506
imp 22217 89
all 22218
imp 22219 89
imp 258 21641
imp 127 22221
spec 216 5 4187
spec 22222 449 22223
= 473 6
imp 22225 89
all 22226
imp 22227 89
imp 22228 127
spec 710 5 4187
spec 22229 449 22230
mp 2107 22231 4187
mp 22220 22224 22232
mp 21954 22233 4187
mp 1234 22216 22234
mp 1161 4187 22235
intro 22236
* 17 1225
s 22238
+ 22239 1
s 6
* 22241 133
s 22242
= 22240 22243
imp 22244 89
all 22245
imp 22246 89
* 1 22243
+ 22248 22238
= 341 22249
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
imp 22247 22254
imp 22255 89
subst 6341 5 449 4187 6343
* 8485 133
s 22258
= 19662 22259
imp 22260 89
all 22261
imp 22262 89
* 1 22259
+ 22264 11215
= 341 22265
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
imp 22263 22270
imp 22271 89
= 133 3500
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
imp 3498 22277
imp 22278 89
= 2754 3494
imp 22280 89
all 22281
imp 22282 89
+ 3499 449
= 133 22284
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
imp 22283 22289
imp 22290 89
* 1388 133
s 22292
= 2745 22293
imp 22294 89
all 22295
imp 22296 89
* 1 22293
+ 22298 506
= 341 22299
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
imp 22297 22304
imp 22305 89
= 7 22293
imp 22307 89
all 22308
imp 22309 89
+ 22298 5
= 341 22311
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 22310 22316
imp 22317 89
imp 22318 6269
imp 22306 22319
* 1226 341
s 22321
= 175 22322
imp 22323 89
all 22324
imp 22325 89
* 1 22322
+ 22327 17
= 443 22328
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
imp 22326 22333
imp 22334 89
= 7 22322
imp 22336 89
all 22337
imp 22338 89
+ 22327 5
= 443 22340
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
imp 22339 22345
imp 22346 89
imp 22347 110
imp 22335 22348
all 22349
imp 22023 110
imp 2684 22351
all 22352
all 22353
= 506 399
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
imp 397 22359
imp 22360 89
= 506 411
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 410 22366
imp 22367 89
imp 22368 110
imp 22361 22369
all 22370
all 22371
all 22372
spec 424 118 4187
spec 22373 17 22374
spec 22354 449 22375
spec 22350 443 22376
spec 22320 1 22377
* 1896 341
s 22379
= 2754 22380
imp 22381 89
all 22382
imp 22383 89
* 1 22380
+ 22385 449
= 443 22386
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
imp 22384 22391
imp 22392 89
= 2745 1896
imp 22394 89
all 22395
imp 22396 89
= 4434 1388
imp 22398 89
all 22399
imp 22400 89
* 1388 443
s 22402
= 7 22403
imp 22404 89
all 22405
imp 22406 89
* 1 22403
+ 22408 5
= 449 22409
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
imp 22407 22414
imp 22415 89
imp 22416 22318
imp 22401 22417
spec 22000 449 4187
spec 22418 443 22419
spec 92 1852 4187
mp 22397 22420 22421
mp 22393 22422 4187
mp 22291 22378 22423
= 175 822
imp 22425 89
all 22426
imp 22427 89
* 1 822
+ 22429 17
= 341 22430
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
imp 22428 22435
imp 22436 89
subst 22437 5 449 4187 4187
mp 22279 22424 22438
subst 22272 443 1 22439 4187
subst 22256 449 5 22257 22440
mp 1161 4187 22441
intro 22442
mp 21954 22237 22443
intro 22444
dne 22445
intro 22446
intro 22447
gen 22448
gen 22449
mp 21709 4187 22450
mp 21727 22451 4187
intro 22452
mp 21730 21952 22453
intro 22454
mp 21733 21912 22455
intro 22456
mp 21910 21911 22457
intro 22458
intro 22459
mp 21743 4187 4187
intro 22461
intro 22462
mp 21745 4187 22463
intro 22464
dne 22465
mp 21743 22460 22466
intro 22467
mp 21727 4187 4187
intro 22469
intro 22470
mp 21745 4187 22471
intro 22472
dne 22473
mp 21727 22468 22474
intro 22475
mp 21746 22476 4187
mp 21869 4187 22477
intro 22478
gen 22479
mp 21748 4187 22480
intro 22481
dne 22482
mp 21836 4187 22483
intro 22484
gen 22485
mp 21751 21806 22486
intro 22487
dne 22488
intro 22489
mp 648 4187 4187
intro 22491
intro 22492
mp 650 4187 22493
intro 22494
dne 22495
mp 648 22490 22496
intro 22497
mp 634 4187 4187
intro 22499
intro 22500
mp 650 4187 22501
intro 22502
dne 22503
mp 634 22498 22504
intro 22505
mp 651 4187 4187
intro 22507
intro 22508
mp 653 4187 22509
intro 22510
dne 22511
mp 651 22506 22512
intro 22513
mp 442 4187 4187
intro 22515
intro 22516
mp 653 4187 22517
intro 22518
dne 22519
mp 442 22514 22520
intro 22521
mp 654 22522 4187
mp 21739 4187 22523
intro 22524
gen 22525
mp 656 4187 22526
intro 22527
dne 22528
mp 21706 4187 22529
intro 22530
gen 22531
mp 659 4187 22532
intro 22533
dne 22534
intro 22535
gen 22536
gen 22537
gen 22538
mp 1074 21679 22539
intro 22540
= 7 3076
imp 22542 89
all 22543
imp 22544 89
+ 3081 5
= 506 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22545 22551
imp 22552 89
imp 22553 89
all 22554
imp 1018 89
all 22556
imp 22557 89
= 1225 313
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
imp 302 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
all 22568
spec 330 443 4187
spec 22569 341 22570
spec 22558 5 22571
* 339 506
s 22573
= 7 22574
imp 22575 89
all 22576
imp 22577 89
* 1 22574
+ 22579 5
= 1009 22580
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
imp 22578 22585
imp 22586 89
= 7 781
imp 22588 89
all 22589
imp 22590 89
+ 1355 5
= 443 22592
imp 22593 89
all 22594
imp 22595 89
imp 22596 89
imp 22591 22597
imp 22598 89
* 339 443
s 22600
= 175 22601
imp 22602 89
all 22603
imp 22604 89
* 1 22601
+ 22606 17
= 449 22607
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
imp 22605 22612
imp 22613 89
= 7 22601
imp 22615 89
all 22616
imp 22617 89
+ 22606 5
= 449 22619
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
imp 22618 22624
imp 22625 89
imp 22626 110
imp 22614 22627
* 342 449
s 22629
= 175 22630
imp 22631 89
all 22632
imp 22633 89
* 1 22630
+ 22635 17
= 506 22636
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
imp 22634 22641
imp 22642 89
= 7 22630
imp 22644 89
all 22645
imp 22646 89
+ 22635 5
= 506 22648
imp 22649 89
all 22650
imp 22651 89
imp 22652 89
imp 22647 22653
imp 22654 89
imp 22655 110
imp 22643 22656
all 22657
= 7 1775
imp 22659 89
all 22660
imp 22661 89
+ 1780 5
= 1009 22663
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
imp 22662 22668
imp 22669 89
imp 22670 110
imp 1788 22671
all 22672
all 22673
= 1225 399
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 397 22679
imp 22680 89
= 1225 411
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 410 22686
imp 22687 89
imp 22688 110
imp 22681 22689
all 22690
all 22691
all 22692
spec 424 341 4187
spec 22693 133 22694
spec 22674 17 22695
spec 22658 1 22696
spec 22628 5 22697
= 473 133
imp 22699 89
all 22700
imp 22701 89
= 340 341
imp 22703 89
all 22704
imp 22705 89
imp 22587 22626
imp 22706 22707
imp 631 22081
all 22709
spec 22710 17 4187
spec 22708 1 22711
mp 22702 22712 4187
mp 22553 22713 4187
mp 22599 22698 22714
mp 1363 22715 4187
subst 22587 1 5 22716 4187
mp 3089 4187 22717
intro 22718
gen 22719
mp 22555 22572 22720
intro 22721
dne 22722
intro 22723
intro 22724
intro 22725
gen 22726
gen 22727
gen 22728
gen 22729
gen 22730
gen 22731
gen 22732
mp 1043 22541 22733
intro 22734
imp 765 726
imp 270 22736
all 22737
+ 341 17
+ 22739 1
= 22740 5
imp 22741 89
all 22742
imp 22743 89
imp 22744 89
imp 22738 22745
imp 22746 89
imp 22747 89
imp 270 22748
imp 22749 89
imp 22750 89
all 22751
+ 443 118
+ 22753 1
= 22754 5
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
imp 729 22759
imp 22760 89
imp 22761 89
imp 270 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
spec 739 119 4187
spec 22767 5 22768
imp 1018 320
imp 505 22770
all 22771
all 22772
imp 22773 89
imp 677 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
imp 985 956
imp 631 22783
all 22784
all 22785
imp 22786 89
all 22787
imp 6309 726
imp 270 22789
all 22790
imp 1018 956
imp 505 22792
all 22793
all 22794
imp 22795 89
all 22796
imp 22797 89
imp 6318 22798
imp 22791 22799
imp 270 22800
imp 22080 956
imp 893 22802
all 22803
all 22804
imp 22805 89
all 22806
imp 22807 89
imp 6348 22808
imp 729 22809
imp 270 22810
all 22811
= 10439 5
imp 22813 89
all 22814
imp 22815 89
= 1426 901
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
imp 899 22821
imp 22822 89
imp 22823 956
imp 893 22824
all 22825
all 22826
imp 22827 89
all 22828
imp 22829 89
imp 22816 22830
imp 729 22831
imp 270 22832
all 22833
all 22834
spec 969 133 4187
spec 22835 118 22836
spec 22812 17 22837
spec 22801 1 22838
mp 270 22839 4187
mp 22738 22840 4187
= 6368 22739
imp 22842 89
all 22843
imp 22844 89
= 6314 22753
imp 22846 89
all 22847
imp 22848 89
imp 22758 6318
imp 22849 22850
spec 19898 21051 19899
spec 22851 1 22852
= 21051 21051
spec 22843 5 4187
refl 21051
law 22856
mp 22854 22855 22857
intro 22858
mp 22845 22853 22859
mp 22744 22860 4187
mp 11308 22841 22861
= 2238 1256
imp 22863 89
all 22864
imp 22865 89
+ 1261 341
= 17 22867
imp 22868 89
all 22869
imp 22870 89
imp 22871 89
imp 22866 22872
imp 22873 89
imp 22080 320
imp 1234 22875
all 22876
all 22877
imp 22878 89
imp 22874 22879
imp 22880 89
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
all 22885
imp 22886 89
= 340 2707
imp 22888 89
all 22889
imp 22890 89
+ 2712 133
= 5 22892
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
imp 22891 22897
imp 22898 89
= 133 1569
imp 22900 89
all 22901
imp 22902 89
imp 22903 89
imp 1567 22904
imp 22905 89
= 118 1569
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
imp 1567 22911
imp 22912 89
imp 22906 22913
imp 505 22914
all 22915
all 22916
imp 22917 89
imp 22899 22918
imp 22919 89
imp 22920 89
all 22921
imp 6309 813
imp 270 22923
all 22924
= 8 443
imp 22926 89
all 22927
imp 22928 89
imp 22929 879
imp 270 22930
all 22931
= 175 3153
imp 22933 89
all 22934
imp 22935 89
+ 3158 17
= 5 22937
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
imp 22936 22942
imp 22943 89
= 341 901
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
imp 899 22949
imp 22950 89
imp 22951 915
imp 1234 22952
all 22953
all 22954
imp 22955 89
imp 22944 22956
imp 22957 89
imp 22958 89
all 22959
imp 22960 89
imp 722 22961
imp 22932 22962
imp 875 22963
imp 722 769
imp 270 22965
all 22966
= 5 1356
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
imp 1354 22972
imp 22973 89
= 443 978
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
imp 976 22979
imp 22980 89
= 118 978
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 976 22986
imp 22987 89
imp 22981 22988
imp 893 22989
all 22990
all 22991
imp 22992 89
imp 22974 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
imp 765 22998
imp 22967 22999
imp 761 23000
all 23001
spec 931 1 4187
spec 930 5 23003
spec 23002 118 23004
spec 22964 17 23005
mp 619 23006 4187
mp 22925 23007 4187
= 22754 17
imp 23009 89
all 23010
imp 23011 89
= 119 22753
imp 23013 89
all 23014
imp 23015 89
+ 449 133
= 134 23017
imp 23018 89
all 23019
imp 23020 89
+ 23017 1
= 23022 5
imp 23023 89
all 23024
imp 23025 89
imp 23026 941
imp 23021 23027
= 6368 17
imp 23029 89
all 23030
imp 23031 89
imp 114 11308
imp 23032 23033
all 23034
spec 131 17 4187
spec 23035 22739 23036
spec 23028 5 23037
+ 17 341
= 23039 22739
spec 23014 341 4187
spec 20999 341 21000
mp 23040 23041 23042
intro 23043
mp 23016 23038 23044
mp 23012 23045 4187
mp 123 23008 23046
= 2792 2909
imp 23048 89
all 23049
imp 23050 89
+ 2914 443
= 17 23052
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
imp 23051 23057
imp 23058 89
imp 22103 320
imp 2904 23060
all 23061
all 23062
imp 23063 89
imp 23059 23064
imp 23065 89
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
all 23070
imp 23071 89
spec 23070 1 4187
imp 1018 22913
imp 505 23074
all 23075
all 23076
imp 23077 89
imp 22899 23078
imp 23079 89
spec 22882 17 4187
mp 22899 4187 4187
= 341 22016
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
imp 22015 23087
imp 23088 89
= 133 22016
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
imp 22015 23094
imp 23095 89
imp 23089 23096
imp 1350 23097
= 341 978
imp 23099 89
all 23100
imp 23101 89
imp 23102 89
imp 976 23103
imp 23104 89
imp 22981 23105
imp 2904 23106
all 23107
spec 23108 5 4187
spec 23098 1 23109
mp 505 23110 4187
= 7 2259
imp 23112 89
all 23113
imp 23114 89
+ 2264 5
= 1225 23116
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
imp 23115 23121
imp 23122 89
imp 23123 23089
imp 1350 23124
imp 22103 22981
imp 2904 23126
all 23127
spec 23128 5 4187
spec 23125 1 23129
mp 505 23130 4187
mp 1018 23131 4187
mp 22906 23111 23132
intro 23133
intro 23134
gen 23135
gen 23136
mp 23077 23082 23137
intro 23138
mp 23080 23081 23139
intro 23140
mp 22884 23073 23141
intro 23142
intro 23143
mp 22917 4187 4187
intro 23145
intro 23146
mp 22919 4187 23147
intro 23148
dne 23149
mp 22917 23144 23150
intro 23151
intro 23082
intro 23153
mp 22919 4187 23154
intro 23155
dne 23156
mp 22899 23152 23157
intro 23158
mp 22920 23159 4187
mp 23072 4187 23160
intro 23161
gen 23162
mp 22922 23047 23163
intro 23164
dne 23165
mp 22887 4187 23166
intro 23167
gen 23168
mp 22788 22862 23169
intro 23170
dne 23171
intro 23172
mp 22744 4187 4187
intro 23174
intro 23175
mp 22746 4187 23176
intro 23177
dne 23178
mp 22744 23173 23179
intro 23180
mp 22738 4187 4187
intro 23182
intro 23183
mp 22746 4187 23184
intro 23185
dne 23186
mp 22738 23181 23187
intro 23188
mp 22747 4187 4187
intro 23190
intro 23191
mp 22749 4187 23192
intro 23193
dne 23194
mp 22747 23189 23195
intro 23196
mp 22749 4187 7063
intro 23198
dne 23199
mp 270 23197 23200
intro 23201
mp 22750 23202 4187
mp 22782 4187 23203
intro 23204
gen 23205
mp 22752 22769 23206
intro 23207
dne 23208
gen 23209
gen 23210
gen 23211
gen 23212
mp 1002 22735 23213
intro 23214
= 175 133
imp 23216 89
all 23217
imp 23218 89
imp 985 22913
imp 23219 23220
all 23221
all 23222
imp 23223 89
all 23224
imp 23225 89
imp 722 23226
all 23227
spec 23227 5 4187
spec 92 5 4187
mp 19419 23229 23230
intro 23231
= 175 339
imp 23233 89
all 23234
imp 23235 89
imp 23236 23220
all 23237
all 23238
imp 23239 89
all 23240
imp 23241 89
imp 820 23242
imp 23227 23243
all 23244
imp 568 957
all 23246
all 23247
imp 23248 89
all 23249
imp 23250 89
imp 21633 23251
ind 23227
= 0 313
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
imp 302 23258
imp 23259 89
imp 1576 23260
imp 568 23261
all 23262
all 23263
spec 23249 0 4187
mp 23264 23265 21667
intro 23266
intro 23267
mp 23252 23253 23268
mp 722 4187 4187
imp 1018 915
imp 19730 23271
all 23272
all 23273
imp 23274 89
all 23275
imp 23276 89
imp 22023 89
all 23278
imp 985 89
all 23280
imp 23281 89
= 1009 313
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
imp 302 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
all 23292
spec 330 341 4187
spec 23293 133 23294
spec 23282 5 23295
imp 22080 22988
imp 448 23297
all 23298
all 23299
imp 23300 89
all 23301
imp 23302 89
* 339 341
s 23304
= 175 23305
imp 23306 89
all 23307
imp 23308 89
* 1 23305
+ 23310 17
= 5 23311
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
imp 23309 23316
imp 23317 89
imp 23105 22988
imp 631 23319
all 23320
all 23321
imp 23322 89
imp 23318 23323
imp 23324 89
imp 23325 89
all 23326
= 59 443
imp 23328 89
all 23329
imp 23330 89
imp 6309 23331
imp 270 23332
all 23333
* 342 443
s 23335
= 175 23336
imp 23337 89
all 23338
imp 23339 89
* 1 23336
+ 23341 17
= 5 23342
imp 23343 89
all 23344
imp 23345 89
imp 23346 89
imp 23340 23347
imp 23348 89
= 443 1011
imp 23350 89
all 23351
imp 23352 89
imp 23353 89
imp 1008 23354
imp 23355 89
= 118 1011
imp 23357 89
all 23358
imp 23359 89
imp 23360 89
imp 1008 23361
imp 23362 89
imp 23356 23363
imp 505 23364
all 23365
all 23366
imp 23367 89
imp 23349 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 6309 23373
imp 23334 23374
imp 2767 23375
= 59 449
imp 23377 89
all 23378
imp 23379 89
imp 722 23380
imp 270 23381
all 23382
= 5 3082
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
imp 3080 23388
imp 23389 89
= 449 22073
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
imp 22071 23395
imp 23396 89
= 118 22073
imp 23398 89
all 23399
imp 23400 89
imp 23401 89
imp 22071 23402
imp 23403 89
imp 23397 23404
imp 893 23405
all 23406
all 23407
imp 23408 89
imp 23390 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
imp 22929 23414
imp 23383 23415
imp 2763 23416
all 23417
= 506 901
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
imp 899 23423
imp 23424 89
imp 23425 915
imp 893 23426
all 23427
all 23428
imp 23429 89
imp 889 23430
imp 23431 89
imp 23432 89
all 23433
imp 23434 89
imp 722 23435
imp 882 23436
imp 875 23437
all 23438
all 23439
spec 931 5 4187
spec 23440 118 23441
spec 23418 17 23442
spec 23376 1 23443
mp 761 23444 4187
= 8 449
imp 23446 89
all 23447
imp 23448 89
imp 23449 23331
imp 270 23450
spec 23451 1 4187
mp 270 23452 4187
= 134 443
imp 23454 89
all 23455
imp 23456 89
= 25 341
imp 23458 89
all 23459
imp 23460 89
imp 11308 114
imp 23461 23462
spec 130 118 17577
spec 23463 341 23464
mp 765 23465 4187
mp 23457 23466 4187
mp 22929 23453 23467
intro 23468
intro 23469
gen 23470
mp 772 23445 23471
= 1496 133
imp 23473 89
all 23474
imp 23475 89
imp 22816 114
imp 22220 23477
spec 130 443 17577
spec 23478 118 23479
* 339 449
s 23481
= 7 23482
imp 23483 89
all 23484
imp 23485 89
* 1 23482
+ 23487 5
= 506 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23486 23493
imp 23494 89
= 8 506
imp 23496 89
all 23497
imp 23498 89
imp 23495 23499
= 8 1009
imp 23501 89
all 23502
imp 23503 89
imp 1018 23504
all 23505
= 8 1225
imp 23507 89
all 23508
imp 23509 89
imp 22565 23510
all 23511
all 23512
spec 936 443 4187
spec 23513 341 23514
spec 23506 17 23515
spec 23500 1 23516
mp 22023 23517 4187
mp 23449 23480 23518
mp 23476 23519 4187
mp 765 23472 23520
imp 22103 23363
imp 1895 23522
all 23523
all 23524
imp 23525 89
all 23526
imp 23527 89
spec 23526 1 4187
= 5 341
imp 23530 89
= 473 449
imp 23532 89
all 23533
imp 23534 89
= 443 22663
imp 23536 89
all 23537
imp 23538 89
imp 23539 89
imp 22662 23540
imp 23541 89
= 133 22663
imp 23543 89
all 23544
imp 23545 89
imp 23546 89
imp 22662 23547
imp 23548 89
imp 23542 23549
imp 23535 23550
= 341 22073
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
imp 22071 23556
imp 23557 89
imp 23397 23558
imp 1234 23559
all 23560
spec 23561 5 4187
spec 23551 1 23562
mp 631 23563 4187
= 7 17727
imp 23565 89
all 23566
imp 23567 89
+ 17732 5
= 1426 23569
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
imp 23568 23574
imp 23575 89
imp 23576 23542
imp 23535 23577
imp 22127 23397
imp 1234 23579
all 23580
spec 23581 5 4187
spec 23578 1 23582
mp 631 23583 4187
mp 22080 23584 4187
mp 23105 23564 23585
intro 23586
= 25 443
imp 23588 89
all 23589
imp 23590 89
spec 22222 341 22223
spec 22229 341 22230
mp 448 23593 4187
mp 23591 23592 23594
mp 23531 23595 4187
mp 631 23587 23596
mp 22988 4187 23597
intro 23598
* 6 506
s 23600
= 175 23601
imp 23602 89
all 23603
imp 23604 89
* 1 23601
+ 23606 17
= 133 23607
imp 23608 89
all 23609
imp 23610 89
imp 23611 89
imp 23605 23612
imp 23613 89
subst 6341 5 341 4187 6343
= 7 17954
imp 23616 89
all 23617
imp 23618 89
+ 17959 5
= 1225 23620
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
imp 23619 23625
imp 23626 89
* 1852 506
s 23628
= 7 23629
imp 23630 89
all 23631
imp 23632 89
* 1 23629
+ 23634 5
= 133 23635
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
imp 23633 23640
imp 23641 89
= 340 17954
imp 23643 89
all 23644
imp 23645 89
+ 17959 133
= 1225 23647
imp 23648 89
all 23649
imp 23650 89
imp 23651 89
imp 23646 23652
imp 23653 89
= 2238 18226
imp 23655 89
all 23656
imp 23657 89
+ 18231 341
= 1426 23659
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 23658 23664
imp 23665 89
= 7 18226
imp 23667 89
all 23668
imp 23669 89
+ 18231 5
= 1426 23671
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 23670 23676
imp 23677 89
imp 23678 6902
imp 23666 23679
* 1896 1426
s 23681
= 175 23682
imp 23683 89
all 23684
imp 23685 89
* 1 23682
+ 23687 17
= 1422 23688
imp 23689 89
all 23690
imp 23691 89
imp 23692 89
imp 23686 23693
imp 23694 89
= 7 23682
imp 23696 89
all 23697
imp 23698 89
+ 23687 5
= 1422 23700
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
imp 23699 23705
imp 23706 89
imp 23707 110
imp 23695 23708
all 23709
= 7 18291
imp 23711 89
all 23712
imp 23713 89
+ 18296 5
= 1475 23715
imp 23716 89
all 23717
imp 23718 89
imp 23719 89
imp 23714 23720
imp 23721 89
imp 23722 110
imp 18304 23723
all 23724
all 23725
= 1424 399
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
imp 397 23731
imp 23732 89
= 1424 411
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
imp 410 23738
imp 23739 89
imp 23740 110
imp 23733 23741
all 23742
all 23743
all 23744
spec 424 1009 4187
spec 23745 506 23746
spec 23726 341 23747
spec 23710 118 23748
spec 23680 1 23749
mp 23654 23750 4187
mp 23627 23751 4187
subst 23642 118 1 23752 4187
intro 23753
* 6 1225
s 23755
= 175 23756
imp 23757 89
all 23758
imp 23759 89
* 1 23756
+ 23761 17
= 1426 23762
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
imp 23760 23767
imp 23768 89
= 1 443
refl 341
law 23771
subst 23770 341 5 23615 23772
subst 23769 5 341 23773 4187
mp 23627 23754 23774
subst 23614 341 5 23615 23775
mp 22988 4187 23776
intro 23777
mp 23531 23599 23778
intro 23779
dne 23780
intro 23781
intro 23782
gen 23783
gen 23784
mp 23300 23529 23785
intro 23786
intro 23787
mp 23322 4187 4187
intro 23789
intro 23790
mp 23324 4187 23791
intro 23792
dne 23793
mp 23322 23788 23794
intro 23795
mp 23318 4187 4187
intro 23797
intro 23798
mp 23324 4187 23799
intro 23800
dne 23801
mp 23318 23796 23802
intro 23803
mp 23325 23804 4187
mp 23528 4187 23805
intro 23806
gen 23807
mp 23327 23521 23808
intro 23809
dne 23810
mp 23303 4187 23811
intro 23812
gen 23813
mp 23279 23296 23814
intro 23815
dne 23816
mp 23277 4187 23817
intro 23818
gen 23819
mp 23225 23270 23820
intro 23821
dne 23822
intro 23823
spec 19433 17 19434
mp 108 23825 19436
mp 820 23826 4187
mp 722 23824 23827
intro 23828
intro 23829
gen 23830
mp 23245 23269 23831
mp 23228 23232 23832
intro 23833
intro 23834
intro 23835
gen 23836
gen 23837
gen 23838
gen 23839
mp 970 23215 23840
intro 23841
mp 317 4187 4187
intro 23843
intro 23844
mp 319 4187 23845
intro 23846
dne 23847
+ 5 312
= 23849 133
spec 23459 312 4187
* 5 393
+ 17 23852
= 23853 1
= 1 341
refl 133
law 23856
subst 23855 133 313 4187 23857
= 25 42
spec 15 5 4187
spec 23859 312 23860
subst 23854 313 133 23858 23861
mp 23850 23851 23862
intro 23863
mp 23461 4187 23864
intro 23865
gen 23866
mp 316 23848 23867
intro 23868
dne 23869
intro 23870
gen 23871
gen 23872
gen 23873
gen 23874
mp 937 23842 23875
intro 23876
= 7 133
imp 23878 89
all 23879
imp 23880 89
* 6 341
s 23882
* 23883 1
* 23305 17
s 23885
= 23884 23886
imp 23887 89
all 23888
imp 23889 89
imp 23881 23890
all 23891
imp 23892 89
all 23893
imp 210 769
imp 270 23895
all 23896
* 6 443
s 23898
* 23899 1
* 2671 17
s 23901
= 23900 23902
imp 23903 89
all 23904
imp 23905 89
imp 820 23906
all 23907
imp 23908 89
all 23909
imp 23910 89
imp 23897 23911
imp 761 23912
spec 837 17 4187
spec 23913 5 23914
mp 875 23915 4187
mp 882 23916 4187
= 473 23305
imp 23918 89
all 23919
imp 23920 89
+ 23310 118
= 5 23922
imp 23923 89
all 23924
imp 23925 89
imp 23926 89
imp 23921 23927
imp 23928 89
imp 985 22988
imp 631 23930
all 23931
all 23932
imp 23933 89
imp 23929 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
* 393 5
s 23940
* 392 341
+ 23942 17
* 23941 23943
+ 341 23944
= 23945 399
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
imp 397 23950
imp 23951 89
* 23336 118
s 23953
* 23335 449
+ 23955 133
* 23954 23956
+ 449 23957
= 23958 901
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
imp 899 23963
imp 23964 89
imp 908 23965
imp 893 23966
all 23967
all 23968
imp 23969 89
imp 23952 23970
imp 23971 89
s 303
* 297 133
+ 23974 5
* 23973 23975
+ 133 23976
spec 23937 23977 4187
= 25 392
imp 23979 89
all 23980
imp 23981 89
imp 127 22228
spec 181 5 4187
spec 23983 297 23984
= 134 392
imp 23986 89
all 23987
imp 23988 89
= 25 133
imp 23990 89
all 23991
imp 23992 89
= 119 341
imp 23994 89
all 23995
imp 23996 89
imp 11308 127
imp 23997 23998
spec 19491 118 19492
spec 23999 297 24000
mp 23993 24001 4187
+ 3056 1
= 24003 392
imp 24004 89
all 24005
imp 24006 89
= 134 3056
imp 24008 89
all 24009
imp 24010 89
= 19872 5
imp 24012 89
all 24013
imp 24014 89
imp 24015 11308
imp 19880 24016
= 6314 17
imp 24018 89
all 24019
imp 24020 89
imp 114 6318
imp 24021 24022
all 24023
spec 131 118 4187
spec 24024 2655 24025
spec 24017 297 24026
= 118 2655
imp 6902 11308
spec 116 118 4187
spec 24029 2655 24030
= 1 3056
spec 56 118 4187
refl 2655
law 24034
subst 24032 2655 118 24033 24035
mp 24028 24031 24036
mp 24011 24027 24037
= 134 133
imp 24039 89
all 24040
imp 24041 89
= 266 278
imp 24043 89
all 24044
imp 24045 89
= 266 339
imp 24047 89
all 24048
imp 24049 89
= 19872 347
imp 24051 89
all 24052
imp 24053 89
imp 11308 24054
imp 24050 24055
= 266 342
imp 24057 89
all 24058
imp 24059 89
= 17570 526
imp 24061 89
all 24062
imp 24063 89
imp 114 24064
imp 24060 24065
all 24066
spec 17645 174 17646
spec 24067 118 24068
spec 24056 118 24069
spec 276 17 4187
mp 24046 24070 24071
spec 92 118 4187
mp 24042 24072 24073
mp 24007 24038 24074
mp 23989 24002 24075
mp 23982 23985 24076
mp 397 4187 24077
* 1 23975
+ 24079 133
* 24080 298
+ 24081 5
= 23977 24082
spec 23947 24080 4187
s 852
* 24085 23943
+ 341 24086
* 1 23943
+ 24088 341
* 24089 393
+ 24090 17
= 24087 24091
* 23305 1
s 24093
* 23304 443
+ 24095 5
* 24094 24096
+ 443 24097
* 1 24096
+ 24099 443
* 24100 23305
+ 24101 5
= 24098 24102
all 24103
* 23336 1
s 24105
* 23335 17
+ 24107 5
* 24106 24108
+ 17 24109
* 1 24108
+ 24111 17
* 24112 23336
+ 24113 5
= 24110 24114
all 24115
all 24116
spec 850 297 4187
spec 24117 133 24118
spec 24104 5 24119
spec 24092 1 24120
mp 24083 24084 24121
intro 24122
mp 23949 24078 24123
intro 24124
mp 23952 4187 24125
* 895 1
= 24127 23957
imp 24128 89
all 24129
imp 24130 89
* 3076 1
= 24132 5
imp 24133 89
all 24134
imp 24135 89
= 14301 3082
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
imp 3080 24141
imp 24142 89
imp 24136 24143
imp 3089 24144
+ 24095 118
* 23886 24146
= 175 22574
imp 24148 89
all 24149
imp 24150 89
+ 22579 17
= 1009 24152
imp 24153 89
all 24154
imp 24155 89
imp 24156 89
imp 24151 24157
imp 24158 89
* 22574 1
= 24160 5
imp 24161 89
all 24162
imp 24163 89
+ 1009 5
= 24165 24152
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
imp 24151 24170
imp 24171 89
imp 24164 24172
imp 24159 24173
all 24174
* 2259 1
= 24176 5
imp 24177 89
all 24178
imp 24179 89
+ 1225 5
= 24181 2265
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
imp 2263 24186
imp 24187 89
imp 24180 24188
imp 2272 24189
all 24190
all 24191
= 1426 399
imp 24193 89
all 24194
imp 24195 89
imp 24196 89
imp 397 24197
imp 24198 89
+ 1426 5
= 24200 399
imp 24201 89
all 24202
imp 24203 89
imp 24204 89
imp 397 24205
imp 24206 89
imp 856 24207
imp 24199 24208
all 24209
all 24210
all 24211
spec 870 443 4187
spec 24212 341 24213
spec 24192 5 24214
spec 24175 1 24215
spec 24145 24147 24216
mp 908 24217 4187
= 24127 23954
imp 24219 89
all 24220
imp 24221 89
* 444 449
s 24223
* 24224 133
s 24225
= 24132 24226
imp 24227 89
all 24228
imp 24229 89
* 24226 5
= 24132 24231
imp 24232 89
all 24233
imp 24234 89
imp 24230 24235
= 24160 17
imp 24237 89
all 24238
imp 24239 89
= 24160 69
imp 24241 89
all 24242
imp 24243 89
imp 24240 24244
all 24245
spec 707 23883 4187
spec 24246 23886 24247
spec 24236 24146 24248
= 7 443
imp 24250 89
all 24251
imp 24252 89
* 6 449
s 24254
* 24255 1
= 24256 24226
imp 24257 89
all 24258
imp 24259 89
imp 24253 24260
spec 24261 5 4187
mp 893 24262 4187
mp 24222 24249 24263
mp 24131 24218 24264
intro 24265
intro 24266
gen 24267
gen 24268
mp 23969 24126 24269
intro 24270
mp 23972 23978 24271
intro 24272
mp 23939 4187 24273
intro 24274
gen 24275
mp 23894 23917 24276
intro 24277
dne 24278
intro 24279
intro 24280
intro 24281
gen 24282
gen 24283
gen 24284
gen 24285
mp 932 23877 24286
intro 24287
mp 397 4187 4187
intro 24289
intro 24290
mp 405 4187 24291
intro 24292
dne 24293
mp 397 4187 24294
mp 403 4187 4187
intro 24296
intro 24297
mp 405 4187 24298
intro 24299
dne 24300
= 7333 23922
imp 24302 89
all 24303
imp 24304 89
= 24093 17
imp 24306 89
all 24307
+ 449 118
+ 23341 133
= 24309 24310
imp 24311 89
all 24312
imp 24313 89
* 8 23305
+ 24315 118
= 7333 24316
spec 24312 8 4187
* 18 23336
+ 24319 133
= 20998 24320
* 5 23305
+ 24322 118
subst 6296 443 24323 4187 6298
* 17 23336
+ 24325 133
+ 24326 1
= 24327 24320
* 23336 5
= 1 24329
refl 24093
law 24331
subst 24330 24093 17 4187 24332
subst 6461 17 24093 24333 6463
+ 24326 24329
= 24335 1
* 133 341
* 1 24337
* 5 24337
+ 1075 118
+ 24339 24340
+ 5 24341
+ 6445 24342
+ 24338 24343
+ 1 24344
= 1 24320
= 24320 1
+ 24339 1075
+ 5 24348
+ 6445 24349
+ 24338 24350
+ 1 24351
+ 24352 118
* 341 443
* 5 24354
* 17 24354
+ 24356 19922
+ 17 24357
+ 569 24358
+ 24355 24359
+ 5 24360
+ 24361 133
= 24362 1
+ 24351 118
+ 1 24364
+ 24360 133
+ 5 24366
= 24367 8
= 24366 1
+ 24350 118
+ 24338 24370
+ 24359 133
+ 24355 24372
+ 24355 1
= 24373 24374
= 24372 1
+ 24349 118
+ 6445 24377
+ 24358 133
+ 569 24379
+ 569 1
= 24380 24381
= 24379 1
+ 24348 118
+ 5 24384
+ 24357 133
+ 17 24386
= 24387 25
+ 24357 1
+ 24356 19927
= 24389 24390
* 443 449
* 118 24392
+ 24393 5
+ 24394 1
+ 24393 8
= 24395 24396
all 24397
spec 23 24339 4187
spec 24398 1075 24399
spec 24391 118 24400
refl 24385
law 24402
subst 24388 24384 24341 24401 24403
+ 24358 1
+ 17 24389
= 24405 24406
+ 118 8
= 165 24408
all 24409
spec 23 5 4187
spec 24410 24348 24411
spec 24407 118 24412
subst 24383 24385 24342 24404 24413
refl 24378
law 24415
subst 24382 24377 24342 24414 24416
+ 24359 1
+ 569 24405
= 24418 24419
* 17 449
+ 24421 5
+ 24422 1
+ 24421 8
= 24423 24424
all 24425
spec 23 6445 4187
spec 24426 24349 24427
spec 24420 118 24428
subst 24376 24378 24343 24417 24429
refl 24371
law 24431
subst 24375 24370 24343 24430 24432
+ 24360 1
+ 24355 24418
= 24434 24435
* 17 24392
+ 24437 5
+ 24438 1
+ 24437 8
= 24439 24440
all 24441
spec 23 24338 4187
spec 24442 24350 24443
spec 24436 118 24444
subst 24369 24371 24344 24433 24445
refl 24365
law 24447
subst 24368 24364 24344 24446 24448
+ 24361 1
+ 5 24434
= 24450 24451
spec 23 1 4187
spec 22 24351 24453
spec 24452 118 24454
subst 24363 24365 24345 24449 24455
+ 1 133
= 24320 24457
= 24319 1
+ 24337 341
+ 51 24460
* 13 24461
+ 5 17
+ 24354 443
+ 51 24464
* 24463 24465
= 24466 1
+ 24338 6445
+ 1 24468
+ 24469 24349
+ 24355 569
+ 5 24471
+ 24472 24358
= 24473 1
+ 24468 24349
+ 1 24475
+ 24471 24358
+ 5 24477
= 24478 8
+ 24471 1
+ 24355 24381
= 24480 24481
spec 24442 6445 24443
spec 24482 24349 24483
refl 24476
law 24485
subst 24479 24475 24351 24484 24486
+ 24472 1
+ 5 24480
= 24488 24489
spec 22 24468 24453
spec 24490 24349 24491
subst 24474 24476 24352 24487 24492
* 1 24461
* 5 24461
+ 24494 24495
* 5 24465
* 17 24465
+ 24497 24498
= 24499 1
+ 24469 24495
+ 24472 24498
= 24502 24488
= 24498 1
* 5 51
* 5 24460
+ 24505 24506
* 17 51
* 17 24464
+ 24508 24509
= 24510 1
+ 5 24506
+ 17 24509
= 24513 25
+ 24354 1
* 17 24515
+ 24356 70
= 24516 24517
* 118 8
+ 154 696
= 24519 24520
all 24521
spec 74 5 4187
spec 24522 24337 24523
spec 24518 341 24524
refl 24512
law 24526
subst 24514 24506 24348 24525 24527
+ 1 24509
= 24510 24529
refl 24507
law 24531
subst 24530 24505 5 20685 24532
subst 24511 24512 24349 24528 24533
* 17 266
+ 24508 70
= 24535 24536
spec 24522 51 24523
spec 24537 24460 24538
subst 24504 24507 24349 24534 24539
refl 24501
law 24541
subst 24503 24495 24349 24540 24542
+ 1 24498
= 24499 24544
= 24497 1
* 1 24460
+ 52 24547
* 5 24464
+ 24505 24549
= 24550 1
+ 1 24547
+ 5 24549
= 24553 8
* 5 24515
+ 24355 59
= 24555 24556
spec 74 1 4187
spec 73 24337 24558
spec 24557 341 24559
refl 24552
law 24561
subst 24554 24547 24468 24560 24562
+ 1 24549
= 24550 24564
spec 53 1 4187
refl 24548
law 24567
subst 24565 52 1 24566 24568
subst 24551 24552 24469 24563 24569
* 5 266
+ 24505 59
= 24571 24572
spec 73 51 24558
spec 24573 24460 24574
subst 24546 24548 24469 24570 24575
refl 24496
law 24577
subst 24545 24494 24469 24576 24578
subst 24500 24501 24470 24543 24579
* 24463 1
+ 59 70
= 24581 24582
spec 80 1 4187
spec 79 5 24584
spec 24583 24461 24585
subst 24467 24496 24470 24580 24586
subst 24467 24470 24352 24493 24587
* 13 23305
* 24463 23336
= 24590 24581
= 23336 1
+ 24460 51
+ 24464 51
= 24594 1
+ 51 341
+ 24337 24596
+ 24354 266
+ 51 24515
= 24598 24599
+ 24392 8
+ 24392 1
+ 5 24602
= 24601 24603
all 24604
spec 34 24337 4187
spec 24605 51 24606
spec 24600 341 24607
+ 24337 21041
+ 443 51
+ 24354 24610
= 24611 24515
+ 1 443
= 6314 24613
spec 15 341 4187
spec 24614 51 24615
refl 24609
law 24617
subst 24612 21041 24596 24616 24618
+ 24464 1
+ 24354 6314
= 24620 24621
+ 24392 5
+ 24623 1
= 24624 24601
all 24625
spec 23 24337 4187
spec 24626 341 24627
spec 24622 51 24628
subst 24595 24609 24597 24619 24629
subst 24595 24597 24461 24608 24630
s 24460
= 1 24594
+ 24460 0
s 24634
+ 24464 0
s 24636
= 24637 199
add0 24460
law 24639
refl 24635
law 24641
subst 24638 24634 24460 24640 24642
addS 24460 0
law 24644
subst 24595 24635 24632 24643 24645
refl 24593
law 24647
subst 24633 24593 24632 24646 24648
= 23336 199
= 23335 1
* 21027 341
* 24596 443
= 24653 1
+ 341 24337
spec 24614 24337 24615
+ 1755 24337
+ 2239 24354
+ 1 24354
= 24658 24659
spec 56 341 4187
refl 24657
law 24662
subst 24660 1755 341 24661 24663
* 24596 1
+ 55 6381
= 24665 24666
spec 6440 133 6441
spec 24667 341 24668
subst 24654 24657 24655 24664 24669
subst 24654 24655 24460 24656 24670
= 23335 11015
= 342 1
= 1 21041
= 21041 1
+ 133 0
s 24676
= 20596 199
add0 133
law 24679
refl 24677
law 24681
subst 24678 24676 133 24680 24682
addS 133 0
law 24684
subst 24675 24677 339 24683 24685
refl 21039
law 24687
subst 24674 21039 339 24686 24688
subst 24673 21039 21027 21044 24689
refl 23304
law 24691
subst 24672 339 21027 24690 24692
subst 24651 24652 24460 24671 24693
refl 23305
law 24695
subst 24650 23304 24460 24694 24696
subst 24592 24632 24593 24649 24697
subst 24592 24593 24461 24631 24698
refl 24589
law 24700
subst 24591 23305 24461 24699 24701
= 24319 23341
spec 23859 1 23860
refl 24315
law 24705
subst 24703 8 13 24704 24706
subst 24459 24589 24462 24702 24707
subst 24459 24462 24352 24588 24708
refl 24316
law 24710
subst 24458 24315 24352 24709 24711
subst 24347 24353 24345 24456 24712
subst 24346 24316 24345 24713 24711
+ 24342 24469
+ 19922 133
+ 24356 24716
+ 17 24717
+ 24718 24472
= 24719 1
+ 6445 24341
+ 24338 24721
+ 1 24722
+ 5 24723
+ 569 24717
+ 24355 24725
+ 5 24726
+ 17 24727
= 24728 1
+ 5 24722
+ 1 24730
+ 17 24726
+ 5 24732
= 24733 8
= 24732 1
+ 5 24721
+ 24338 24736
+ 17 24725
+ 24355 24738
= 24739 24374
+ 17 24381
+ 569 25
= 24741 24742
+ 5 119
= 24408 24744
all 24745
spec 34 5 4187
spec 24746 6445 24747
spec 24743 24341 24748
refl 24737
law 24750
subst 24740 24736 24343 24749 24751
+ 17 24374
+ 24355 25
= 24753 24754
spec 24746 24338 24747
spec 24755 24721 24756
subst 24735 24737 24344 24752 24757
refl 24731
law 24759
subst 24734 24730 24344 24758 24760
spec 24746 1 24747
spec 32 24722 24762
subst 24729 24731 24345 24761 24763
+ 24341 24469
+ 5 24765
+ 24717 24472
+ 17 24767
= 24768 25
= 24767 1
+ 6445 24340
+ 24338 24771
+ 1 24772
+ 24339 24773
+ 569 24716
+ 24355 24775
+ 5 24776
+ 24356 24777
= 24778 1
+ 24339 24772
+ 1 24780
+ 24356 24776
+ 5 24782
= 24783 8
= 24782 1
+ 24339 24771
+ 24338 24786
+ 24356 24775
+ 24355 24788
= 24789 24374
+ 24356 24381
+ 24356 1
+ 569 24792
= 24791 24793
+ 24393 1
+ 5 24795
= 24396 24796
all 24797
spec 34 24339 4187
spec 24798 6445 24799
spec 24794 24340 24800
refl 24787
law 24802
subst 24790 24786 24721 24801 24803
+ 24356 24374
+ 24355 24792
= 24805 24806
spec 24798 24338 24799
spec 24807 24771 24808
subst 24785 24787 24722 24804 24809
refl 24781
law 24811
subst 24784 24780 24722 24810 24812
+ 24356 8
+ 5 24792
= 24814 24815
spec 24798 1 24799
spec 24816 24772 24817
subst 24779 24781 24723 24813 24818
+ 24340 24469
+ 24339 24820
+ 24716 24472
+ 24356 24822
= 24823 24792
= 24822 1
+ 6445 118
+ 24338 24826
+ 1 24827
+ 1075 24828
+ 569 133
+ 24355 24830
+ 5 24831
+ 19922 24832
= 24833 1
+ 1075 24827
+ 1 24835
+ 19922 24831
+ 5 24837
= 24838 8
= 24837 1
+ 1075 24826
+ 24338 24841
+ 19922 24830
+ 24355 24843
= 24844 24374
+ 19922 24381
+ 569 19927
= 24846 24847
+ 21378 8
+ 21378 1
+ 5 24850
= 24849 24851
all 24852
spec 34 1075 4187
spec 24853 6445 24854
spec 24848 118 24855
refl 24842
law 24857
subst 24845 24841 24771 24856 24858
+ 19922 24374
+ 24355 19927
= 24860 24861
spec 24853 24338 24854
spec 24862 24826 24863
subst 24840 24842 24772 24859 24864
refl 24836
law 24866
subst 24839 24835 24772 24865 24867
+ 19922 8
+ 5 19927
= 24869 24870
spec 24853 1 24854
spec 24871 24827 24872
subst 24834 24836 24773 24868 24873
+ 118 24469
+ 1075 24875
+ 133 24472
+ 19922 24877
= 24878 19927
= 24877 1
+ 118 24468
+ 1 24881
+ 133 24471
+ 5 24883
= 24884 8
= 24883 1
+ 118 6445
+ 24338 24887
+ 133 569
+ 24355 24889
= 24890 24374
= 134 24457
spec 15 118 4187
spec 24892 6445 24893
refl 24888
law 24895
subst 24891 24887 24826 24894 24896
+ 133 24374
+ 24355 134
= 24898 24899
+ 341 8
+ 5 6368
= 24901 24902
all 24903
spec 34 118 4187
spec 24904 24338 24905
spec 24900 6445 24906
subst 24886 24888 24827 24897 24907
refl 24882
law 24909
subst 24885 24881 24827 24908 24910
spec 24904 1 24905
spec 21034 24468 24912
subst 24880 24882 24828 24911 24913
refl 24876
law 24915
subst 24879 24875 24828 24914 24916
+ 24716 1
+ 19922 134
= 24918 24919
+ 21378 5
+ 24921 1
= 24922 24849
all 24923
spec 23 1075 4187
spec 24924 118 24925
spec 24920 24469 24926
subst 24825 24876 24829 24917 24927
subst 24825 24829 24773 24874 24928
refl 24821
law 24930
subst 24824 24820 24773 24929 24931
+ 24717 1
+ 24356 24918
= 24933 24934
spec 24398 24340 24399
spec 24935 24469 24936
subst 24770 24821 24774 24932 24937
subst 24770 24774 24723 24819 24938
refl 24766
law 24940
subst 24769 24765 24723 24939 24941
+ 24718 1
+ 17 24933
= 24943 24944
spec 24410 24341 24411
spec 24945 24469 24946
subst 24720 24766 24724 24942 24947
subst 24720 24724 24345 24764 24948
+ 24342 24093
+ 24718 24329
= 24951 24943
= 24329 1
* 24461 1
* 24465 5
= 24955 1
* 24460 1
+ 55 24957
* 24464 5
+ 428 24959
= 24960 1
+ 1 24957
+ 5 24959
= 24963 8
= 24959 1
* 24337 1
+ 24966 6381
* 24354 5
+ 24968 6336
= 24969 1
+ 24338 6381
+ 24355 6336
= 24972 24374
refl 24971
law 24974
subst 24973 6381 6445 11052 24975
+ 1 6336
= 24969 24977
= 24968 1
* 133 6445
* 341 569
= 24981 1
* 19720 341
* 1075 1
* 5 6381
= 24984 24985
spec 85 133 10967
spec 24986 341 24987
* 20892 341
* 17630 443
= 24990 11015
spec 11491 1 11492
refl 24989
law 24993
subst 24991 20892 19720 24992 24994
= 1 24990
spec 11375 1 11376
spec 20920 341 24997
subst 24996 24989 24980 24998 24994
subst 24982 24989 24983 24995 24999
subst 24982 24983 24338 24988 25000
* 133 6381
* 341 6336
= 25003 6381
refl 25002
law 25005
subst 25004 6381 6445 11052 25006
* 24354 1
* 341 6385
= 25008 25009
spec 11375 341 11376
spec 25010 1 25011
subst 24979 25002 24980 25007 25012
subst 24979 24980 24338 25001 25013
refl 24967
law 25015
subst 24978 24966 24338 25014 25016
subst 24970 24971 24468 24976 25017
* 24464 1
+ 25008 6385
= 25019 25020
* 24623 1
* 24392 1
+ 25023 59
= 25022 25024
all 25025
spec 80 24337 4187
spec 25026 341 25027
spec 25021 1 25028
subst 24965 24967 24468 25018 25029
refl 24962
law 25031
subst 24964 24957 24468 25030 25032
+ 1 24959
= 24960 25034
refl 24958
law 25036
subst 25035 55 1 17584 25037
subst 24961 24962 24469 25033 25038
* 24465 1
+ 55 25019
= 25040 25041
spec 6440 24460 6441
spec 25042 1 25043
subst 24956 24958 24469 25039 25044
= 24329 64
subst 25046 23305 24461 24699 24332
subst 24953 24954 24469 25045 25047
refl 24950
law 25049
subst 24952 24093 24469 25048 25050
+ 1 24329
= 24335 25052
= 24326 1
= 24326 24457
= 24325 1
= 24325 70
refl 24322
law 25058
subst 25057 23305 24461 24699 25059
subst 25056 24495 24349 24540 25060
refl 24323
law 25062
subst 25055 24322 24349 25061 25063
subst 25054 24377 24342 24414 25064
+ 24323 24093
refl 25066
law 25067
subst 25053 24323 24342 25065 25068
subst 24336 24950 24715 25051 25069
subst 24336 24715 24345 24949 25070
subst 24336 24345 24316 24714 25071
subst 24328 24093 17 24334 25072
subst 24321 24323 443 24324 25073
mp 24317 24318 25074
intro 25075
mp 24314 4187 25076
intro 25077
gen 25078
mp 24308 4187 25079
intro 25080
dne 25081
mp 24305 4187 25082
intro 25083
gen 25084
mp 402 24301 25085
intro 25086
dne 25087
mp 861 24295 25088
intro 25089
intro 25090
intro 25091
gen 25092
gen 25093
gen 25094
gen 25095
gen 25096
mp 871 24288 25097
intro 25098
+ 20592 17
* 635 25100
+ 118 25101
= 25102 1
* 1 6331
* 17 118
* 1 25105
* 118 118
* 17 25107
* 1 25108
+ 17 25105
+ 5 25110
+ 25109 25111
+ 25106 25112
+ 25104 25113
+ 64 25114
* 5 25100
+ 25116 118
* 25117 339
+ 25118 17
= 1 25119
= 25119 1
+ 25109 25110
+ 25106 25122
+ 25104 25123
+ 64 25124
+ 25125 5
* 5 21780
* 5 21439
* 133 133
* 118 25129
* 5 25130
+ 118 21439
+ 25131 25132
+ 25128 25133
+ 25127 25134
+ 6472 25135
+ 25136 17
= 25137 1
+ 25124 5
+ 64 25139
+ 25135 17
+ 6472 25141
+ 6472 1
= 25142 25143
= 25141 1
+ 25123 5
+ 25104 25146
+ 25134 17
+ 25127 25148
+ 25127 1
= 25149 25150
= 25148 1
+ 25122 5
+ 25106 25153
+ 25133 17
+ 25128 25155
+ 25128 1
= 25156 25157
= 25155 1
+ 25110 5
+ 25109 25160
+ 25132 17
+ 25131 25162
+ 25131 1
= 25163 25164
= 25162 1
+ 5 25105
+ 17 25167
+ 118 25
+ 17 119
= 25169 25170
spec 21035 5 21036
spec 25171 25105 25172
+ 25105 5
+ 17 25174
+ 21439 17
+ 118 25176
= 25177 119
+ 21439 1
+ 1 21439
= 25179 25180
spec 15 25105 4187
spec 25181 5 25182
refl 25175
law 25184
subst 25178 25174 25167 25183 25185
+ 25132 1
+ 118 25179
= 25187 25188
spec 21054 25105 21055
spec 25189 5 25190
subst 25166 25175 25168 25186 25191
subst 25166 25168 25111 25173 25192
refl 25161
law 25194
subst 25165 25160 25111 25193 25195
+ 25133 1
+ 25131 25187
= 25197 25198
* 341 341
* 133 25200
* 17 25201
+ 25202 5
+ 25203 1
+ 25202 8
= 25204 25205
all 25206
spec 23 25109 4187
spec 25207 25110 25208
spec 25199 5 25209
subst 25159 25161 25112 25196 25210
refl 25154
law 25212
subst 25158 25153 25112 25211 25213
+ 25134 1
+ 25128 25197
= 25215 25216
* 17 24337
+ 25218 5
+ 25219 1
+ 25218 8
= 25220 25221
all 25222
spec 23 25106 4187
spec 25223 25122 25224
spec 25217 5 25225
subst 25152 25154 25113 25214 25226
refl 25147
law 25228
subst 25151 25146 25113 25227 25229
+ 25135 1
+ 25127 25215
= 25231 25232
* 17 1044
+ 25234 5
+ 25235 1
+ 25234 8
= 25236 25237
all 25238
spec 23 25104 4187
spec 25239 25123 25240
spec 25233 5 25241
subst 25145 25147 25114 25230 25242
refl 25140
law 25244
subst 25144 25139 25114 25243 25245
+ 25136 1
+ 6472 25231
= 25247 25248
+ 25174 1
+ 25105 8
= 25250 25251
all 25252
spec 23 64 4187
spec 25253 25124 25254
spec 25249 5 25255
subst 25138 25140 25115 25246 25256
= 25119 42
= 25118 1
+ 25106 17
+ 64 25260
* 25261 19521
+ 25128 118
+ 6472 25263
* 25264 21027
= 25265 1
+ 64 25104
+ 25267 25123
+ 6472 25127
+ 25269 1
+ 6472 25150
= 25270 25271
spec 25253 25104 25254
spec 25272 25123 25273
* 64 19521
* 25260 19521
+ 25275 25276
* 6472 21027
* 25263 21027
+ 25278 25279
= 25280 1
+ 25267 25276
+ 25269 25279
= 25283 25270
= 25279 1
+ 25106 25109
+ 25286 25110
+ 25128 25131
+ 25288 1
+ 25128 25164
= 25289 25290
spec 25223 25109 25224
spec 25291 25110 25292
* 25106 19521
* 17 19521
+ 25294 25295
* 25128 21027
* 118 21027
+ 25297 25298
= 25299 1
+ 25286 25295
+ 25288 25298
= 25302 25289
= 25298 1
+ 24508 25105
* 118 51
+ 25306 21439
= 25307 25180
spec 53 17 4187
refl 25305
law 25310
subst 25308 24508 17 25309 25311
* 118 266
+ 25306 696
= 25313 25314
* 133 8
+ 10686 20892
= 25316 25317
all 25318
spec 74 17 4187
spec 25319 51 25320
spec 25315 118 25321
subst 25304 25305 25110 25312 25322
refl 25301
law 25324
subst 25303 25295 25110 25323 25325
+ 1 25298
= 25299 25327
= 25297 1
* 25106 51
* 25106 118
+ 25330 25331
* 25128 51
* 25128 133
+ 25333 25334
= 25335 1
+ 25106 25331
+ 25128 25334
= 25338 25157
= 25334 1
* 25105 118
* 1 25341
* 21439 133
* 5 25343
= 25344 59
* 21439 1
* 118 20892
= 25346 25347
all 20917
spec 86 17 4187
spec 25349 118 25350
spec 25348 118 25351
refl 25342
law 25353
subst 25345 25341 25108 25352 25354
* 25128 1
* 5 25346
= 25356 25357
spec 85 25105 10967
spec 25358 118 25359
subst 25340 25342 25109 25355 25360
refl 25337
law 25362
subst 25339 25331 25109 25361 25363
+ 1 25334
= 25335 25365
spec 53 25106 4187
refl 25332
law 25368
subst 25366 25330 25106 25367 25369
subst 25336 25337 25286 25364 25370
* 25128 266
+ 25333 25356
= 25372 25373
* 25218 8
* 25218 5
* 25218 1
+ 25376 25377
= 25375 25378
all 25379
spec 74 25106 4187
spec 25380 51 25381
spec 25374 118 25382
subst 25329 25332 25286 25371 25383
refl 25296
law 25385
subst 25328 25294 25286 25384 25386
subst 25300 25301 25287 25326 25387
* 25263 1
+ 25356 696
= 25389 25390
* 25219 1
+ 25377 59
= 25392 25393
all 25394
spec 80 25106 4187
spec 25395 17 25396
spec 25391 19521 25397
subst 25285 25296 25287 25388 25398
subst 25285 25287 25123 25293 25399
refl 25282
law 25401
subst 25284 25276 25123 25400 25402
+ 1 25279
= 25280 25404
= 25278 1
* 64 51
* 64 118
+ 25407 25408
* 6472 51
* 6472 133
+ 25410 25411
= 25412 1
+ 64 25408
+ 6472 25411
= 25415 25143
* 6472 1
* 5 70
= 25417 25418
spec 85 5 10967
spec 25419 118 25420
refl 25414
law 25422
subst 25416 25408 25104 25421 25423
+ 1 25411
= 25412 25425
spec 53 64 4187
refl 25409
law 25428
subst 25426 25407 64 25427 25429
subst 25413 25414 25267 25424 25430
* 6472 266
+ 25410 25417
= 25432 25433
* 25105 8
* 25105 5
* 25105 1
+ 25436 25437
= 25435 25438
all 25439
spec 74 64 4187
spec 25440 51 25441
spec 25434 118 25442
subst 25406 25409 25267 25431 25443
refl 25277
law 25445
subst 25405 25275 25267 25444 25446
subst 25281 25282 25268 25403 25447
* 25264 1
+ 25417 25389
= 25449 25450
* 25174 1
+ 25437 59
= 25452 25453
all 25454
spec 80 64 4187
spec 25455 25260 25456
spec 25451 19521 25457
subst 25266 25277 25268 25448 25458
subst 25266 25268 25125 25274 25459
* 25261 278
* 25264 339
= 25462 25449
= 339 1
spec 24892 51 24893
= 1 21039
= 21039 1
= 24677 199
add0 118
law 25469
refl 21006
law 25471
subst 25468 20691 118 25470 25472
addS 118 0
law 25474
subst 25467 21006 278 25473 25475
refl 21002
law 25477
subst 25466 21002 278 25476 25478
subst 25464 21002 19521 25465 25479
refl 25461
law 25481
subst 25463 278 19521 25480 25482
* 1 339
= 25118 25484
= 25117 1
+ 64 25106
+ 25487 17
+ 6472 25128
+ 25489 1
+ 6472 25157
= 25490 25491
spec 25253 25106 25254
spec 25492 17 25493
= 25117 20998
= 25116 1
* 1 25167
* 5 25
+ 6472 59
= 25498 25499
spec 73 5 24558
spec 25500 25105 25501
= 25116 59
= 25100 1
= 25100 42
spec 20908 17 20909
refl 840
law 25507
subst 25505 750 25105 25506 25508
subst 25504 25174 25167 25183 25509
refl 843
law 25511
subst 25503 840 25167 25510 25512
subst 25496 25497 25487 25502 25513
refl 844
law 25515
subst 25495 843 25487 25514 25516
subst 25486 25488 25261 25494 25517
refl 845
law 25519
subst 25485 844 25261 25518 25520
subst 25259 25461 25262 25483 25521
subst 25259 25262 25125 25460 25522
refl 846
law 25524
subst 25258 845 25125 25523 25525
subst 25121 25126 25115 25257 25526
subst 25120 846 25115 25527 25525
+ 25109 25167
+ 25106 25529
+ 25104 25530
+ 64 25531
+ 17 25532
+ 17 21439
+ 25131 25534
+ 25128 25535
+ 25127 25536
+ 6472 25537
+ 118 25538
= 25539 1
+ 17 25531
+ 64 25541
+ 118 25537
+ 6472 25543
= 25544 25143
= 25543 1
+ 17 25530
+ 25104 25547
+ 118 25536
+ 25127 25549
= 25550 25150
= 25549 1
+ 17 25529
+ 25106 25553
+ 118 25535
+ 25128 25555
= 25556 25157
= 25555 1
+ 25109 25168
+ 118 25534
+ 25131 25560
= 25561 25164
refl 25559
law 25563
subst 25562 25168 25111 25173 25564
+ 118 25164
+ 25131 119
= 25566 25567
spec 21035 25109 21036
spec 25568 25167 25569
subst 25558 25559 25112 25565 25570
refl 25554
law 25572
subst 25557 25553 25112 25571 25573
+ 118 25157
+ 25128 119
= 25575 25576
spec 21035 25106 21036
spec 25577 25529 25578
subst 25552 25554 25113 25574 25579
refl 25548
law 25581
subst 25551 25547 25113 25580 25582
+ 118 25150
+ 25127 119
= 25584 25585
spec 21035 25104 21036
spec 25586 25530 25587
subst 25546 25548 25114 25583 25588
refl 25542
law 25590
subst 25545 25541 25114 25589 25591
+ 118 25143
+ 6472 119
= 25593 25594
spec 21035 64 21036
spec 25595 25531 25596
subst 25540 25542 25115 25592 25597
= 25102 119
= 25101 1
+ 1 553
+ 51 25601
* 25602 25167
+ 5 11350
+ 51 25604
* 25605 25534
= 25606 1
+ 25104 25286
+ 64 25608
+ 25167 25609
+ 25127 25288
+ 6472 25611
+ 25534 25612
= 25613 1
+ 25109 25105
+ 25106 25615
+ 25104 25616
+ 64 25617
+ 5 25618
+ 25131 21439
+ 25128 25620
+ 25127 25621
+ 6472 25622
+ 17 25623
= 25624 1
+ 5 25617
+ 64 25626
+ 17 25622
+ 6472 25628
= 25629 25143
= 25628 1
+ 5 25616
+ 25104 25632
+ 17 25621
+ 25127 25634
= 25635 25150
= 25634 1
+ 5 25615
+ 25106 25638
+ 17 25620
+ 25128 25640
= 25641 25157
+ 17 25164
+ 25131 25
= 25643 25644
spec 24746 25109 24747
spec 25645 25105 25646
refl 25639
law 25648
subst 25642 25638 25529 25647 25649
+ 17 25157
+ 25128 25
= 25651 25652
spec 24746 25106 24747
spec 25653 25615 25654
subst 25637 25639 25530 25650 25655
refl 25633
law 25657
subst 25636 25632 25530 25656 25658
+ 17 25150
+ 25127 25
= 25660 25661
spec 24746 25104 24747
spec 25662 25616 25663
subst 25631 25633 25531 25659 25664
refl 25627
law 25666
subst 25630 25626 25531 25665 25667
+ 17 25143
+ 6472 25
= 25669 25670
spec 24746 64 24747
spec 25671 25617 25672
subst 25625 25627 25532 25668 25673
+ 25105 25609
+ 5 25675
+ 21439 25612
+ 17 25677
= 25678 25
= 25677 1
+ 25105 25608
+ 64 25681
+ 21439 25611
+ 6472 25683
= 25684 25143
= 25683 1
+ 25105 25286
+ 25104 25687
+ 21439 25288
+ 25127 25689
= 25690 25150
= 25689 1
+ 25105 25109
+ 25106 25693
+ 21439 25131
+ 25128 25695
= 25696 25157
spec 25181 25109 25182
refl 25694
law 25699
subst 25697 25693 25615 25698 25700
+ 21439 25157
+ 25128 25179
= 25702 25703
+ 24337 8
+ 24337 1
+ 5 25706
= 25705 25707
all 25708
spec 34 25105 4187
spec 25709 25106 25710
spec 25704 25109 25711
subst 25692 25694 25616 25701 25712
refl 25688
law 25714
subst 25691 25687 25616 25713 25715
+ 21439 25150
+ 25127 25179
= 25717 25718
spec 25709 25104 25710
spec 25719 25286 25720
subst 25686 25688 25617 25716 25721
refl 25682
law 25723
subst 25685 25681 25617 25722 25724
+ 21439 25143
+ 6472 25179
= 25726 25727
spec 25709 64 25710
spec 25728 25608 25729
subst 25680 25682 25618 25725 25730
refl 25676
law 25732
subst 25679 25675 25618 25731 25733
+ 25534 1
+ 17 25179
= 25735 25736
spec 24410 25105 24411
spec 25737 25609 25738
subst 25614 25676 25619 25734 25739
subst 25614 25619 25532 25674 25740
* 51 25167
* 25601 25167
+ 25742 25743
* 51 25534
* 25604 25534
+ 25745 25746
= 25747 1
+ 25167 25743
+ 25534 25746
= 25750 25735
= 25746 1
+ 25104 25109
+ 25487 25753
+ 25127 25131
+ 25489 25755
= 25756 1
+ 25106 25753
+ 64 25758
+ 25128 25755
+ 6472 25760
= 25761 25143
+ 25128 25150
+ 25127 25157
= 25763 25764
+ 25218 1
+ 5 25766
= 25221 25767
all 25768
spec 34 25106 4187
spec 25769 25104 25770
spec 25765 25109 25771
refl 25759
law 25773
subst 25762 25758 25608 25772 25774
spec 25492 25753 25493
subst 25757 25759 25609 25775 25776
* 553 25167
+ 25497 25778
* 5 25534
* 11350 25534
+ 25780 25781
= 25782 1
+ 25487 25778
+ 25489 25781
= 25785 25490
= 25781 1
* 553 5
* 553 25105
+ 25788 25789
* 11350 17
* 11350 21439
+ 25791 25792
= 25793 1
+ 25104 25789
+ 25127 25792
= 25796 25150
= 25792 1
* 118 25105
* 1 25799
* 133 21439
* 5 25801
= 25802 59
= 25801 1
* 750 118
* 20592 133
= 25806 19720
refl 25805
law 25808
subst 25807 750 25105 25506 25809
= 1 25806
* 20592 1
* 133 696
= 25812 25813
spec 20921 17 20922
spec 25814 118 25815
subst 25811 25805 25799 25816 25809
subst 25804 25805 25341 25810 25817
subst 25804 25341 25108 25352 25818
refl 25800
law 25820
subst 25803 25799 25108 25819 25821
spec 20904 25105 20905
subst 25798 25800 25109 25822 25823
refl 25795
law 25825
subst 25797 25789 25109 25824 25826
+ 1 25792
= 25793 25828
= 25791 1
* 1 154
* 5 152
= 25832 59
spec 20908 5 20909
refl 25831
law 25835
subst 25833 154 6331 25834 25836
spec 20904 5 20905
subst 25830 25831 25104 25837 25838
refl 25790
law 25840
subst 25829 25788 25104 25839 25841
subst 25794 25795 25753 25827 25842
* 11350 25
+ 25791 20902
= 25844 25845
* 11353 8
* 11353 5
+ 25848 11515
= 25847 25849
all 25850
spec 74 553 4187
spec 25851 5 25852
spec 25846 25105 25853
subst 25787 25790 25753 25843 25854
refl 25784
law 25856
subst 25786 25778 25753 25855 25857
+ 1 25781
= 25782 25859
refl 25779
law 25861
subst 25860 25497 25487 25502 25862
subst 25783 25784 25754 25858 25863
* 25604 1
+ 59 20902
= 25865 25866
spec 79 553 24584
spec 25867 25167 25868
subst 25752 25779 25754 25864 25869
subst 25752 25754 25609 25777 25870
refl 25749
law 25872
subst 25751 25743 25609 25871 25873
+ 1 25746
= 25747 25875
= 25745 1
* 51 25105
+ 428 25878
* 51 21439
+ 1332 25880
= 25881 1
+ 5 25878
+ 17 25880
= 25884 25
spec 56 25105 4187
refl 25883
law 25887
subst 25885 25878 25105 25886 25888
+ 1 25880
= 25881 25890
spec 56 5 4187
refl 25879
law 25893
subst 25891 428 5 25892 25894
subst 25882 25883 25167 25889 25895
* 51 25
+ 1332 55
= 25897 25898
* 51 8
+ 428 55
= 25900 25901
all 25902
spec 74 51 4187
spec 25903 5 25904
spec 25899 25105 25905
subst 25877 25879 25167 25896 25906
refl 25744
law 25908
subst 25876 25742 25167 25907 25909
subst 25748 25749 25610 25874 25910
* 25605 1
+ 55 25865
= 25912 25913
spec 6440 25601 6441
spec 25914 25167 25915
subst 25607 25744 25610 25911 25916
subst 25607 25610 25532 25741 25917
* 25602 840
* 25605 25100
= 25920 25912
refl 25919
law 25922
subst 25921 840 25167 25510 25923
* 1 25100
= 25101 25925
= 635 1
+ 25601 51
+ 25604 51
= 25929 1
+ 51 553
+ 1 25931
+ 5 266
+ 51 8
= 25933 25934
spec 34 1 4187
spec 33 51 25936
spec 25935 553 25937
+ 553 51
+ 1 25939
+ 11350 51
+ 5 25941
= 25942 8
+ 11350 1
+ 1 11350
= 25944 25945
spec 15 553 4187
spec 25946 51 25947
refl 25940
law 25949
subst 25943 25939 25931 25948 25950
+ 25604 1
+ 5 25944
= 25952 25953
spec 22 553 24453
spec 25954 51 25955
subst 25930 25940 25932 25951 25956
subst 25930 25932 25602 25938 25957
s 25601
= 1 25929
+ 25601 0
s 25961
+ 25604 0
s 25963
= 25964 199
add0 25601
law 25966
refl 25962
law 25968
subst 25965 25961 25601 25967 25969
addS 25601 0
law 25971
subst 25930 25962 25959 25970 25972
refl 25928
law 25974
subst 25960 25928 25959 25973 25975
= 635 199
= 347 1
* 19521 1
* 21027 5
= 25980 1
+ 55 696
+ 428 10686
= 25983 1
+ 1 696
+ 5 10686
= 25986 8
refl 25985
law 25988
subst 25987 696 553 20910 25989
+ 1 10686
= 25983 25991
refl 25982
law 25993
subst 25992 55 1 17584 25994
subst 25984 25985 25601 25990 25995
* 21027 1
+ 55 20892
= 25997 25998
spec 6440 118 6441
spec 25999 1 26000
subst 25981 25982 25601 25996 26001
= 347 64
refl 283
law 26004
subst 26003 278 19521 25480 26005
subst 25978 25979 25601 26002 26006
refl 839
law 26008
subst 25977 283 25601 26007 26009
subst 25927 25959 25928 25976 26010
subst 25927 25928 25602 25958 26011
refl 841
law 26013
subst 25926 839 25602 26012 26014
subst 25600 25919 25603 25924 26015
subst 25600 25603 25532 25918 26016
refl 842
law 26018
subst 25599 841 25532 26017 26019
subst 25103 25533 25115 25598 26020
subst 25103 25115 846 25528 26021
gen 26022
gen 26023
gen 26024
gen 26025
mp 851 25099 26026
intro 26027
imp 820 23890
all 26029
imp 26030 89
all 26031
imp 26032 89
imp 210 26033
all 26034
spec 26034 1 4187
mp 92 26036 17651
intro 26037
imp 282 23890
all 26039
imp 26040 89
all 26041
imp 26042 89
imp 335 26043
imp 26034 26044
all 26045
= 7 0
imp 26047 89
all 26048
imp 26049 89
imp 26050 829
all 26051
imp 26052 89
all 26053
imp 26054 89
imp 97 26055
ind 26034
* 6 118
s 26058
* 26059 1
* 298 0
s 26061
= 26060 26062
imp 26063 89
all 26064
imp 26065 89
imp 26050 26066
all 26067
spec 26053 0 4187
spec 187 1 4187
imp 97 192
imp 568 26071
= 473 17
imp 26073 89
all 26074
imp 26075 89
imp 114 21641
imp 26076 26077
all 26078
spec 131 199 4187
spec 26079 0 26080
spec 26072 1 26081
mp 26050 26082 4187
mp 97 26083 17676
mp 186 26070 26084
intro 26085
dne 26086
intro 26087
gen 26088
mp 26068 26069 26089
intro 26090
intro 26091
mp 26056 26057 26092
mp 335 19437 4187
mp 210 4187 26094
= 7 339
imp 26096 89
all 26097
imp 26098 89
* 23336 17
s 26100
= 23900 26101
imp 26102 89
all 26103
imp 26104 89
imp 26099 26105
all 26106
imp 26107 89
all 26108
imp 26109 89
* 781 5
= 26111 24094
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
all 26116
= 119 118
imp 26118 89
all 26119
imp 26120 89
* 895 5
= 26122 24106
imp 26123 89
all 26124
imp 26125 89
imp 26126 89
all 26127
imp 26128 89
imp 23881 26129
imp 24042 26130
imp 23334 26131
imp 2767 26132
imp 22929 23380
imp 270 26134
all 26135
* 972 5
s 24132
= 26137 26138
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
imp 335 26145
imp 23461 26146
imp 26136 26147
imp 2763 26148
all 26149
= 59 506
imp 26151 89
all 26152
imp 26153 89
imp 765 26154
imp 270 26155
all 26156
* 1004 5
* 1775 1
s 26159
= 26158 26160
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
all 26165
imp 26166 89
imp 335 26167
imp 776 26168
imp 26157 26169
imp 2753 26170
all 26171
all 26172
spec 797 118 4187
spec 26173 17 26174
spec 26150 17 26175
spec 26133 5 26176
mp 761 26177 4187
mp 772 26178 4187
spec 92 17 4187
mp 26121 26179 26180
mp 1026 26181 4187
= 7 342
imp 26183 89
all 26184
imp 26185 89
* 24224 17
s 26187
= 24256 26188
imp 26189 89
all 26190
imp 26191 89
imp 26186 26192
all 26193
imp 26194 89
all 26195
imp 26196 89
= 7 444
imp 26198 89
all 26199
imp 26200 89
* 23601 1
* 23629 17
s 26203
= 26202 26204
imp 26205 89
all 26206
imp 26207 89
imp 26201 26208
all 26209
imp 26210 89
all 26211
imp 26212 89
* 133 26188
+ 26214 17
* 24224 26215
s 26216
= 24256 26217
imp 26218 89
all 26219
imp 26220 89
imp 26186 26221
all 26222
* 17 24094
+ 26224 1
spec 26211 26225 4187
* 1004 1
= 26227 5
imp 26228 89
all 26229
imp 26230 89
s 24329
* 23954 26232
* 118 26232
+ 26234 5
* 23336 26235
s 26236
= 1 26217
* 24224 1
s 26239
* 133 26240
+ 26241 1
* 24224 26242
s 26243
* 24226 26240
= 26244 26245
* 23629 1
s 26247
* 5 26248
+ 26249 1
* 23629 26250
s 26251
* 23629 5
s 26253
* 26254 26248
= 26252 26255
all 26256
spec 808 23336 4187
spec 26257 118 26258
spec 26246 5 26259
refl 26237
law 26261
subst 26238 26237 26233 26260 26262
imp 6319 89
* 24226 26188
= 24256 26265
imp 26266 89
all 26267
imp 26268 89
* 23629 341
s 26270
= 26227 26271
imp 26272 89
all 26273
imp 26274 89
* 26271 5
= 26227 26276
imp 26277 89
all 26278
imp 26279 89
imp 26275 26280
= 24176 17
imp 26282 89
all 26283
imp 26284 89
= 24176 69
imp 26286 89
all 26287
imp 26288 89
imp 26285 26289
all 26290
* 199 443
s 26292
spec 707 26293 4187
spec 26291 23954 26294
spec 26281 26232 26295
= 7 341
imp 26297 89
all 26298
imp 26299 89
= 26202 26271
imp 26301 89
all 26302
imp 26303 89
imp 24253 26304
spec 26305 1 4187
spec 216 1 4187
spec 215 133 26307
spec 710 1 4187
spec 709 133 26309
mp 26186 26310 4187
mp 6309 26308 26311
mp 26264 26312 4187
mp 26300 26306 26313
mp 24260 26296 26314
mp 26269 4187 26315
intro 26316
* 23629 118
s 26318
* 26271 26319
= 26202 26320
imp 26321 89
all 26322
imp 26323 89
subst 6481 1 133 4187 6483
* 444 506
s 26326
* 26327 1
= 26328 5
imp 26329 89
all 26330
imp 26331 89
* 26232 23954
= 1 26265
* 24226 1
* 1 24226
= 26335 26336
spec 66 23954 4187
spec 26337 26232 26338
refl 26233
law 26340
subst 26334 26233 26333 26339 26341
* 22630 1
= 26343 26188
imp 26344 89
all 26345
imp 26346 89
= 26328 26319
imp 26348 89
all 26349
imp 26350 89
* 26319 5
= 26328 26352
imp 26353 89
all 26354
imp 26355 89
imp 26351 26356
* 1852 1009
s 26358
* 26359 1
= 26360 17
imp 26361 89
all 26362
imp 26363 89
= 26360 69
imp 26365 89
all 26366
imp 26367 89
imp 26364 26368
all 26369
spec 707 22601 4187
spec 26370 26232 26371
spec 26357 23954 26372
* 22601 17
= 26374 26232
spec 26345 17 4187
mp 26375 26376 4187
intro 26377
mp 26347 26373 26378
subst 26332 26333 26233 26342 26379
subst 26324 133 1 26325 26380
mp 26269 4187 26381
intro 26382
mp 26264 26317 26383
intro 26384
dne 26385
subst 26231 26233 26237 26263 26386
intro 26387
gen 26388
mp 26223 26226 26389
intro 26390
mp 26213 4187 26391
intro 26392
gen 26393
mp 26114 4187 26394
intro 26395
dne 26396
mp 26197 4187 26397
intro 26398
gen 26399
mp 26117 26182 26400
intro 26401
dne 26402
mp 26110 4187 26403
intro 26404
gen 26405
mp 26032 26095 26406
intro 26407
dne 26408
intro 26409
intro 26410
gen 26411
mp 26046 26093 26412
mp 26035 26038 26413
intro 26414
intro 26415
gen 26416
gen 26417
mp 838 26028 26418
intro 26419
s 154
* 17 26421
+ 26422 5
* 118 26423
s 26424
= 26425 1
* 17 17
* 5 26427
* 1 26428
+ 21348 6472
+ 26429 26430
+ 51 26431
s 750
* 26433 26421
= 1 26434
= 26434 1
+ 51 6472
+ 51 21348
* 26437 26438
+ 51 25105
+ 51 6331
* 26440 26441
= 26442 1
+ 26429 6472
+ 26438 26444
* 5 25108
+ 26446 25105
+ 26441 26447
= 26448 1
+ 21348 26444
+ 51 26450
+ 6331 26447
+ 51 26452
= 26453 266
+ 26446 1
+ 6331 26455
+ 6331 1
+ 26446 26457
= 26456 26458
+ 21780 8
+ 21780 1
+ 5 26461
= 26460 26462
all 26463
spec 34 21348 4187
spec 26464 26429 26465
spec 26459 6472 26466
refl 26451
law 26468
subst 26454 26450 26431 26467 26469
+ 26441 1
+ 51 26457
= 26471 26472
= 19330 25934
all 26474
spec 23 51 4187
spec 26475 21348 26476
spec 26473 26444 26477
subst 26449 26451 26432 26470 26478
* 51 26438
* 6472 26438
+ 26480 26481
* 51 26441
* 25105 26441
+ 26483 26484
= 26485 1
+ 26438 26481
+ 26441 26484
= 26488 26471
= 26484 1
+ 6472 26429
+ 25105 1
+ 1 25105
= 26492 26493
spec 15 6472 4187
spec 26494 26429 26495
* 6472 21348
+ 25410 26497
* 25105 51
* 25105 6331
+ 26499 26500
= 26501 1
+ 6472 26497
+ 25105 26500
= 26504 26492
= 26500 1
* 1 26427
* 5 26507
* 5 25107
* 17 26509
= 26510 1
* 64 26427
spec 25419 26427 25420
* 59 26427
* 69 25107
* 1 25107
= 26515 26516
= 70 21348
spec 66 5 4187
spec 26518 1 26519
refl 26514
law 26521
subst 26517 59 64 26520 26522
= 1 26515
spec 11416 1 11417
spec 84 26427 26525
subst 26524 26514 26508 26526 26522
subst 26511 26514 26512 26523 26527
subst 26511 26512 26429 26513 26528
* 17 21348
* 5 26530
* 118 6331
* 17 26532
= 26533 70
= 26532 1
* 21348 17
* 6331 1
* 5 696
= 26537 26538
spec 85 17 10967
spec 26539 17 26540
* 70 17
* 154 118
= 26543 553
= 696 553
spec 66 17 4187
spec 26545 1 26546
refl 26542
law 26548
subst 26544 70 21348 26547 26549
= 1 26543
spec 25349 1 25350
spec 11415 17 26552
subst 26551 26542 26530 26553 26549
subst 26535 26542 26536 26550 26554
subst 26535 26536 26507 26541 26555
refl 26531
law 26557
subst 26534 26530 26507 26556 26558
* 17 696
= 25437 26560
spec 11416 17 11417
spec 26561 21348 26562
subst 26506 26531 26508 26559 26563
subst 26506 26508 26429 26529 26564
refl 26503
law 26566
subst 26505 26497 26429 26565 26567
+ 1 26500
= 26501 26569
spec 53 6472 4187
refl 26498
law 26572
subst 26570 25410 6472 26571 26573
subst 26502 26503 26491 26568 26574
* 25105 266
+ 26499 25437
= 26576 26577
* 21439 8
* 21439 5
+ 26580 25346
= 26579 26581
all 26582
spec 74 6472 4187
spec 26583 51 26584
spec 26578 21348 26585
subst 26490 26498 26491 26575 26586
subst 26490 26491 26444 26496 26587
refl 26487
law 26589
subst 26489 26481 26444 26588 26590
+ 1 26484
= 26485 26592
= 26483 1
* 51 21348
+ 6485 26595
* 51 6331
+ 6485 26597
= 26598 1
+ 51 26595
+ 51 26597
= 26601 266
spec 56 21348 4187
refl 26600
law 26604
subst 26602 26595 21348 26603 26605
+ 1 26597
= 26598 26607
refl 26596
law 26609
subst 26608 6485 51 6492 26610
subst 26599 26600 26438 26606 26611
* 51 266
+ 6485 55
= 26613 26614
spec 25903 51 25904
spec 26615 21348 26616
subst 26594 26596 26438 26612 26617
refl 26482
law 26619
subst 26593 26480 26438 26618 26620
subst 26486 26487 26445 26591 26621
* 26440 1
+ 55 25437
= 26623 26624
spec 6440 6472 6441
spec 26625 26438 26626
subst 26443 26482 26445 26622 26627
subst 26443 26445 26432 26479 26628
* 26437 799
* 26440 26421
= 26631 26623
= 26421 1
+ 21348 51
+ 1 6331
= 26457 26635
spec 15 21348 4187
spec 26636 51 26637
s 21348
+ 6331 51
= 1 26640
= 26640 1
+ 21348 0
s 26643
+ 6331 0
s 26645
= 26646 199
add0 21348
law 26648
refl 26644
law 26650
subst 26647 26643 21348 26649 26651
addS 21348 0
law 26653
subst 26642 26644 26639 26652 26654
refl 26634
law 26656
subst 26641 26634 26639 26655 26657
= 26421 199
refl 799
law 26660
subst 26659 70 21348 26547 26661
subst 26633 26639 26634 26658 26662
subst 26633 26634 26438 26638 26663
refl 26630
law 26665
subst 26632 799 26438 26664 26666
* 1 26421
= 26434 26668
= 26433 1
+ 6472 51
spec 26494 51 26495
s 6472
+ 25105 51
= 1 26674
= 26674 1
+ 6472 0
s 26677
+ 25105 0
s 26679
= 26680 199
add0 6472
law 26682
refl 26678
law 26684
subst 26681 26677 6472 26683 26685
addS 6472 0
law 26687
subst 26676 26678 26673 26686 26688
refl 26671
law 26690
subst 26675 26671 26673 26689 26691
= 26433 199
spec 26545 5 26546
refl 804
law 26695
subst 26693 69 6472 26694 26696
subst 26670 26673 26671 26692 26697
subst 26670 26671 26437 26672 26698
refl 805
law 26700
subst 26669 804 26437 26699 26701
subst 26436 26630 26439 26667 26702
subst 26436 26439 26432 26629 26703
subst 26435 805 26432 26704 26701
+ 26431 51
+ 6331 25105
+ 26446 26707
+ 26708 51
= 26709 1
+ 51 26430
+ 26429 26711
+ 26446 266
+ 51 26455
= 26713 26714
* 17 25130
+ 26716 8
+ 26716 1
+ 5 26718
= 26717 26719
all 26720
spec 34 26429 4187
spec 26721 51 26722
spec 26715 26430 26723
+ 26430 51
+ 26429 26725
+ 26707 51
+ 26446 26727
= 26728 26455
= 26727 1
+ 21348 26437
+ 6331 266
= 26732 26472
spec 26464 51 26465
spec 26733 6472 26734
+ 21348 26671
+ 6331 26674
= 26737 26457
refl 26736
law 26739
subst 26738 26671 26437 26672 26740
+ 26707 1
+ 6331 26492
= 26742 26743
+ 21780 5
+ 26745 1
= 26746 26460
all 26747
spec 23 21348 4187
spec 26748 6472 26749
spec 26744 51 26750
subst 26730 26736 26731 26741 26751
subst 26730 26731 26711 26735 26752
refl 26726
law 26754
subst 26729 26725 26711 26753 26755
+ 26708 1
+ 26446 26742
= 26757 26758
+ 26716 5
+ 26760 1
= 26761 26717
all 26762
spec 23 26429 4187
spec 26763 26430 26764
spec 26759 51 26765
subst 26710 26726 26712 26756 26766
subst 26710 26712 26432 26724 26767
s 26431
= 1 26709
+ 26431 0
s 26771
+ 26708 0
s 26773
= 26774 199
add0 26431
law 26776
refl 26772
law 26778
subst 26775 26771 26431 26777 26779
addS 26431 0
law 26781
subst 26710 26772 26769 26780 26782
refl 26706
law 26784
subst 26770 26706 26769 26783 26785
= 26425 199
= 26424 1
* 1 6472
+ 26789 5
+ 1 26790
* 17 26791
* 5 25105
+ 26793 17
+ 5 26794
* 118 26795
= 26796 1
* 17 26790
+ 70 26798
* 118 26794
+ 154 26800
= 26801 1
+ 21348 26798
+ 6331 26800
= 26804 26457
= 26800 1
* 17 26789
+ 26807 69
* 118 26793
+ 26809 750
= 26810 1
+ 26429 69
+ 26446 750
= 26813 26455
refl 26812
law 26815
subst 26814 69 6472 26694 26816
+ 1 750
= 26810 26818
= 26809 1
* 17 6472
* 1 26821
* 5 25799
= 26823 59
= 25799 1
* 6472 17
spec 26561 17 26562
* 69 17
= 25805 553
refl 26828
law 26830
subst 26829 69 6472 26694 26831
= 1 25805
* 750 1
* 118 70
= 26834 26835
spec 25349 5 25350
spec 26836 17 26837
subst 26833 26828 26821 26838 26831
subst 26825 26828 26826 26832 26839
subst 26825 26826 26428 26827 26840
refl 26822
law 26842
subst 26824 26821 26428 26841 26843
* 21348 6472
spec 26539 6472 26540
* 70 6472
* 154 25105
= 26848 25106
refl 26847
law 26850
subst 26849 70 21348 26547 26851
= 1 26848
spec 11415 6472 26552
subst 26853 26847 26807 26854 26851
subst 26820 26847 26845 26852 26855
subst 26820 26845 26822 26846 26856
subst 26820 26822 26429 26844 26857
refl 26808
law 26859
subst 26819 26807 26429 26858 26860
subst 26811 26812 26444 26817 26861
+ 26793 1
* 118 26863
+ 26809 696
= 26864 26865
spec 25319 26789 25320
spec 26866 5 26867
subst 26806 26808 26444 26862 26868
refl 26803
law 26870
subst 26805 26798 26444 26869 26871
+ 1 26800
= 26801 26873
refl 26799
law 26875
subst 26874 70 21348 26547 26876
subst 26802 26803 26450 26872 26877
spec 25319 1 25320
spec 24521 26790 26879
subst 26797 26799 26450 26878 26880
subst 26797 26450 26431 26467 26881
= 26424 696
= 26423 1
+ 26790 1
+ 26794 5
= 26886 1
+ 26789 13
+ 26793 8
+ 5 26863
= 26889 26890
* 17 21439
+ 26892 8
+ 26892 1
+ 5 26894
= 26893 26895
all 26896
spec 34 26789 4187
spec 26897 1 26898
spec 26891 5 26899
+ 26789 8
+ 26793 18
= 26902 26863
refl 26901
law 26904
subst 26903 8 13 24704 26905
+ 26794 1
+ 26793 25
= 26907 26908
+ 26892 5
+ 26910 1
= 26911 26893
all 26912
spec 23 26789 4187
spec 26913 5 26914
spec 26909 1 26915
subst 26887 26901 26888 26906 26916
subst 26887 26888 26791 26900 26917
= 26423 13
= 26422 1
* 5 26438
* 17 26441
= 26922 1
+ 5 26789
spec 23859 26789 23860
* 5 21348
+ 24505 26926
* 17 6331
+ 24508 26928
= 26929 1
+ 5 26926
+ 17 26928
= 26932 25
= 26928 1
* 64 17
spec 25419 17 25420
* 59 17
* 69 118
= 26938 553
refl 26937
law 26940
subst 26939 59 64 26520 26941
= 1 26938
spec 84 17 26525
subst 26943 26937 26926 26944 26941
subst 26934 26937 26935 26942 26945
subst 26934 26935 26789 26936 26946
refl 26931
law 26948
subst 26933 26926 26789 26947 26949
+ 1 26928
= 26929 26951
refl 26927
law 26953
subst 26952 24505 5 20685 26954
subst 26930 26931 26924 26950 26955
spec 24537 21348 24538
subst 26923 26927 26924 26956 26957
subst 26923 26924 26790 26925 26958
= 26422 70
refl 800
law 26961
subst 26960 799 26438 26664 26962
subst 26920 26921 26790 26959 26963
refl 801
law 26965
subst 26919 800 26790 26964 26966
subst 26884 26885 26791 26918 26967
refl 802
law 26969
subst 26883 801 26791 26968 26970
subst 26788 26792 26431 26882 26971
refl 803
law 26973
subst 26787 802 26431 26972 26974
subst 26426 26769 26706 26786 26975
subst 26426 26706 26432 26768 26976
subst 26426 26432 805 26705 26977
gen 26978
gen 26979
gen 26980
mp 809 26420 26981
intro 26982
* 2671 5
* 22601 1
s 26985
= 26984 26986
imp 26987 89
all 26988
imp 26989 89
imp 26990 89
all 26991
imp 26992 89
= 58 341
imp 26994 89
all 26995
spec 23333 199 4187
spec 276 1 4187
mp 276 26997 26998
= 119 133
imp 27000 89
all 27001
imp 27002 89
imp 941 192
imp 23219 27004
spec 26079 17 26080
spec 27005 118 27006
+ 199 5
= 27008 17
spec 818 5 4187
+ 6 17
= 27011 1
+ 51 13
+ 174 5
= 1 27014
= 27014 1
+ 19472 5
= 27017 1
+ 51 18
= 27019 266
refl 25934
law 27021
subst 27020 8 13 24704 27022
+ 51 25
= 19477 27024
spec 26475 5 26476
spec 27025 1 27026
subst 27018 25934 27013 27023 27027
= 27014 13
= 174 1
spec 23859 51 23860
= 1 20997
= 20997 1
= 21005 199
add0 5
law 27035
refl 19447
law 27037
subst 27034 19446 5 27036 27038
addS 5 0
law 27040
subst 27033 19447 6 27039 27041
refl 19325
law 27043
subst 27032 19325 6 27042 27044
subst 27030 19325 6436 27031 27045
refl 7
law 27047
subst 27029 6 6436 27046 27048
subst 27016 19330 27013 27028 27049
subst 27015 7 27013 27050 27048
+ 266 5
spec 26475 1 26476
spec 26474 5 27053
= 27011 42
refl 27008
law 27056
subst 27055 199 266 19458 27057
subst 27012 27052 27013 27054 27058
subst 27012 27013 7 27051 27059
subst 27012 7 17 4187 27060
mp 27009 27010 27061
intro 27062
mp 820 27007 27063
mp 27003 27064 4187
mp 23881 26999 27065
* 23482 5
s 26343
= 27067 27068
imp 27069 89
all 27070
imp 27071 89
imp 27072 89
all 27073
imp 27074 89
* 2671 1
* 2670 2670
* 2670 27077
s 27078
= 27076 27079
imp 27080 89
all 27081
= 266 2670
imp 27083 89
all 27084
imp 27085 89
spec 748 777 4187
= 266 347
imp 27088 89
all 27089
imp 27090 89
imp 270 27091
imp 24050 27092
spec 626 174 4187
spec 27093 341 27094
mp 24046 27095 24071
mp 2763 27096 4187
mp 27086 27087 27097
* 2532 5
s 26328
= 27099 27100
imp 27101 89
all 27102
imp 27103 89
imp 27104 89
all 27105
imp 27106 89
* 339 17
* 339 23481
* 27108 27109
+ 27110 5
* 23482 27111
= 27112 27068
imp 27113 89
all 27114
imp 27115 89
* 278 2670
* 6527 27117
+ 27118 1
spec 27105 27119 4187
* 2671 27119
* 22601 27118
s 27122
= 27121 27123
spec 27114 27118 4187
= 27112 1
* 2671 27118
+ 27127 27076
* 23482 27110
+ 27129 27067
= 27130 1
+ 27127 27079
* 23481 23481
* 23481 27133
s 27134
+ 27129 27135
= 27136 1
* 894 27118
s 27138
+ 27127 27139
* 3075 27110
s 27141
+ 27129 27142
= 27143 1
+ 2671 894
* 27145 27118
s 27146
+ 23482 3075
* 27148 27110
s 27149
* 1 27110
s 27151
= 27150 27152
= 1 22630
= 22630 1
+ 278 174
* 27156 443
s 27157
+ 339 278
* 27159 449
s 27160
= 27161 1
+ 2670 894
s 27163
= 1 27148
+ 23482 1
+ 23481 1
s 27167
= 27166 27168
spec 11 2670 4187
spec 27169 894 27170
refl 27145
law 27172
subst 27165 27145 27164 27171 27173
= 27161 199
* 27159 1
+ 350 283
= 27176 27177
+ 342 5
* 27179 1
+ 18128 59
= 27180 27181
all 27182
spec 80 278 4187
spec 27183 174 27184
spec 27178 443 27185
refl 27158
law 27187
subst 27175 27157 27163 27186 27188
subst 27162 27164 27145 27174 27189
s 20797
= 22630 27191
+ 278 17
s 27193
= 1 27159
addS 278 17
law 27196
refl 27156
law 27198
subst 27195 27156 27194 27197 27199
= 342 199
+ 339 118
= 1 27202
refl 27193
law 27204
subst 27203 27193 133 4187 27205
refl 339
law 27207
subst 27201 133 27193 27206 27208
subst 24673 27194 27156 27200 27209
refl 22601
law 27211
subst 27192 339 27156 27210 27212
subst 27155 27158 27145 27190 27213
subst 27154 22601 27145 27214 27212
refl 27147
law 27216
subst 27153 27145 22601 27215 27217
+ 27127 27138
s 27219
+ 27129 27141
s 27221
= 27222 199
= 1 27149
* 27148 1
* 23482 1
* 3075 1
+ 27226 27227
= 27225 27228
+ 2532 5
* 27230 1
* 2532 1
+ 27232 59
= 27231 27233
all 27234
spec 80 2671 4187
spec 27235 894 27236
spec 27229 27118 27237
refl 27146
law 27239
subst 27224 27146 27219 27238 27240
refl 27220
law 27242
subst 27223 27219 27146 27241 27243
addS 27127 27138
law 27245
subst 27144 27220 27147 27244 27246
subst 27144 27147 27123 27218 27247
+ 27129 199
= 27136 27249
= 1 27141
= 27141 1
* 174 6527
* 443 27117
* 27253 27254
* 449 27109
* 1 27256
= 27257 27134
* 278 27108
= 1 27259
= 27259 1
* 174 5
* 278 27262
* 278 17
* 339 27264
= 27265 350
refl 27263
law 27267
subst 27266 27262 443 4187 27268
+ 26793 6331
+ 6472 27270
+ 5 27271
= 1 27265
= 27265 1
+ 5 6472
* 19521 27275
* 21027 25110
= 27277 1
+ 27275 27270
+ 25110 1
+ 17 26492
= 27280 27281
spec 24410 6472 24411
spec 27282 27270 27283
* 51 27275
* 118 27275
+ 27285 27286
* 51 25110
* 133 25110
+ 27288 27289
= 27290 1
+ 27275 27286
+ 25110 27289
= 27293 27280
= 27289 1
+ 6331 26793
+ 1 21780
= 26461 27297
spec 15 6331 4187
spec 27298 26793 27299
* 118 6472
+ 154 27301
* 133 25105
+ 152 27303
= 27304 1
+ 6331 27301
+ 21780 27303
= 27307 26461
= 27303 1
* 5 750
* 17 20592
= 27311 70
refl 27310
law 27313
subst 27312 750 25105 25506 27314
* 6331 17
* 21780 1
* 17 20892
= 27317 27318
spec 11416 118 11417
spec 27319 17 27320
* 154 17
* 152 118
= 27323 553
refl 27322
law 27325
subst 27324 154 6331 25834 27326
= 1 27323
* 152 1
* 133 70
= 27329 27330
spec 20921 5 20922
spec 27331 17 27332
subst 27328 27322 27301 27333 27326
subst 27309 27322 27316 27327 27334
subst 27309 27316 27310 27321 27335
subst 27309 27310 26793 27315 27336
refl 27306
law 27338
subst 27308 27301 26793 27337 27339
+ 1 27303
= 27304 27341
refl 27302
law 27343
subst 27342 154 6331 25834 27344
subst 27305 27306 27296 27340 27345
* 133 25
+ 152 20892
= 27347 27348
* 341 8
+ 17630 6381
= 27350 27351
all 27352
spec 74 118 4187
spec 27353 5 27354
spec 27349 6472 27355
subst 27295 27302 27296 27346 27356
subst 27295 27296 27270 27300 27357
refl 27292
law 27359
subst 27294 27286 27270 27358 27360
+ 1 27289
= 27290 27362
= 27288 1
* 51 6472
+ 428 27365
+ 1332 25878
= 27367 1
+ 5 27365
+ 17 25878
= 27370 25
spec 56 6472 4187
refl 27369
law 27373
subst 27371 27365 6472 27372 27374
+ 1 25878
= 27367 27376
refl 27366
law 27378
subst 27377 428 5 25892 27379
subst 27368 27369 27275 27375 27380
spec 25899 6472 25905
subst 27364 27366 27275 27381 27382
refl 27287
law 27384
subst 27363 27285 27275 27383 27385
subst 27291 27292 27279 27361 27386
spec 25999 27275 26000
subst 27278 27287 27279 27387 27388
subst 27278 27279 27272 27284 27389
* 19521 27262
* 21027 27264
= 27392 25997
= 27264 1
* 19472 5
* 19521 17
= 27396 1
+ 428 69
+ 1332 750
= 27399 1
+ 5 69
+ 17 750
= 27402 25
refl 27401
law 27404
subst 27403 69 6472 26694 27405
= 27399 26818
refl 27398
law 27408
subst 27407 428 5 25892 27409
subst 27400 27401 27275 27406 27410
= 25979 25982
spec 6440 17 6441
spec 27412 5 27413
subst 27397 27398 27275 27411 27414
= 27264 21348
refl 27262
law 27417
subst 27416 174 19472 21017 27418
subst 27394 27395 27275 27415 27419
refl 27391
law 27421
subst 27393 27262 27275 27420 27422
* 1 27264
= 27265 27424
subst 27425 278 19521 25480 27268
subst 27274 27391 27276 27423 27426
subst 27274 27276 27272 27390 27427
subst 27273 27263 27272 27428 27268
+ 5 6331
* 19472 27430
+ 17 21780
* 19521 27432
= 27433 1
+ 6472 26793
+ 27430 27435
+ 25105 26892
+ 27432 27437
= 27438 1
+ 6331 27435
+ 5 27440
+ 21780 27437
+ 17 27442
= 27443 25
= 27442 1
+ 6472 27296
+ 21780 26892
+ 25105 27447
= 27448 26492
refl 27446
law 27450
subst 27449 27296 27270 27300 27451
+ 21780 26492
+ 25105 26461
= 27453 27454
+ 1044 8
+ 1044 1
+ 5 27457
= 27456 27458
all 27459
spec 34 6331 4187
spec 27460 6472 27461
spec 27455 26793 27462
subst 27445 27446 27271 27452 27463
refl 27441
law 27465
subst 27444 27440 27271 27464 27466
+ 27432 1
+ 17 26461
= 27468 27469
spec 24410 6331 24411
spec 27470 27435 27471
subst 27439 27441 27272 27467 27472
* 51 27430
* 17 27430
+ 27474 27475
* 51 27432
* 118 27432
+ 27477 27478
= 27479 1
+ 27430 27475
+ 27432 27478
= 27482 27468
= 27478 1
+ 69 26928
* 118 21780
+ 750 27486
= 27487 1
+ 6472 26928
+ 25105 27486
= 27490 26492
= 27486 1
* 6472 118
spec 26561 118 26562
* 750 133
= 27495 19720
refl 26938
law 27497
subst 27496 69 6472 26694 27498
= 1 27495
spec 26836 118 26837
subst 27500 26938 26928 27501 27498
subst 27492 26938 27493 27499 27502
subst 27492 27493 26793 27494 27503
refl 27489
law 27505
subst 27491 26928 26793 27504 27506
+ 1 27486
= 27487 27508
refl 27485
law 27510
subst 27509 69 6472 26694 27511
subst 27488 27489 27435 27507 27512
* 118 25
+ 750 696
= 27514 27515
spec 25319 5 25320
spec 27516 6331 27517
subst 27484 27485 27435 27513 27518
refl 27481
law 27520
subst 27483 27475 27435 27519 27521
+ 1 27478
= 27479 27523
= 27477 1
+ 428 26597
* 51 21780
+ 1332 27527
= 27528 1
+ 5 26597
+ 17 27527
= 27531 25
spec 56 6331 4187
refl 27530
law 27534
subst 27532 26597 6331 27533 27535
+ 1 27527
= 27528 27537
refl 27526
law 27539
subst 27538 428 5 25892 27540
subst 27529 27530 27430 27536 27541
spec 25899 6331 25905
subst 27525 27526 27430 27542 27543
refl 27476
law 27545
subst 27524 27474 27430 27544 27546
subst 27480 27481 27436 27522 27547
spec 27412 27430 27413
subst 27434 27476 27436 27548 27549
subst 27434 27436 27272 27473 27550
* 19472 6527
* 19521 27108
= 27553 25979
= 27108 1
* 19521 5
* 21027 17
= 27557 1
+ 428 154
+ 1332 152
= 27560 1
+ 5 154
+ 17 152
= 27563 25
refl 27562
law 27565
subst 27564 154 6331 25834 27566
+ 1 152
= 27560 27568
refl 27559
law 27570
subst 27569 428 5 25892 27571
subst 27561 27562 27430 27567 27572
spec 25999 5 26000
subst 27558 27559 27430 27573 27574
= 27108 21348
refl 6527
law 27577
subst 27576 278 19521 25480 27578
subst 27555 27556 27430 27575 27579
refl 27552
law 27581
subst 27554 6527 27430 27580 27582
* 1 27108
= 27259 27584
refl 27253
law 27586
subst 27585 174 19472 21017 27587
subst 27261 27552 27431 27583 27588
subst 27261 27431 27272 27551 27589
subst 27261 27272 27263 27429 27590
subst 27261 27263 2670 27269 27591
subst 27260 27253 2670 27592 27587
* 23481 1
= 27594 27134
= 1 27256
= 27256 1
* 443 278
* 27598 2670
* 449 339
* 27600 23481
* 1 23481
= 27601 27602
* 449 1
= 27604 20797
spec 66 443 4187
spec 27605 278 27606
refl 27599
law 27608
subst 27603 27598 2670 27607 27609
= 1 27601
* 27600 1
* 449 350
= 27612 27613
* 11172 1
* 506 59
= 27615 27616
all 27617
spec 86 443 4187
spec 27618 278 27619
spec 27614 2670 27620
subst 27611 27599 27254 27621 27609
subst 27597 27599 27077 27610 27622
refl 27254
law 27624
subst 27596 27254 27077 27623 27625
refl 27078
law 27627
subst 27595 27077 27254 27626 27628
subst 27258 2670 27253 27593 27629
* 27108 1
* 3075 27631
* 27259 27604
= 27632 27633
* 22573 59
* 506 1
* 347 27636
= 27635 27637
all 27638
* 1643 59
* 526 70
= 27640 27641
all 27642
all 27643
spec 756 174 4187
spec 27644 443 27645
spec 27639 6527 27646
spec 27634 27117 27647
subst 27252 27255 27078 27630 27648
refl 27138
law 27650
subst 27251 27138 27078 27649 27651
refl 27132
law 27653
subst 27250 27078 27138 27652 27654
subst 27137 27140 27123 27248 27655
+ 27129 1
= 27130 27657
refl 27128
law 27659
subst 27658 27076 27079 4187 27660
subst 27131 27132 27123 27656 27661
+ 27110 1
* 23482 27663
+ 27129 27226
= 27664 27665
* 2532 8
+ 27099 27232
= 27667 27668
all 27669
spec 74 2671 4187
spec 27670 27118 27671
spec 27666 1 27672
subst 27126 27128 27123 27662 27673
mp 27124 27125 27674
intro 27675
mp 27116 27120 27676
intro 27677
mp 27107 4187 27678
intro 27679
gen 27680
mp 27082 27098 27681
intro 27682
dne 27683
mp 27075 4187 27684
intro 27685
gen 27686
mp 26996 27066 27687
intro 27688
dne 27689
mp 26993 4187 27690
intro 27691
gen 27692
mp 334 4187 27693
intro 27694
dne 27695
intro 27696
intro 27697
intro 27698
intro 27699
gen 27700
gen 27701
gen 27702
gen 27703
mp 798 26983 27704
intro 27705
* 20592 69
= 27707 1
* 118 83
* 118 69
* 133 27710
= 27711 1
* 118 25418
* 152 154
= 1 27714
spec 27331 70 27332
refl 752
law 27717
subst 27715 752 27713 27716 27718
= 27711 20892
= 27710 1
* 17 154
= 1 27722
= 27722 1
= 27722 70
refl 25418
law 27726
subst 27725 70 21348 26547 27727
subst 27724 26926 26789 26947 27728
subst 27723 25418 26789 27729 27727
* 17 64
= 27301 1
* 1 69
= 27310 59
refl 27733
law 27735
subst 27734 69 6472 26694 27736
* 21348 5
spec 26539 5 26540
* 70 5
= 27322 21348
refl 27740
law 27742
subst 27741 70 21348 26547 27743
= 1 27322
spec 11415 5 26552
subst 27745 27740 27731 27746 27743
subst 27732 27740 27738 27744 27747
subst 27732 27738 27733 27739 27748
subst 27732 27733 26789 27737 27749
= 27710 696
refl 83
law 27752
subst 27751 59 64 26520 27753
subst 27721 27731 26789 27750 27754
subst 27721 26789 25418 27730 27755
refl 27709
law 27757
subst 27720 83 25418 27756 27758
subst 27712 27713 752 27719 27759
spec 25814 59 25815
subst 27708 27709 752 27760 27761
gen 27762
gen 27763
gen 27764
gen 27765
mp 757 27706 27766
intro 27767
spec 271 1 4187
mp 270 27769 4187
* 174 1
* 17 26427
s 27772
= 27771 27773
imp 27774 89
all 27775
imp 27776 89
s 59
* 6 27778
= 27779 743
spec 27775 27778 4187
s 64
* 199 27782
* 1 1
* 1 27784
s 27785
= 27783 27786
subst 6341 5 199 4187 6343
* 6 5
s 27789
* 22241 27790
= 27791 1
+ 27784 27785
+ 27784 27793
+ 27784 27794
+ 1 27795
+ 1 27796
+ 1 27797
+ 51 27798
+ 51 27799
* 199 199
* 199 27801
s 27802
* 6 6
* 6 27804
s 27805
= 1 27806
= 27806 1
+ 27799 51
+ 741 742
+ 741 27810
+ 741 27811
+ 5 27812
+ 5 27813
+ 5 27814
+ 51 27815
+ 27816 51
= 27817 1
+ 27798 51
+ 51 27819
+ 27815 51
+ 51 27821
= 27822 266
= 27821 1
+ 51 27797
+ 1 27825
spec 25935 27797 25937
+ 27797 51
+ 1 27828
+ 27814 51
+ 5 27830
= 27831 8
= 27830 1
+ 51 27796
+ 1 27834
spec 25935 27796 25937
+ 27796 51
+ 1 27837
+ 27813 51
+ 5 27839
= 27840 8
= 27839 1
+ 51 27795
+ 1 27843
spec 25935 27795 25937
+ 27795 51
+ 1 27846
+ 27812 51
+ 5 27848
= 27849 8
= 27848 1
+ 51 27794
+ 27784 27852
+ 741 266
+ 741 1
+ 51 27855
= 27854 27856
+ 26427 8
+ 26427 1
+ 5 27859
= 27858 27860
all 27861
spec 34 27784 4187
spec 27862 51 27863
spec 27857 27794 27864
+ 27794 51
+ 27784 27866
+ 27811 51
+ 741 27868
= 27869 27855
= 27868 1
+ 51 27793
+ 27784 27872
spec 27857 27793 27864
+ 27793 51
+ 27784 27875
+ 27810 51
+ 741 27877
= 27878 27855
= 27877 1
+ 51 27785
+ 27784 27881
spec 27857 27785 27864
+ 27785 51
+ 27784 27884
+ 742 51
+ 741 27886
= 27887 27855
+ 742 1
+ 1 742
= 27889 27890
spec 15 27785 4187
spec 27891 51 27892
refl 27885
law 27894
subst 27888 27884 27881 27893 27895
+ 27810 1
+ 741 27889
= 27897 27898
+ 26427 5
+ 27900 1
= 27901 27858
all 27902
spec 23 27784 4187
spec 27903 27785 27904
spec 27899 51 27905
subst 27880 27885 27882 27896 27906
subst 27880 27882 27872 27883 27907
refl 27876
law 27909
subst 27879 27875 27872 27908 27910
+ 27811 1
+ 741 27897
= 27912 27913
spec 27903 27793 27904
spec 27914 51 27915
subst 27871 27876 27873 27911 27916
subst 27871 27873 27852 27874 27917
refl 27867
law 27919
subst 27870 27866 27852 27918 27920
+ 27812 1
+ 741 27912
= 27922 27923
spec 27903 27794 27904
spec 27924 51 27925
subst 27851 27867 27853 27921 27926
subst 27851 27853 27843 27865 27927
refl 27847
law 27929
subst 27850 27846 27843 27928 27930
+ 27813 1
+ 5 27922
= 27932 27933
spec 22 27795 24453
spec 27934 51 27935
subst 27842 27847 27844 27931 27936
subst 27842 27844 27834 27845 27937
refl 27838
law 27939
subst 27841 27837 27834 27938 27940
+ 27814 1
+ 5 27932
= 27942 27943
spec 22 27796 24453
spec 27944 51 27945
subst 27833 27838 27835 27941 27946
subst 27833 27835 27825 27836 27947
refl 27829
law 27949
subst 27832 27828 27825 27948 27950
+ 27815 1
+ 5 27942
= 27952 27953
spec 22 27797 24453
spec 27954 51 27955
subst 27824 27829 27826 27951 27956
subst 27824 27826 27799 27827 27957
refl 27820
law 27959
subst 27823 27819 27799 27958 27960
+ 27816 1
+ 51 27952
= 27962 27963
spec 26475 27798 26476
spec 27964 51 27965
subst 27818 27820 27800 27961 27966
s 27799
= 1 27817
+ 27799 0
s 27970
+ 27816 0
s 27972
= 27973 199
add0 27799
law 27975
refl 27971
law 27977
subst 27974 27970 27799 27976 27978
addS 27799 0
law 27980
subst 27818 27971 27968 27979 27981
refl 27809
law 27983
subst 27969 27809 27968 27982 27984
= 27806 199
= 27805 1
+ 1 27784
+ 1 27988
+ 51 27989
* 266 27990
+ 5 741
+ 5 27992
+ 51 27993
* 6436 27994
= 27995 1
+ 1 27794
+ 27990 27997
+ 5 27811
+ 27994 27999
= 28000 1
+ 27989 27997
+ 51 28002
+ 27993 27999
+ 51 28004
= 28005 266
= 28004 1
+ 27988 27997
+ 1 28008
+ 27992 27999
+ 5 28010
= 28011 8
= 28010 1
+ 27784 27997
+ 1 28014
+ 741 27999
+ 5 28016
= 28017 8
+ 741 8
+ 5 27855
= 28019 28020
spec 27862 1 27863
spec 28021 27794 28022
refl 28015
law 28024
subst 28018 28014 27796 28023 28025
+ 27992 1
= 28027 28020
spec 22 27784 24453
spec 28028 27997 28029
subst 28013 28015 27797 28026 28030
refl 28009
law 28032
subst 28012 28008 27797 28031 28033
+ 27993 1
+ 5 28027
= 28035 28036
spec 22 27988 24453
spec 28037 27997 28038
subst 28007 28009 27798 28034 28039
refl 28003
law 28041
subst 28006 28002 27798 28040 28042
+ 27994 1
+ 51 28035
= 28044 28045
spec 26475 27989 26476
spec 28046 27997 28047
subst 28001 28003 27799 28043 28048
* 51 27990
* 1 27990
+ 28050 28051
* 51 27994
* 5 27994
+ 28053 28054
= 28055 1
+ 27990 28051
+ 27994 28054
= 28058 28044
= 28054 1
* 1 27989
+ 52 28061
* 5 27993
+ 24505 28063
= 28064 1
+ 1 28061
+ 5 28063
= 28067 8
= 28063 1
* 1 27988
+ 27784 28070
* 5 27992
+ 741 28072
= 28073 27855
* 5 8
+ 741 59
= 28075 28076
spec 73 1 24558
spec 28077 27784 28078
refl 28071
law 28080
subst 28074 28070 27793 28079 28081
spec 28077 27988 28078
subst 28069 28071 27794 28082 28083
refl 28066
law 28085
subst 28068 28061 27794 28084 28086
+ 1 28063
= 28064 28088
refl 28062
law 28090
subst 28089 52 1 24566 28091
subst 28065 28066 27997 28087 28092
spec 24573 27989 24574
subst 28060 28062 27997 28093 28094
refl 28057
law 28096
subst 28059 28051 27997 28095 28097
+ 1 28054
= 28055 28099
= 28053 1
* 51 27989
+ 6485 28102
* 51 27993
+ 6485 28104
= 28105 1
+ 51 28102
+ 51 28104
= 28108 266
= 28104 1
* 51 27988
+ 55 28111
* 51 27992
+ 428 28113
= 28114 1
+ 1 28111
+ 5 28113
= 28117 8
= 28113 1
* 51 27784
+ 55 28120
* 51 741
+ 428 28122
= 28123 1
+ 1 28120
+ 5 28122
= 28126 8
spec 56 27784 4187
refl 28125
law 28129
subst 28127 28120 27784 28128 28130
+ 1 28122
= 28123 28132
refl 28121
law 28134
subst 28133 55 1 17584 28135
subst 28124 28125 27988 28131 28136
spec 25903 1 25904
spec 25902 27784 28138
subst 28119 28121 27988 28137 28139
refl 28116
law 28141
subst 28118 28111 27988 28140 28142
+ 1 28113
= 28114 28144
refl 28112
law 28146
subst 28145 55 1 17584 28147
subst 28115 28116 27989 28143 28148
spec 25902 27988 28138
subst 28110 28112 27989 28149 28150
refl 28107
law 28152
subst 28109 28102 27989 28151 28153
+ 1 28104
= 28105 28155
refl 28103
law 28157
subst 28156 6485 51 6492 28158
subst 28106 28107 27990 28154 28159
spec 26615 27989 26616
subst 28101 28103 27990 28160 28161
refl 28052
law 28163
subst 28100 28050 27990 28162 28164
subst 28056 28057 27998 28098 28165
spec 6440 1 6441
spec 6439 27990 28167
subst 27996 28052 27998 28166 28168
subst 27996 27998 27799 28049 28169
* 266 27801
* 6436 27804
= 28172 6437
= 27804 1
* 6436 6436
= 28175 1
+ 266 27988
spec 26474 27988 27053
* 1 266
+ 26613 28179
* 51 6436
* 5 6436
+ 28181 28182
= 28183 1
+ 266 28179
+ 6436 28182
= 28186 19330
= 28182 1
+ 52 27784
+ 24505 741
+ 1 741
= 28190 28191
refl 28189
law 28193
subst 28192 52 1 24566 28194
spec 24573 1 24574
subst 28188 28189 27988 28195 28196
refl 28185
law 28198
subst 28187 28179 27988 28197 28199
+ 1 28182
= 28183 28201
= 28181 1
+ 6485 428
= 28204 1
+ 51 55
+ 51 428
= 28207 266
refl 28206
law 28209
subst 28208 55 1 17584 28210
= 28204 19576
refl 26614
law 28213
subst 28212 6485 51 6492 28214
subst 28205 28206 266 28211 28215
spec 26615 1 26616
subst 28203 26614 266 28216 28217
refl 28180
law 28219
subst 28202 26613 266 28218 28220
subst 28184 28185 28177 28200 28221
spec 6439 266 28167
subst 28176 28180 28177 28222 28223
subst 28176 28177 27990 28178 28224
* 266 199
* 6436 6
= 28227 6437
refl 28226
law 28229
subst 28228 199 266 19458 28230
* 1 6
= 27804 28232
refl 27801
law 28234
subst 28233 199 266 19458 28235
subst 28174 28226 7314 28231 28236
subst 28174 7314 27990 28225 28237
refl 28171
law 28239
subst 28173 27801 27990 28238 28240
* 1 27804
= 27805 28242
refl 27802
law 28244
subst 28243 199 266 19458 28245
subst 27987 28171 27991 28241 28246
subst 27987 27991 27799 28170 28247
refl 27803
law 28249
subst 27986 27802 27799 28248 28250
subst 27808 27968 27809 27985 28251
subst 27808 27809 27800 27967 28252
subst 27807 27803 27800 28253 28250
+ 51 266
+ 51 27988
* 28255 28256
+ 51 6436
+ 51 27992
* 28258 28259
= 28260 1
+ 1 27997
+ 51 28262
+ 28256 28263
+ 5 27999
+ 51 28265
+ 28259 28266
= 28267 1
+ 27988 28263
+ 51 28269
+ 27992 28266
+ 51 28271
= 28272 266
= 28271 1
+ 27784 28263
+ 1 28275
+ 741 28266
+ 5 28277
= 28278 8
= 28277 1
+ 27784 28262
+ 51 28281
+ 741 28265
+ 51 28283
= 28284 266
= 28283 1
spec 28021 27997 28022
subst 28286 28015 27797 28026 28287
refl 28282
law 28289
subst 28285 28281 27797 28288 28290
spec 27857 28262 27864
subst 28280 28282 27825 28291 28292
refl 28276
law 28294
subst 28279 28275 27825 28293 28295
spec 28028 28263 28029
subst 28274 28276 27826 28296 28297
subst 28274 27826 27799 27827 28298
refl 28270
law 28300
subst 28273 28269 27799 28299 28301
+ 28259 1
+ 51 28027
= 28303 28304
spec 26475 27988 26476
spec 28305 28263 28306
subst 28268 28270 27800 28302 28307
* 51 28256
* 266 28256
+ 28309 28310
* 51 28259
* 6436 28259
+ 28312 28313
= 28314 1
+ 28256 28310
+ 28259 28313
= 28317 28303
= 28313 1
+ 1 27793
+ 28256 28320
+ 5 27810
+ 28259 28322
= 28323 1
+ 27988 28320
+ 51 28325
+ 27992 28322
+ 51 28327
= 28328 266
= 28327 1
+ 27784 28320
+ 1 28331
+ 741 28322
+ 5 28333
= 28334 8
spec 28021 27793 28022
refl 28332
law 28337
subst 28335 28331 27997 28336 28338
spec 28028 28320 28029
subst 28330 28332 28262 28339 28340
refl 28326
law 28342
subst 28329 28325 28262 28341 28343
spec 28305 28320 28306
subst 28324 28326 28263 28344 28345
* 1 28256
+ 28309 28347
* 5 28259
+ 28312 28349
= 28350 1
+ 28256 28347
+ 28259 28349
= 28353 28303
= 28349 1
+ 52 28070
+ 24505 28072
= 28357 1
+ 1 28070
+ 5 28072
= 28360 8
refl 28359
law 28362
subst 28361 28070 27793 28079 28363
+ 1 28072
= 28357 28365
refl 28356
law 28367
subst 28366 52 1 24566 28368
subst 28358 28359 28320 28364 28369
spec 24573 27988 24574
subst 28355 28356 28320 28370 28371
refl 28352
law 28373
subst 28354 28347 28320 28372 28374
+ 1 28349
= 28350 28376
= 28312 1
+ 6485 28111
+ 6485 28113
= 28380 1
+ 51 28111
+ 51 28113
= 28383 266
refl 28382
law 28385
subst 28384 28111 27988 28140 28386
= 28380 28144
refl 28379
law 28389
subst 28388 6485 51 6492 28390
subst 28381 28382 28256 28387 28391
spec 26615 27988 26616
subst 28378 28379 28256 28392 28393
refl 28348
law 28395
subst 28377 28309 28256 28394 28396
subst 28351 28352 28321 28375 28397
spec 6439 28256 28167
subst 28319 28348 28321 28398 28399
subst 28319 28321 28263 28346 28400
refl 28316
law 28402
subst 28318 28310 28263 28401 28403
+ 1 28313
= 28314 28405
refl 28311
law 28407
subst 28406 28309 28256 28394 28408
subst 28315 28316 28264 28404 28409
* 28258 1
+ 55 6437
= 28411 28412
spec 6440 266 6441
spec 28413 28256 28414
subst 28261 28311 28264 28410 28415
subst 28261 28264 27800 28308 28416
* 199 1
s 28418
* 28255 28419
* 28258 27790
= 28421 28411
= 27790 1
+ 27988 51
+ 27992 51
= 28425 1
+ 51 27784
+ 1 28427
spec 25935 27784 25937
+ 27784 51
+ 1 28430
+ 741 51
+ 5 28432
= 28433 8
= 27855 28191
spec 15 27784 4187
spec 28435 51 28436
refl 28431
law 28438
subst 28434 28430 28427 28437 28439
spec 28028 51 28029
subst 28426 28431 28428 28440 28441
subst 28426 28428 28256 28429 28442
s 27988
= 1 28425
+ 27988 0
s 28446
+ 27992 0
s 28448
= 28449 199
add0 27988
law 28451
refl 28447
law 28453
subst 28450 28446 27988 28452 28454
addS 27988 0
law 28456
subst 28426 28447 28444 28455 28457
refl 28424
law 28459
subst 28445 28424 28444 28458 28460
= 27790 199
= 27789 1
* 266 1
* 6436 5
= 28465 1
+ 55 27784
+ 428 741
= 28468 28191
refl 28467
law 28470
subst 28469 55 1 17584 28471
spec 6439 1 28167
subst 28466 28467 27988 28472 28473
= 27789 64
refl 28418
law 28476
subst 28475 199 266 19458 28477
subst 28463 28464 27988 28474 28478
refl 28419
law 28480
subst 28462 28418 27988 28479 28481
subst 28423 28444 28424 28461 28482
subst 28423 28424 28256 28443 28483
refl 28420
law 28485
subst 28422 28419 28256 28484 28486
* 1 27790
= 27791 28488
s 199
= 22241 1
+ 266 51
+ 6436 51
= 28493 1
+ 51 19358
+ 51 19325
= 28496 266
refl 28495
law 28498
subst 28497 19358 266 19402 28499
spec 26474 51 27053
subst 28494 28495 28255 28500 28501
s 266
= 1 28493
+ 266 0
s 28505
+ 6436 0
s 28507
= 28508 199
add0 266
law 28510
refl 28506
law 28512
subst 28509 28505 266 28511 28513
addS 266 0
law 28515
subst 28494 28506 28503 28514 28516
refl 28492
law 28518
subst 28504 28492 28503 28517 28519
= 22241 199
refl 28490
law 28522
subst 28521 199 266 19458 28523
subst 28491 28503 28492 28520 28524
subst 28491 28492 28255 28502 28525
* 28490 28419
refl 28527
law 28528
subst 28489 28490 28255 28526 28529
subst 27792 28420 28257 28487 28530
subst 27792 28257 27800 28417 28531
subst 27792 27800 27803 28254 28532
subst 27787 199 5 27788 28533
mp 27780 27781 28534
intro 28535
mp 27777 4187 28536
intro 28537
gen 28538
mp 202 27770 28539
intro 28540
dne 28541
intro 28542
gen 28543
mp 749 27768 28544
intro 28545
= 8 278
imp 28547 89
all 28548
imp 28549 89
imp 28550 726
imp 270 28551
all 28552
imp 28553 730
imp 28554 89
imp 28555 89
imp 270 28556
imp 28557 89
imp 28558 89
all 28559
imp 28560 89
imp 738 28561
all 28562
= 8 0
imp 28564 89
all 28565
imp 28566 89
imp 28567 726
imp 270 28568
all 28569
imp 28570 206
imp 28571 89
imp 28572 89
imp 270 28573
imp 28574 89
imp 28575 89
all 28576
imp 28577 89
ind 738
= 59 174
imp 28580 89
all 28581
imp 28582 89
imp 28567 28583
imp 270 28584
all 28585
imp 108 89
imp 28586 28587
imp 28588 89
imp 28589 89
imp 276 28590
imp 28591 89
spec 28576 199 4187
mp 276 4187 26998
= 266 0
imp 28595 89
all 28596
imp 28597 89
spec 187 0 4187
spec 19612 1 19613
spec 19611 0 28600
mp 270 28601 4187
mp 28567 28602 4187
mp 28598 28599 28603
intro 28604
dne 28605
intro 28606
intro 28607
gen 28608
mp 28586 4187 28609
mp 108 28610 19436
intro 28611
mp 28589 28594 28612
intro 28613
mp 28592 28593 28614
intro 28615
mp 28578 28579 28616
= 8 339
imp 28618 89
all 28619
imp 28620 89
imp 28621 726
imp 270 28622
all 28623
imp 941 89
imp 28624 28625
imp 28626 89
imp 28627 89
imp 270 28628
imp 28629 89
imp 28630 89
all 28631
imp 28632 89
* 5 174
= 266 28634
imp 28635 89
all 28636
imp 28637 89
* 17 278
= 59 28639
imp 28640 89
all 28641
imp 28642 89
imp 28550 28643
imp 270 28644
all 28645
= 119 28634
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
imp 28646 28651
imp 28652 89
imp 28653 89
imp 28638 28654
imp 28655 89
spec 28631 28232 4187
= 266 174
imp 28658 89
all 28659
imp 28660 89
spec 626 1 4187
spec 625 6 28662
mp 270 28663 4187
spec 276 5 4187
mp 28661 28664 28665
mp 28638 4187 28666
= 1 174
imp 28668 89
= 70 118
imp 28670 89
all 28671
imp 28672 89
= 70 154
imp 28674 89
all 28675
imp 28676 89
imp 28673 28677
spec 707 1 4187
spec 706 5 28679
spec 28678 174 28680
imp 765 813
imp 270 28682
spec 28683 1 4187
mp 270 28684 4187
spec 709 17 26309
spec 215 174 26307
mp 28550 28687 4187
mp 28669 28688 4187
mp 282 28686 28689
mp 722 28685 28690
mp 726 28681 28691
mp 28643 4187 28692
intro 28693
= 64 28634
spec 28641 5 4187
= 21348 28639
subst 6481 1 174 4187 6483
* 1 278
= 283 28699
spec 66 174 4187
spec 28700 5 28701
subst 28697 174 1 28698 28702
mp 28695 28696 28703
intro 28704
mp 28643 4187 28705
intro 28706
mp 28669 28694 28707
intro 28708
dne 28709
intro 28710
intro 28711
gen 28712
mp 28646 4187 28713
= 8 28634
imp 28715 89
all 28716
imp 28717 89
spec 23035 1 23036
spec 19490 28232 28719
mp 127 28720 4187
spec 717 1 4187
spec 716 6 28722
mp 28661 28723 28665
mp 28718 28721 28724
mp 28650 28714 28725
intro 28726
mp 28653 28667 28727
intro 28728
mp 28656 28657 28729
intro 28730
intro 28731
mp 127 4187 4187
intro 28733
intro 28734
mp 731 4187 28735
intro 28736
dne 28737
mp 127 28732 28738
intro 28739
mp 729 4187 4187
intro 28741
intro 28742
mp 731 4187 28743
intro 28744
dne 28745
mp 729 28740 28746
intro 28747
mp 732 4187 4187
intro 28749
intro 28750
mp 734 4187 28751
intro 28752
dne 28753
mp 732 28748 28754
intro 28755
mp 734 4187 7063
intro 28757
dne 28758
mp 270 28756 28759
intro 28760
mp 735 28761 4187
mp 28633 4187 28762
intro 28763
gen 28764
mp 737 4187 28765
intro 28766
dne 28767
intro 28768
gen 28769
mp 28563 28617 28770
gen 28771
mp 740 28546 28772
intro 28773
+ 24508 1
= 28775 69
imp 28776 89
all 28777
imp 28778 89
= 25 24508
imp 28780 89
all 28781
imp 28782 89
= 119 25306
imp 28784 89
all 28785
imp 28786 89
+ 25306 1
= 28788 5
imp 28789 89
all 28790
imp 28791 89
imp 28792 127
imp 28787 28793
spec 19491 24505 19492
spec 28794 59 28795
= 5 24505
spec 19397 24505 19398
= 1 24508
refl 24505
law 28800
subst 28799 24505 5 20685 28801
mp 28797 28798 28802
mp 28783 28796 28803
= 28788 154
imp 28805 89
all 28806
imp 28807 89
imp 270 28808
imp 26121 28809
= 153 10686
imp 28811 89
all 28812
imp 28813 89
imp 114 28814
imp 24042 28815
all 28816
+ 11232 1
= 28818 154
imp 28819 89
all 28820
imp 28821 89
imp 114 28822
imp 19871 28823
all 28824
all 28825
spec 163 5 4187
spec 28826 5 28827
spec 28817 51 28828
spec 28810 1 28829
mp 19419 28830 23230
mp 270 28831 4187
mp 28779 28804 28832
intro 28833
gen 28834
gen 28835
mp 718 28774 28836
intro 28837
+ 20997 1
= 28839 19325
imp 28840 89
all 28841
imp 28842 89
= 21052 18
imp 28844 89
all 28845
imp 28846 89
imp 28847 19488
all 28848
spec 172 5 4187
spec 28849 1 28850
spec 170 51 28851
= 175 19325
imp 28853 89
all 28854
imp 28855 89
= 28839 174
imp 28857 89
all 28858
imp 28859 89
+ 21002 1
= 28861 278
imp 28862 89
all 28863
imp 28864 89
= 28861 5
imp 28866 89
all 28867
imp 28868 89
imp 21641 28869
imp 28865 28870
+ 21039 1
= 28872 17
imp 28873 89
all 28874
imp 28875 89
= 28872 5
imp 28877 89
all 28878
imp 28879 89
imp 114 28880
imp 28876 28881
all 28882
spec 131 19325 4187
spec 28883 6 28884
spec 28871 19358 28885
= 19325 6
imp 27033 28869
spec 116 19325 4187
spec 28888 6 28889
refl 6
law 28891
subst 28668 6 6436 27046 28892
subst 27033 6436 6 28893 27031
mp 28887 28890 28894
mp 28860 28886 28895
= 7 19325
imp 28897 89
all 28898
imp 28899 89
= 473 174
imp 28901 89
all 28902
imp 28903 89
imp 192 21641
imp 28904 28905
spec 21654 199 21655
spec 28906 19358 28907
mp 179 28908 4187
= 199 19358
spec 19440 19358 19441
subst 19439 266 19358 19405 19458
mp 28910 28911 28912
mp 28900 28909 28913
mp 28856 28896 28914
mp 28843 28852 28915
intro 28916
gen 28917
gen 28918
mp 711 28838 28919
intro 28920
= 20892 750
imp 28922 89
all 28923
imp 28924 89
* 118 64
= 28926 69
spec 28923 64 4187
* 133 6472
= 28929 1
* 696 5
* 10686 17
= 28932 21348
refl 28931
law 28934
subst 28933 696 17 4187 28935
= 1 28932
spec 20917 5 20923
subst 28937 28931 28926 28938 28935
subst 28930 28931 69 28936 28939
mp 28927 28928 28940
intro 28941
mp 28925 4187 28942
intro 28943
gen 28944
mp 699 4187 28945
intro 28946
dne 28947
intro 28948
gen 28949
gen 28950
gen 28951
mp 708 28921 28952
intro 28953
= 340 20707
imp 28955 89
all 28956
imp 28957 89
+ 20712 133
= 17 28959
imp 28960 89
all 28961
imp 28962 89
imp 28963 89
imp 28958 28964
imp 28965 89
imp 28966 89
imp 21333 28967
imp 28968 89
imp 28969 89
imp 442 28970
imp 28971 89
imp 28972 89
all 28973
imp 28974 89
imp 28975 89
all 28976
imp 28977 89
imp 21344 110
imp 28978 28979
all 28980
all 28981
imp 693 28982
all 28983
imp 568 469
all 28985
all 28986
= 340 429
imp 28988 89
all 28989
imp 28990 89
+ 434 133
= 17 28992
imp 28993 89
all 28994
imp 28995 89
imp 28996 89
imp 28991 28997
imp 28998 89
imp 28999 89
imp 28987 29000
imp 29001 89
imp 29002 89
imp 442 29003
imp 29004 89
imp 29005 89
all 29006
imp 29007 89
imp 29008 89
all 29009
imp 29010 89
imp 28987 600
imp 29012 89
imp 29013 89
imp 442 29014
imp 29015 89
imp 29016 89
all 29017
imp 29018 89
imp 29019 89
all 29020
imp 29021 89
imp 29022 110
imp 29011 29023
all 29024
all 29025
ind 693
imp 20583 612
spec 614 17 4187
spec 29028 1 29029
mp 29022 29030 4187
subst 6481 1 51 29031 6483
spec 29028 5 29029
mp 29011 29033 4187
subst 257 51 1 29032 29034
intro 29035
intro 29036
gen 29037
gen 29038
mp 29026 29027 29039
imp 19657 19722
imp 29041 89
imp 29042 89
all 29043
= 473 21714
imp 29045 89
all 29046
imp 29047 89
+ 21719 118
= 17 29049
imp 29050 89
all 29051
imp 29052 89
imp 29053 89
imp 29048 29054
imp 29055 89
imp 29056 89
imp 21709 29057
imp 29058 89
imp 29059 89
imp 442 29060
imp 29061 89
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
all 29066
imp 29067 89
imp 2904 19675
all 29069
all 29070
imp 29071 2923
imp 29072 89
imp 29073 89
imp 442 29074
imp 29075 89
imp 29076 89
all 29077
imp 29078 89
imp 29079 89
all 29080
imp 29081 89
imp 29082 19790
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 29068 29087
spec 19848 17 19849
spec 29088 5 29089
mp 28978 29090 4187
= 17 6445
imp 29092 89
imp 29082 29093
imp 29094 89
imp 29095 89
all 29096
= 340 21714
imp 29098 89
all 29099
imp 29100 89
+ 21719 133
= 17 29102
imp 29103 89
all 29104
imp 29105 89
imp 29106 89
imp 29101 29107
imp 29108 89
imp 29109 89
imp 21709 29110
imp 29111 89
imp 29112 89
imp 442 29113
imp 29114 89
imp 29115 89
all 29116
imp 29117 89
imp 29118 89
all 29119
imp 29120 89
imp 21766 89
imp 21809 29122
imp 29123 89
imp 29124 89
imp 442 29125
imp 29126 89
imp 29127 89
all 29128
imp 29129 89
imp 29130 89
all 29131
imp 29132 89
imp 2854 19825
all 29134
all 29135
imp 29136 6064
imp 29137 89
imp 29138 89
imp 442 29139
imp 29140 89
imp 29141 89
all 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 29147 19841
imp 29148 89
imp 29149 89
all 29150
imp 29151 89
imp 29133 29152
spec 20806 118 20807
spec 29153 5 29154
mp 29121 29155 4187
= 118 17
= 19922 1
mp 29092 4187 4187
intro 29159
intro 29160
mp 29094 4187 29161
intro 29162
dne 29163
subst 6461 17 6445 29164 6463
= 19922 11015
imp 29071 20090
imp 29167 89
imp 29168 89
imp 442 29169
imp 29170 89
imp 29171 89
all 29172
imp 29173 89
imp 29174 89
all 29175
imp 29176 89
= 2238 2875
imp 29178 89
all 29179
imp 29180 89
+ 2880 341
= 17 29182
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
imp 29181 29187
imp 29188 89
imp 29189 89
imp 29136 29190
imp 29191 89
imp 29192 89
imp 442 29193
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
imp 29198 89
all 29199
imp 29200 89
imp 29147 257
imp 29201 29202
imp 2823 20782
all 29204
all 29205
imp 29206 6040
imp 29207 89
imp 29208 89
imp 442 29209
imp 29210 89
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 29206 6215
imp 29218 89
imp 29219 89
imp 442 29220
imp 29221 89
imp 29222 89
all 29223
imp 29224 89
imp 29225 89
all 29226
imp 29227 89
imp 29228 110
imp 29217 29229
all 29230
spec 29231 5 4187
spec 29203 1 29232
= 118 1075
imp 29234 89
imp 29177 29235
mp 29177 4187 4187
intro 29237
intro 29238
mp 29236 4187 29239
intro 29240
dne 29241
mp 29177 29233 29242
mp 29082 4187 4187
intro 29244
intro 29245
mp 29094 4187 29246
intro 29247
dne 29248
mp 29082 29243 29249
refl 1075
law 29251
subst 29166 5 1 29250 29252
subst 29158 6445 17 29165 29253
mp 29234 4187 4187
intro 29255
intro 29256
mp 29236 4187 29257
intro 29258
dne 29259
subst 6902 1075 17 29254 29260
mp 29157 4187 29261
intro 29262
gen 29263
mp 29097 29156 29264
intro 29265
dne 29266
mp 37 4187 29267
intro 29268
gen 29269
mp 29044 29091 29270
intro 29271
dne 29272
intro 29273
intro 29274
gen 29275
gen 29276
intro 29277
gen 29278
mp 28984 29040 29279
gen 29280
mp 695 28954 29281
intro 29282
imp 501 270
all 29284
imp 662 29285
all 29286
imp 611 270
all 29288
ind 662
imp 29022 612
spec 614 5 4187
spec 29291 1 29292
mp 611 29293 4187
subst 6481 1 51 29294 6483
subst 270 51 1 29295 6300
intro 29296
gen 29297
mp 29289 29290 29298
= 5 19720
imp 29300 89
imp 19657 29301
imp 29302 89
imp 29303 89
all 29304
imp 29305 89
imp 21344 29306
all 19796
spec 563 17 4187
spec 29308 5 29309
spec 29307 1 29310
mp 501 29311 4187
mp 554 4187 4187
intro 29313
intro 29314
mp 556 4187 29315
intro 29316
dne 29317
subst 6341 5 553 29318 6343
spec 625 118 28662
imp 19657 270
spec 29321 1 4187
mp 552 4187 4187
intro 29323
intro 29324
mp 556 4187 29325
intro 29326
dne 29327
mp 552 29322 29328
mp 270 29320 29329
mp 761 29330 4187
subst 270 553 5 29319 29331
mp 619 4187 29332
intro 29333
gen 29334
mp 559 29312 29335
intro 29336
dne 29337
intro 29338
gen 29339
intro 29340
gen 29341
mp 29287 29299 29342
intro 29343
gen 29344
mp 665 29283 29345
intro 29346
+ 6485 1
= 29348 69
imp 29349 89
all 29350
imp 29351 89
= 266 6485
imp 29353 89
all 29354
imp 29355 89
= 29348 5
imp 29357 89
all 29358
imp 29359 89
imp 29360 270
imp 29356 29361
spec 19612 6485 19613
spec 29362 59 29363
mp 29356 29364 6496
= 29348 154
imp 29366 89
all 29367
imp 29368 89
imp 270 29369
imp 875 29370
all 17629
spec 17645 5 17646
spec 29372 51 29373
spec 29371 1 29374
mp 619 29375 4187
mp 270 29376 4187
mp 29352 29365 29377
intro 29378
intro 29379
gen 29380
gen 29381
mp 627 29347 29382
intro 29383
= 5 51
= 340 1333
imp 29386 89
all 29387
imp 29388 89
+ 1338 133
= 118 29390
imp 29391 89
all 29392
imp 29393 89
imp 29394 89
imp 29389 29395
imp 29396 89
imp 1346 7318
imp 29397 29398
= 7 2656
imp 29400 89
all 29401
imp 29402 89
+ 2661 5
= 133 29404
imp 29405 89
all 29406
imp 29407 89
imp 29408 89
imp 29403 29409
imp 29410 89
imp 29411 110
imp 2669 29412
all 29413
= 443 399
imp 29415 89
all 29416
imp 29417 89
imp 29418 89
imp 397 29419
imp 29420 89
= 443 411
imp 29422 89
all 29423
imp 29424 89
imp 29425 89
imp 410 29426
imp 29427 89
imp 29428 110
imp 29421 29429
all 29430
all 29431
all 29432
spec 424 5 4187
spec 29433 1 29434
spec 422 0 29435
spec 29414 17 29436
spec 29399 51 29437
mp 599 29438 4187
mp 442 29439 4187
intro 29440
mp 599 4187 4187
intro 29442
intro 29443
mp 601 4187 29444
intro 29445
dne 29446
mp 599 29441 29447
intro 29448
mp 587 4187 4187
intro 29450
intro 29451
mp 601 4187 29452
intro 29453
dne 29454
mp 587 29449 29455
intro 29456
mp 602 4187 4187
intro 29458
intro 29459
mp 604 4187 29460
intro 29461
dne 29462
mp 602 29457 29463
intro 29464
mp 604 4187 22517
intro 29466
dne 29467
mp 442 29465 29468
intro 29469
mp 605 29470 4187
mp 6304 4187 29471
intro 29472
gen 29473
mp 607 4187 29474
intro 29475
dne 29476
mp 29385 4187 29477
intro 29478
gen 29479
mp 610 4187 29480
intro 29481
dne 29482
intro 29483
gen 29484
gen 29485
mp 615 29384 29486
intro 29487
imp 29044 89
= 118 6445
imp 29490 89
imp 29082 29491
imp 29492 89
imp 29493 89
all 29494
imp 29495 89
= 7 1644
imp 29497 89
all 29498
imp 29499 89
+ 1649 5
= 118 29501
imp 29502 89
all 29503
imp 29504 89
imp 29505 89
imp 29500 29506
imp 29507 89
imp 29508 89
all 29509
imp 21883 89
all 29511
imp 29512 89
all 29513
spec 330 5 4187
spec 29514 1 29515
spec 328 118 29516
= 133 11015
imp 29518 89
imp 29147 29519
imp 29520 89
imp 29521 89
all 29522
imp 29523 89
spec 29522 1 4187
= 133 435
imp 29526 89
all 29527
imp 29528 89
imp 29529 89
imp 433 29530
imp 29531 89
= 443 313
imp 29533 89
all 29534
imp 29535 89
imp 29536 89
imp 302 29537
imp 29538 89
= 443 1154
imp 29540 89
all 29541
imp 29542 89
imp 29543 89
imp 1153 29544
imp 29545 89
imp 29539 29546
imp 1234 29547
all 29548
all 29549
= 175 1256
imp 29551 89
all 29552
imp 29553 89
+ 1261 17
= 133 29555
imp 29556 89
all 29557
imp 29558 89
imp 29559 89
imp 29554 29560
imp 29561 89
imp 29562 89
imp 29550 29563
imp 29564 89
imp 29565 89
imp 29532 29566
imp 29567 89
imp 29568 89
all 29569
imp 29570 89
spec 29080 17 4187
= 427 1333
imp 29573 89
all 29574
imp 29575 89
+ 1338 51
= 118 29577
imp 29578 89
all 29579
imp 29580 89
imp 29581 89
imp 29576 29582
imp 29583 89
* 453 133
s 29585
= 509 29586
imp 29587 89
all 29588
imp 29589 89
* 1 29586
+ 29591 507
= 341 29592
imp 29593 89
all 29594
imp 29595 89
imp 29596 89
imp 29590 29597
imp 29598 89
imp 1033 29599
imp 505 29600
all 29601
all 29602
imp 29603 29509
imp 29604 89
imp 29605 89
imp 29584 29606
imp 29607 89
spec 29569 5 4187
mp 29584 4187 4187
= 473 1896
imp 29611 89
all 29612
imp 29613 89
= 1149 1366
imp 29615 89
all 29616
imp 29617 89
+ 1371 1147
= 443 29619
imp 29620 89
all 29621
imp 29622 89
imp 29623 89
imp 29618 29624
imp 29625 89
imp 22599 29626
imp 29614 29627
* 453 443
s 29629
= 19662 29630
imp 29631 89
all 29632
imp 29633 89
* 1 29630
+ 29635 11215
= 449 29636
imp 29637 89
all 29638
imp 29639 89
imp 29640 89
imp 29634 29641
imp 29642 89
imp 908 29643
imp 2378 29644
all 29645
spec 29646 5 4187
spec 29628 1 29647
= 1496 1852
imp 29649 89
all 29650
imp 29651 89
imp 22816 21641
imp 1350 29653
spec 21654 443 21655
spec 29654 444 29655
mp 505 29656 4187
spec 108 443 4187
mp 29652 29657 29658
mp 1895 29648 29659
mp 1033 29660 4187
intro 29661
intro 29662
gen 29663
gen 29664
mp 29603 4187 29665
mp 29508 29666 4187
intro 29667
mp 29605 29610 29668
intro 29669
mp 29608 29609 29670
intro 29671
mp 29571 29572 29672
intro 29673
mp 29082 4187 29674
* 2379 17
s 29676
= 571 29677
imp 29678 89
all 29679
imp 29680 89
* 1 29677
+ 29682 569
= 118 29683
imp 29684 89
all 29685
imp 29686 89
imp 29687 89
imp 29681 29688
imp 29689 89
= 340 29677
imp 29691 89
all 29692
imp 29693 89
+ 29682 133
= 118 29695
imp 29696 89
all 29697
imp 29698 89
imp 29699 89
imp 29694 29700
imp 29701 89
* 17805 118
s 29703
= 2238 29704
imp 29705 89
all 29706
imp 29707 89
* 1 29704
+ 29709 341
= 133 29710
imp 29711 89
all 29712
imp 29713 89
imp 29714 89
imp 29708 29715
imp 29716 89
= 7 29704
imp 29718 89
all 29719
imp 29720 89
+ 29709 5
= 133 29722
imp 29723 89
all 29724
imp 29725 89
imp 29726 89
imp 29721 29727
imp 29728 89
imp 29729 6902
imp 29717 29730
* 18089 133
s 29732
= 175 29733
imp 29734 89
all 29735
imp 29736 89
* 1 29733
+ 29738 17
= 341 29739
imp 29740 89
all 29741
imp 29742 89
imp 29743 89
imp 29737 29744
imp 29745 89
= 7 29733
imp 29747 89
all 29748
imp 29749 89
+ 29738 5
= 341 29751
imp 29752 89
all 29753
imp 29754 89
imp 29755 89
imp 29750 29756
imp 29757 89
imp 29758 110
imp 29746 29759
all 29760
imp 22599 110
imp 1363 29762
all 29763
all 29764
= 449 399
imp 29766 89
all 29767
imp 29768 89
imp 29769 89
imp 397 29770
imp 29771 89
= 449 411
imp 29773 89
all 29774
imp 29775 89
imp 29776 89
imp 410 29777
imp 29778 89
imp 29779 110
imp 29772 29780
all 29781
all 29782
all 29783
spec 424 17 4187
spec 29784 5 29785
spec 29765 339 29786
spec 29761 118 29787
spec 29731 6445 29788
mp 29702 29789 4187
= 2238 342
imp 29791 89
all 29792
imp 29793 89
= 2792 444
imp 29795 89
all 29796
imp 29797 89
* 444 118
s 29799
= 7 29800
imp 29801 89
all 29802
imp 29803 89
* 1 29800
+ 29805 5
= 133 29806
imp 29807 89
all 29808
imp 29809 89
imp 29810 89
imp 29804 29811
imp 29812 89
= 452 29704
imp 29814 89
all 29815
imp 29816 89
+ 29709 450
= 133 29818
imp 29819 89
all 29820
imp 29821 89
imp 29822 89
imp 29817 29823
imp 29824 89
imp 29813 29825
imp 29798 29826
imp 1895 29600
all 29828
spec 29829 133 4187
spec 29827 1 29830
spec 92 339 4187
mp 29794 29831 29832
mp 29508 29833 4187
mp 29690 29790 29834
mp 29490 29675 29835
intro 29836
mp 29493 29525 29837
intro 29838
mp 29524 4187 29839
intro 29840
gen 29841
mp 29510 29517 29842
intro 29843
dne 29844
intro 29845
mp 489 4187 4187
intro 29847
intro 29848
mp 491 4187 29849
intro 29850
dne 29851
mp 489 29846 29852
intro 29853
mp 472 4187 4187
intro 29855
intro 29856
mp 491 4187 29857
intro 29858
dne 29859
mp 472 29854 29860
intro 29861
mp 492 4187 4187
intro 29863
intro 29864
mp 494 4187 29865
intro 29866
dne 29867
mp 492 29862 29868
intro 29869
mp 494 4187 22517
intro 29871
dne 29872
mp 442 29870 29873
intro 29874
mp 495 29875 4187
mp 29496 4187 29876
intro 29877
gen 29878
mp 497 4187 29879
intro 29880
dne 29881
mp 29489 4187 29882
intro 29883
gen 29884
mp 500 4187 29885
intro 29886
dne 29887
intro 29888
gen 29889
gen 29890
gen 29891
mp 564 29488 29892
intro 29893
+ 852 5
= 29895 341
imp 29896 89
all 29897
imp 29898 89
imp 29899 89
imp 410 29900
imp 29901 89
+ 852 17
= 29903 341
imp 29904 89
all 29905
imp 29906 89
imp 29907 89
imp 397 29908
imp 29909 89
+ 24093 118
= 29911 443
imp 29912 89
all 29913
imp 29914 89
imp 29915 89
imp 23921 29916
imp 29917 89
= 7 23305
imp 29919 89
all 29920
imp 29921 89
+ 24093 5
= 29923 443
imp 29924 89
all 29925
imp 29926 89
imp 29927 89
imp 29922 29928
imp 29929 89
imp 29930 257
imp 29918 29931
+ 24105 17
= 29933 449
imp 29934 89
all 29935
imp 29936 89
imp 29937 89
imp 23340 29938
imp 29939 89
= 7 23336
imp 29941 89
all 29942
imp 29943 89
+ 24105 5
= 29945 449
imp 29946 89
all 29947
imp 29948 89
imp 29949 89
imp 29944 29950
imp 29951 89
imp 29952 110
imp 29940 29953
all 29954
= 366 506
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
imp 365 29960
imp 29961 89
= 284 506
imp 29963 89
all 29964
imp 29965 89
imp 29966 89
imp 282 29967
imp 29968 89
imp 29969 110
imp 29962 29970
all 29971
all 29972
spec 385 133 4187
spec 29973 297 29974
spec 29955 5 29975
spec 29932 1 29976
+ 23310 5
= 443 29978
imp 29979 89
all 29980
imp 29981 89
imp 29982 89
imp 29922 29983
imp 29984 89
imp 29985 29930
+ 24127 5
= 29987 449
imp 29988 89
all 29989
imp 29990 89
imp 29991 89
imp 899 29992
imp 29993 89
imp 908 29994
all 29995
= 506 313
imp 29997 89
all 29998
imp 29999 89
imp 30000 89
imp 302 30001
imp 30002 89
= 304 506
imp 30004 89
all 30005
imp 30006 89
imp 30007 89
imp 302 30008
imp 30009 89
imp 30003 30010
all 30011
all 30012
spec 390 133 4187
spec 30013 118 30014
spec 29996 17 30015
spec 29986 5 30016
mp 406 30017 4187
mp 29910 29977 30018
spec 29986 1 30016
mp 418 30020 4187
mp 29902 30019 30021
intro 30022
intro 30023
gen 30024
gen 30025
gen 30026
gen 30027
gen 30028
mp 425 29894 30029
intro 30030
mp 302 4187 4187
intro 30032
intro 30033
mp 319 4187 30034
intro 30035
dne 30036
mp 302 4187 30037
spec 29905 1 4187
+ 23940 17
= 30040 1
= 30040 42
= 852 398
spec 66 298 4187
spec 30043 1 30044
refl 304
law 30046
subst 30042 303 312 30045 30047
subst 30041 313 133 23858 30048
mp 305 30039 30049
intro 30050
mp 29907 4187 30051
intro 30052
gen 30053
mp 316 23848 30054
intro 30055
dne 30056
mp 308 30038 30057
intro 30058
intro 30059
gen 30060
gen 30061
gen 30062
gen 30063
mp 391 30031 30064
intro 30065
imp 352 89
all 30067
+ 347 17
= 348 30069
= 24457 20998
= 133 118
imp 30071 30072
= 20977 13
imp 30074 7327
all 30075
spec 46 118 4187
spec 30076 17 30077
spec 30073 347 30078
+ 1643 133
= 30080 1
+ 18128 118
+ 1643 118
= 30082 30083
imp 722 257
imp 127 30085
spec 220 5 4187
spec 30086 1 30087
= 473 342
imp 30089 89
all 30090
imp 30091 89
= 340 444
imp 30093 89
all 30094
imp 30095 89
+ 526 118
= 30097 443
+ 18128 133
= 30099 443
imp 30100 210
imp 30098 30101
imp 30096 30102
= 2238 1852
imp 30104 89
all 30105
imp 30106 89
+ 1255 133
= 30108 449
* 444 1
+ 30110 341
= 30111 449
imp 30112 210
imp 30109 30113
imp 30107 30114
all 30115
= 2792 1896
imp 30117 89
all 30118
imp 30119 89
+ 2908 341
= 30121 506
* 1852 1
+ 30123 17
= 30124 506
imp 30125 210
imp 30122 30126
imp 30120 30127
all 30128
all 30129
= 340 1388
imp 30131 89
all 30132
imp 30133 89
+ 2874 118
= 30135 1009
+ 7620 17
= 30137 1009
imp 30138 210
imp 30136 30139
imp 30134 30140
all 30141
all 30142
all 30143
= 348 1225
= 351 1225
imp 30146 210
imp 30145 30147
imp 346 30148
all 30149
all 30150
all 30151
all 30152
spec 360 341 4187
spec 30153 133 30154
spec 30144 17 30155
spec 30130 118 30156
spec 30116 1 30157
spec 30103 5 30158
mp 30092 30159 4187
mp 352 30160 4187
mp 349 30161 4187
mp 114 30088 30162
= 2238 444
imp 30164 89
all 30165
imp 30166 89
= 30080 443
= 30082 443
imp 30169 722
imp 30168 30170
imp 30167 30171
= 2792 1852
imp 30173 89
all 30174
imp 30175 89
+ 1255 341
= 30177 449
+ 30110 133
= 30179 449
imp 30180 210
imp 30178 30181
imp 30176 30182
all 30183
= 2754 1896
imp 30185 89
all 30186
imp 30187 89
+ 2908 443
= 30189 506
imp 30190 30126
imp 30188 30191
all 30192
all 30193
spec 30144 118 30155
spec 30194 17 30195
spec 30184 5 30196
spec 30172 1 30197
mp 346 30198 4187
mp 349 30199 4187
mp 352 30200 4187
mp 210 30163 30201
subst 6341 5 1 30202 6343
subst 6481 1 5 30203 6483
refl 30069
law 30205
subst 30084 5 1 30204 30206
= 1 30097
refl 351
law 30209
subst 30208 351 341 4187 30210
subst 2070 351 30069 30207 30211
subst 30081 341 30069 30212 4187
mp 30070 30079 30213
mp 29157 4187 30214
intro 30215
gen 30216
mp 30068 4187 30217
intro 30218
dne 30219
mp 37 4187 30220
intro 30221
gen 30222
mp 369 4187 30223
intro 30224
dne 30225
intro 30226
mp 377 4187 4187
intro 30228
intro 30229
mp 379 4187 30230
intro 30231
dne 30232
mp 377 30227 30233
intro 30234
mp 282 4187 4187
intro 30236
intro 30237
mp 379 4187 30238
intro 30239
dne 30240
mp 282 30235 30241
intro 30242
mp 380 30243 4187
intro 30244
mp 370 4187 4187
intro 30246
intro 30247
mp 372 4187 30248
intro 30249
dne 30250
mp 370 30245 30251
intro 30252
mp 365 4187 4187
intro 30254
intro 30255
mp 372 4187 30256
intro 30257
dne 30258
mp 365 30253 30259
intro 30260
mp 373 30261 4187
intro 30262
intro 30263
gen 30264
gen 30265
gen 30266
gen 30267
mp 386 30066 30268
intro 30269
s 30080
+ 30271 1
= 30272 30080
imp 30273 89
all 30274
imp 30275 89
spec 187 348 4187
+ 30097 1
= 30278 30080
imp 30279 89
all 30280
imp 30281 89
= 30272 30097
imp 30283 89
all 30284
imp 30285 89
+ 29799 341
s 30287
+ 30288 1
* 444 17
+ 30290 133
= 30289 30291
imp 30292 89
all 30293
imp 30294 89
+ 30291 1
= 30296 5
imp 30297 89
all 30298
imp 30299 89
= 30289 5
imp 30301 89
all 30302
imp 30303 89
imp 30300 30304
imp 30295 30305
* 1852 133
+ 30307 443
s 30308
+ 30309 1
= 30310 17
imp 30311 89
all 30312
imp 30313 89
= 30310 5
imp 30315 89
all 30316
imp 30317 89
imp 114 30318
imp 30314 30319
all 30320
s 348
spec 131 30322 4187
spec 30321 351 30323
spec 30306 348 30324
+ 1643 342
+ 30326 1
= 30327 30097
imp 30328 89
all 30329
imp 30330 89
= 30272 30326
imp 30332 89
all 30333
imp 30334 89
+ 29799 444
= 30289 30336
imp 30337 89
all 30338
imp 30339 89
+ 30336 1
= 30341 5
imp 30342 89
all 30343
imp 30344 89
imp 30345 30304
imp 30340 30346
+ 347 339
spec 30321 30348 30323
spec 30347 351 30349
+ 1643 339
+ 30351 1
= 30352 30326
imp 30353 89
all 30354
imp 30355 89
= 30272 30351
imp 30357 89
all 30358
imp 30359 89
+ 29799 342
= 30289 30361
imp 30362 89
all 30363
imp 30364 89
+ 30361 1
= 30366 5
imp 30367 89
all 30368
imp 30369 89
imp 30370 30304
imp 30365 30371
+ 347 278
spec 30321 30373 30323
spec 30372 30348 30374
= 30322 30373
= 30271 1
imp 30377 30304
spec 116 30322 4187
spec 30378 30373 30379
= 1 30351
addS 347 118
law 30382
refl 30373
law 30384
subst 30381 30373 30322 30383 30385
mp 30376 30380 30386
mp 30360 30375 30387
+ 1643 1
= 30389 1643
imp 30390 89
all 30391
imp 30392 89
+ 29799 1
= 30394 29799
imp 30395 89
all 30396
imp 30397 89
= 2238 5
imp 30399 89
all 30400
imp 30401 89
+ 29799 5
= 30366 30403
imp 30404 89
all 30405
imp 30406 89
imp 30402 30407
imp 30398 30408
+ 30307 1
= 30410 30307
imp 30411 89
all 30412
imp 30413 89
+ 30307 17
+ 30415 1
+ 30307 5
= 30416 30417
imp 30418 89
all 30419
imp 30420 89
imp 114 30421
imp 30414 30422
all 30423
+ 22379 1
= 30425 118
imp 30426 89
all 30427
imp 30428 89
+ 22379 17
+ 30430 1
= 30431 141
imp 30432 89
all 30433
imp 30434 89
imp 114 30435
imp 30429 30436
all 30437
all 30438
spec 150 347 4187
spec 30439 347 30440
spec 30424 278 30441
spec 30409 339 30442
spec 92 347 4187
mp 30393 30443 30444
mp 346 30445 4187
mp 30356 30388 30446
mp 30335 30350 30447
+ 526 1
= 30449 30097
imp 30450 89
all 30451
imp 30452 89
= 30327 526
imp 30454 89
all 30455
imp 30456 89
= 30341 30290
imp 30458 89
all 30459
imp 30460 89
+ 30290 1
= 30462 5
imp 30463 89
all 30464
imp 30465 89
imp 30466 30345
imp 30461 30467
+ 30307 1852
+ 30469 1
= 30470 17
imp 30471 89
all 30472
imp 30473 89
= 30470 5
imp 30475 89
all 30476
imp 30477 89
imp 114 30478
imp 30474 30479
all 30480
spec 131 30348 4187
spec 30481 350 30482
spec 30468 351 30483
* 342 174
+ 30485 1
= 30486 526
imp 30487 89
all 30488
imp 30489 89
= 30327 30485
imp 30491 89
all 30492
imp 30493 89
* 444 278
= 30341 30495
imp 30496 89
all 30497
imp 30498 89
+ 30495 1
= 30500 5
imp 30501 89
all 30502
imp 30503 89
imp 30504 30345
imp 30499 30505
* 339 6
spec 30481 30507 30482
spec 30506 350 30508
= 30348 30507
= 30326 1
imp 30511 30345
spec 116 30348 4187
spec 30512 30507 30513
= 1 30485
mulS 339 5
law 30516
refl 30507
law 30518
subst 30515 30507 30348 30517 30519
mp 30510 30514 30520
mp 30494 30509 30521
= 30500 1255
imp 30523 89
all 30524
imp 30525 89
imp 21641 30526
imp 29798 30527
= 2754 1852
imp 30529 89
all 30530
imp 30531 89
* 1852 17
+ 30533 1
= 30534 2908
imp 30535 89
all 30536
imp 30537 89
imp 114 30538
imp 30532 30539
all 30540
= 2745 118
imp 30542 89
all 30543
imp 30544 89
* 1896 17
+ 30546 1
= 30547 154
imp 30548 89
all 30549
imp 30550 89
imp 114 30551
imp 30545 30552
all 30553
all 30554
spec 163 339 4187
spec 30555 339 30556
spec 30541 6 30557
spec 30528 1 30558
mp 29794 30559 29832
mp 192 30560 4187
mp 30490 30522 30561
mp 30457 30484 30562
= 351 351
spec 30451 17 4187
mp 30564 30565 30210
intro 30566
mp 30453 30563 30567
mp 30331 30448 30568
mp 30286 30325 30569
= 351 348
= 30097 1
imp 30572 30300
spec 116 351 4187
spec 30573 348 30574
= 1 30080
refl 348
law 30577
subst 30576 348 341 4187 30578
subst 30572 341 348 30579 4187
mp 30571 30575 30580
mp 30282 30570 30581
mp 30276 30277 30582
intro 30583
imp 210 89
spec 337 1 4187
spec 336 5 30586
mp 30585 30587 4187
mp 192 30584 30588
intro 30589
dne 30590
intro 30591
intro 30592
intro 30593
gen 30594
gen 30595
gen 30596
gen 30597
gen 30598
gen 30599
mp 361 30270 30600
intro 30601
imp 6481 89
spec 215 5 26307
imp 730 722
spec 212 5 4187
spec 30605 1 30606
mp 206 30607 4187
mp 210 30604 30608
spec 19397 1 19398
subst 6481 1 5 4187 6483
mp 110 30610 30611
mp 114 4187 30612
intro 30613
mp 30603 30609 30614
intro 30615
gen 30616
gen 30617
mp 338 30602 30618
intro 30619
imp 311 89
all 30621
= 29895 17
imp 30623 89
all 30624
imp 30625 89
imp 30626 89
imp 410 30627
imp 30628 89
imp 30629 89
all 30630
imp 30631 89
* 199 5
spec 295 30633 4187
spec 30632 17 30634
imp 418 89
all 30636
imp 30637 89
spec 30636 1 4187
imp 29902 418
* 778 1
+ 30641 5
= 30642 443
imp 30643 89
all 30644
imp 30645 89
imp 30646 89
imp 1567 30647
imp 30648 89
imp 30649 1576
all 30650
= 304 449
imp 30652 89
all 30653
imp 30654 89
imp 30655 89
imp 302 30656
imp 30657 89
= 449 313
imp 30659 89
all 30660
imp 30661 89
imp 30662 89
imp 302 30663
imp 30664 89
imp 30658 30665
all 30666
all 30667
spec 324 118 4187
spec 30668 17 30669
spec 30651 5 30670
spec 30640 1 30671
mp 311 30672 4187
mp 320 30639 30673
intro 30674
mp 30638 4187 30675
intro 30676
gen 30677
mp 30622 30635 30678
intro 30679
dne 30680
gen 30681
gen 30682
gen 30683
mp 331 30620 30684
intro 30685
mp 310 4187 30034
intro 30687
dne 30688
mp 302 4187 30689
mp 308 4187 4187
intro 30691
intro 30692
mp 310 4187 30693
intro 30694
dne 30695
spec 401 1 4187
= 1 30040
subst 30698 304 133 4187 30047
subst 19903 304 313 30048 30699
mp 314 30697 30700
intro 30701
mp 403 4187 30702
intro 30703
gen 30704
mp 307 30696 30705
intro 30706
dne 30707
mp 317 30690 30708
intro 30709
intro 30710
gen 30711
gen 30712
gen 30713
gen 30714
mp 325 30686 30715
intro 30716
= 284 174
imp 30718 89
all 30719
imp 30720 89
imp 30721 89
imp 282 30722
imp 30723 89
imp 30724 89
all 30725
imp 30726 89
imp 294 30727
all 30728
= 7 174
imp 30730 89
all 30731
imp 30732 89
+ 27771 5
= 30734 0
imp 30735 89
all 30736
imp 30737 89
imp 30738 89
imp 30733 30739
imp 30740 89
imp 30741 89
all 30742
imp 30743 89
ind 294
+ 58 0
= 30746 0
imp 30747 89
all 30748
imp 30749 89
imp 30750 89
imp 276 30751
imp 30752 89
spec 30742 0 4187
* 199 0
+ 30755 0
= 30756 0
spec 30748 0 4187
* 6 0
+ 30759 0
= 30760 1
mul0 199
law 30762
add0 30755
law 30764
subst 30761 30755 0 30763 30765
mp 30757 30758 30766
intro 30767
mp 30750 28594 30768
intro 30769
mp 30753 30754 30770
intro 30771
mp 30744 30745 30772
+ 350 5
= 30774 278
imp 30775 89
all 30776
imp 30777 89
imp 30778 89
imp 26099 30779
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
mp 288 4187 4187
intro 30785
intro 30786
mp 290 4187 30787
intro 30788
dne 30789
+ 18128 5
= 30791 339
imp 30792 89
all 30793
imp 30794 89
imp 30795 89
imp 26186 30796
imp 30797 89
imp 30798 89
all 30799
imp 30800 89
= 6 278
imp 30802 89
= 21970 339
imp 30804 89
all 30805
imp 30806 89
+ 350 174
= 30808 278
imp 30809 89
all 30810
imp 30811 89
imp 30812 89
imp 30807 30813
imp 30814 89
spec 30799 6 4187
imp 27030 89
= 21975 5
imp 30818 89
all 30819
imp 30820 89
imp 30817 30821
imp 21641 30822
spec 216 6 4187
spec 30823 278 30824
mp 23236 30825 4187
mp 30803 30826 4187
mp 30807 4187 30827
+ 283 6
= 30829 174
spec 30810 1 4187
+ 347 174
= 30832 1
s 284
s 30069
= 30835 199
refl 30834
law 30837
subst 30836 284 17 4187 30838
addS 283 5
law 30840
subst 30833 30834 174 30839 30841
mp 30830 30831 30842
intro 30843
mp 30812 30828 30844
intro 30845
mp 30815 30816 30846
intro 30847
mp 30801 4187 30848
intro 30849
+ 350 0
= 30851 278
imp 30852 89
all 30853
imp 30854 89
imp 30855 89
imp 24050 30856
imp 30857 89
spec 30799 0 4187
spec 276 118 4187
mp 24050 4187 30860
* 278 199
+ 30862 0
= 30863 174
spec 30853 199 4187
+ 30507 0
= 30866 1
+ 283 278
= 30348 1
+ 64 1
+ 64 174
= 30870 30871
subst 28668 6 278 4187 28892
refl 278
law 30874
subst 17837 278 6 30873 30875
+ 58 6
refl 30877
law 30878
subst 30872 6 278 30876 30879
subst 30869 30829 174 30842 30880
mulS 278 1
law 30882
add0 30862
law 30884
subst 30867 30862 30868 30883 30885
subst 30867 30868 174 30881 30886
mp 30864 30865 30887
intro 30888
mp 30855 30861 30889
intro 30890
mp 30858 30859 30891
intro 30892
mp 30801 4187 30893
intro 30894
mp 30803 30850 30895
intro 30896
dne 30897
mp 30801 4187 30898
intro 30899
gen 30900
mp 287 30790 30901
intro 30902
dne 30903
intro 30904
mp 290 4187 30238
intro 30906
dne 30907
mp 282 30905 30908
mp 30784 4187 30909
intro 30910
gen 30911
mp 293 4187 30912
intro 30913
dne 30914
intro 30915
gen 30916
mp 30729 30773 30917
gen 30918
mp 296 30717 30919
intro 30920
imp 97 276
spec 181 0 4187
spec 30922 1 30923
mp 97 30924 17676
gen 30925
mp 277 30921 30926
intro 30927
spec 204 1 4187
spec 17679 1 17680
mp 270 30930 4187
mp 17670 30931 17684
intro 30932
mp 198 30929 30933
intro 30934
gen 30935
mp 272 30928 30936
intro 30937
mp 256 4187 4187
= 244 119
= 20998 13
imp 30941 256
= 24457 13
= 133 5
imp 30943 30944
all 30945
spec 46 17 4187
spec 30946 1 30947
spec 30942 118 30948
= 222 1
= 13 21051
subst 6319 118 5 4187 6321
subst 6341 5 118 30952 6343
refl 119
law 30954
subst 30951 118 5 30953 30955
subst 30950 8 119 30956 4187
mp 30940 30949 30957
mp 257 30939 30958
intro 30959
intro 30960
+ 245 5
= 246 30962
= 24457 42
= 133 17
imp 30964 30965
spec 30076 5 30077
spec 30966 245 30967
+ 27784 17
+ 229 17
= 30969 30970
= 1 18
= 1 222
refl 244
law 30974
subst 30973 244 8 4187 30975
refl 8
law 30977
subst 30972 8 244 30976 30978
refl 30962
law 30980
subst 30971 244 8 30979 30981
subst 7369 248 30962 30982 4187
mp 30963 30968 30983
mp 256 30961 30984
intro 30985
* 25 25
+ 30987 17
= 230 30988
= 222 25
imp 30989 30990
= 7323 8
imp 7326 30992
all 30993
= 7333 8
imp 7336 30995
all 30996
all 30997
spec 254 118 4187
spec 30998 17 30999
spec 30994 5 31000
spec 30991 1 31001
mp 249 31002 4187
mp 250 30986 31003
intro 31004
gen 31005
gen 31006
gen 31007
gen 31008
mp 265 30938 31009
intro 31010
+ 222 1
= 31012 18
imp 31013 89
all 31014
imp 31015 89
imp 31016 89
= 248 246
= 1902 230
imp 31019 89
all 31020
imp 31021 89
s 246
+ 31023 1
= 31024 5
imp 31025 89
all 31026
imp 31027 89
= 234 1
imp 31029 89
imp 31028 31030
spec 195 248 4187
spec 31031 246 31032
s 18
+ 31034 1
= 31035 222
imp 31036 89
all 31037
imp 31038 89
s 244
+ 31040 1
= 31041 857
imp 31042 89
all 31043
imp 31044 89
* 857 857
+ 31046 341
= 31024 31047
imp 31048 89
all 31049
imp 31050 89
imp 31045 31051
+ 20964 1
= 31053 18
imp 31054 89
all 31055
imp 31056 89
s 7812
+ 31058 1
= 31059 234
imp 31060 89
all 31061
imp 31062 89
imp 31057 31063
all 31064
all 31065
spec 242 5 4187
spec 31066 1 31067
spec 240 118 31068
spec 31052 17 31069
= 8 244
imp 31071 89
= 19 222
imp 31073 89
all 31074
imp 31075 89
+ 244 1
= 31077 5
imp 31078 89
all 31079
imp 31080 89
= 18 1
imp 31082 89
= 31041 5
imp 31084 89
all 31085
imp 31086 89
imp 31083 31087
imp 31081 31088
spec 216 8 4187
spec 31089 244 31090
+ 7323 1
= 31092 5
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
= 8 7323
imp 31098 89
all 31099
imp 31100 89
imp 31097 31101
spec 212 244 4187
spec 31102 8 31103
mp 31017 31104 4187
mp 31076 31091 31105
subst 30972 8 244 4187 30978
mp 250 4187 31107
intro 31108
mp 31072 31106 31109
mp 31039 31070 31110
mp 31022 31033 31111
= 1 230
refl 246
law 31114
subst 31113 246 248 4187 31115
mp 31018 31112 31116
mp 89 4187 31117
intro 31118
s 7325
+ 31120 1
= 31121 5
imp 31122 89
all 31123
imp 31124 89
imp 31125 7370
spec 195 246 4187
spec 31126 248 31127
s 7323
+ 31129 1
= 31130 141
imp 31131 89
all 31132
imp 31133 89
* 141 141
+ 31135 118
= 31121 31136
imp 31137 89
all 31138
imp 31139 89
imp 31134 31140
+ 443 341
s 31142
+ 31143 1
= 31144 18
imp 31145 89
all 31146
imp 31147 89
* 31142 31142
+ 31149 443
s 31150
+ 31151 1
= 31152 234
imp 31153 89
all 31154
imp 31155 89
imp 31148 31156
all 31157
s 24309
+ 31159 1
= 31160 18
imp 31161 89
all 31162
imp 31163 89
* 24309 24309
+ 31165 449
s 31166
+ 31167 1
= 31168 234
imp 31169 89
all 31170
imp 31171 89
imp 31164 31172
all 31173
all 31174
spec 242 118 4187
spec 31175 17 31176
spec 31158 5 31177
spec 31141 1 31178
imp 250 89
imp 30950 89
= 31130 5
imp 31182 89
all 31183
imp 31184 89
imp 31181 31185
imp 31096 31186
spec 216 244 4187
spec 31187 8 31188
mp 31016 31189 4187
mp 31180 31190 4187
mp 228 31179 31191
mp 238 31128 31192
mp 249 31193 4187
mp 89 4187 31194
intro 31195
mp 31017 31119 31196
intro 31197
dne 31198
intro 31199
dne 31200
intro 31201
gen 31202
gen 31203
gen 31204
gen 31205
mp 255 31011 31206
intro 31207
+ 229 222
s 31209
+ 31210 1
= 31211 234
imp 31212 89
all 31213
imp 31214 89
= 232 31210
imp 31216 89
all 31217
imp 31218 89
+ 7324 7323
s 31220
= 31121 31221
imp 31222 89
all 31223
imp 31224 89
+ 31221 1
= 31226 5
imp 31227 89
all 31228
imp 31229 89
imp 31230 31125
imp 31225 31231
= 31152 17
imp 31233 89
all 31234
imp 31235 89
= 31152 5
imp 31237 89
all 31238
imp 31239 89
imp 114 31240
imp 31236 31241
all 31242
+ 245 244
s 31244
spec 131 31023 4187
spec 31243 31245 31246
spec 31232 248 31247
+ 230 1
= 31249 31209
imp 31250 89
all 31251
imp 31252 89
+ 7325 1
= 31254 5
imp 31255 89
all 31256
imp 31257 89
= 31121 6
imp 31259 89
all 31260
imp 31261 89
imp 31258 31262
spec 181 246 4187
spec 31263 31244 31264
= 134 222
imp 31266 89
all 31267
imp 31268 89
+ 229 1
= 31270 229
imp 31271 89
all 31272
imp 31273 89
+ 7324 1
= 31275 7324
imp 31276 89
all 31277
imp 31278 89
+ 7324 5
= 31254 31280
imp 31281 89
all 31282
imp 31283 89
imp 11308 31284
imp 31279 31285
+ 31149 1
= 31287 31149
imp 31288 89
all 31289
imp 31290 89
+ 31149 17
+ 31292 1
+ 31149 5
= 31293 31294
imp 31295 89
all 31296
imp 31297 89
imp 114 31298
imp 31291 31299
all 31300
+ 7751 1
= 31302 118
imp 31303 89
all 31304
imp 31305 89
+ 7751 17
+ 31307 1
= 31308 141
imp 31309 89
all 31310
imp 31311 89
imp 114 31312
imp 31306 31313
all 31314
all 31315
spec 150 245 4187
spec 31316 245 31317
spec 31301 118 31318
spec 31286 244 31319
spec 92 245 4187
mp 31274 31320 31321
= 6368 857
imp 31323 89
all 31324
imp 31325 89
spec 103 118 4187
spec 31326 17 31327
mp 31269 31322 31328
mp 31253 31265 31329
mp 31219 31248 31330
* 223 223
+ 31332 1
= 31333 234
imp 31334 89
all 31335
imp 31336 89
= 31211 31332
imp 31338 89
all 31339
imp 31340 89
* 31129 31129
= 31226 31342
imp 31343 89
all 31344
imp 31345 89
+ 31342 1
= 31347 5
imp 31348 89
all 31349
imp 31350 89
imp 31351 31230
imp 31346 31352
+ 31149 31142
s 31354
+ 31355 1
= 31356 17
imp 31357 89
all 31358
imp 31359 89
= 31356 5
imp 31361 89
all 31362
imp 31363 89
imp 114 31364
imp 31360 31365
all 31366
* 31040 31040
spec 131 31245 4187
spec 31367 31368 31369
spec 31353 248 31370
+ 31245 244
= 31372 31368
spec 31339 244 4187
+ 31210 222
= 31375 1
+ 118 25107
+ 118 31377
+ 25105 31378
+ 25105 31379
+ 26427 31380
+ 17 31381
+ 17 31382
+ 51 31383
= 1 31332
= 31332 1
+ 17 118
+ 51 31387
* 31388 31388
+ 118 133
+ 51 31390
* 31391 31391
= 31392 1
+ 25105 31377
+ 25105 31394
+ 26427 31395
+ 17 31396
+ 31388 31397
+ 133 25129
+ 21439 31399
+ 21439 31400
+ 25107 31401
+ 118 31402
+ 31391 31403
= 31404 1
+ 31387 31397
+ 51 31406
+ 31390 31403
+ 51 31408
= 31409 266
= 31408 1
+ 118 31397
+ 17 31412
+ 133 31403
+ 118 31414
= 31415 119
= 31414 1
+ 118 31396
+ 17 31418
+ 133 31402
+ 118 31420
= 31421 119
= 31420 1
+ 118 31395
+ 26427 31424
+ 133 31401
+ 25107 31426
+ 25107 1
= 31427 31428
= 31426 1
+ 118 31394
+ 25105 31431
+ 133 31400
+ 21439 31433
= 31434 25179
+ 133 25179
+ 21439 134
= 31436 31437
spec 24904 25105 24905
spec 31438 31377 31439
refl 31432
law 31441
subst 31435 31431 31379 31440 31442
spec 31438 31394 31439
subst 31430 31432 31380 31443 31444
refl 31425
law 31446
subst 31429 31424 31380 31445 31447
+ 133 31428
+ 25107 134
= 31449 31450
spec 24904 26427 24905
spec 31451 31395 31452
subst 31423 31425 31381 31448 31453
refl 31419
law 31455
subst 31422 31418 31381 31454 31456
+ 133 119
+ 118 134
= 31458 31459
spec 24904 17 24905
spec 31460 31396 31461
subst 31417 31419 31382 31457 31462
refl 31413
law 31464
subst 31416 31412 31382 31463 31465
+ 31390 1
= 31467 31459
spec 21054 118 21055
spec 31468 31397 31469
subst 31411 31413 31383 31466 31470
refl 31407
law 31472
subst 31410 31406 31383 31471 31473
+ 31391 1
+ 51 31467
= 31475 31476
spec 26475 31387 26476
spec 31477 31397 31478
subst 31405 31407 31384 31474 31479
* 51 31388
* 31387 31388
+ 31481 31482
* 51 31391
* 31390 31391
+ 31484 31485
= 31486 1
+ 31388 31482
+ 31391 31485
= 31489 31475
= 31485 1
+ 26427 25105
+ 17 31492
+ 31493 31394
+ 25107 21439
+ 118 31495
+ 31496 31400
= 31497 1
+ 31492 31394
+ 17 31499
+ 31495 31400
+ 118 31501
= 31502 119
+ 31495 1
+ 25107 25179
= 31504 31505
+ 25129 5
+ 31507 1
+ 25129 8
= 31508 31509
all 31510
spec 23 26427 4187
spec 31511 25105 31512
spec 31506 31394 31513
refl 31500
law 31515
subst 31503 31499 31396 31514 31516
+ 31496 1
+ 118 31504
= 31518 31519
spec 21054 31492 21055
spec 31520 31394 31521
subst 31498 31500 31397 31517 31522
* 17 31388
* 118 31388
+ 31524 31525
* 118 31391
* 133 31391
+ 31527 31528
= 31529 1
+ 31493 31525
+ 31496 31528
= 31532 31518
= 31528 1
+ 25105 25107
+ 118 31535
spec 31438 25107 31439
* 118 31387
+ 25306 31538
* 133 31390
+ 6361 31540
= 31541 1
+ 118 31538
+ 133 31540
= 31544 134
= 31540 1
+ 750 25107
+ 20592 25129
+ 1 25129
= 31548 31549
refl 31547
law 31551
subst 31550 750 25105 25506 31552
* 133 119
+ 20592 20892
= 31554 31555
spec 27353 17 27354
spec 31556 118 31557
subst 31546 31547 31535 31553 31558
refl 31543
law 31560
subst 31545 31538 31535 31559 31561
+ 1 31540
= 31541 31563
spec 53 118 4187
refl 31539
law 31566
subst 31564 25306 118 31565 31567
subst 31542 31543 31536 31562 31568
* 133 266
+ 6361 20892
= 31570 31571
spec 27353 51 27354
spec 31572 31387 31573
subst 31534 31539 31536 31569 31574
subst 31534 31536 31394 31537 31575
refl 31531
law 31577
subst 31533 31525 31394 31576 31578
+ 1 31528
= 31529 31580
= 31527 1
* 17 31387
+ 24508 31583
* 118 31390
+ 25306 31585
= 31586 1
+ 17 31583
+ 118 31585
= 31589 119
* 118 119
+ 25107 696
= 31591 31592
spec 25319 17 25320
spec 31593 118 31594
refl 31588
law 31596
subst 31590 31583 31492 31595 31597
+ 1 31585
= 31586 31599
refl 31584
law 31601
subst 31600 24508 17 25309 31602
subst 31587 31588 31493 31598 31603
spec 25315 31387 25321
subst 31582 31584 31493 31604 31605
refl 31526
law 31607
subst 31581 31524 31493 31606 31608
subst 31530 31531 31494 31579 31609
* 31390 1
+ 696 20892
= 31611 31612
* 21051 1
+ 20892 59
= 31614 31615
all 31616
spec 80 17 4187
spec 31617 118 31618
spec 31613 31388 31619
subst 31491 31526 31494 31610 31620
subst 31491 31494 31397 31523 31621
refl 31488
law 31623
subst 31490 31482 31397 31622 31624
+ 1 31485
= 31486 31626
= 31484 1
* 51 31387
+ 6485 31629
* 51 31390
+ 6485 31631
= 31632 1
+ 51 31629
+ 51 31631
= 31635 266
= 31631 1
+ 1332 2655
+ 2655 3056
= 31639 1
+ 17 2655
+ 118 3056
= 31642 119
refl 31641
law 31644
subst 31643 2655 118 24033 31645
+ 1 3056
= 31639 31647
spec 56 17 4187
refl 31638
law 31650
subst 31648 1332 17 31649 31651
subst 31640 31641 31387 31646 31652
* 51 119
+ 2655 55
= 31654 31655
spec 25903 17 25904
spec 31656 118 31657
subst 31637 31638 31387 31653 31658
refl 31634
law 31660
subst 31636 31629 31387 31659 31661
+ 1 31631
= 31632 31663
refl 31630
law 31665
subst 31664 6485 51 6492 31666
subst 31633 31634 31388 31662 31667
spec 26615 31387 26616
subst 31628 31630 31388 31668 31669
refl 31483
law 31671
subst 31627 31481 31388 31670 31672
subst 31487 31488 31398 31625 31673
* 31391 1
+ 55 31611
= 31675 31676
spec 6440 31387 6441
spec 31677 31388 31678
subst 31393 31483 31398 31674 31679
subst 31393 31398 31384 31480 31680
* 31388 31040
* 31391 223
= 31683 31675
= 223 1
+ 31387 51
+ 31390 51
= 31687 1
+ 17 19521
spec 21031 118 21037
+ 17 21002
+ 118 21039
= 31692 119
refl 31691
law 31694
subst 31693 21002 19521 25465 31695
spec 31468 51 31469
subst 31688 31691 31689 31696 31697
subst 31688 31689 31388 31690 31698
s 31387
= 1 31687
+ 31387 0
s 31702
+ 31390 0
s 31704
= 31705 199
add0 31387
law 31707
refl 31703
law 31709
subst 31706 31702 31387 31708 31710
addS 31387 0
law 31712
subst 31688 31703 31700 31711 31713
refl 31686
law 31715
subst 31701 31686 31700 31714 31716
= 223 199
spec 24892 17 24893
refl 31040
law 31720
subst 31718 244 31387 31719 31721
subst 31685 31700 31686 31717 31722
subst 31685 31686 31388 31699 31723
refl 31682
law 31725
subst 31684 31040 31388 31724 31726
* 1 223
= 31332 31728
refl 31368
law 31730
subst 31729 31040 31388 31724 31731
subst 31386 31682 31389 31727 31732
subst 31386 31389 31384 31681 31733
subst 31385 31368 31384 31734 31731
+ 51 31397
+ 31736 31387
+ 51 31403
+ 31738 31390
= 31739 1
+ 31397 31387
+ 51 31741
+ 31403 31390
+ 51 31743
= 31744 266
= 31743 1
+ 31396 31387
+ 17 31747
+ 31402 31390
+ 118 31749
= 31750 119
= 31749 1
+ 17 31380
+ 26427 31753
+ 25107 119
+ 118 31428
= 31755 31756
+ 25129 1
+ 5 31758
= 31509 31759
all 31760
spec 34 26427 4187
spec 31761 17 31762
spec 31757 31380 31763
+ 31395 31387
+ 26427 31765
+ 31401 31390
+ 25107 31767
= 31768 31428
= 31767 1
+ 17 31379
+ 25105 31771
+ 21439 119
= 31773 25188
spec 25709 17 25710
spec 31774 31379 31775
+ 31394 31387
+ 25105 31777
+ 31400 31390
+ 21439 31779
= 31780 25179
= 31779 1
+ 17 31378
+ 25105 31783
spec 31774 31378 31775
+ 31377 31387
+ 25105 31786
+ 31399 31390
+ 21439 31788
= 31789 25179
= 31788 1
+ 17 31377
+ 118 31792
spec 31460 31377 31461
+ 25107 31387
+ 118 31795
+ 25129 31390
+ 133 31797
= 31798 134
= 31797 1
+ 25107 118
+ 17 31801
+ 25129 133
+ 118 31803
= 31804 119
= 31758 31549
spec 15 25107 4187
spec 31806 118 31807
refl 31802
law 31809
subst 31805 31801 31377 31808 31810
+ 25129 119
+ 118 31758
= 31812 31813
+ 25200 8
+ 25200 1
+ 5 31816
= 31815 31817
all 31818
spec 34 25107 4187
spec 31819 17 31820
spec 31814 118 31821
subst 31800 31802 31792 31811 31822
refl 31796
law 31824
subst 31799 31795 31792 31823 31825
+ 31399 1
+ 133 31758
= 31827 31828
+ 857 1
= 31830 24901
all 31831
spec 23 118 4187
spec 31832 25107 31833
spec 31829 31387 31834
subst 31791 31796 31793 31826 31835
subst 31791 31793 31783 31794 31836
refl 31787
law 31838
subst 31790 31786 31783 31837 31839
+ 31400 1
+ 21439 31827
= 31841 31842
+ 24337 5
+ 31844 1
= 31845 25705
all 31846
spec 23 25105 4187
spec 31847 31377 31848
spec 31843 31387 31849
subst 31782 31787 31784 31840 31850
subst 31782 31784 31771 31785 31851
refl 31778
law 31853
subst 31781 31777 31771 31852 31854
+ 31401 1
+ 21439 31841
= 31856 31857
spec 31847 31394 31848
spec 31858 31387 31859
subst 31770 31778 31772 31855 31860
subst 31770 31772 31753 31776 31861
refl 31766
law 31863
subst 31769 31765 31753 31862 31864
+ 31402 1
+ 25107 31856
= 31866 31867
spec 31511 31395 31512
spec 31868 31387 31869
subst 31752 31766 31754 31865 31870
subst 31752 31754 31382 31764 31871
refl 31748
law 31873
subst 31751 31747 31382 31872 31874
+ 31403 1
+ 118 31866
= 31876 31877
spec 21054 31396 21055
spec 31878 31387 31879
subst 31746 31748 31383 31875 31880
refl 31742
law 31882
subst 31745 31741 31383 31881 31883
+ 31738 1
+ 51 31876
= 31885 31886
spec 26475 31397 26476
spec 31887 31387 31888
subst 31740 31742 31384 31884 31889
+ 31736 244
+ 31738 222
= 31892 31885
refl 31891
law 31894
subst 31893 244 31387 31719 31895
+ 1 222
= 31375 31897
= 31210 1
+ 31397 51
+ 31403 51
= 31901 1
+ 51 31396
+ 17 31903
spec 21031 31396 21037
+ 31396 51
+ 17 31906
+ 31402 51
+ 118 31908
= 31909 119
= 31908 1
+ 51 31395
+ 26427 31912
+ 25107 266
+ 51 31428
= 31914 31915
spec 31761 51 31762
spec 31916 31395 31917
+ 31395 51
+ 26427 31919
+ 31401 51
+ 25107 31921
= 31922 31428
= 31921 1
+ 51 31394
+ 25105 31925
+ 21439 266
+ 51 25179
= 31927 31928
spec 25709 51 25710
spec 31929 31394 31930
+ 31394 51
+ 25105 31932
+ 31400 51
+ 21439 31934
= 31935 25179
= 31934 1
+ 51 31377
+ 25105 31938
spec 31929 31377 31930
+ 31377 51
+ 25105 31941
+ 31399 51
+ 21439 31943
= 31944 25179
= 31943 1
+ 51 25107
+ 118 31947
+ 133 266
+ 51 134
= 31949 31950
spec 24904 51 24905
spec 31951 25107 31952
+ 25107 51
+ 118 31954
+ 25129 51
+ 133 31956
= 31957 134
spec 31806 51 31807
refl 31955
law 31960
subst 31958 31954 31947 31959 31961
spec 31829 51 31834
subst 31946 31955 31948 31962 31963
subst 31946 31948 31938 31953 31964
refl 31942
law 31966
subst 31945 31941 31938 31965 31967
spec 31843 51 31849
subst 31937 31942 31939 31968 31969
subst 31937 31939 31925 31940 31970
refl 31933
law 31972
subst 31936 31932 31925 31971 31973
spec 31858 51 31859
subst 31924 31933 31926 31974 31975
subst 31924 31926 31912 31931 31976
refl 31920
law 31978
subst 31923 31919 31912 31977 31979
spec 31868 51 31869
subst 31911 31920 31913 31980 31981
subst 31911 31913 31903 31918 31982
refl 31907
law 31984
subst 31910 31906 31903 31983 31985
spec 31878 51 31879
subst 31902 31907 31904 31986 31987
subst 31902 31904 31736 31905 31988
s 31397
= 1 31901
+ 31397 0
s 31992
+ 31403 0
s 31994
= 31995 199
add0 31397
law 31997
refl 31993
law 31999
subst 31996 31992 31397 31998 32000
addS 31397 0
law 32002
subst 31902 31993 31990 32001 32003
refl 31900
law 32005
subst 31991 31900 31990 32004 32006
= 31210 199
= 31209 1
+ 25105 31535
+ 26427 32010
+ 32011 31387
+ 21439 25129
+ 21439 32013
+ 25107 32014
+ 32015 31390
= 32016 1
+ 17 31395
+ 26427 32018
spec 31757 31395 31763
+ 32010 31387
+ 26427 32021
+ 32014 31390
+ 25107 32023
= 32024 31428
= 32023 1
+ 17 31394
+ 25105 32027
spec 31774 31394 31775
+ 31535 31387
+ 25105 32030
+ 32013 31390
+ 21439 32032
= 32033 25179
= 32032 1
+ 25105 31792
spec 31774 31377 31775
+ 25105 31795
+ 21439 31797
= 32039 25179
refl 32038
law 32041
subst 32040 31795 31792 31823 32042
+ 32013 1
+ 21439 31758
= 32044 32045
spec 31847 25107 31848
spec 32046 31387 32047
subst 32035 32038 32036 32043 32048
subst 32035 32036 32027 32037 32049
refl 32031
law 32051
subst 32034 32030 32027 32050 32052
+ 32014 1
+ 21439 32044
= 32054 32055
spec 31847 31535 31848
spec 32056 31387 32057
subst 32026 32031 32028 32053 32058
subst 32026 32028 32018 32029 32059
refl 32022
law 32061
subst 32025 32021 32018 32060 32062
+ 32015 1
+ 25107 32054
= 32064 32065
spec 31511 32010 31512
spec 32066 31387 32067
subst 32017 32022 32019 32063 32068
subst 32017 32019 31397 32020 32069
+ 32011 244
+ 32015 222
= 32072 32064
refl 32071
law 32074
subst 32073 244 31387 31719 32075
= 31209 31897
= 229 1
* 31387 31387
* 31390 31390
= 32080 1
+ 31492 31535
spec 31506 31535 31513
+ 31583 31538
+ 31585 31540
= 32085 1
+ 31492 31538
+ 31495 31540
= 32088 31504
refl 32087
law 32090
subst 32089 31538 31535 31559 32091
= 32085 31563
refl 32084
law 32094
subst 32093 31583 31492 31595 32095
subst 32086 32087 32082 32092 32096
spec 31613 31387 31619
subst 32081 32084 32082 32097 32098
subst 32081 32082 32011 32083 32099
* 31387 244
* 31390 222
= 32102 31611
refl 32101
law 32104
subst 32103 244 31387 31719 32105
* 1 222
= 229 32107
refl 245
law 32109
subst 32108 244 31387 31719 32110
subst 32078 32101 32079 32106 32111
subst 32078 32079 32011 32100 32112
refl 31244
law 32114
subst 32077 245 32011 32113 32115
subst 32009 32071 32012 32076 32116
subst 32009 32012 31397 32070 32117
refl 31245
law 32119
subst 32008 31244 31397 32118 32120
subst 31899 31990 31900 32007 32121
subst 31899 31900 31736 31989 32122
refl 31372
law 32124
subst 31898 31245 31736 32123 32125
subst 31376 31891 31737 31896 32126
subst 31376 31737 31384 31890 32127
subst 31376 31384 31368 31735 32128
mp 31373 31374 32129
intro 32130
mp 31341 31371 32131
+ 233 1
= 32133 234
imp 32134 89
all 32135
imp 32136 89
= 31333 233
imp 32138 89
all 32139
imp 32140 89
= 31347 245
imp 32142 89
all 32143
imp 32144 89
+ 245 1
= 32146 5
imp 32147 89
all 32148
imp 32149 89
imp 32150 31351
imp 32145 32151
* 31143 31143
+ 32153 1
= 32154 17
imp 32155 89
all 32156
imp 32157 89
= 32154 5
imp 32159 89
all 32160
imp 32161 89
imp 114 32162
imp 32158 32163
all 32164
spec 131 31368 4187
spec 32165 247 32166
spec 32152 248 32167
= 31130 244
imp 32169 89
all 32170
imp 32171 89
* 244 5
= 31347 32173
imp 32174 89
all 32175
imp 32176 89
imp 31185 32177
imp 32172 32178
= 31144 222
imp 32180 89
all 32181
imp 32182 89
* 31143 17
+ 32184 1
* 222 5
= 32185 32186
imp 32187 89
all 32188
imp 32189 89
imp 114 32190
imp 32183 32191
all 32192
s 7750
+ 32194 1
= 32195 118
imp 32196 89
all 32197
imp 32198 89
* 32194 17
+ 32200 1
= 32201 154
imp 32202 89
all 32203
imp 32204 89
imp 114 32205
imp 32199 32206
all 32207
all 32208
spec 163 31040 4187
spec 32209 8 32210
spec 32193 31040 32211
spec 32179 8 32212
mp 228 32213 4187
mp 228 32214 4187
mp 32141 32168 32215
= 32146 30962
imp 32217 89
all 32218
imp 32219 89
spec 103 247 4187
spec 32220 5 32221
mp 32137 32216 32222
mp 31337 32132 32223
mp 31215 31331 32224
intro 32225
gen 32226
gen 32227
gen 32228
gen 32229
mp 243 31208 32230
intro 32231
spec 21654 1 21655
spec 26078 5 32233
spec 22222 1 22223
mp 114 32235 4187
mp 193 32236 4187
mp 192 32234 32237
mp 210 32238 4187
mp 21628 21629 32239
intro 32240
dne 32241
intro 32242
intro 32243
gen 32244
gen 32245
mp 221 32232 32246
intro 32247
mp 198 30929 4187
= 340 118
imp 32250 89
all 32251
imp 32252 89
spec 32251 1 4187
+ 339 5
= 32255 1
= 1 139
refl 141
law 32258
subst 32257 141 17 4187 32259
subst 6461 17 141 32260 6463
= 32255 134
+ 51 20998
+ 118 199
+ 133 6
= 1 32265
= 32265 1
+ 133 6436
= 32268 1
+ 51 21051
= 32270 266
spec 24892 1 24893
refl 21030
law 32273
subst 32271 119 20998 32272 32274
spec 31951 1 31952
subst 32269 21030 32263 32275 32276
= 32265 134
refl 32264
law 32279
subst 32278 199 266 19458 32280
subst 32267 21029 32263 32277 32281
subst 32266 32264 32263 32282 32280
+ 21027 5
= 32284 1
+ 21027 1
= 32286 31950
spec 26475 118 26476
spec 32287 1 32288
subst 32285 21030 32263 32275 32289
= 32255 13
refl 473
law 32292
subst 32291 278 19521 25480 32293
subst 32256 19522 32263 32290 32294
subst 32256 32263 32264 32283 32295
subst 32262 199 5 27788 32296
subst 32256 141 17 32261 32297
mp 26073 32254 32298
intro 32299
mp 32253 4187 32300
intro 32301
gen 32302
mp 202 32249 32303
intro 32304
dne 32305
mp 26076 4187 32306
intro 32307
= 118 119
subst 32309 0 1 17684 20697
subst 7318 25 5 4187 32310
mp 37 4187 32311
intro 32312
dne 32313
mp 26076 4187 32314
intro 32315
mp 198 32308 32316
intro 32317
dne 32318
mp 26076 4187 32319
intro 32320
gen 32321
mp 113 4187 32322
intro 32323
dne 32324
intro 32325
intro 32326
gen 32327
gen 32328
mp 217 32248 32329
intro 32330
imp 192 89
= 8 174
imp 32333 89
all 32334
imp 32335 89
imp 32332 32336
all 32337
imp 212 32338
all 32339
imp 97 89
imp 32341 28567
all 32342
ind 212
mp 97 4187 17676
intro 32345
dne 32346
intro 32347
gen 32348
mp 32343 32344 32349
= 25 278
imp 32351 89
all 32352
imp 32353 89
spec 181 1 4187
spec 180 17 32355
imp 28625 765
spec 32357 1 4187
= 340 6
imp 32359 89
all 32360
imp 32361 89
imp 941 32362
spec 181 17 4187
spec 32363 1 32364
mp 127 32365 4187
subst 21651 199 5 27788 32366
mp 26076 4187 32367
intro 32368
mp 730 32358 32369
mp 722 32356 32370
subst 28621 199 5 27788 32371
mp 32354 4187 32372
intro 32373
gen 32374
mp 202 32249 32375
intro 32376
dne 32377
mp 32336 4187 32378
intro 32379
spec 97 6 4187
subst 28550 0 1 17684 32381
mp 32336 4187 32382
intro 32383
mp 198 32380 32384
intro 32385
dne 32386
intro 32387
gen 32388
intro 32389
gen 32390
mp 32340 32350 32391
mp 213 32331 32392
intro 32393
= 199 0
imp 32395 89
= 6 199
imp 32397 89
all 32398
imp 32399 89
imp 32396 32400
imp 204 32401
all 32402
= 0 0
imp 32404 89
= 0 199
imp 32406 89
all 32407
imp 32408 89
imp 32405 32409
ind 204
mp 32404 4187 17693
intro 32412
dne 32413
intro 32414
mp 32410 32411 32415
= 199 199
spec 32398 1 4187
refl 199
law 32419
mp 32417 32418 32420
intro 32421
intro 32422
intro 32423
gen 32424
mp 32403 32416 32425
mp 205 32394 32426
intro 32427
mp 192 32234 4187
spec 115 5 17581
subst 6341 5 1 4187 6343
mp 6481 32430 32431
mp 210 32429 32432
mp 21628 21629 32433
intro 32434
intro 32435
gen 32436
gen 32437
mp 196 32428 32438
intro 32439
nz 1
law 32441
+ 5 199
= 32443 19446
+ 1 6
= 32445 19444
= 6 0
imp 32446 32447
+ 1 174
= 32449 13
= 174 5
imp 32450 32451
all 32452
spec 46 199 4187
spec 32453 0 32454
spec 32448 5 32455
+ 17 6
= 32457 1
= 1 20690
refl 19446
law 32460
subst 32459 19446 5 27036 32461
subst 27016 5 19446 32462 4187
+ 17 6436
= 32464 1
+ 17 266
= 32466 27024
spec 24746 51 24747
spec 32467 1 32468
subst 32465 25934 27013 27023 32469
= 32457 25
refl 32443
law 32472
subst 32471 199 266 19458 32473
subst 32458 25933 27013 32470 32474
subst 32458 27013 7 27051 32475
subst 32458 7 19446 32463 32476
mp 32444 32456 32477
mp 32395 32442 32478
mp 89 4187 32479
intro 32480
gen 32481
mp 185 4187 32482
intro 32483
dne 32484
intro 32485
gen 32486
mp 188 32440 32487
intro 32488
spec 28902 1 4187
+ 278 5
= 32491 199
= 1 141
refl 25
law 32494
subst 32493 25 5 4187 32495
subst 6341 5 25 32496 6343
= 32491 1
+ 51 42
s 25
s 141
= 1 32501
= 32501 1
+ 42 51
+ 5 118
+ 32505 51
= 32506 1
+ 1 19472
spec 25935 17 25937
+ 1 20997
+ 5 21002
= 32511 8
refl 32510
law 32513
subst 32512 20997 19472 21001 32514
+ 32505 1
= 32516 24744
spec 22 17 24453
spec 32517 51 32518
subst 32507 32510 32508 32515 32519
subst 32507 32508 32499 32509 32520
s 42
= 1 32506
+ 42 0
s 32524
+ 32505 0
s 32526
= 32527 199
add0 42
law 32529
refl 32525
law 32531
subst 32528 32524 42 32530 32532
addS 42 0
law 32534
subst 32507 32525 32522 32533 32535
refl 32504
law 32537
subst 32523 32504 32522 32536 32538
= 32501 199
spec 20999 1 21000
refl 32500
law 32542
subst 32540 25 42 32541 32543
subst 32503 32522 32504 32539 32544
subst 32503 32504 32499 32521 32545
subst 32502 32500 32499 32546 32543
+ 19521 5
= 32548 1
+ 51 141
= 32550 266
refl 27024
law 32552
subst 32551 25 42 32541 32553
= 19522 21030
spec 26475 17 26476
spec 32555 1 32556
subst 32549 27024 32499 32554 32557
= 32491 13
refl 175
law 32560
subst 32559 174 19472 21017 32561
subst 32498 19477 32499 32558 32562
subst 32498 32499 32500 32547 32563
subst 32492 25 5 32497 32564
mp 176 32490 32565
intro 32566
mp 28904 4187 32567
intro 32568
gen 32569
mp 113 4187 32570
intro 32571
dne 32572
intro 32573
gen 32574
gen 32575
mp 182 32489 32576
intro 32577
spec 136 1 4187
+ 119 5
= 32580 18
= 21052 119
= 21051 118
imp 32582 32583
= 22740 8
= 22739 5
imp 32585 32586
all 32587
spec 40 119 4187
spec 32588 17 32589
spec 32584 5 32590
+ 21051 17
= 32592 1
+ 1 32505
+ 139 5
= 1 32595
= 32595 1
+ 20966 5
= 32598 1
+ 5 20998
spec 32 118 24762
+ 17 21051
= 32602 25
refl 24744
law 32604
subst 32603 119 20998 32272 32605
+ 20966 1
+ 17 134
= 32607 32608
spec 24410 118 24411
spec 32609 1 32610
subst 32599 24744 32600 32606 32611
subst 32599 32600 32594 32601 32612
= 32595 13
spec 24892 5 24893
refl 165
law 32616
subst 32614 141 32505 32615 32617
subst 32597 32516 32594 32613 32618
subst 32596 165 32594 32619 32617
+ 20998 5
+ 5 133
+ 32622 17
= 32623 1
+ 1 141
+ 5 139
= 32626 8
refl 32625
law 32628
subst 32627 141 32505 32615 32629
+ 32622 1
= 32631 21033
spec 22 118 24453
spec 32632 5 32633
subst 32624 32625 32594 32630 32634
= 32592 42
refl 32580
law 32637
subst 32636 119 20998 32272 32638
subst 32593 32621 32594 32635 32639
subst 32593 32594 165 32620 32640
subst 32593 165 18 4187 32641
mp 32581 32591 32642
mp 120 32579 32643
intro 32644
mp 138 4187 32645
intro 32646
gen 32647
mp 168 4187 32648
intro 32649
dne 32650
intro 32651
gen 32652
gen 32653
gen 32654
mp 173 32578 32655
intro 32656
+ 1185 1
= 32658 152
imp 32659 89
all 32660
imp 32661 89
+ 20819 1
= 32663 1185
imp 32664 89
all 32665
imp 32666 89
+ 6331 20892
+ 1185 32668
= 32669 152
spec 32665 32668 4187
+ 21780 64
+ 20819 32672
= 32673 553
= 1 7333
refl 857
law 32676
subst 32675 857 133 4187 32677
subst 23855 133 857 32678 23857
* 7333 5
+ 21780 32680
+ 20819 32681
* 7333 1
= 32682 32683
= 1 21051
subst 32685 119 17 4187 30955
subst 6461 17 119 32686 6463
= 32682 1
+ 6331 1044
+ 6445 32689
+ 64 32690
* 857 119
* 7333 21051
= 1 32693
= 32693 1
+ 5 341
* 32696 20998
+ 17 443
* 32698 32622
= 32699 1
+ 64 6331
+ 6445 1044
+ 32701 32702
+ 6472 21780
+ 569 21680
+ 32704 32705
= 32706 1
+ 6331 32702
+ 64 32708
+ 21780 32705
+ 6472 32710
= 32711 25143
+ 21780 24381
+ 569 26461
= 32713 32714
spec 27460 6445 27461
spec 32715 1044 32716
refl 32709
law 32718
subst 32712 32708 32690 32717 32719
+ 32704 1
+ 6472 26461
= 32721 32722
spec 25253 6331 25254
spec 32723 32702 32724
subst 32707 32709 32691 32720 32725
* 5 20998
* 341 20998
+ 32727 32728
* 17 32622
* 443 32622
+ 32730 32731
= 32732 1
+ 32701 32728
+ 32704 32731
= 32735 32721
= 32731 1
+ 6381 1185
+ 6336 20819
= 32739 1
+ 6445 1185
+ 569 20819
= 32742 24381
spec 11050 118 11051
refl 32741
law 32745
subst 32743 1185 1044 32744 32746
+ 1 20819
= 32739 32748
refl 32738
law 32750
subst 32749 6381 6445 11052 32751
subst 32740 32741 32702 32747 32752
* 449 8
+ 10924 27604
= 32754 32755
all 32756
spec 74 341 4187
spec 32757 1 32758
spec 6387 118 32759
subst 32737 32738 32702 32753 32760
refl 32734
law 32762
subst 32736 32728 32702 32761 32763
+ 1 32731
= 32732 32765
= 32730 1
+ 59 6331
+ 69 21780
= 32769 27297
refl 32768
law 32771
subst 32770 59 64 26520 32772
spec 24522 1 24523
spec 72 118 32774
subst 32767 32768 32701 32773 32775
refl 32729
law 32777
subst 32766 32727 32701 32776 32778
subst 32733 32734 32703 32764 32779
* 32698 1
+ 70 6385
= 32781 32782
* 141 1
+ 696 59
= 32784 32785
all 32786
spec 80 5 4187
spec 32787 341 32788
spec 32783 20998 32789
subst 32700 32729 32703 32780 32790
subst 32700 32703 32691 32726 32791
* 32696 119
* 32698 21051
= 32794 32781
refl 32793
law 32796
subst 32795 119 20998 32272 32797
* 1 21051
= 32693 32799
spec 24614 5 24615
refl 32692
law 32802
subst 32800 857 32696 32801 32803
subst 32695 32793 32697 32798 32804
subst 32695 32697 32691 32792 32805
subst 32694 32692 32691 32806 32803
+ 6445 6331
+ 64 32808
+ 1044 32809
+ 569 21780
+ 6472 32811
+ 21680 32812
= 32813 1
+ 1044 32808
+ 64 32815
+ 21680 32811
+ 6472 32817
= 32818 25143
= 32817 1
+ 1044 6331
+ 6445 32821
+ 21680 21780
+ 569 32823
= 32824 24381
+ 21680 1
+ 1 21680
= 32826 32827
spec 15 1044 4187
spec 32828 6331 32829
refl 32822
law 32831
subst 32825 32821 32689 32830 32832
+ 21680 24381
+ 569 32826
= 32834 32835
+ 21710 8
+ 21710 1
+ 5 32838
= 32837 32839
all 32840
spec 34 1044 4187
spec 32841 6445 32842
spec 32836 6331 32843
subst 32820 32822 32690 32833 32844
refl 32816
law 32846
subst 32819 32815 32690 32845 32847
+ 21680 25143
+ 6472 32826
= 32849 32850
spec 32841 64 32842
spec 32851 32808 32852
subst 32814 32816 32691 32848 32853
* 857 1
+ 6331 32855
+ 1044 32856
+ 21680 32681
= 32858 32826
= 32681 1
+ 64 6445
+ 6331 32861
+ 6472 569
+ 21780 32863
= 32864 1
+ 6331 6445
+ 64 32866
+ 21780 569
+ 6472 32868
= 32869 25143
spec 27298 6445 27299
refl 32867
law 32872
subst 32870 32866 32808 32871 32873
+ 21780 25143
= 32875 32722
spec 27460 64 27461
spec 32876 6445 32877
subst 32865 32867 32809 32874 32878
= 32681 26461
= 32680 1
* 32696 1
* 32698 5
= 32883 1
+ 59 6381
+ 69 6336
= 32886 1
+ 64 6381
+ 6472 6336
= 32889 25143
refl 32888
law 32891
subst 32890 6381 6445 11052 32892
= 32886 24977
refl 32885
law 32895
subst 32894 59 64 26520 32896
subst 32887 32888 32861 32893 32897
spec 32783 1 32789
subst 32884 32885 32861 32898 32899
= 32680 64
refl 32855
law 32902
subst 32901 857 32696 32801 32903
subst 32881 32882 32861 32900 32904
refl 32856
law 32906
subst 32880 32855 32861 32905 32907
subst 32860 32862 32809 32879 32908
refl 32857
law 32910
subst 32859 32856 32809 32909 32911
+ 1 32681
= 32682 32913
+ 1185 32856
refl 32915
law 32916
subst 32914 1185 1044 32744 32917
subst 32688 32857 32810 32912 32918
subst 32688 32810 32691 32854 32919
subst 32688 32691 32692 32807 32920
subst 32684 119 17 32687 32921
subst 32674 857 133 32679 32922
mp 32670 32671 32923
intro 32924
mp 32667 4187 32925
intro 32926
gen 32927
mp 122 4187 32928
intro 32929
dne 32930
mp 32662 4187 32931
intro 32932
gen 32933
mp 137 4187 32934
intro 32935
dne 32936
intro 32937
intro 32938
gen 32939
gen 32940
gen 32941
gen 32942
mp 164 32657 32943
intro 32944
+ 7810 1
= 32946 139
imp 32947 89
all 32948
imp 32949 89
+ 1188 1
= 32951 7810
imp 32952 89
all 32953
imp 32954 89
+ 7810 8
= 32956 139
spec 32953 8 4187
+ 1188 18
= 32959 20998
+ 7333 1
= 32959 32961
= 32959 1
+ 5 21024
+ 1 32964
+ 857 119
+ 7333 21051
= 1 32967
= 32967 1
+ 32696 20998
+ 32698 32622
= 32971 1
+ 1 21024
+ 5 32973
spec 32 21024 24762
+ 341 20998
+ 5 32976
+ 443 32622
+ 17 32978
= 32979 25
= 32978 1
+ 1 7810
+ 5 1188
= 32983 8
spec 24614 118 24615
refl 32982
law 32986
subst 32984 7810 21024 32985 32987
+ 449 8
+ 5 1496
= 32989 32990
all 32991
spec 34 341 4187
spec 32992 1 32993
spec 20989 118 32994
subst 32981 32982 32973 32988 32995
refl 32977
law 32997
subst 32980 32976 32973 32996 32998
+ 32698 1
+ 17 6314
= 33000 33001
spec 24410 341 24411
spec 33002 20998 33003
subst 32972 32977 32974 32999 33004
subst 32972 32974 32965 32975 33005
+ 32696 119
+ 32698 21051
= 33008 33000
refl 33007
law 33010
subst 33009 119 20998 32272 33011
+ 1 21051
= 32967 33013
refl 32966
law 33015
subst 33014 857 32696 32801 33016
subst 32969 33007 32970 33012 33017
subst 32969 32970 32965 33006 33018
subst 32968 32966 32965 33019 33016
+ 21024 13
+ 133 443
+ 33022 24463
= 33023 1
+ 1 32696
+ 118 33025
+ 5 32698
+ 133 33027
= 33028 1
+ 118 32696
+ 1 33030
+ 133 32698
+ 5 33032
= 33033 8
+ 133 25
= 33035 32608
spec 24904 5 24905
spec 33036 341 33037
refl 33031
law 33039
subst 33034 33030 32964 33038 33040
spec 21034 32696 24912
subst 33029 33031 32965 33041 33042
+ 341 13
+ 118 33044
+ 443 24463
+ 133 33046
= 33047 134
= 33046 1
+ 1 857
+ 5 7333
= 33051 8
refl 33050
law 33053
subst 33052 857 32696 32801 33054
spec 20989 5 32994
subst 33049 33050 33025 33055 33056
refl 33045
law 33058
subst 33048 33044 33025 33057 33059
+ 33022 1
+ 133 6314
= 33061 33062
spec 31832 341 31833
spec 33063 13 33064
subst 33024 33045 33026 33060 33065
subst 33024 33026 32965 33043 33066
+ 21024 8
+ 33022 18
= 33069 33061
refl 33068
law 33071
subst 33070 8 13 24704 33072
+ 1 18
= 32959 33074
refl 32956
law 33076
subst 33075 7810 21024 32985 33077
subst 32963 33068 33021 33073 33078
subst 32963 33021 32965 33067 33079
subst 32963 32965 32966 33020 33080
subst 32962 119 17 32687 33081
subst 32960 857 133 32679 33082
mp 32957 32958 33083
intro 33084
mp 32955 4187 33085
intro 33086
gen 33087
mp 122 4187 33088
intro 33089
dne 33090
mp 32950 4187 33091
intro 33092
gen 33093
mp 137 4187 33094
intro 33095
dne 33096
intro 33097
intro 33098
gen 33099
gen 33100
gen 33101
gen 33102
mp 151 32945 33103
intro 33104
= 21032 17
spec 19869 8 4187
+ 341 18
= 33108 1
= 33108 13
= 1 22739
subst 33111 21051 118 4187 22857
subst 6319 118 21051 33112 6321
+ 1 32622
+ 22739 5
= 1 33115
= 33115 1
+ 23039 5
= 33118 1
+ 5 24457
spec 32 133 24762
+ 17 857
= 33122 25
spec 20978 1 20979
refl 21033
law 33125
subst 33123 134 24457 33124 33126
+ 23039 1
+ 17 6368
= 33128 33129
spec 24410 133 24411
spec 33130 1 33131
subst 33119 21033 33120 33127 33132
subst 33119 33120 33114 33121 33133
= 33115 13
spec 20978 5 20979
refl 21052
law 33137
subst 33135 21051 32622 33136 33138
subst 33117 32631 33114 33134 33139
subst 33116 21052 33114 33140 33138
+ 133 13
+ 341 24463
= 33143 1
+ 5 22739
= 33145 8
refl 33013
law 33147
subst 33146 21051 32622 33136 33148
spec 20990 1 20991
spec 24903 5 33150
subst 33144 33013 33114 33149 33151
= 33108 6368
refl 21032
law 33154
subst 33153 8 13 24704 33155
subst 33109 33142 33114 33152 33156
subst 33109 33114 21052 33141 33157
subst 33110 21051 118 33113 33158
subst 33109 119 17 32687 33159
mp 33106 33107 33160
intro 33161
mp 19871 4187 33162
intro 33163
gen 33164
mp 122 4187 33165
intro 33166
dne 33167
mp 19488 4187 33168
intro 33169
gen 33170
mp 122 4187 33171
intro 33172
dne 33173
intro 33174
intro 33175
gen 33176
gen 33177
gen 33178
mp 132 33105 33179
intro 33180
= 19446 1
spec 112 0 4187
= 20690 1
subst 33184 5 1 4187 27036
mp 33182 33183 33185
intro 33186
intro 33187
gen 33188
gen 33189
mp 117 33181 33190
intro 33191
= 19358 199
spec 106 51 4187
= 1 6
subst 33195 199 266 19458 32420
subst 19443 266 199 33196 19402
mp 33193 33194 33197
intro 33198
gen 33199
mp 109 33192 33200
intro 33201
= 8 8
spec 100 1 4187
mp 33203 33204 30978
intro 33205
gen 33206
gen 33207
mp 104 33202 33208
intro 33209
spec 95 1 4187
spec 3 1 4187
mp 3 33211 33212
intro 33213
gen 33214
mp 98 33210 33215
intro 33216
= 19444 1
spec 90 0 4187
mp 33218 33219 19450
intro 33220
gen 33221
mp 93 33217 33222
intro 33223
* 69 199
* 5 199
* 17 33226
= 33225 33227
imp 84 33228
all 33229
* 59 0
* 1 0
* 5 33232
= 33231 33233
ind 84
* 69 0
= 33236 1
* 5 0
* 17 0
= 33239 70
= 1 33238
mul0 1
law 33242
refl 33232
law 33244
subst 33241 33232 0 33243 33245
refl 33238
law 33247
subst 33240 0 33232 33246 33248
= 1 33239
mul0 5
law 33251
subst 33250 33238 0 33252 33248
subst 17670 33238 33233 33249 33253
mul0 59
law 33255
subst 33237 0 33233 33254 33256
mp 33234 33235 33257
* 750 6
= 33259 1
+ 82 69
* 750 5
+ 33262 750
= 33263 1
+ 83 69
+ 27710 750
= 33266 1
+ 59 5
* 17 33268
+ 69 17
* 118 33270
= 33271 696
* 17 6
= 1 33273
mulS 5 1
law 33275
refl 33226
law 33277
subst 33274 33226 33268 33276 33278
refl 33269
law 33280
subst 33272 33268 33226 33279 33281
= 1 33271
+ 69 1
* 118 33284
+ 27710 696
= 33285 33286
spec 25319 59 25320
spec 33287 5 33288
subst 33283 33269 33265 33289 33281
subst 33267 33269 33227 33282 33290
= 33263 26818
refl 33261
law 33293
subst 33292 82 83 4187 33294
subst 33264 33265 33227 33291 33295
mulS 69 1
law 33297
subst 33260 33261 33227 33296 33298
intro 33299
gen 33300
mp 33230 33258 33301
gen 33302
gen 33303
mp 87 33224 33304
intro 33305
= 32173 1
* 1 18
* 5 244
= 33309 1
+ 21348 64
+ 6331 6472
= 33312 1
+ 70 64
+ 154 6472
= 33315 17590
spec 66 1 4187
spec 65 5 33317
refl 33314
law 33319
subst 33316 64 59 33318 33320
+ 1 6472
= 33312 33322
spec 65 17 33317
refl 33311
law 33325
subst 33323 21348 70 33324 33326
subst 33313 33314 77 33321 33327
* 5 119
+ 6331 59
= 33329 33330
spec 73 17 24558
spec 33331 5 33332
subst 33310 33311 77 33328 33333
* 244 1
* 1 244
= 33335 33336
spec 66 18 4187
spec 33337 1 33338
subst 33307 33308 77 33334 33339
gen 33340
gen 33341
gen 33342
mp 81 33306 33343
intro 33344
* 17 32443
* 17 199
+ 69 33347
= 33346 33348
imp 72 33349
all 33350
* 5 19444
+ 59 33238
= 33352 33353
ind 72
* 17 19446
= 33356 1
= 69 1
+ 59 0
+ 69 0
= 33360 33284
refl 33359
law 33362
subst 33361 0 33238 33253 33363
= 1 33360
add0 59
law 33366
subst 33365 33359 59 33367 33363
subst 33358 33359 33353 33364 33368
= 33356 70
refl 33352
law 33371
subst 33370 19444 1 19450 33372
subst 33357 59 33353 33369 33373
mp 33354 33355 33374
* 118 32457
= 33376 1
* 17 9
* 118 31034
= 33379 1
+ 68 17
* 118 18
+ 33382 118
= 33383 1
+ 71 17
+ 750 154
+ 33386 118
= 33387 1
+ 70 17
+ 69 33389
+ 154 118
+ 750 33391
+ 750 1
= 33392 33393
* 118 6
= 1 33395
mulS 17 1
law 33397
refl 33347
law 33399
subst 33396 33347 33389 33398 33400
refl 33390
law 33402
subst 33394 33389 33347 33401 33403
+ 33386 1
+ 750 17590
= 33405 33406
+ 20592 5
+ 33408 1
+ 20592 8
= 33409 33410
all 33411
spec 23 69 4187
spec 33412 70 33413
spec 33407 17 33414
subst 33388 33390 33348 33404 33415
= 33383 20998
refl 33381
law 33418
subst 33417 68 71 4187 33419
subst 33384 33385 33348 33416 33420
mulS 17 8
law 33422
subst 33380 33381 33348 33421 33423
= 33376 696
addS 5 1
law 33426
refl 33346
law 33428
subst 33425 32443 9 33427 33429
subst 33377 33378 33348 33424 33430
intro 33431
gen 33432
mp 33351 33375 33433
gen 33434
gen 33435
mp 75 33345 33436
intro 33437
= 33226 30633
imp 65 33439
all 33440
= 33232 48
ind 65
= 33238 1
* 0 5
= 1 33445
spec 49 1 4187
refl 48
law 33448
subst 33446 48 0 33447 33449
subst 33444 0 48 33450 33243
mp 33442 33443 33451
= 33273 1
= 33270 1
+ 64 5
* 6 17
= 1 33456
spec 62 1 4187
spec 61 5 33458
refl 30633
law 33460
subst 33457 30633 33455 33459 33461
= 33270 42
refl 33268
law 33464
subst 33463 59 64 4187 33465
subst 33454 33455 30633 33462 33466
subst 33453 33268 30633 33467 33276
intro 33468
gen 33469
mp 33441 33452 33470
gen 33471
mp 67 33438 33472
intro 33473
* 6 199
+ 33226 199
= 33475 33476
imp 61 33477
all 33478
+ 33232 0
= 30755 33480
ind 61
= 30759 1
+ 33238 0
= 1 33484
add0 33232
law 33486
refl 33480
law 33488
subst 33485 33480 33232 33487 33489
subst 17670 33232 33480 33490 33246
subst 33483 0 33480 33491 30763
mp 33481 33482 33492
* 174 6
= 33494 1
+ 27262 174
= 33496 1
+ 60 6
+ 69 5
+ 33499 174
= 33500 1
+ 60 5
s 33502
+ 33499 17
s 33504
= 33505 1
+ 33268 1
s 33507
+ 33270 5
s 33509
= 33510 1
+ 33268 199
+ 33270 6
= 33513 32445
refl 33512
law 33515
subst 33514 33268 33226 33279 33516
= 1 33513
addS 33268 1
law 33519
subst 33518 33512 33508 33520 33516
subst 33511 33512 33476 33517 33521
= 33505 199
+ 33499 1
+ 33284 5
= 33524 33525
+ 840 1
+ 33393 5
= 33527 33528
all 33529
spec 29 59 4187
spec 33530 1 33531
spec 33526 5 33532
refl 33503
law 33534
subst 33523 33502 33507 33533 33535
subst 33506 33508 33476 33522 33536
addS 60 5
law 33538
subst 33501 33503 33476 33537 33539
= 33496 32449
subst 33541 58 60 4187 30879
subst 33497 33498 33476 33540 33542
mulS 6 1
law 33544
subst 33495 30877 33476 33543 33545
intro 33546
gen 33547
mp 33479 33493 33548
gen 33549
mp 63 33474 33550
intro 33551
* 51 199
= 33553 199
imp 56 33554
all 33555
* 51 0
= 33557 0
ind 56
mul0 51
law 33560
mp 33558 33559 33561
* 51 6
= 33563 1
+ 55 51
+ 428 51
= 33566 1
+ 55 0
s 33568
+ 428 0
s 33570
= 33571 1
s 55
= 429 199
refl 33573
law 33575
subst 33574 55 1 4187 33576
= 33571 199
add0 55
law 33579
refl 33569
law 33581
subst 33578 33568 55 33580 33582
subst 33572 33573 199 33577 33583
addS 55 0
law 33585
subst 33567 33569 199 33584 33586
mulS 51 1
law 33588
subst 33564 33565 199 33587 33589
intro 33590
gen 33591
mp 33556 33562 33592
mp 57 33552 33593
intro 33594
= 24505 1
+ 33232 1
+ 33238 5
= 33598 1
= 33598 13
refl 33597
law 33601
subst 33600 33232 0 33243 33602
subst 33599 2 1 33212 33603
mulS 1 0
law 33605
subst 33596 33597 1 33604 33606
gen 33607
mp 54 33595 33608
intro 33609
* 0 199
= 33611 0
imp 49 33612
all 33613
* 0 0
= 33615 0
ind 49
mul0 0
law 33618
mp 33616 33617 33619
* 0 6
= 33621 1
+ 48 0
+ 33445 0
= 33624 1
add0 48
law 33626
subst 33625 48 0 4187 33627
mulS 0 1
law 33629
subst 33622 33623 0 33628 33630
intro 33631
gen 33632
mp 33614 33620 33633
mp 50 33610 33634
intro 33635
= 119 25
imp 33637 29157
= 134 8
imp 33639 30944
all 33640
spec 40 17 4187
spec 33641 5 33642
spec 33638 1 33643
= 141 1
= 32505 1
spec 14 5 19401
subst 33646 13 8 33647 4187
subst 33645 42 8 33648 32541
mp 36 33644 33649
intro 33650
gen 33651
gen 33652
gen 33653
mp 47 33636 33654
intro 33655
+ 17 199
= 33657 32443
imp 33658 37
imp 38 33659
all 33660
= 19446 19444
imp 33662 110
ind 38
subst 33184 19444 1 19450 4187
subst 257 19446 1 33665 32462
intro 33666
mp 33663 33664 33667
= 32500 9
inj 25 8
law 33670
+ 118 6
= 33672 1
subst 33673 32443 9 33427 4187
= 1 33672
addS 17 1
law 33676
refl 33657
law 33678
subst 33675 33657 32500 33677 33679
subst 32503 33657 9 33674 33680
mp 33669 33671 33681
mp 36 4187 33682
intro 33683
intro 33684
gen 33685
mp 33661 33668 33686
gen 33687
gen 33688
mp 41 33656 33689
intro 33690
+ 118 18
= 33692 1
+ 244 5
= 33694 1
+ 24463 1
+ 31387 1
= 33697 25170
spec 24410 17 24411
spec 33698 1 33699
= 33694 13
spec 20999 5 21000
refl 19
law 33703
subst 33701 18 24463 33702 33704
subst 33695 33696 31 33700 33705
= 1 33694
= 31077 25169
spec 21054 5 21055
spec 33708 1 33709
subst 33707 19 20 33710 33704
subst 33693 19 31 33706 33711
gen 33712
gen 33713
gen 33714
mp 35 33691 33715
intro 33716
+ 17 13
+ 141 17
= 1 33719
spec 21054 1 21055
spec 24409 5 33721
refl 26
law 33723
subst 33720 26 33718 33722 33724
= 33692 119
refl 20
law 33727
subst 33726 8 13 24704 33728
subst 33693 33718 26 33725 33729
subst 33695 20 26 33730 33710
gen 33731
gen 33732
gen 33733
mp 30 33717 33734
intro 33735
+ 18 199
+ 17 32443
= 33737 33738
imp 21 33739
all 33740
+ 8 0
+ 5 19444
= 33742 33743
ind 21
+ 18 0
= 33746 1
= 18 25
= 1 19446
refl 19444
law 33750
subst 33749 19444 1 19450 33751
subst 33748 1 19444 33752 30978
add0 8
law 33754
subst 33747 8 33743 33753 33755
mp 33744 33745 33756
+ 244 6
= 33758 1
s 19
s 33694
= 33761 1
s 20
s 33692
= 33764 1
+ 17 9
+ 118 31034
= 33767 119
= 1 32457
subst 33769 32443 9 33427 32473
refl 33766
law 33771
subst 33768 9 32443 33770 33772
= 1 33767
addS 17 8
law 33775
subst 33774 33766 33763 33776 33772
subst 33765 33766 33738 33773 33777
= 33761 199
refl 33760
law 33780
subst 33779 19 20 4187 33781
subst 33762 33763 33738 33778 33782
addS 18 1
law 33784
subst 33759 33760 33738 33783 33785
intro 33786
gen 33787
mp 33741 33757 33788
gen 33789
gen 33790
mp 24 33736 33791
intro 33792
= 32443 27008
imp 14 33794
all 33795
= 19444 2
ind 14
+ 0 5
= 1 33799
refl 2
law 33801
subst 33800 2 1 33212 33802
subst 33182 1 2 33803 19450
mp 33797 33798 33804
= 31034 1
s 13
= 1 27011
spec 11 1 4187
spec 10 5 33809
subst 33808 27008 33807 33810 27057
= 31034 199
refl 9
law 33813
subst 33812 8 13 4187 33814
subst 33806 33807 27008 33811 33815
subst 32458 9 27008 33816 33427
intro 33817
gen 33818
mp 33796 33805 33819
gen 33820
mp 16 33793 33821
intro 33822
+ 6 199
s 32443
= 33824 33825
imp 10 33826
all 33827
+ 199 0
= 33829 19445
ind 10
+ 6 0
= 33832 1
subst 32397 1 19444 33752 32420
add0 199
law 33835
subst 33833 199 19445 33834 33836
mp 33830 33831 33837
+ 174 6
= 33839 1
s 7
s 27014
= 33842 1
s 9
s 31034
= 33845 199
refl 33844
law 33847
subst 33846 9 32443 33770 33848
= 33842 199
refl 33841
law 33851
subst 33850 7 9 4187 33852
subst 33843 33844 33825 33849 33853
addS 6 1
law 33855
subst 33840 33841 33825 33854 33856
intro 33857
gen 33858
mp 33828 33838 33859
gen 33860
mp 12 33823 33861
intro 33862
+ 0 199
= 33864 199
imp 3 33865
all 33866
+ 0 0
= 33868 0
ind 3
add0 0
law 33871
mp 33869 33870 33872
+ 0 6
= 33874 1
s 2
s 33799
= 33877 199
refl 33876
law 33879
subst 33878 2 1 4187 33880
addS 0 1
law 33882
subst 33875 33876 199 33881 33883
intro 33884
gen 33885
mp 33867 33873 33886
mp 4 33863 33887"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
