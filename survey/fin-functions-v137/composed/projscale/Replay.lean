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
* 19 2
= 725 1
imp 726 13
all 727
imp 728 13
imp 729 13
= 114 11
imp 731 13
all 732
imp 733 13
= 114 0
imp 735 13
all 736
imp 737 13
= 114 172
imp 739 13
all 740
imp 741 13
* 0 172
s 743
+ 744 2
s 281
= 745 746
imp 747 13
all 748
imp 749 13
= 3 36
imp 751 13
all 752
imp 753 13
= 247 300
imp 755 13
all 756
imp 757 13
= 247 0
imp 759 13
all 760
imp 761 13
imp 758 762
imp 724 763
imp 754 764
all 765
* 181 2
= 767 743
imp 768 13
all 769
imp 770 13
* 181 0
* 772 2
= 773 743
imp 774 13
all 775
imp 776 13
imp 771 777
s 320
+ 779 2
* 37 281
s 781
= 780 782
imp 783 13
all 784
imp 785 13
* 2 782
+ 787 320
= 300 788
imp 789 13
all 790
imp 791 13
imp 792 13
imp 786 793
imp 794 13
+ 0 19
* 796 796
+ 797 0
+ 181 798
* 799 799
+ 800 181
s 801
+ 802 2
* 503 1
s 804
= 803 805
imp 806 13
all 807
imp 808 13
* 2 805
+ 810 801
= 7 811
imp 812 13
all 813
imp 814 13
imp 815 13
imp 809 816
imp 817 13
imp 818 13
imp 795 819
imp 820 13
imp 821 13
all 822
imp 823 13
imp 824 13
all 825
imp 826 13
imp 827 13
all 828
imp 829 13
+ 26 19
* 831 831
+ 832 26
+ 172 833
* 834 834
+ 835 172
s 836
+ 837 2
* 198 55
s 839
* 840 1
s 841
= 838 842
imp 843 13
all 844
imp 845 13
* 2 842
+ 847 836
= 7 848
imp 849 13
all 850
imp 851 13
imp 852 13
imp 846 853
imp 854 13
imp 855 13
imp 795 856
imp 857 13
imp 858 13
all 859
imp 860 13
imp 861 13
all 862
imp 863 13
imp 864 13
all 865
imp 866 13
+ 193 2
= 868 37
imp 869 13
all 870
imp 871 13
= 7 36
imp 872 873
= 26 36
imp 875 873
imp 59 658
all 877
all 878
= 192 88
imp 880 13
all 881
imp 882 13
+ 93 19
= 7 884
imp 885 13
all 886
imp 887 13
imp 888 13
imp 883 889
imp 890 13
imp 891 13
imp 879 892
imp 893 13
imp 894 13
imp 54 895
imp 896 13
imp 897 13
all 898
imp 899 13
imp 900 13
all 901
imp 902 13
* 2 1
= 904 172
imp 905 13
imp 903 906
imp 907 13
imp 908 13
all 909
imp 910 13
= 39 193
imp 912 13
all 913
imp 914 13
imp 875 13
* 193 2
= 917 1
imp 918 13
all 919
imp 920 13
imp 921 13
imp 916 922
imp 915 923
imp 924 13
imp 911 925
imp 926 13
imp 927 13
imp 876 928
imp 929 13
imp 930 13
imp 874 931
imp 932 13
imp 933 13
all 934
imp 935 13
= 1 36
imp 872 937
= 0 36
imp 939 937
imp 567 658
all 941
all 942
imp 943 602
imp 944 13
imp 945 13
imp 54 946
imp 947 13
imp 948 13
all 949
imp 950 13
imp 951 13
all 952
imp 953 13
= 904 181
imp 955 13
imp 954 956
imp 957 13
imp 958 13
all 959
imp 960 13
imp 939 13
imp 962 922
imp 915 963
imp 964 13
imp 961 965
imp 966 13
imp 967 13
imp 940 968
imp 969 13
imp 970 13
imp 938 971
imp 972 13
imp 973 13
all 974
imp 975 13
= 1 2
imp 976 977
imp 936 978
all 979
all 980
= 19 36
imp 982 873
= 904 26
imp 984 13
imp 903 985
imp 986 13
imp 987 13
all 988
imp 989 13
imp 982 13
imp 991 922
imp 915 992
imp 993 13
imp 990 994
imp 995 13
imp 996 13
imp 983 997
imp 998 13
imp 999 13
imp 874 1000
imp 1001 13
imp 1002 13
all 1003
imp 1004 13
= 172 36
imp 1006 937
= 904 0
imp 1008 13
imp 954 1009
imp 1010 13
imp 1011 13
all 1012
imp 1013 13
imp 1006 13
imp 1015 922
imp 915 1016
imp 1017 13
imp 1014 1018
imp 1019 13
imp 1020 13
imp 1007 1021
imp 1022 13
imp 1023 13
imp 938 1024
imp 1025 13
imp 1026 13
all 1027
imp 1028 13
imp 1029 977
imp 1005 1030
all 1031
all 1032
imp 1033 13
imp 981 1034
imp 1035 13
imp 867 1036
imp 830 1037
imp 778 1038
imp 766 1039
imp 750 1040
imp 742 1041
imp 738 1042
imp 734 1043
all 1044
all 1045
all 1046
all 1047
all 1048
imp 730 1049
imp 724 1050
imp 709 1051
imp 630 1052
imp 118 1053
imp 563 1054
imp 548 1055
imp 544 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
= 181 5
= 9 746
imp 1069 13
all 1070
imp 1071 13
* 1 277
s 1073
+ 1074 2
= 1075 66
imp 1076 13
all 1077
imp 1078 13
+ 71 1073
= 26 1080
imp 1081 13
all 1082
imp 1083 13
imp 1084 13
imp 1079 1085
imp 1086 13
imp 35 1087
imp 59 1088
all 1089
all 1090
imp 1091 102
imp 1092 13
imp 1093 13
imp 54 1094
imp 1095 13
imp 1096 13
all 1097
imp 1098 13
imp 1099 13
all 1100
imp 1101 13
imp 1102 150
imp 1103 13
imp 1104 13
all 1105
imp 1106 13
imp 1107 13
all 1108
imp 1109 13
imp 35 1110
imp 1072 1111
all 1112
all 1113
imp 1114 13
imp 1068 1115
imp 1116 13
imp 1117 13
all 1118
imp 1119 13
imp 1120 13
all 1121
imp 1122 13
+ 86 2
* 37 181
s 1125
= 1124 1126
imp 1127 13
all 1128
imp 1129 13
* 2 1126
+ 1131 0
= 55 1132
imp 1133 13
all 1134
imp 1135 13
imp 1136 13
imp 1130 1137
imp 1138 13
= 192 279
imp 1140 13
all 1141
imp 1142 13
* 191 205
s 1144
= 9 1145
imp 1146 13
all 1147
imp 1148 13
* 2 1145
+ 1150 7
= 193 1151
imp 1152 13
all 1153
imp 1154 13
imp 1155 13
imp 1149 1156
imp 1157 13
* 215 205
s 1159
= 18 1160
imp 1161 13
all 1162
imp 1163 13
* 2 1160
+ 1165 1
= 193 1166
imp 1167 13
all 1168
imp 1169 13
imp 1170 13
imp 1164 1171
imp 1172 13
s 308
= 9 1174
imp 1175 13
all 1176
imp 1177 13
= 262 308
imp 1179 13
all 1180
imp 1181 13
imp 1182 271
imp 1183 13
imp 1184 13
imp 261 1185
imp 1186 13
imp 1187 419
imp 1187 13
imp 1189 470
imp 1190 13
imp 1188 1191
imp 1192 13
imp 35 1193
imp 1178 1194
all 1195
all 1196
imp 1197 13
imp 235 1198
imp 1199 13
imp 1200 13
imp 234 1201
imp 1202 13
imp 1203 13
all 1204
imp 1205 13
imp 1206 13
all 1207
imp 1208 13
imp 1209 13
all 1210
imp 1211 13
imp 1212 13
all 1213
imp 1214 13
imp 1173 1215
imp 1158 1216
imp 1143 1217
all 1218
all 1219
all 1220
* 242 181
s 1222
= 174 1223
imp 1224 13
all 1225
imp 1226 13
* 2 1223
+ 1228 172
= 55 1229
imp 1230 13
all 1231
imp 1232 13
imp 1233 13
imp 1227 1234
imp 1235 13
imp 1072 520
all 1237
all 1238
imp 1239 13
imp 6 1240
imp 1241 13
imp 1242 13
all 1243
imp 1244 13
imp 1245 13
all 1246
imp 1247 13
imp 1248 13
imp 1236 1249
imp 1250 13
imp 1251 13
imp 1221 1252
imp 1253 13
imp 1254 13
imp 1139 1255
imp 1256 13
imp 1257 13
imp 1123 1258
imp 1259 13
= 39 26
imp 1261 13
all 1262
imp 1263 13
= 247 172
imp 1265 13
all 1266
imp 1267 13
= 2 26
imp 254 1269
imp 1268 1270
all 1271
imp 1272 13
imp 1264 1273
imp 1274 13
= 114 19
imp 1276 13
all 1277
imp 1278 13
imp 903 700
imp 1280 13
imp 1281 13
all 1282
imp 1283 13
= 18 26
imp 1285 13
all 1286
imp 1287 13
v n17
* 1 1289
s 1290
+ 1291 2
= 1292 66
imp 1293 13
all 1294
imp 1295 13
+ 71 1290
= 26 1297
imp 1298 13
all 1299
imp 1300 13
imp 1301 13
imp 1296 1302
imp 1303 13
imp 35 1304
imp 641 1305
all 1306
all 1307
imp 1308 677
imp 1309 13
imp 1310 13
imp 54 1311
imp 1312 13
imp 1313 13
all 1314
imp 1315 13
imp 1316 13
all 1317
imp 1318 13
* 181 1
+ 7 1320
+ 37 767
= 1321 1322
imp 1323 13
all 1324
imp 1325 13
imp 1326 13
all 1327
imp 1328 13
imp 1329 13
imp 1319 1330
imp 1331 13
imp 1332 13
all 1333
imp 1334 13
imp 1335 13
imp 1288 1336
imp 633 1337
all 1338
= 39 7
imp 1340 13
all 1341
imp 1342 13
= 247 19
imp 1344 13
all 1345
imp 1346 13
= 2 7
imp 254 1348
imp 1347 1349
all 1350
imp 1351 13
imp 1343 1352
imp 1353 13
* 26 2
= 1355 7
imp 1356 13
all 1357
imp 1358 13
imp 1359 13
= 1124 746
imp 1361 13
all 1362
imp 1363 13
= 1124 181
imp 1365 13
all 1366
imp 1367 13
* 181 172
s 1369
+ 1370 2
= 1371 301
imp 1372 13
all 1373
imp 1374 13
= 3 181
imp 1376 13
all 1377
imp 1378 13
= 247 642
imp 1380 13
all 1381
imp 1382 13
imp 1383 762
imp 724 1384
imp 1379 1385
all 1386
* 55 2
= 1388 1369
imp 1389 13
all 1390
imp 1391 13
* 55 181
* 1393 2
= 1394 1369
imp 1395 13
all 1396
imp 1397 13
imp 1392 1398
* 242 300
s 1400
= 780 1401
imp 1402 13
all 1403
imp 1404 13
* 2 1401
+ 1406 320
= 642 1407
imp 1408 13
all 1409
imp 1410 13
imp 1411 13
imp 1405 1412
imp 1413 13
imp 1414 819
imp 1415 13
imp 1416 13
all 1417
imp 1418 13
imp 1419 13
all 1420
imp 1421 13
imp 1422 13
all 1423
imp 1424 13
* 205 55
s 1426
* 1427 1
s 1428
= 838 1429
imp 1430 13
all 1431
imp 1432 13
* 2 1429
+ 1434 836
= 7 1435
imp 1436 13
all 1437
imp 1438 13
imp 1439 13
imp 1433 1440
imp 1441 13
imp 1442 13
imp 1414 1443
imp 1444 13
imp 1445 13
all 1446
imp 1447 13
imp 1448 13
all 1449
imp 1450 13
imp 1451 13
all 1452
imp 1453 13
+ 279 2
= 1455 37
imp 1456 13
all 1457
imp 1458 13
imp 1459 873
imp 59 1305
all 1461
all 1462
imp 1463 892
imp 1464 13
imp 1465 13
imp 54 1466
imp 1467 13
imp 1468 13
all 1469
imp 1470 13
imp 1471 13
all 1472
imp 1473 13
imp 1474 906
imp 1475 13
imp 1476 13
all 1477
imp 1478 13
= 39 279
imp 1480 13
all 1481
imp 1482 13
* 279 2
= 1484 1
imp 1485 13
all 1486
imp 1487 13
imp 1488 13
imp 916 1489
imp 1483 1490
imp 1491 13
imp 1479 1492
imp 1493 13
imp 1494 13
imp 876 1495
imp 1496 13
imp 1497 13
imp 1460 1498
imp 1499 13
imp 1500 13
all 1501
imp 1502 13
imp 1459 937
imp 567 1305
all 1505
all 1506
imp 1507 602
imp 1508 13
imp 1509 13
imp 54 1510
imp 1511 13
imp 1512 13
all 1513
imp 1514 13
imp 1515 13
all 1516
imp 1517 13
imp 1518 956
imp 1519 13
imp 1520 13
all 1521
imp 1522 13
imp 962 1489
imp 1483 1524
imp 1525 13
imp 1523 1526
imp 1527 13
imp 1528 13
imp 940 1529
imp 1530 13
imp 1531 13
imp 1504 1532
imp 1533 13
imp 1534 13
all 1535
imp 1536 13
imp 1537 977
imp 1503 1538
all 1539
all 1540
imp 1474 985
imp 1542 13
imp 1543 13
all 1544
imp 1545 13
imp 991 1489
imp 1483 1547
imp 1548 13
imp 1546 1549
imp 1550 13
imp 1551 13
imp 983 1552
imp 1553 13
imp 1554 13
imp 1460 1555
imp 1556 13
imp 1557 13
all 1558
imp 1559 13
imp 1518 1009
imp 1561 13
imp 1562 13
all 1563
imp 1564 13
imp 1015 1489
imp 1483 1566
imp 1567 13
imp 1565 1568
imp 1569 13
imp 1570 13
imp 1007 1571
imp 1572 13
imp 1573 13
imp 1504 1574
imp 1575 13
imp 1576 13
all 1577
imp 1578 13
imp 1579 977
imp 1560 1580
all 1581
all 1582
imp 1583 13
imp 1541 1584
imp 1585 13
imp 1454 1586
imp 1425 1587
imp 1399 1588
imp 1387 1589
imp 1375 1590
imp 742 1591
imp 1368 1592
imp 1364 1593
all 1594
all 1595
all 1596
all 1597
all 1598
s 86
+ 1600 2
= 1601 746
imp 1602 13
all 1603
imp 1604 13
= 1601 181
imp 1606 13
all 1607
imp 1608 13
s 181
= 3 1610
imp 1611 13
all 1612
imp 1613 13
imp 1614 1385
all 1615
s 242
* 1617 300
s 1618
= 780 1619
imp 1620 13
all 1621
imp 1622 13
* 2 1619
+ 1624 320
= 642 1625
imp 1626 13
all 1627
imp 1628 13
imp 1629 13
imp 1623 1630
imp 1631 13
imp 1632 819
imp 1633 13
imp 1634 13
all 1635
imp 1636 13
imp 1637 13
all 1638
imp 1639 13
imp 1640 13
all 1641
imp 1642 13
imp 1632 1443
imp 1644 13
imp 1645 13
all 1646
imp 1647 13
imp 1648 13
all 1649
imp 1650 13
imp 1651 13
all 1652
imp 1653 13
imp 1654 1586
imp 1643 1655
imp 1399 1656
imp 1616 1657
imp 1375 1658
imp 742 1659
imp 1609 1660
imp 1605 1661
all 1662
all 1663
all 1664
all 1665
all 1666
imp 1599 1667
imp 1360 1668
imp 1354 1669
imp 1339 1670
imp 1284 1671
imp 1279 1672
imp 1275 1673
imp 915 1674
imp 1260 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
all 1683
all 1684
all 1685
all 1686
all 1599
imp 730 1688
imp 724 1689
imp 709 1690
imp 630 1691
imp 118 1692
imp 563 1693
imp 548 1694
imp 544 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
imp 1687 1706
imp 1067 1707"
noncomputable def certificate : Peanis.Proof :=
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
* 19 2
= 725 1
imp 726 13
all 727
imp 728 13
imp 729 13
= 114 11
imp 731 13
all 732
imp 733 13
= 114 0
imp 735 13
all 736
imp 737 13
= 114 172
imp 739 13
all 740
imp 741 13
* 0 172
s 743
+ 744 2
s 281
= 745 746
imp 747 13
all 748
imp 749 13
= 3 36
imp 751 13
all 752
imp 753 13
= 247 300
imp 755 13
all 756
imp 757 13
= 247 0
imp 759 13
all 760
imp 761 13
imp 758 762
imp 724 763
imp 754 764
all 765
* 181 2
= 767 743
imp 768 13
all 769
imp 770 13
* 181 0
* 772 2
= 773 743
imp 774 13
all 775
imp 776 13
imp 771 777
s 320
+ 779 2
* 37 281
s 781
= 780 782
imp 783 13
all 784
imp 785 13
* 2 782
+ 787 320
= 300 788
imp 789 13
all 790
imp 791 13
imp 792 13
imp 786 793
imp 794 13
+ 0 19
* 796 796
+ 797 0
+ 181 798
* 799 799
+ 800 181
s 801
+ 802 2
* 503 1
s 804
= 803 805
imp 806 13
all 807
imp 808 13
* 2 805
+ 810 801
= 7 811
imp 812 13
all 813
imp 814 13
imp 815 13
imp 809 816
imp 817 13
imp 818 13
imp 795 819
imp 820 13
imp 821 13
all 822
imp 823 13
imp 824 13
all 825
imp 826 13
imp 827 13
all 828
imp 829 13
+ 26 19
* 831 831
+ 832 26
+ 172 833
* 834 834
+ 835 172
s 836
+ 837 2
* 198 55
s 839
* 840 1
s 841
= 838 842
imp 843 13
all 844
imp 845 13
* 2 842
+ 847 836
= 7 848
imp 849 13
all 850
imp 851 13
imp 852 13
imp 846 853
imp 854 13
imp 855 13
imp 795 856
imp 857 13
imp 858 13
all 859
imp 860 13
imp 861 13
all 862
imp 863 13
imp 864 13
all 865
imp 866 13
+ 193 2
= 868 37
imp 869 13
all 870
imp 871 13
= 7 36
imp 872 873
= 26 36
imp 875 873
imp 59 658
all 877
all 878
= 192 88
imp 880 13
all 881
imp 882 13
+ 93 19
= 7 884
imp 885 13
all 886
imp 887 13
imp 888 13
imp 883 889
imp 890 13
imp 891 13
imp 879 892
imp 893 13
imp 894 13
imp 54 895
imp 896 13
imp 897 13
all 898
imp 899 13
imp 900 13
all 901
imp 902 13
* 2 1
= 904 172
imp 905 13
imp 903 906
imp 907 13
imp 908 13
all 909
imp 910 13
= 39 193
imp 912 13
all 913
imp 914 13
imp 875 13
* 193 2
= 917 1
imp 918 13
all 919
imp 920 13
imp 921 13
imp 916 922
imp 915 923
imp 924 13
imp 911 925
imp 926 13
imp 927 13
imp 876 928
imp 929 13
imp 930 13
imp 874 931
imp 932 13
imp 933 13
all 934
imp 935 13
= 1 36
imp 872 937
= 0 36
imp 939 937
imp 567 658
all 941
all 942
imp 943 602
imp 944 13
imp 945 13
imp 54 946
imp 947 13
imp 948 13
all 949
imp 950 13
imp 951 13
all 952
imp 953 13
= 904 181
imp 955 13
imp 954 956
imp 957 13
imp 958 13
all 959
imp 960 13
imp 939 13
imp 962 922
imp 915 963
imp 964 13
imp 961 965
imp 966 13
imp 967 13
imp 940 968
imp 969 13
imp 970 13
imp 938 971
imp 972 13
imp 973 13
all 974
imp 975 13
= 1 2
imp 976 977
imp 936 978
all 979
all 980
= 19 36
imp 982 873
= 904 26
imp 984 13
imp 903 985
imp 986 13
imp 987 13
all 988
imp 989 13
imp 982 13
imp 991 922
imp 915 992
imp 993 13
imp 990 994
imp 995 13
imp 996 13
imp 983 997
imp 998 13
imp 999 13
imp 874 1000
imp 1001 13
imp 1002 13
all 1003
imp 1004 13
= 172 36
imp 1006 937
= 904 0
imp 1008 13
imp 954 1009
imp 1010 13
imp 1011 13
all 1012
imp 1013 13
imp 1006 13
imp 1015 922
imp 915 1016
imp 1017 13
imp 1014 1018
imp 1019 13
imp 1020 13
imp 1007 1021
imp 1022 13
imp 1023 13
imp 938 1024
imp 1025 13
imp 1026 13
all 1027
imp 1028 13
imp 1029 977
imp 1005 1030
all 1031
all 1032
imp 1033 13
imp 981 1034
imp 1035 13
imp 867 1036
imp 830 1037
imp 778 1038
imp 766 1039
imp 750 1040
imp 742 1041
imp 738 1042
imp 734 1043
all 1044
all 1045
all 1046
all 1047
all 1048
imp 730 1049
imp 724 1050
imp 709 1051
imp 630 1052
imp 118 1053
imp 563 1054
imp 548 1055
imp 544 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
imp 1067 1057
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
= 181 5
= 9 746
imp 1080 13
all 1081
imp 1082 13
* 1 277
s 1084
+ 1085 2
= 1086 66
imp 1087 13
all 1088
imp 1089 13
+ 71 1084
= 26 1091
imp 1092 13
all 1093
imp 1094 13
imp 1095 13
imp 1090 1096
imp 1097 13
imp 35 1098
imp 59 1099
all 1100
all 1101
imp 1102 102
imp 1103 13
imp 1104 13
imp 54 1105
imp 1106 13
imp 1107 13
all 1108
imp 1109 13
imp 1110 13
all 1111
imp 1112 13
imp 1113 150
imp 1114 13
imp 1115 13
all 1116
imp 1117 13
imp 1118 13
all 1119
imp 1120 13
imp 35 1121
imp 1083 1122
all 1123
all 1124
imp 1125 13
imp 1079 1126
imp 1127 13
imp 1128 13
all 1129
imp 1130 13
imp 1131 13
all 1132
imp 1133 13
+ 86 2
* 37 181
s 1136
= 1135 1137
imp 1138 13
all 1139
imp 1140 13
* 2 1137
+ 1142 0
= 55 1143
imp 1144 13
all 1145
imp 1146 13
imp 1147 13
imp 1141 1148
imp 1149 13
= 192 279
imp 1151 13
all 1152
imp 1153 13
* 191 205
s 1155
= 9 1156
imp 1157 13
all 1158
imp 1159 13
* 2 1156
+ 1161 7
= 193 1162
imp 1163 13
all 1164
imp 1165 13
imp 1166 13
imp 1160 1167
imp 1168 13
* 215 205
s 1170
= 18 1171
imp 1172 13
all 1173
imp 1174 13
* 2 1171
+ 1176 1
= 193 1177
imp 1178 13
all 1179
imp 1180 13
imp 1181 13
imp 1175 1182
imp 1183 13
s 308
= 9 1185
imp 1186 13
all 1187
imp 1188 13
= 262 308
imp 1190 13
all 1191
imp 1192 13
imp 1193 271
imp 1194 13
imp 1195 13
imp 261 1196
imp 1197 13
imp 1198 419
imp 1198 13
imp 1200 470
imp 1201 13
imp 1199 1202
imp 1203 13
imp 35 1204
imp 1189 1205
all 1206
all 1207
imp 1208 13
imp 235 1209
imp 1210 13
imp 1211 13
imp 234 1212
imp 1213 13
imp 1214 13
all 1215
imp 1216 13
imp 1217 13
all 1218
imp 1219 13
imp 1220 13
all 1221
imp 1222 13
imp 1223 13
all 1224
imp 1225 13
imp 1184 1226
imp 1169 1227
imp 1154 1228
all 1229
all 1230
all 1231
* 242 181
s 1233
= 174 1234
imp 1235 13
all 1236
imp 1237 13
* 2 1234
+ 1239 172
= 55 1240
imp 1241 13
all 1242
imp 1243 13
imp 1244 13
imp 1238 1245
imp 1246 13
imp 1083 520
all 1248
all 1249
imp 1250 13
imp 6 1251
imp 1252 13
imp 1253 13
all 1254
imp 1255 13
imp 1256 13
all 1257
imp 1258 13
imp 1259 13
imp 1247 1260
imp 1261 13
imp 1262 13
imp 1232 1263
imp 1264 13
imp 1265 13
imp 1150 1266
imp 1267 13
imp 1268 13
imp 1134 1269
imp 1270 13
= 39 26
imp 1272 13
all 1273
imp 1274 13
= 247 172
imp 1276 13
all 1277
imp 1278 13
= 2 26
imp 254 1280
imp 1279 1281
all 1282
imp 1283 13
imp 1275 1284
imp 1285 13
= 114 19
imp 1287 13
all 1288
imp 1289 13
imp 903 700
imp 1291 13
imp 1292 13
all 1293
imp 1294 13
= 18 26
imp 1296 13
all 1297
imp 1298 13
v n17
* 1 1300
s 1301
+ 1302 2
= 1303 66
imp 1304 13
all 1305
imp 1306 13
+ 71 1301
= 26 1308
imp 1309 13
all 1310
imp 1311 13
imp 1312 13
imp 1307 1313
imp 1314 13
imp 35 1315
imp 641 1316
all 1317
all 1318
imp 1319 677
imp 1320 13
imp 1321 13
imp 54 1322
imp 1323 13
imp 1324 13
all 1325
imp 1326 13
imp 1327 13
all 1328
imp 1329 13
* 181 1
+ 7 1331
+ 37 767
= 1332 1333
imp 1334 13
all 1335
imp 1336 13
imp 1337 13
all 1338
imp 1339 13
imp 1340 13
imp 1330 1341
imp 1342 13
imp 1343 13
all 1344
imp 1345 13
imp 1346 13
imp 1299 1347
imp 633 1348
all 1349
= 39 7
imp 1351 13
all 1352
imp 1353 13
= 247 19
imp 1355 13
all 1356
imp 1357 13
= 2 7
imp 254 1359
imp 1358 1360
all 1361
imp 1362 13
imp 1354 1363
imp 1364 13
* 26 2
= 1366 7
imp 1367 13
all 1368
imp 1369 13
imp 1370 13
= 1135 746
imp 1372 13
all 1373
imp 1374 13
= 1135 181
imp 1376 13
all 1377
imp 1378 13
* 181 172
s 1380
+ 1381 2
= 1382 301
imp 1383 13
all 1384
imp 1385 13
= 3 181
imp 1387 13
all 1388
imp 1389 13
= 247 642
imp 1391 13
all 1392
imp 1393 13
imp 1394 762
imp 724 1395
imp 1390 1396
all 1397
* 55 2
= 1399 1380
imp 1400 13
all 1401
imp 1402 13
* 55 181
* 1404 2
= 1405 1380
imp 1406 13
all 1407
imp 1408 13
imp 1403 1409
* 242 300
s 1411
= 780 1412
imp 1413 13
all 1414
imp 1415 13
* 2 1412
+ 1417 320
= 642 1418
imp 1419 13
all 1420
imp 1421 13
imp 1422 13
imp 1416 1423
imp 1424 13
imp 1425 819
imp 1426 13
imp 1427 13
all 1428
imp 1429 13
imp 1430 13
all 1431
imp 1432 13
imp 1433 13
all 1434
imp 1435 13
* 205 55
s 1437
* 1438 1
s 1439
= 838 1440
imp 1441 13
all 1442
imp 1443 13
* 2 1440
+ 1445 836
= 7 1446
imp 1447 13
all 1448
imp 1449 13
imp 1450 13
imp 1444 1451
imp 1452 13
imp 1453 13
imp 1425 1454
imp 1455 13
imp 1456 13
all 1457
imp 1458 13
imp 1459 13
all 1460
imp 1461 13
imp 1462 13
all 1463
imp 1464 13
+ 279 2
= 1466 37
imp 1467 13
all 1468
imp 1469 13
imp 1470 873
imp 59 1316
all 1472
all 1473
imp 1474 892
imp 1475 13
imp 1476 13
imp 54 1477
imp 1478 13
imp 1479 13
all 1480
imp 1481 13
imp 1482 13
all 1483
imp 1484 13
imp 1485 906
imp 1486 13
imp 1487 13
all 1488
imp 1489 13
= 39 279
imp 1491 13
all 1492
imp 1493 13
* 279 2
= 1495 1
imp 1496 13
all 1497
imp 1498 13
imp 1499 13
imp 916 1500
imp 1494 1501
imp 1502 13
imp 1490 1503
imp 1504 13
imp 1505 13
imp 876 1506
imp 1507 13
imp 1508 13
imp 1471 1509
imp 1510 13
imp 1511 13
all 1512
imp 1513 13
imp 1470 937
imp 567 1316
all 1516
all 1517
imp 1518 602
imp 1519 13
imp 1520 13
imp 54 1521
imp 1522 13
imp 1523 13
all 1524
imp 1525 13
imp 1526 13
all 1527
imp 1528 13
imp 1529 956
imp 1530 13
imp 1531 13
all 1532
imp 1533 13
imp 962 1500
imp 1494 1535
imp 1536 13
imp 1534 1537
imp 1538 13
imp 1539 13
imp 940 1540
imp 1541 13
imp 1542 13
imp 1515 1543
imp 1544 13
imp 1545 13
all 1546
imp 1547 13
imp 1548 977
imp 1514 1549
all 1550
all 1551
imp 1485 985
imp 1553 13
imp 1554 13
all 1555
imp 1556 13
imp 991 1500
imp 1494 1558
imp 1559 13
imp 1557 1560
imp 1561 13
imp 1562 13
imp 983 1563
imp 1564 13
imp 1565 13
imp 1471 1566
imp 1567 13
imp 1568 13
all 1569
imp 1570 13
imp 1529 1009
imp 1572 13
imp 1573 13
all 1574
imp 1575 13
imp 1015 1500
imp 1494 1577
imp 1578 13
imp 1576 1579
imp 1580 13
imp 1581 13
imp 1007 1582
imp 1583 13
imp 1584 13
imp 1515 1585
imp 1586 13
imp 1587 13
all 1588
imp 1589 13
imp 1590 977
imp 1571 1591
all 1592
all 1593
imp 1594 13
imp 1552 1595
imp 1596 13
imp 1465 1597
imp 1436 1598
imp 1410 1599
imp 1398 1600
imp 1386 1601
imp 742 1602
imp 1379 1603
imp 1375 1604
all 1605
all 1606
all 1607
all 1608
all 1609
s 86
+ 1611 2
= 1612 746
imp 1613 13
all 1614
imp 1615 13
= 1612 181
imp 1617 13
all 1618
imp 1619 13
s 181
= 3 1621
imp 1622 13
all 1623
imp 1624 13
imp 1625 1396
all 1626
s 242
* 1628 300
s 1629
= 780 1630
imp 1631 13
all 1632
imp 1633 13
* 2 1630
+ 1635 320
= 642 1636
imp 1637 13
all 1638
imp 1639 13
imp 1640 13
imp 1634 1641
imp 1642 13
imp 1643 819
imp 1644 13
imp 1645 13
all 1646
imp 1647 13
imp 1648 13
all 1649
imp 1650 13
imp 1651 13
all 1652
imp 1653 13
imp 1643 1454
imp 1655 13
imp 1656 13
all 1657
imp 1658 13
imp 1659 13
all 1660
imp 1661 13
imp 1662 13
all 1663
imp 1664 13
imp 1665 1597
imp 1654 1666
imp 1410 1667
imp 1627 1668
imp 1386 1669
imp 742 1670
imp 1620 1671
imp 1616 1672
all 1673
all 1674
all 1675
all 1676
all 1677
imp 1610 1678
imp 1371 1679
imp 1365 1680
imp 1350 1681
imp 1295 1682
imp 1290 1683
imp 1286 1684
imp 915 1685
imp 1271 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
all 1695
all 1696
all 1697
imp 1698 1687
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
all 1709
all 1610
imp 730 1711
imp 724 1712
imp 709 1713
imp 630 1714
imp 118 1715
imp 563 1716
imp 548 1717
imp 544 1718
imp 1698 1719
imp 1067 1720
all 1721
all 1722
all 1723
all 1724
all 1725
all 1726
all 1727
all 1728
all 1729
all 1730
= 1366 1
imp 1732 13
all 1733
imp 1734 13
imp 1735 13
= 1135 301
imp 1737 13
all 1738
imp 1739 13
s 642
= 1382 1741
imp 1742 13
all 1743
imp 1744 13
= 247 1300
imp 1746 13
all 1747
imp 1748 13
imp 1749 762
imp 724 1750
imp 1390 1751
all 1752
* 198 2
= 1754 1380
imp 1755 13
all 1756
imp 1757 13
* 198 181
* 1759 2
= 1760 1380
imp 1761 13
all 1762
imp 1763 13
imp 1758 1764
* 242 642
s 1766
= 780 1767
imp 1768 13
all 1769
imp 1770 13
* 2 1767
+ 1772 320
= 1300 1773
imp 1774 13
all 1775
imp 1776 13
imp 1777 13
imp 1771 1778
imp 1779 13
imp 1780 819
imp 1781 13
imp 1782 13
all 1783
imp 1784 13
imp 1785 13
all 1786
imp 1787 13
imp 1788 13
all 1789
imp 1790 13
imp 1780 1454
imp 1792 13
imp 1793 13
all 1794
imp 1795 13
imp 1796 13
all 1797
imp 1798 13
imp 1799 13
all 1800
imp 1801 13
+ 10 2
= 1803 37
imp 1804 13
all 1805
imp 1806 13
imp 1807 873
* 1 236
s 1809
+ 1810 2
= 1811 66
imp 1812 13
all 1813
imp 1814 13
+ 71 1809
= 26 1816
imp 1817 13
all 1818
imp 1819 13
imp 1820 13
imp 1815 1821
imp 1822 13
imp 35 1823
imp 59 1824
all 1825
all 1826
imp 1827 892
imp 1828 13
imp 1829 13
imp 54 1830
imp 1831 13
imp 1832 13
all 1833
imp 1834 13
imp 1835 13
all 1836
imp 1837 13
imp 1838 906
imp 1839 13
imp 1840 13
all 1841
imp 1842 13
= 39 10
imp 1844 13
all 1845
imp 1846 13
* 10 2
= 1848 1
imp 1849 13
all 1850
imp 1851 13
imp 1852 13
imp 916 1853
imp 1847 1854
imp 1855 13
imp 1843 1856
imp 1857 13
imp 1858 13
imp 876 1859
imp 1860 13
imp 1861 13
imp 1808 1862
imp 1863 13
imp 1864 13
all 1865
imp 1866 13
imp 1807 937
imp 567 1824
all 1869
all 1870
imp 1871 602
imp 1872 13
imp 1873 13
imp 54 1874
imp 1875 13
imp 1876 13
all 1877
imp 1878 13
imp 1879 13
all 1880
imp 1881 13
imp 1882 956
imp 1883 13
imp 1884 13
all 1885
imp 1886 13
imp 962 1853
imp 1847 1888
imp 1889 13
imp 1887 1890
imp 1891 13
imp 1892 13
imp 940 1893
imp 1894 13
imp 1895 13
imp 1868 1896
imp 1897 13
imp 1898 13
all 1899
imp 1900 13
imp 1901 977
imp 1867 1902
all 1903
all 1904
imp 1838 985
imp 1906 13
imp 1907 13
all 1908
imp 1909 13
imp 991 1853
imp 1847 1911
imp 1912 13
imp 1910 1913
imp 1914 13
imp 1915 13
imp 983 1916
imp 1917 13
imp 1918 13
imp 1808 1919
imp 1920 13
imp 1921 13
all 1922
imp 1923 13
imp 1882 1009
imp 1925 13
imp 1926 13
all 1927
imp 1928 13
imp 1015 1853
imp 1847 1930
imp 1931 13
imp 1929 1932
imp 1933 13
imp 1934 13
imp 1007 1935
imp 1936 13
imp 1937 13
imp 1868 1938
imp 1939 13
imp 1940 13
all 1941
imp 1942 13
imp 1943 977
imp 1924 1944
all 1945
all 1946
imp 1947 13
imp 1905 1948
imp 1949 13
imp 1802 1950
imp 1791 1951
imp 1765 1952
imp 1753 1953
imp 1745 1954
imp 742 1955
imp 1379 1956
imp 1740 1957
all 1958
all 1959
all 1960
all 1961
all 1962
all 1963
imp 1736 1964
imp 724 1965
imp 1350 1966
imp 1295 1967
imp 1290 1968
imp 1286 1969
imp 915 1970
imp 1271 1971
imp 1698 1972
imp 1067 1973
= 55 5
= 9 301
imp 1976 13
all 1977
imp 1978 13
v n22
* 1 1980
s 1981
+ 1982 2
= 1983 66
imp 1984 13
all 1985
imp 1986 13
+ 71 1981
= 26 1988
imp 1989 13
all 1990
imp 1991 13
imp 1992 13
imp 1987 1993
imp 1994 13
imp 35 1995
imp 59 1996
all 1997
all 1998
imp 1999 102
imp 2000 13
imp 2001 13
imp 54 2002
imp 2003 13
imp 2004 13
all 2005
imp 2006 13
imp 2007 13
all 2008
imp 2009 13
imp 2010 150
imp 2011 13
imp 2012 13
all 2013
imp 2014 13
imp 2015 13
all 2016
imp 2017 13
imp 35 2018
imp 1979 2019
all 2020
all 2021
imp 2022 13
imp 1975 2023
imp 2024 13
imp 2025 13
all 2026
imp 2027 13
imp 2028 13
all 2029
imp 2030 13
+ 1621 2
* 37 55
s 2033
= 2032 2034
imp 2035 13
all 2036
imp 2037 13
* 2 2034
+ 2039 181
= 198 2040
imp 2041 13
all 2042
imp 2043 13
imp 2044 13
imp 2038 2045
imp 2046 13
= 192 10
imp 2048 13
all 2049
imp 2050 13
* 191 193
s 2052
= 9 2053
imp 2054 13
all 2055
imp 2056 13
* 2 2053
+ 2058 7
= 279 2059
imp 2060 13
all 2061
imp 2062 13
imp 2063 13
imp 2057 2064
imp 2065 13
* 215 193
s 2067
= 18 2068
imp 2069 13
all 2070
imp 2071 13
* 2 2068
+ 2073 1
= 279 2074
imp 2075 13
all 2076
imp 2077 13
imp 2078 13
imp 2072 2079
imp 2080 13
s 60
= 9 2082
imp 2083 13
all 2084
imp 2085 13
= 262 60
imp 2087 13
all 2088
imp 2089 13
imp 2090 271
imp 2091 13
imp 2092 13
imp 261 2093
imp 2094 13
imp 2095 419
imp 2095 13
imp 2097 470
imp 2098 13
imp 2096 2099
imp 2100 13
imp 35 2101
imp 2086 2102
all 2103
all 2104
imp 2105 13
imp 235 2106
imp 2107 13
imp 2108 13
imp 234 2109
imp 2110 13
imp 2111 13
all 2112
imp 2113 13
imp 2114 13
all 2115
imp 2116 13
imp 2117 13
all 2118
imp 2119 13
imp 2120 13
all 2121
imp 2122 13
imp 2081 2123
imp 2066 2124
imp 2051 2125
all 2126
all 2127
all 2128
* 248 55
s 2130
= 1135 2131
imp 2132 13
all 2133
imp 2134 13
* 2 2131
+ 2136 0
= 198 2137
imp 2138 13
all 2139
imp 2140 13
imp 2141 13
imp 2135 2142
imp 2143 13
imp 1979 520
all 2145
all 2146
imp 2147 13
imp 1079 2148
imp 2149 13
imp 2150 13
all 2151
imp 2152 13
imp 2153 13
all 2154
imp 2155 13
imp 2156 13
imp 2144 2157
imp 2158 13
imp 2159 13
imp 2129 2160
imp 2161 13
imp 2162 13
imp 2047 2163
imp 2164 13
imp 2165 13
imp 2031 2166
imp 2167 13
= 39 172
imp 2169 13
all 2170
imp 2171 13
= 2 172
imp 254 2173
imp 762 2174
all 2175
imp 2176 13
imp 2172 2177
imp 2178 13
imp 1529 1341
imp 2180 13
imp 2181 13
all 2182
imp 2183 13
imp 641 1824
all 2185
all 2186
imp 2187 677
imp 2188 13
imp 2189 13
imp 54 2190
imp 2191 13
imp 2192 13
all 2193
imp 2194 13
imp 2195 13
all 2196
imp 2197 13
* 55 1
+ 7 2199
+ 37 1399
= 2200 2201
imp 2202 13
all 2203
imp 2204 13
imp 2205 13
all 2206
imp 2207 13
imp 2208 13
imp 2198 2209
imp 2210 13
imp 2211 13
all 2212
imp 2213 13
imp 2214 13
imp 637 2215
imp 633 2216
all 2217
= 616 1
imp 2219 13
all 2220
imp 2221 13
imp 2222 13
= 1135 1741
imp 2224 13
all 2225
imp 2226 13
s 1300
= 1382 2228
imp 2229 13
all 2230
imp 2231 13
= 247 236
imp 2233 13
all 2234
imp 2235 13
imp 2236 762
imp 724 2237
imp 1390 2238
all 2239
* 242 1300
s 2241
= 780 2242
imp 2243 13
all 2244
imp 2245 13
* 2 2242
+ 2247 320
= 236 2248
imp 2249 13
all 2250
imp 2251 13
imp 2252 13
imp 2246 2253
imp 2254 13
imp 2255 819
imp 2256 13
imp 2257 13
all 2258
imp 2259 13
imp 2260 13
all 2261
imp 2262 13
imp 2263 13
all 2264
imp 2265 13
imp 2255 1454
imp 2267 13
imp 2268 13
all 2269
imp 2270 13
imp 2271 13
all 2272
imp 2273 13
imp 2274 13
all 2275
imp 2276 13
+ 281 2
= 2278 37
imp 2279 13
all 2280
imp 2281 13
imp 2282 873
* 1 308
s 2284
+ 2285 2
= 2286 66
imp 2287 13
all 2288
imp 2289 13
+ 71 2284
= 26 2291
imp 2292 13
all 2293
imp 2294 13
imp 2295 13
imp 2290 2296
imp 2297 13
imp 35 2298
imp 59 2299
all 2300
all 2301
imp 2302 892
imp 2303 13
imp 2304 13
imp 54 2305
imp 2306 13
imp 2307 13
all 2308
imp 2309 13
imp 2310 13
all 2311
imp 2312 13
imp 2313 906
imp 2314 13
imp 2315 13
all 2316
imp 2317 13
= 39 281
imp 2319 13
all 2320
imp 2321 13
* 281 2
= 2323 1
imp 2324 13
all 2325
imp 2326 13
imp 2327 13
imp 916 2328
imp 2322 2329
imp 2330 13
imp 2318 2331
imp 2332 13
imp 2333 13
imp 876 2334
imp 2335 13
imp 2336 13
imp 2283 2337
imp 2338 13
imp 2339 13
all 2340
imp 2341 13
imp 2282 937
imp 567 2299
all 2344
all 2345
imp 2346 602
imp 2347 13
imp 2348 13
imp 54 2349
imp 2350 13
imp 2351 13
all 2352
imp 2353 13
imp 2354 13
all 2355
imp 2356 13
imp 2357 956
imp 2358 13
imp 2359 13
all 2360
imp 2361 13
imp 962 2328
imp 2322 2363
imp 2364 13
imp 2362 2365
imp 2366 13
imp 2367 13
imp 940 2368
imp 2369 13
imp 2370 13
imp 2343 2371
imp 2372 13
imp 2373 13
all 2374
imp 2375 13
imp 2376 977
imp 2342 2377
all 2378
all 2379
imp 2313 985
imp 2381 13
imp 2382 13
all 2383
imp 2384 13
imp 991 2328
imp 2322 2386
imp 2387 13
imp 2385 2388
imp 2389 13
imp 2390 13
imp 983 2391
imp 2392 13
imp 2393 13
imp 2283 2394
imp 2395 13
imp 2396 13
all 2397
imp 2398 13
imp 2357 1009
imp 2400 13
imp 2401 13
all 2402
imp 2403 13
imp 1015 2328
imp 2322 2405
imp 2406 13
imp 2404 2407
imp 2408 13
imp 2409 13
imp 1007 2410
imp 2411 13
imp 2412 13
imp 2343 2413
imp 2414 13
imp 2415 13
all 2416
imp 2417 13
imp 2418 977
imp 2399 2419
all 2420
all 2421
imp 2422 13
imp 2380 2423
imp 2424 13
imp 2277 2425
imp 2266 2426
imp 1410 2427
imp 2240 2428
imp 2232 2429
imp 742 2430
imp 1379 2431
imp 2227 2432
all 2433
all 2434
all 2435
all 2436
all 2437
all 2438
imp 2223 2439
imp 724 2440
imp 2218 2441
imp 2184 2442
imp 118 2443
imp 2179 2444
imp 1494 2445
imp 2168 2446
imp 1698 2447
imp 1067 2448
all 2449
= 198 5
= 9 1741
imp 2452 13
all 2453
imp 2454 13
v n23
* 1 2456
s 2457
+ 2458 2
= 2459 66
imp 2460 13
all 2461
imp 2462 13
+ 71 2457
= 26 2464
imp 2465 13
all 2466
imp 2467 13
imp 2468 13
imp 2463 2469
imp 2470 13
imp 35 2471
imp 59 2472
all 2473
all 2474
imp 2475 102
imp 2476 13
imp 2477 13
imp 54 2478
imp 2479 13
imp 2480 13
all 2481
imp 2482 13
imp 2483 13
all 2484
imp 2485 13
imp 2486 150
imp 2487 13
imp 2488 13
all 2489
imp 2490 13
imp 2491 13
all 2492
imp 2493 13
imp 35 2494
imp 2455 2495
all 2496
all 2497
imp 2498 13
imp 2451 2499
imp 2500 13
imp 2501 13
all 2502
imp 2503 13
imp 2504 13
all 2505
imp 2506 13
+ 503 2
* 37 198
s 2509
= 2508 2510
imp 2511 13
all 2512
imp 2513 13
* 2 2510
+ 2515 55
= 205 2516
imp 2517 13
all 2518
imp 2519 13
imp 2520 13
imp 2514 2521
imp 2522 13
= 192 281
imp 2524 13
all 2525
imp 2526 13
* 191 279
s 2528
= 9 2529
imp 2530 13
all 2531
imp 2532 13
* 2 2529
+ 2534 7
= 10 2535
imp 2536 13
all 2537
imp 2538 13
imp 2539 13
imp 2533 2540
imp 2541 13
* 215 279
s 2543
= 18 2544
imp 2545 13
all 2546
imp 2547 13
* 2 2544
+ 2549 1
= 10 2550
imp 2551 13
all 2552
imp 2553 13
imp 2554 13
imp 2548 2555
imp 2556 13
= 9 278
imp 2558 13
all 2559
imp 2560 13
= 262 277
imp 2562 13
all 2563
imp 2564 13
imp 2565 271
imp 2566 13
imp 2567 13
imp 261 2568
imp 2569 13
imp 2570 419
imp 2570 13
imp 2572 470
imp 2573 13
imp 2571 2574
imp 2575 13
imp 35 2576
imp 2561 2577
all 2578
all 2579
imp 2580 13
imp 235 2581
imp 2582 13
imp 2583 13
imp 234 2584
imp 2585 13
imp 2586 13
all 2587
imp 2588 13
imp 2589 13
all 2590
imp 2591 13
imp 2592 13
all 2593
imp 2594 13
imp 2595 13
all 2596
imp 2597 13
imp 2557 2598
imp 2542 2599
imp 2527 2600
all 2601
all 2602
all 2603
s 193
* 2605 198
s 2606
= 2032 2607
imp 2608 13
all 2609
imp 2610 13
* 2 2607
+ 2612 181
= 205 2613
imp 2614 13
all 2615
imp 2616 13
imp 2617 13
imp 2611 2618
imp 2619 13
imp 2455 520
all 2621
all 2622
imp 2623 13
imp 1975 2624
imp 2625 13
imp 2626 13
all 2627
imp 2628 13
imp 2629 13
all 2630
imp 2631 13
imp 2632 13
imp 2620 2633
imp 2634 13
imp 2635 13
imp 2604 2636
imp 2637 13
imp 2638 13
imp 2523 2639
imp 2640 13
imp 2641 13
imp 2507 2642
imp 2643 13
imp 1882 625
imp 2645 13
imp 2646 13
all 2647
imp 2648 13
imp 641 2299
all 2650
all 2651
imp 2652 677
imp 2653 13
imp 2654 13
imp 54 2655
imp 2656 13
imp 2657 13
all 2658
imp 2659 13
imp 2660 13
all 2661
imp 2662 13
imp 2663 700
imp 2664 13
imp 2665 13
all 2666
imp 2667 13
imp 2668 13
imp 637 2669
imp 633 2670
all 2671
= 1135 2228
imp 2673 13
all 2674
imp 2675 13
= 1382 237
imp 2677 13
all 2678
imp 2679 13
= 247 308
imp 2681 13
all 2682
imp 2683 13
imp 2684 762
imp 724 2685
imp 1390 2686
all 2687
* 242 236
s 2689
= 780 2690
imp 2691 13
all 2692
imp 2693 13
* 2 2690
+ 2695 320
= 308 2696
imp 2697 13
all 2698
imp 2699 13
imp 2700 13
imp 2694 2701
imp 2702 13
imp 2703 819
imp 2704 13
imp 2705 13
all 2706
imp 2707 13
imp 2708 13
all 2709
imp 2710 13
imp 2711 13
all 2712
imp 2713 13
imp 2703 1454
imp 2715 13
imp 2716 13
all 2717
imp 2718 13
imp 2719 13
all 2720
imp 2721 13
imp 2722 13
all 2723
imp 2724 13
imp 2725 1597
imp 2714 2726
imp 1410 2727
imp 2688 2728
imp 2680 2729
imp 742 2730
imp 1379 2731
imp 2676 2732
all 2733
all 2734
all 2735
all 2736
all 2737
all 2738
imp 730 2739
imp 724 2740
imp 2672 2741
imp 2649 2742
imp 118 2743
imp 563 2744
imp 1847 2745
imp 2644 2746
imp 1698 2747
imp 1067 2748
all 2749
all 2750
= 205 5
= 9 2228
imp 2753 13
all 2754
imp 2755 13
v n24
* 1 2757
s 2758
+ 2759 2
= 2760 66
imp 2761 13
all 2762
imp 2763 13
+ 71 2758
= 26 2765
imp 2766 13
all 2767
imp 2768 13
imp 2769 13
imp 2764 2770
imp 2771 13
imp 35 2772
imp 59 2773
all 2774
all 2775
imp 2776 102
imp 2777 13
imp 2778 13
imp 54 2779
imp 2780 13
imp 2781 13
all 2782
imp 2783 13
imp 2784 13
all 2785
imp 2786 13
imp 2787 150
imp 2788 13
imp 2789 13
all 2790
imp 2791 13
imp 2792 13
all 2793
imp 2794 13
imp 35 2795
imp 2756 2796
all 2797
all 2798
imp 2799 13
imp 2752 2800
imp 2801 13
imp 2802 13
all 2803
imp 2804 13
imp 2805 13
all 2806
imp 2807 13
+ 242 2
* 37 205
s 2810
= 2809 2811
imp 2812 13
all 2813
imp 2814 13
* 2 2811
+ 2816 198
= 193 2817
imp 2818 13
all 2819
imp 2820 13
imp 2821 13
imp 2815 2822
imp 2823 13
= 192 300
imp 2825 13
all 2826
imp 2827 13
* 191 10
s 2829
= 9 2830
imp 2831 13
all 2832
imp 2833 13
* 2 2830
+ 2835 7
= 281 2836
imp 2837 13
all 2838
imp 2839 13
imp 2840 13
imp 2834 2841
imp 2842 13
* 215 10
s 2844
= 18 2845
imp 2846 13
all 2847
imp 2848 13
* 2 2845
+ 2850 1
= 281 2851
imp 2852 13
all 2853
imp 2854 13
imp 2855 13
imp 2849 2856
imp 2857 13
s 1980
= 9 2859
imp 2860 13
all 2861
imp 2862 13
= 262 1980
imp 2864 13
all 2865
imp 2866 13
imp 2867 271
imp 2868 13
imp 2869 13
imp 261 2870
imp 2871 13
imp 2872 419
imp 2872 13
imp 2874 470
imp 2875 13
imp 2873 2876
imp 2877 13
imp 35 2878
imp 2863 2879
all 2880
all 2881
imp 2882 13
imp 235 2883
imp 2884 13
imp 2885 13
imp 234 2886
imp 2887 13
imp 2888 13
all 2889
imp 2890 13
imp 2891 13
all 2892
imp 2893 13
imp 2894 13
all 2895
imp 2896 13
imp 2897 13
all 2898
imp 2899 13
imp 2858 2900
imp 2843 2901
imp 2828 2902
all 2903
all 2904
all 2905
s 279
* 2907 205
s 2908
= 85 2909
imp 2910 13
all 2911
imp 2912 13
* 2 2909
+ 2914 26
= 193 2915
imp 2916 13
all 2917
imp 2918 13
imp 2919 13
imp 2913 2920
imp 2921 13
imp 2756 520
all 2923
all 2924
imp 2925 13
imp 519 2926
imp 2927 13
imp 2928 13
all 2929
imp 2930 13
imp 2931 13
all 2932
imp 2933 13
imp 2934 13
imp 2922 2935
imp 2936 13
imp 2937 13
imp 2906 2938
imp 2939 13
imp 2940 13
imp 2824 2941
imp 2942 13
imp 2943 13
imp 2808 2944
imp 2945 13
imp 2357 625
imp 2947 13
imp 2948 13
all 2949
imp 2950 13
imp 641 80
all 2952
all 2953
imp 2954 677
imp 2955 13
imp 2956 13
imp 54 2957
imp 2958 13
imp 2959 13
all 2960
imp 2961 13
imp 2962 13
all 2963
imp 2964 13
imp 2965 700
imp 2966 13
imp 2967 13
all 2968
imp 2969 13
imp 2970 13
imp 637 2971
imp 633 2972
all 2973
= 1135 237
imp 2975 13
all 2976
imp 2977 13
= 1382 1185
imp 2979 13
all 2980
imp 2981 13
= 247 60
imp 2983 13
all 2984
imp 2985 13
imp 2986 762
imp 724 2987
imp 1390 2988
all 2989
* 242 308
s 2991
= 780 2992
imp 2993 13
all 2994
imp 2995 13
* 2 2992
+ 2997 320
= 60 2998
imp 2999 13
all 3000
imp 3001 13
imp 3002 13
imp 2996 3003
imp 3004 13
imp 3005 819
imp 3006 13
imp 3007 13
all 3008
imp 3009 13
imp 3010 13
all 3011
imp 3012 13
imp 3013 13
all 3014
imp 3015 13
imp 3005 1454
imp 3017 13
imp 3018 13
all 3019
imp 3020 13
imp 3021 13
all 3022
imp 3023 13
imp 3024 13
all 3025
imp 3026 13
imp 3027 1597
imp 3016 3028
imp 1410 3029
imp 2990 3030
imp 2982 3031
imp 742 3032
imp 1379 3033
imp 2978 3034
all 3035
all 3036
all 3037
all 3038
all 3039
all 3040
imp 730 3041
imp 724 3042
imp 2974 3043
imp 2951 3044
imp 118 3045
imp 563 3046
imp 2322 3047
imp 2946 3048
imp 1698 3049
imp 1067 3050
all 3051
all 3052
all 3053
v n25
* 1 3055
s 3056
+ 3057 2
= 3058 66
imp 3059 13
all 3060
imp 3061 13
+ 71 3056
= 26 3063
imp 3064 13
all 3065
imp 3066 13
imp 3067 13
imp 3062 3068
imp 3069 13
imp 35 3070
imp 59 3071
all 3072
all 3073
imp 3074 102
imp 3075 13
imp 3076 13
imp 54 3077
imp 3078 13
imp 3079 13
all 3080
imp 3081 13
imp 3082 13
all 3083
imp 3084 13
imp 3085 150
imp 3086 13
imp 3087 13
all 3088
imp 3089 13
imp 3090 13
all 3091
imp 3092 13
imp 35 3093
imp 241 3094
all 3095
all 3096
imp 3097 13
imp 6 3098
imp 3099 13
imp 3100 13
all 3101
imp 3102 13
imp 3103 13
all 3104
imp 3105 13
* 37 193
s 3107
= 174 3108
imp 3109 13
all 3110
imp 3111 13
* 2 3108
+ 3113 172
= 279 3114
imp 3115 13
all 3116
imp 3117 13
imp 3118 13
imp 3112 3119
imp 3120 13
= 192 642
imp 3122 13
all 3123
imp 3124 13
* 191 281
s 3126
= 9 3127
imp 3128 13
all 3129
imp 3130 13
* 2 3127
+ 3132 7
= 300 3133
imp 3134 13
all 3135
imp 3136 13
imp 3137 13
imp 3131 3138
imp 3139 13
* 215 281
s 3141
= 18 3142
imp 3143 13
all 3144
imp 3145 13
* 2 3142
+ 3147 1
= 300 3148
imp 3149 13
all 3150
imp 3151 13
imp 3152 13
imp 3146 3153
imp 3154 13
s 2456
= 9 3156
imp 3157 13
all 3158
imp 3159 13
= 262 2456
imp 3161 13
all 3162
imp 3163 13
imp 3164 271
imp 3165 13
imp 3166 13
imp 261 3167
imp 3168 13
imp 3169 419
imp 3169 13
imp 3171 470
imp 3172 13
imp 3170 3173
imp 3174 13
imp 35 3175
imp 3160 3176
all 3177
all 3178
imp 3179 13
imp 235 3180
imp 3181 13
imp 3182 13
imp 234 3183
imp 3184 13
imp 3185 13
all 3186
imp 3187 13
imp 3188 13
all 3189
imp 3190 13
imp 3191 13
all 3192
imp 3193 13
imp 3194 13
all 3195
imp 3196 13
imp 3155 3197
imp 3140 3198
imp 3125 3199
all 3200
all 3201
all 3202
* 11 193
s 3204
= 85 3205
imp 3206 13
all 3207
imp 3208 13
* 2 3205
+ 3210 26
= 279 3211
imp 3212 13
all 3213
imp 3214 13
imp 3215 13
imp 3209 3216
imp 3217 13
imp 241 520
all 3219
all 3220
imp 3221 13
imp 519 3222
imp 3223 13
imp 3224 13
all 3225
imp 3226 13
imp 3227 13
all 3228
imp 3229 13
imp 3230 13
imp 3218 3231
imp 3232 13
imp 3233 13
imp 3203 3234
imp 3235 13
imp 3236 13
imp 3121 3237
imp 3238 13
imp 3239 13
imp 3106 3240
imp 3241 13
= 39 300
imp 3243 13
all 3244
imp 3245 13
imp 567 80
all 3247
all 3248
imp 3249 602
imp 3250 13
imp 3251 13
imp 54 3252
imp 3253 13
imp 3254 13
all 3255
imp 3256 13
imp 3257 13
all 3258
imp 3259 13
imp 3260 625
imp 3261 13
imp 3262 13
all 3263
imp 3264 13
imp 641 1099
all 3266
all 3267
imp 3268 677
imp 3269 13
imp 3270 13
imp 54 3271
imp 3272 13
imp 3273 13
all 3274
imp 3275 13
imp 3276 13
all 3277
imp 3278 13
imp 3279 700
imp 3280 13
imp 3281 13
all 3282
imp 3283 13
imp 3284 13
imp 637 3285
imp 633 3286
all 3287
= 1135 1185
imp 3289 13
all 3290
imp 3291 13
= 1382 2082
imp 3293 13
all 3294
imp 3295 13
= 247 277
imp 3297 13
all 3298
imp 3299 13
imp 3300 762
imp 724 3301
imp 1390 3302
all 3303
* 242 60
s 3305
= 780 3306
imp 3307 13
all 3308
imp 3309 13
* 2 3306
+ 3311 320
= 277 3312
imp 3313 13
all 3314
imp 3315 13
imp 3316 13
imp 3310 3317
imp 3318 13
imp 3319 819
imp 3320 13
imp 3321 13
all 3322
imp 3323 13
imp 3324 13
all 3325
imp 3326 13
imp 3327 13
all 3328
imp 3329 13
imp 3319 1454
imp 3331 13
imp 3332 13
all 3333
imp 3334 13
imp 3335 13
all 3336
imp 3337 13
imp 3338 13
all 3339
imp 3340 13
imp 3341 1597
imp 3330 3342
imp 1410 3343
imp 3304 3344
imp 3296 3345
imp 742 3346
imp 1379 3347
imp 3292 3348
all 3349
all 3350
all 3351
all 3352
all 3353
all 3354
imp 730 3355
imp 724 3356
imp 3288 3357
imp 3265 3358
imp 118 3359
imp 563 3360
imp 3246 3361
imp 3242 3362
imp 1698 3363
imp 1067 3364
all 3365
all 3366
all 3367
all 3368
v n26
* 1 3370
s 3371
+ 3372 2
= 3373 66
imp 3374 13
all 3375
imp 3376 13
+ 71 3371
= 26 3378
imp 3379 13
all 3380
imp 3381 13
imp 3382 13
imp 3377 3383
imp 3384 13
imp 35 3385
imp 59 3386
all 3387
all 3388
imp 3389 102
imp 3390 13
imp 3391 13
imp 54 3392
imp 3393 13
imp 3394 13
all 3395
imp 3396 13
imp 3397 13
all 3398
imp 3399 13
imp 3400 150
imp 3401 13
imp 3402 13
all 3403
imp 3404 13
imp 3405 13
all 3406
imp 3407 13
imp 35 3408
imp 1189 3409
all 3410
all 3411
imp 3412 13
imp 6 3413
imp 3414 13
imp 3415 13
all 3416
imp 3417 13
imp 3418 13
all 3419
imp 3420 13
= 10 183
imp 3422 13
all 3423
imp 3424 13
imp 3425 13
imp 180 3426
imp 3427 13
= 192 1300
imp 3429 13
all 3430
imp 3431 13
= 642 207
imp 3433 13
all 3434
imp 3435 13
imp 3436 13
imp 204 3437
imp 3438 13
= 642 223
imp 3440 13
all 3441
imp 3442 13
imp 3443 13
imp 221 3444
imp 3445 13
s 2757
= 9 3447
imp 3448 13
all 3449
imp 3450 13
= 262 2757
imp 3452 13
all 3453
imp 3454 13
imp 3455 271
imp 3456 13
imp 3457 13
imp 261 3458
imp 3459 13
imp 3460 419
imp 3460 13
imp 3462 470
imp 3463 13
imp 3461 3464
imp 3465 13
imp 35 3466
imp 3451 3467
all 3468
all 3469
imp 3470 13
imp 235 3471
imp 3472 13
imp 3473 13
imp 234 3474
imp 3475 13
imp 3476 13
all 3477
imp 3478 13
imp 3479 13
all 3480
imp 3481 13
imp 3482 13
all 3483
imp 3484 13
imp 3485 13
all 3486
imp 3487 13
imp 3446 3488
imp 3439 3489
imp 3432 3490
all 3491
all 3492
all 3493
* 746 0
s 3495
= 85 3496
imp 3497 13
all 3498
imp 3499 13
* 2 3496
+ 3501 26
= 10 3502
imp 3503 13
all 3504
imp 3505 13
imp 3506 13
imp 3500 3507
imp 3508 13
imp 1189 520
all 3510
all 3511
imp 3512 13
imp 519 3513
imp 3514 13
imp 3515 13
all 3516
imp 3517 13
imp 3518 13
all 3519
imp 3520 13
imp 3521 13
imp 3509 3522
imp 3523 13
imp 3524 13
imp 3494 3525
imp 3526 13
imp 3527 13
imp 3428 3528
imp 3529 13
imp 3530 13
imp 3421 3531
imp 3532 13
= 39 642
imp 3534 13
all 3535
imp 3536 13
imp 567 1099
all 3538
all 3539
imp 3540 602
imp 3541 13
imp 3542 13
imp 54 3543
imp 3544 13
imp 3545 13
all 3546
imp 3547 13
imp 3548 13
all 3549
imp 3550 13
imp 3551 625
imp 3552 13
imp 3553 13
all 3554
imp 3555 13
imp 641 1996
all 3557
all 3558
imp 3559 677
imp 3560 13
imp 3561 13
imp 54 3562
imp 3563 13
imp 3564 13
all 3565
imp 3566 13
imp 3567 13
all 3568
imp 3569 13
imp 3570 700
imp 3571 13
imp 3572 13
all 3573
imp 3574 13
imp 3575 13
imp 637 3576
imp 633 3577
all 3578
= 1135 2082
imp 3580 13
all 3581
imp 3582 13
= 1382 278
imp 3584 13
all 3585
imp 3586 13
= 247 1980
imp 3588 13
all 3589
imp 3590 13
imp 3591 762
imp 724 3592
imp 1390 3593
all 3594
= 1980 1418
imp 3596 13
all 3597
imp 3598 13
imp 3599 13
imp 1416 3600
imp 3601 13
imp 3602 819
imp 3603 13
imp 3604 13
all 3605
imp 3606 13
imp 3607 13
all 3608
imp 3609 13
imp 3610 13
all 3611
imp 3612 13
imp 3602 1454
imp 3614 13
imp 3615 13
all 3616
imp 3617 13
imp 3618 13
all 3619
imp 3620 13
imp 3621 13
all 3622
imp 3623 13
imp 3624 1597
imp 3613 3625
imp 1410 3626
imp 3595 3627
imp 3587 3628
imp 742 3629
imp 1379 3630
imp 3583 3631
all 3632
all 3633
all 3634
all 3635
all 3636
all 3637
imp 730 3638
imp 724 3639
imp 3579 3640
imp 3556 3641
imp 118 3642
imp 563 3643
imp 3537 3644
imp 3533 3645
imp 1698 3646
imp 1067 3647
all 3648
all 3649
all 3650
all 3651
all 3652
v n27
* 1 3654
s 3655
+ 3656 2
= 3657 66
imp 3658 13
all 3659
imp 3660 13
+ 71 3655
= 26 3662
imp 3663 13
all 3664
imp 3665 13
imp 3666 13
imp 3661 3667
imp 3668 13
imp 35 3669
imp 59 3670
all 3671
all 3672
imp 3673 102
imp 3674 13
imp 3675 13
imp 54 3676
imp 3677 13
imp 3678 13
all 3679
imp 3680 13
imp 3681 13
all 3682
imp 3683 13
imp 3684 150
imp 3685 13
imp 3686 13
all 3687
imp 3688 13
imp 3689 13
all 3690
imp 3691 13
imp 35 3692
imp 2086 3693
all 3694
all 3695
imp 3696 13
imp 6 3697
imp 3698 13
imp 3699 13
all 3700
imp 3701 13
imp 3702 13
all 3703
imp 3704 13
= 192 236
imp 3706 13
all 3707
imp 3708 13
s 3055
= 9 3710
imp 3711 13
all 3712
imp 3713 13
= 262 3055
imp 3715 13
all 3716
imp 3717 13
imp 3718 271
imp 3719 13
imp 3720 13
imp 261 3721
imp 3722 13
imp 3723 419
imp 3723 13
imp 3725 470
imp 3726 13
imp 3724 3727
imp 3728 13
imp 35 3729
imp 3714 3730
all 3731
all 3732
imp 3733 13
imp 235 3734
imp 3735 13
imp 3736 13
imp 234 3737
imp 3738 13
imp 3739 13
all 3740
imp 3741 13
imp 3742 13
all 3743
imp 3744 13
imp 3745 13
all 3746
imp 3747 13
imp 3748 13
all 3749
imp 3750 13
imp 230 3751
imp 214 3752
imp 3709 3753
all 3754
all 3755
all 3756
* 301 0
s 3758
= 85 3759
imp 3760 13
all 3761
imp 3762 13
* 2 3759
+ 3764 26
= 181 3765
imp 3766 13
all 3767
imp 3768 13
imp 3769 13
imp 3763 3770
imp 3771 13
imp 2086 520
all 3773
all 3774
imp 3775 13
imp 519 3776
imp 3777 13
imp 3778 13
all 3779
imp 3780 13
imp 3781 13
all 3782
imp 3783 13
imp 3784 13
imp 3772 3785
imp 3786 13
imp 3787 13
imp 3757 3788
imp 3789 13
imp 3790 13
imp 190 3791
imp 3792 13
imp 3793 13
imp 3705 3794
imp 3795 13
= 39 1300
imp 3797 13
all 3798
imp 3799 13
imp 567 1996
all 3801
all 3802
imp 3803 602
imp 3804 13
imp 3805 13
imp 54 3806
imp 3807 13
imp 3808 13
all 3809
imp 3810 13
imp 3811 13
all 3812
imp 3813 13
imp 3814 625
imp 3815 13
imp 3816 13
all 3817
imp 3818 13
imp 641 2472
all 3820
all 3821
imp 3822 677
imp 3823 13
imp 3824 13
imp 54 3825
imp 3826 13
imp 3827 13
all 3828
imp 3829 13
imp 3830 13
all 3831
imp 3832 13
imp 3833 700
imp 3834 13
imp 3835 13
all 3836
imp 3837 13
imp 3838 13
imp 637 3839
imp 633 3840
all 3841
= 1135 278
imp 3843 13
all 3844
imp 3845 13
= 1382 2859
imp 3847 13
all 3848
imp 3849 13
= 247 2456
imp 3851 13
all 3852
imp 3853 13
imp 3854 762
imp 724 3855
imp 1390 3856
all 3857
imp 3858 1600
imp 3850 3859
imp 742 3860
imp 1379 3861
imp 3846 3862
all 3863
all 3864
all 3865
all 3866
all 3867
all 3868
imp 730 3869
imp 724 3870
imp 3842 3871
imp 3819 3872
imp 118 3873
imp 563 3874
imp 3800 3875
imp 3796 3876
imp 1698 3877
imp 1067 3878
all 3879
all 3880
all 3881
all 3882
all 3883
all 3884
v n28
* 1 3886
s 3887
+ 3888 2
= 3889 66
imp 3890 13
all 3891
imp 3892 13
+ 71 3887
= 26 3894
imp 3895 13
all 3896
imp 3897 13
imp 3898 13
imp 3893 3899
imp 3900 13
imp 35 3901
imp 59 3902
all 3903
all 3904
imp 3905 102
imp 3906 13
imp 3907 13
imp 54 3908
imp 3909 13
imp 3910 13
all 3911
imp 3912 13
imp 3913 13
all 3914
imp 3915 13
imp 3916 150
imp 3917 13
imp 3918 13
all 3919
imp 3920 13
imp 3921 13
all 3922
imp 3923 13
imp 35 3924
imp 2561 3925
all 3926
all 3927
imp 3928 13
imp 6 3929
imp 3930 13
imp 3931 13
all 3932
imp 3933 13
imp 3934 13
all 3935
imp 3936 13
s 3370
= 9 3938
imp 3939 13
all 3940
imp 3941 13
= 262 3370
imp 3943 13
all 3944
imp 3945 13
imp 3946 271
imp 3947 13
imp 3948 13
imp 261 3949
imp 3950 13
imp 3951 419
imp 3951 13
imp 3953 470
imp 3954 13
imp 3952 3955
imp 3956 13
imp 35 3957
imp 3942 3958
all 3959
all 3960
imp 3961 13
imp 235 3962
imp 3963 13
imp 3964 13
imp 234 3965
imp 3966 13
imp 3967 13
all 3968
imp 3969 13
imp 3970 13
all 3971
imp 3972 13
imp 3973 13
all 3974
imp 3975 13
imp 3976 13
all 3977
imp 3978 13
imp 230 3979
imp 214 3980
imp 197 3981
all 3982
all 3983
all 3984
imp 2561 520
all 3986
all 3987
imp 3988 13
imp 519 3989
imp 3990 13
imp 3991 13
all 3992
imp 3993 13
imp 3994 13
all 3995
imp 3996 13
imp 3997 13
imp 518 3998
imp 3999 13
imp 4000 13
imp 3985 4001
imp 4002 13
imp 4003 13
imp 190 4004
imp 4005 13
imp 4006 13
imp 3937 4007
imp 4008 13
= 39 236
imp 4010 13
all 4011
imp 4012 13
imp 567 2472
all 4014
all 4015
imp 4016 602
imp 4017 13
imp 4018 13
imp 54 4019
imp 4020 13
imp 4021 13
all 4022
imp 4023 13
imp 4024 13
all 4025
imp 4026 13
imp 4027 625
imp 4028 13
imp 4029 13
all 4030
imp 4031 13
imp 641 2773
all 4033
all 4034
imp 4035 677
imp 4036 13
imp 4037 13
imp 54 4038
imp 4039 13
imp 4040 13
all 4041
imp 4042 13
imp 4043 13
all 4044
imp 4045 13
imp 4046 700
imp 4047 13
imp 4048 13
all 4049
imp 4050 13
imp 4051 13
imp 637 4052
imp 633 4053
all 4054
= 1382 3156
imp 4056 13
all 4057
imp 4058 13
= 247 2757
imp 4060 13
all 4061
imp 4062 13
imp 4063 762
imp 724 4064
imp 1390 4065
all 4066
imp 4067 1600
imp 4059 4068
imp 742 4069
imp 1379 4070
imp 1375 4071
all 4072
all 4073
all 4074
all 4075
all 4076
all 4077
imp 730 4078
imp 724 4079
imp 4055 4080
imp 4032 4081
imp 118 4082
imp 563 4083
imp 4013 4084
imp 4009 4085
imp 1698 4086
imp 1067 4087
all 4088
all 4089
all 4090
all 4091
all 4092
all 4093
all 4094
v n29
* 1 4096
s 4097
+ 4098 2
= 4099 66
imp 4100 13
all 4101
imp 4102 13
+ 71 4097
= 26 4104
imp 4105 13
all 4106
imp 4107 13
imp 4108 13
imp 4103 4109
imp 4110 13
imp 35 4111
imp 59 4112
all 4113
all 4114
imp 4115 102
imp 4116 13
imp 4117 13
imp 54 4118
imp 4119 13
imp 4120 13
all 4121
imp 4122 13
imp 4123 13
all 4124
imp 4125 13
imp 4126 150
imp 4127 13
imp 4128 13
all 4129
imp 4130 13
imp 4131 13
all 4132
imp 4133 13
imp 35 4134
imp 16 4135
all 4136
all 4137
imp 4138 13
imp 6 4139
imp 4140 13
imp 4141 13
all 4142
imp 4143 13
imp 4144 13
all 4145
imp 4146 13
imp 4147 542
imp 4148 13
= 39 308
imp 4150 13
all 4151
imp 4152 13
imp 567 2773
all 4154
all 4155
imp 4156 602
imp 4157 13
imp 4158 13
imp 54 4159
imp 4160 13
imp 4161 13
all 4162
imp 4163 13
imp 4164 13
all 4165
imp 4166 13
imp 4167 625
imp 4168 13
imp 4169 13
all 4170
imp 4171 13
imp 641 3071
all 4173
all 4174
imp 4175 677
imp 4176 13
imp 4177 13
imp 54 4178
imp 4179 13
imp 4180 13
all 4181
imp 4182 13
imp 4183 13
all 4184
imp 4185 13
imp 4186 700
imp 4187 13
imp 4188 13
all 4189
imp 4190 13
imp 4191 13
imp 637 4192
imp 633 4193
all 4194
imp 4195 1713
imp 4172 4196
imp 118 4197
imp 563 4198
imp 4153 4199
imp 4149 4200
imp 1698 4201
imp 1067 4202
all 4203
all 4204
all 4205
all 4206
all 4207
all 4208
all 4209
all 4210
hyp
spec 1730 198 4212
spec 4211 55 4213
spec 4095 181 4214
spec 3885 0 4215
spec 3653 172 4216
spec 3369 26 4217
spec 3054 19 4218
spec 2751 7 4219
spec 2450 1 4220
spec 1974 2 4221
mp 1067 4222 4212
mp 1698 4223 4212
gen 4224
gen 4225
gen 4226
gen 4227
gen 4228
gen 4229
gen 4230
gen 4231
gen 4232
gen 4233
intro 4234
intro 4235
intro 4236
all 1679
ind 1610
= 114 746
imp 4240 13
all 4241
imp 4242 13
= 745 301
imp 4244 13
all 4245
imp 4246 13
imp 754 1396
all 4248
= 1399 743
imp 4250 13
all 4251
imp 4252 13
* 55 0
* 4254 2
= 4255 743
imp 4256 13
all 4257
imp 4258 13
imp 4253 4259
* 37 300
s 4261
= 780 4262
imp 4263 13
all 4264
imp 4265 13
* 2 4262
+ 4267 320
= 642 4268
imp 4269 13
all 4270
imp 4271 13
imp 4272 13
imp 4266 4273
imp 4274 13
imp 4275 819
imp 4276 13
imp 4277 13
all 4278
imp 4279 13
imp 4280 13
all 4281
imp 4282 13
imp 4283 13
all 4284
imp 4285 13
imp 4275 856
imp 4287 13
imp 4288 13
all 4289
imp 4290 13
imp 4291 13
all 4292
imp 4293 13
imp 4294 13
all 4295
imp 4296 13
imp 4297 1597
imp 4286 4298
imp 4260 4299
imp 4249 4300
imp 4247 4301
imp 742 4302
imp 738 4303
imp 4243 4304
all 4305
all 4306
all 4307
all 4308
all 4309
imp 1736 4310
imp 724 4311
imp 1350 4312
imp 1295 4313
imp 1290 4314
imp 1286 4315
imp 915 4316
imp 1271 4317
imp 1067 4318
= 114 301
imp 4320 13
all 4321
imp 4322 13
= 745 1741
imp 4324 13
all 4325
imp 4326 13
imp 754 1751
all 4328
* 37 642
s 4330
= 780 4331
imp 4332 13
all 4333
imp 4334 13
* 2 4331
+ 4336 320
= 1300 4337
imp 4338 13
all 4339
imp 4340 13
imp 4341 13
imp 4335 4342
imp 4343 13
imp 4344 819
imp 4345 13
imp 4346 13
all 4347
imp 4348 13
imp 4349 13
all 4350
imp 4351 13
imp 4352 13
all 4353
imp 4354 13
imp 4344 856
imp 4356 13
imp 4357 13
all 4358
imp 4359 13
imp 4360 13
all 4361
imp 4362 13
imp 4363 13
all 4364
imp 4365 13
imp 4366 1950
imp 4355 4367
imp 778 4368
imp 4329 4369
imp 4327 4370
imp 742 4371
imp 738 4372
imp 4323 4373
all 4374
all 4375
all 4376
all 4377
all 4378
imp 2223 4379
imp 724 4380
imp 2218 4381
imp 2184 4382
imp 118 4383
imp 2179 4384
imp 1494 4385
imp 2168 4386
imp 1067 4387
all 4388
= 114 1741
imp 4390 13
all 4391
imp 4392 13
= 745 2228
imp 4394 13
all 4395
imp 4396 13
imp 754 2238
all 4398
* 37 1300
s 4400
= 780 4401
imp 4402 13
all 4403
imp 4404 13
* 2 4401
+ 4406 320
= 236 4407
imp 4408 13
all 4409
imp 4410 13
imp 4411 13
imp 4405 4412
imp 4413 13
imp 4414 819
imp 4415 13
imp 4416 13
all 4417
imp 4418 13
imp 4419 13
all 4420
imp 4421 13
imp 4422 13
all 4423
imp 4424 13
imp 4414 856
imp 4426 13
imp 4427 13
all 4428
imp 4429 13
imp 4430 13
all 4431
imp 4432 13
imp 4433 13
all 4434
imp 4435 13
imp 4436 1036
imp 4425 4437
imp 778 4438
imp 4399 4439
imp 4397 4440
imp 742 4441
imp 738 4442
imp 4393 4443
all 4444
all 4445
all 4446
all 4447
all 4448
imp 730 4449
imp 724 4450
imp 2672 4451
imp 2649 4452
imp 118 4453
imp 563 4454
imp 1847 4455
imp 2644 4456
imp 1067 4457
all 4458
all 4459
= 114 2228
imp 4461 13
all 4462
imp 4463 13
= 745 237
imp 4465 13
all 4466
imp 4467 13
imp 754 2686
all 4469
* 37 236
s 4471
= 780 4472
imp 4473 13
all 4474
imp 4475 13
* 2 4472
+ 4477 320
= 308 4478
imp 4479 13
all 4480
imp 4481 13
imp 4482 13
imp 4476 4483
imp 4484 13
imp 4485 819
imp 4486 13
imp 4487 13
all 4488
imp 4489 13
imp 4490 13
all 4491
imp 4492 13
imp 4493 13
all 4494
imp 4495 13
imp 4485 856
imp 4497 13
imp 4498 13
all 4499
imp 4500 13
imp 4501 13
all 4502
imp 4503 13
imp 4504 13
all 4505
imp 4506 13
imp 4507 1036
imp 4496 4508
imp 778 4509
imp 4470 4510
imp 4468 4511
imp 742 4512
imp 738 4513
imp 4464 4514
all 4515
all 4516
all 4517
all 4518
all 4519
imp 730 4520
imp 724 4521
imp 2974 4522
imp 2951 4523
imp 118 4524
imp 563 4525
imp 2322 4526
imp 2946 4527
imp 1067 4528
all 4529
all 4530
all 4531
= 114 237
imp 4533 13
all 4534
imp 4535 13
= 745 1185
imp 4537 13
all 4538
imp 4539 13
imp 754 2988
all 4541
* 37 308
s 4543
= 780 4544
imp 4545 13
all 4546
imp 4547 13
* 2 4544
+ 4549 320
= 60 4550
imp 4551 13
all 4552
imp 4553 13
imp 4554 13
imp 4548 4555
imp 4556 13
imp 4557 819
imp 4558 13
imp 4559 13
all 4560
imp 4561 13
imp 4562 13
all 4563
imp 4564 13
imp 4565 13
all 4566
imp 4567 13
imp 4557 856
imp 4569 13
imp 4570 13
all 4571
imp 4572 13
imp 4573 13
all 4574
imp 4575 13
imp 4576 13
all 4577
imp 4578 13
imp 4579 1036
imp 4568 4580
imp 778 4581
imp 4542 4582
imp 4540 4583
imp 742 4584
imp 738 4585
imp 4536 4586
all 4587
all 4588
all 4589
all 4590
all 4591
imp 730 4592
imp 724 4593
imp 3288 4594
imp 3265 4595
imp 118 4596
imp 563 4597
imp 3246 4598
imp 3242 4599
imp 1067 4600
all 4601
all 4602
all 4603
all 4604
= 114 1185
imp 4606 13
all 4607
imp 4608 13
= 745 2082
imp 4610 13
all 4611
imp 4612 13
imp 754 3302
all 4614
= 277 788
imp 4616 13
all 4617
imp 4618 13
imp 4619 13
imp 786 4620
imp 4621 13
imp 4622 819
imp 4623 13
imp 4624 13
all 4625
imp 4626 13
imp 4627 13
all 4628
imp 4629 13
imp 4630 13
all 4631
imp 4632 13
imp 4622 856
imp 4634 13
imp 4635 13
all 4636
imp 4637 13
imp 4638 13
all 4639
imp 4640 13
imp 4641 13
all 4642
imp 4643 13
imp 4644 1036
imp 4633 4645
imp 778 4646
imp 4615 4647
imp 4613 4648
imp 742 4649
imp 738 4650
imp 4609 4651
all 4652
all 4653
all 4654
all 4655
all 4656
imp 730 4657
imp 724 4658
imp 3579 4659
imp 3556 4660
imp 118 4661
imp 563 4662
imp 3537 4663
imp 3533 4664
imp 1067 4665
all 4666
all 4667
all 4668
all 4669
all 4670
= 114 2082
imp 4672 13
all 4673
imp 4674 13
= 745 278
imp 4676 13
all 4677
imp 4678 13
imp 754 3593
all 4680
imp 4681 1039
imp 4679 4682
imp 742 4683
imp 738 4684
imp 4675 4685
all 4686
all 4687
all 4688
all 4689
all 4690
imp 730 4691
imp 724 4692
imp 3842 4693
imp 3819 4694
imp 118 4695
imp 563 4696
imp 3800 4697
imp 3796 4698
imp 1067 4699
all 4700
all 4701
all 4702
all 4703
all 4704
all 4705
= 745 2859
imp 4707 13
all 4708
imp 4709 13
imp 754 3856
all 4711
imp 4712 1039
imp 4710 4713
imp 742 4714
imp 738 4715
imp 734 4716
all 4717
all 4718
all 4719
all 4720
all 4721
imp 730 4722
imp 724 4723
imp 4055 4724
imp 4032 4725
imp 118 4726
imp 563 4727
imp 4013 4728
imp 4009 4729
imp 1067 4730
all 4731
all 4732
all 4733
all 4734
all 4735
all 4736
all 4737
imp 4195 1051
imp 4172 4739
imp 118 4740
imp 563 4741
imp 4153 4742
imp 4149 4743
imp 1067 4744
all 4745
all 4746
all 4747
all 4748
all 4749
all 4750
all 4751
all 4752
spec 1077 198 4212
spec 4753 55 4754
spec 4738 181 4755
spec 4706 0 4756
spec 4671 172 4757
spec 4605 26 4758
spec 4532 19 4759
spec 4460 7 4760
spec 4389 1 4761
spec 4319 2 4762
mp 1067 4763 4212
mp 544 4764 4212
mp 548 4765 4212
mp 563 4766 4212
mp 118 4767 4212
mp 630 4768 4212
mp 709 4769 4212
mp 724 4770 4212
mp 730 4771 4212
mp 1049 4239 4772
= 114 26
imp 4774 13
all 4775
imp 4776 13
= 9 198
imp 4778 13
all 4779
imp 4780 13
imp 4781 1316
all 4782
all 4783
* 1621 1
s 4785
= 192 4786
imp 4787 13
all 4788
imp 4789 13
* 2 4786
+ 4791 19
= 7 4792
imp 4793 13
all 4794
imp 4795 13
imp 4796 13
imp 4790 4797
imp 4798 13
imp 4799 13
imp 4784 4800
imp 4801 13
imp 4802 13
imp 54 4803
imp 4804 13
imp 4805 13
all 4806
imp 4807 13
imp 4808 13
all 4809
imp 4810 13
imp 4811 1341
imp 4812 13
imp 4813 13
all 4814
imp 4815 13
= 18 172
imp 4817 13
all 4818
imp 4819 13
imp 4820 2215
imp 633 4821
all 4822
= 616 19
imp 4824 13
all 4825
imp 4826 13
imp 4827 13
= 1135 55
imp 4829 13
all 4830
imp 4831 13
* 55 172
s 4833
+ 4834 2
= 4835 1741
imp 4836 13
all 4837
imp 4838 13
= 1754 4833
imp 4840 13
all 4841
imp 4842 13
* 839 2
= 4844 4833
imp 4845 13
all 4846
imp 4847 13
imp 4843 4848
* 193 55
s 4850
* 4851 1
s 4852
= 838 4853
imp 4854 13
all 4855
imp 4856 13
* 2 4853
+ 4858 836
= 7 4859
imp 4860 13
all 4861
imp 4862 13
imp 4863 13
imp 4857 4864
imp 4865 13
imp 4866 13
imp 1780 4867
imp 4868 13
imp 4869 13
all 4870
imp 4871 13
imp 4872 13
all 4873
imp 4874 13
imp 4875 13
all 4876
imp 4877 13
imp 4878 1950
imp 1791 4879
imp 4849 4880
imp 1753 4881
imp 4839 4882
imp 742 4883
imp 4832 4884
imp 1740 4885
all 4886
all 4887
all 4888
all 4889
all 4890
= 1612 301
imp 4892 13
all 4893
imp 4894 13
= 1612 55
imp 4896 13
all 4897
imp 4898 13
imp 1625 1751
all 4900
* 1628 642
s 4902
= 780 4903
imp 4904 13
all 4905
imp 4906 13
* 2 4903
+ 4908 320
= 1300 4909
imp 4910 13
all 4911
imp 4912 13
imp 4913 13
imp 4907 4914
imp 4915 13
imp 4916 819
imp 4917 13
imp 4918 13
all 4919
imp 4920 13
imp 4921 13
all 4922
imp 4923 13
imp 4924 13
all 4925
imp 4926 13
imp 4916 4867
imp 4928 13
imp 4929 13
all 4930
imp 4931 13
imp 4932 13
all 4933
imp 4934 13
imp 4935 13
all 4936
imp 4937 13
imp 4938 1950
imp 4927 4939
imp 4849 4940
imp 4901 4941
imp 4839 4942
imp 742 4943
imp 4899 4944
imp 4895 4945
all 4946
all 4947
all 4948
all 4949
all 4950
imp 4891 4951
imp 4828 4952
imp 563 4953
imp 4823 4954
imp 4816 4955
imp 4777 4956
imp 2179 4957
imp 1494 4958
imp 2168 4959
imp 1698 4960
= 39 0
imp 4962 13
all 4963
imp 4964 13
= 247 181
imp 4966 13
all 4967
imp 4968 13
= 2 0
imp 254 4970
imp 4969 4971
all 4972
imp 4973 13
imp 4965 4974
imp 4975 13
= 9 205
imp 4977 13
all 4978
imp 4979 13
imp 4980 1824
all 4981
all 4982
= 192 805
imp 4984 13
all 4985
imp 4986 13
+ 810 19
= 7 4988
imp 4989 13
all 4990
imp 4991 13
imp 4992 13
imp 4987 4993
imp 4994 13
imp 4995 13
imp 4983 4996
imp 4997 13
imp 4998 13
imp 54 4999
imp 5000 13
imp 5001 13
all 5002
imp 5003 13
imp 5004 13
all 5005
imp 5006 13
imp 5007 2209
imp 5008 13
imp 5009 13
all 5010
imp 5011 13
= 18 0
imp 5013 13
all 5014
imp 5015 13
* 198 1
+ 7 5017
+ 37 1754
= 5018 5019
imp 5020 13
all 5021
imp 5022 13
imp 5023 13
all 5024
imp 5025 13
imp 5026 13
imp 2663 5027
imp 5028 13
imp 5029 13
all 5030
imp 5031 13
imp 5032 13
imp 5016 5033
imp 633 5034
all 5035
= 691 7
imp 5037 13
all 5038
imp 5039 13
imp 5040 13
* 205 2
= 5042 1380
imp 5043 13
all 5044
imp 5045 13
* 205 181
* 5047 2
= 5048 1380
imp 5049 13
all 5050
imp 5051 13
imp 5046 5052
imp 5053 2427
imp 2240 5054
imp 2232 5055
imp 742 5056
imp 1379 5057
imp 2227 5058
all 5059
all 5060
all 5061
all 5062
all 5063
= 1612 1741
imp 5065 13
all 5066
imp 5067 13
imp 1625 2238
all 5069
* 1628 1300
s 5071
= 780 5072
imp 5073 13
all 5074
imp 5075 13
* 2 5072
+ 5077 320
= 236 5078
imp 5079 13
all 5080
imp 5081 13
imp 5082 13
imp 5076 5083
imp 5084 13
imp 5085 819
imp 5086 13
imp 5087 13
all 5088
imp 5089 13
imp 5090 13
all 5091
imp 5092 13
imp 5093 13
all 5094
imp 5095 13
imp 5085 1454
imp 5097 13
imp 5098 13
all 5099
imp 5100 13
imp 5101 13
all 5102
imp 5103 13
imp 5104 13
all 5105
imp 5106 13
imp 5107 2425
imp 5096 5108
imp 5053 5109
imp 5070 5110
imp 2232 5111
imp 742 5112
imp 1620 5113
imp 5068 5114
all 5115
all 5116
all 5117
all 5118
all 5119
imp 5064 5120
imp 5041 5121
imp 1365 5122
imp 5036 5123
imp 5012 5124
imp 742 5125
imp 4976 5126
imp 1847 5127
imp 2644 5128
imp 1698 5129
all 5130
= 2508 2909
imp 5132 13
all 5133
imp 5134 13
+ 2914 55
= 193 5136
imp 5137 13
all 5138
imp 5139 13
imp 5140 13
imp 5135 5141
imp 5142 13
imp 2451 2926
imp 5144 13
imp 5145 13
all 5146
imp 5147 13
imp 5148 13
all 5149
imp 5150 13
imp 5151 13
imp 5143 5152
imp 5153 13
imp 5154 13
imp 2906 5155
imp 5156 13
imp 5157 13
imp 2824 5158
imp 5159 13
imp 5160 13
imp 2808 5161
imp 5162 13
= 39 181
imp 5164 13
all 5165
imp 5166 13
= 247 55
imp 5168 13
all 5169
imp 5170 13
= 2 181
imp 254 5172
imp 5171 5173
all 5174
imp 5175 13
imp 5167 5176
imp 5177 13
imp 2313 5027
imp 5179 13
imp 5180 13
all 5181
imp 5182 13
* 205 1
+ 7 5184
+ 37 5042
= 5185 5186
imp 5187 13
all 5188
imp 5189 13
imp 5190 13
all 5191
imp 5192 13
imp 5193 13
imp 2965 5194
imp 5195 13
imp 5196 13
all 5197
imp 5198 13
imp 5199 13
imp 1299 5200
imp 633 5201
all 5202
= 767 7
imp 5204 13
all 5205
imp 5206 13
imp 5207 13
+ 300 2
= 5209 37
imp 5210 13
all 5211
imp 5212 13
imp 5213 873
imp 83 892
imp 5215 13
imp 5216 13
imp 54 5217
imp 5218 13
imp 5219 13
all 5220
imp 5221 13
imp 5222 13
all 5223
imp 5224 13
imp 5225 906
imp 5226 13
imp 5227 13
all 5228
imp 5229 13
* 300 2
= 5231 1
imp 5232 13
all 5233
imp 5234 13
imp 5235 13
imp 916 5236
imp 3246 5237
imp 5238 13
imp 5230 5239
imp 5240 13
imp 5241 13
imp 876 5242
imp 5243 13
imp 5244 13
imp 5214 5245
imp 5246 13
imp 5247 13
all 5248
imp 5249 13
imp 5213 937
imp 3260 956
imp 5252 13
imp 5253 13
all 5254
imp 5255 13
imp 962 5236
imp 3246 5257
imp 5258 13
imp 5256 5259
imp 5260 13
imp 5261 13
imp 940 5262
imp 5263 13
imp 5264 13
imp 5251 5265
imp 5266 13
imp 5267 13
all 5268
imp 5269 13
imp 5270 977
imp 5250 5271
all 5272
all 5273
imp 5225 985
imp 5275 13
imp 5276 13
all 5277
imp 5278 13
imp 991 5236
imp 3246 5280
imp 5281 13
imp 5279 5282
imp 5283 13
imp 5284 13
imp 983 5285
imp 5286 13
imp 5287 13
imp 5214 5288
imp 5289 13
imp 5290 13
all 5291
imp 5292 13
imp 3260 1009
imp 5294 13
imp 5295 13
all 5296
imp 5297 13
imp 1015 5236
imp 3246 5299
imp 5300 13
imp 5298 5301
imp 5302 13
imp 5303 13
imp 1007 5304
imp 5305 13
imp 5306 13
imp 5251 5307
imp 5308 13
imp 5309 13
all 5310
imp 5311 13
imp 5312 977
imp 5293 5313
all 5314
all 5315
imp 5316 13
imp 5274 5317
imp 5318 13
imp 2725 5319
imp 2714 5320
imp 1410 5321
imp 2688 5322
imp 2680 5323
imp 742 5324
imp 1379 5325
imp 2676 5326
all 5327
all 5328
all 5329
all 5330
all 5331
= 1612 2228
imp 5333 13
all 5334
imp 5335 13
imp 1625 2686
all 5337
* 1628 236
s 5339
= 780 5340
imp 5341 13
all 5342
imp 5343 13
* 2 5340
+ 5345 320
= 308 5346
imp 5347 13
all 5348
imp 5349 13
imp 5350 13
imp 5344 5351
imp 5352 13
imp 5353 819
imp 5354 13
imp 5355 13
all 5356
imp 5357 13
imp 5358 13
all 5359
imp 5360 13
imp 5361 13
all 5362
imp 5363 13
imp 5353 1454
imp 5365 13
imp 5366 13
all 5367
imp 5368 13
imp 5369 13
all 5370
imp 5371 13
imp 5372 13
all 5373
imp 5374 13
imp 5375 5319
imp 5364 5376
imp 1410 5377
imp 5338 5378
imp 2680 5379
imp 742 5380
imp 1620 5381
imp 5336 5382
all 5383
all 5384
all 5385
all 5386
all 5387
imp 5332 5388
imp 5208 5389
imp 1365 5390
imp 5203 5391
imp 5183 5392
imp 1290 5393
imp 5178 5394
imp 2322 5395
imp 5163 5396
imp 1698 5397
all 5398
all 5399
= 193 5
imp 5401 3098
imp 5402 13
imp 5403 13
all 5404
imp 5405 13
imp 5406 13
all 5407
imp 5408 13
+ 248 2
= 5410 3108
imp 5411 13
all 5412
imp 5413 13
+ 3113 205
= 279 5415
imp 5416 13
all 5417
imp 5418 13
imp 5419 13
imp 5414 5420
imp 5421 13
= 2809 3205
imp 5423 13
all 5424
imp 5425 13
+ 3210 198
= 279 5427
imp 5428 13
all 5429
imp 5430 13
imp 5431 13
imp 5426 5432
imp 5433 13
imp 2752 3222
imp 5435 13
imp 5436 13
all 5437
imp 5438 13
imp 5439 13
all 5440
imp 5441 13
imp 5442 13
imp 5434 5443
imp 5444 13
imp 5445 13
imp 3203 5446
imp 5447 13
imp 5448 13
imp 5422 5449
imp 5450 13
imp 5451 13
imp 5409 5452
imp 5453 13
imp 5225 700
imp 5455 13
imp 5456 13
all 5457
imp 5458 13
imp 3279 1341
imp 5460 13
imp 5461 13
all 5462
imp 5463 13
imp 5464 13
imp 1299 5465
imp 633 5466
all 5467
= 1612 237
imp 5469 13
all 5470
imp 5471 13
imp 1625 2988
all 5473
* 1628 308
s 5475
= 780 5476
imp 5477 13
all 5478
imp 5479 13
* 2 5476
+ 5481 320
= 60 5482
imp 5483 13
all 5484
imp 5485 13
imp 5486 13
imp 5480 5487
imp 5488 13
imp 5489 819
imp 5490 13
imp 5491 13
all 5492
imp 5493 13
imp 5494 13
all 5495
imp 5496 13
imp 5497 13
all 5498
imp 5499 13
imp 5489 1454
imp 5501 13
imp 5502 13
all 5503
imp 5504 13
imp 5505 13
all 5506
imp 5507 13
imp 5508 13
all 5509
imp 5510 13
imp 5511 1597
imp 5500 5512
imp 1410 5513
imp 5474 5514
imp 2982 5515
imp 742 5516
imp 1620 5517
imp 5472 5518
all 5519
all 5520
all 5521
all 5522
all 5523
imp 3040 5524
imp 1371 5525
imp 1365 5526
imp 5468 5527
imp 5459 5528
imp 1290 5529
imp 1286 5530
imp 3246 5531
imp 5454 5532
imp 1698 5533
all 5534
all 5535
all 5536
= 279 5
imp 5538 3413
imp 5539 13
imp 5540 13
all 5541
imp 5542 13
imp 5543 13
all 5544
imp 5545 13
+ 2605 2
* 37 279
s 5548
= 5547 5549
imp 5550 13
all 5551
imp 5552 13
* 2 5549
+ 5554 193
= 10 5555
imp 5556 13
all 5557
imp 5558 13
imp 5559 13
imp 5553 5560
imp 5561 13
* 191 300
s 5563
= 9 5564
imp 5565 13
all 5566
imp 5567 13
* 2 5564
+ 5569 7
= 642 5570
imp 5571 13
all 5572
imp 5573 13
imp 5574 13
imp 5568 5575
imp 5576 13
* 215 300
s 5578
= 18 5579
imp 5580 13
all 5581
imp 5582 13
* 2 5579
+ 5584 1
= 642 5585
imp 5586 13
all 5587
imp 5588 13
imp 5589 13
imp 5583 5590
imp 5591 13
imp 5592 3488
imp 5577 5593
imp 3432 5594
all 5595
all 5596
all 5597
* 746 279
s 5599
= 174 5600
imp 5601 13
all 5602
imp 5603 13
* 2 5600
+ 5605 172
= 10 5606
imp 5607 13
all 5608
imp 5609 13
imp 5610 13
imp 5604 5611
imp 5612 13
imp 6 3513
imp 5614 13
imp 5615 13
all 5616
imp 5617 13
imp 5618 13
all 5619
imp 5620 13
imp 5621 13
imp 5613 5622
imp 5623 13
imp 5624 13
imp 5598 5625
imp 5626 13
imp 5627 13
imp 5562 5628
imp 5629 13
imp 5630 13
imp 5546 5631
imp 5632 13
imp 1102 892
imp 5634 13
imp 5635 13
imp 54 5636
imp 5637 13
imp 5638 13
all 5639
imp 5640 13
imp 5641 13
all 5642
imp 5643 13
imp 5644 700
imp 5645 13
imp 5646 13
all 5647
imp 5648 13
imp 3570 1341
imp 5650 13
imp 5651 13
all 5652
imp 5653 13
imp 5654 13
imp 1299 5655
imp 633 5656
all 5657
= 1612 1185
imp 5659 13
all 5660
imp 5661 13
imp 1625 3302
all 5663
* 1628 60
s 5665
= 780 5666
imp 5667 13
all 5668
imp 5669 13
* 2 5666
+ 5671 320
= 277 5672
imp 5673 13
all 5674
imp 5675 13
imp 5676 13
imp 5670 5677
imp 5678 13
imp 5679 819
imp 5680 13
imp 5681 13
all 5682
imp 5683 13
imp 5684 13
all 5685
imp 5686 13
imp 5687 13
all 5688
imp 5689 13
imp 5679 1454
imp 5691 13
imp 5692 13
all 5693
imp 5694 13
imp 5695 13
all 5696
imp 5697 13
imp 5698 13
all 5699
imp 5700 13
imp 5701 1597
imp 5690 5702
imp 1410 5703
imp 5664 5704
imp 3296 5705
imp 742 5706
imp 1620 5707
imp 5662 5708
all 5709
all 5710
all 5711
all 5712
all 5713
imp 3354 5714
imp 1371 5715
imp 1365 5716
imp 5658 5717
imp 5649 5718
imp 1290 5719
imp 1286 5720
imp 3537 5721
imp 5633 5722
imp 1698 5723
all 5724
all 5725
all 5726
all 5727
imp 1079 3697
imp 5729 13
imp 5730 13
all 5731
imp 5732 13
imp 5733 13
all 5734
imp 5735 13
* 37 10
s 5737
= 1135 5738
imp 5739 13
all 5740
imp 5741 13
* 2 5738
+ 5743 0
= 281 5744
imp 5745 13
all 5746
imp 5747 13
imp 5748 13
imp 5742 5749
imp 5750 13
* 191 642
s 5752
= 9 5753
imp 5754 13
all 5755
imp 5756 13
* 2 5753
+ 5758 7
= 1300 5759
imp 5760 13
all 5761
imp 5762 13
imp 5763 13
imp 5757 5764
imp 5765 13
* 215 642
s 5767
= 18 5768
imp 5769 13
all 5770
imp 5771 13
* 2 5768
+ 5773 1
= 1300 5774
imp 5775 13
all 5776
imp 5777 13
imp 5778 13
imp 5772 5779
imp 5780 13
imp 5781 3751
imp 5766 5782
imp 3709 5783
all 5784
all 5785
all 5786
* 301 10
s 5788
= 174 5789
imp 5790 13
all 5791
imp 5792 13
* 2 5789
+ 5794 172
= 281 5795
imp 5796 13
all 5797
imp 5798 13
imp 5799 13
imp 5793 5800
imp 5801 13
imp 6 3776
imp 5803 13
imp 5804 13
all 5805
imp 5806 13
imp 5807 13
all 5808
imp 5809 13
imp 5810 13
imp 5802 5811
imp 5812 13
imp 5813 13
imp 5787 5814
imp 5815 13
imp 5816 13
imp 5751 5817
imp 5818 13
imp 5819 13
imp 5736 5820
imp 5821 13
imp 1999 892
imp 5823 13
imp 5824 13
imp 54 5825
imp 5826 13
imp 5827 13
all 5828
imp 5829 13
imp 5830 13
all 5831
imp 5832 13
imp 5833 700
imp 5834 13
imp 5835 13
all 5836
imp 5837 13
imp 3833 1341
imp 5839 13
imp 5840 13
all 5841
imp 5842 13
imp 5843 13
imp 1299 5844
imp 633 5845
all 5846
* 242 277
s 5848
= 780 5849
imp 5850 13
all 5851
imp 5852 13
* 2 5849
+ 5854 320
= 1980 5855
imp 5856 13
all 5857
imp 5858 13
imp 5859 13
imp 5853 5860
imp 5861 13
imp 5862 819
imp 5863 13
imp 5864 13
all 5865
imp 5866 13
imp 5867 13
all 5868
imp 5869 13
imp 5870 13
all 5871
imp 5872 13
imp 5862 1454
imp 5874 13
imp 5875 13
all 5876
imp 5877 13
imp 5878 13
all 5879
imp 5880 13
imp 5881 13
all 5882
imp 5883 13
imp 5884 1597
imp 5873 5885
imp 1410 5886
imp 3595 5887
imp 3587 5888
imp 742 5889
imp 1379 5890
imp 3583 5891
all 5892
all 5893
all 5894
all 5895
all 5896
= 1612 2082
imp 5898 13
all 5899
imp 5900 13
imp 1625 3593
all 5902
* 1628 277
s 5904
= 780 5905
imp 5906 13
all 5907
imp 5908 13
* 2 5905
+ 5910 320
= 1980 5911
imp 5912 13
all 5913
imp 5914 13
imp 5915 13
imp 5909 5916
imp 5917 13
imp 5918 819
imp 5919 13
imp 5920 13
all 5921
imp 5922 13
imp 5923 13
all 5924
imp 5925 13
imp 5926 13
all 5927
imp 5928 13
imp 5918 1454
imp 5930 13
imp 5931 13
all 5932
imp 5933 13
imp 5934 13
all 5935
imp 5936 13
imp 5937 13
all 5938
imp 5939 13
imp 5940 1597
imp 5929 5941
imp 1410 5942
imp 5903 5943
imp 3587 5944
imp 742 5945
imp 1620 5946
imp 5901 5947
all 5948
all 5949
all 5950
all 5951
all 5952
imp 5897 5953
imp 1371 5954
imp 1365 5955
imp 5847 5956
imp 5838 5957
imp 1290 5958
imp 1286 5959
imp 3800 5960
imp 5822 5961
imp 1698 5962
all 5963
all 5964
all 5965
all 5966
all 5967
imp 1079 3929
imp 5969 13
imp 5970 13
all 5971
imp 5972 13
imp 5973 13
all 5974
imp 5975 13
= 300 1143
imp 5977 13
all 5978
imp 5979 13
imp 5980 13
imp 1141 5981
imp 5982 13
= 192 308
imp 5984 13
all 5985
imp 5986 13
= 236 1162
imp 5988 13
all 5989
imp 5990 13
imp 5991 13
imp 1160 5992
imp 5993 13
= 236 1177
imp 5995 13
all 5996
imp 5997 13
imp 5998 13
imp 1175 5999
imp 6000 13
imp 6001 3979
imp 5994 6002
imp 5987 6003
all 6004
all 6005
all 6006
* 1741 181
s 6008
= 174 6009
imp 6010 13
all 6011
imp 6012 13
* 2 6009
+ 6014 172
= 300 6015
imp 6016 13
all 6017
imp 6018 13
imp 6019 13
imp 6013 6020
imp 6021 13
imp 6 3989
imp 6023 13
imp 6024 13
all 6025
imp 6026 13
imp 6027 13
all 6028
imp 6029 13
imp 6030 13
imp 6022 6031
imp 6032 13
imp 6033 13
imp 6007 6034
imp 6035 13
imp 6036 13
imp 5983 6037
imp 6038 13
imp 6039 13
imp 5976 6040
imp 6041 13
imp 2475 892
imp 6043 13
imp 6044 13
imp 54 6045
imp 6046 13
imp 6047 13
all 6048
imp 6049 13
imp 6050 13
all 6051
imp 6052 13
imp 6053 700
imp 6054 13
imp 6055 13
all 6056
imp 6057 13
imp 4046 1341
imp 6059 13
imp 6060 13
all 6061
imp 6062 13
imp 6063 13
imp 1299 6064
imp 633 6065
all 6066
= 2456 1418
imp 6068 13
all 6069
imp 6070 13
imp 6071 13
imp 1416 6072
imp 6073 13
imp 6074 819
imp 6075 13
imp 6076 13
all 6077
imp 6078 13
imp 6079 13
all 6080
imp 6081 13
imp 6082 13
all 6083
imp 6084 13
imp 6074 1454
imp 6086 13
imp 6087 13
all 6088
imp 6089 13
imp 6090 13
all 6091
imp 6092 13
imp 6093 13
all 6094
imp 6095 13
imp 6096 1597
imp 6085 6097
imp 1410 6098
imp 3858 6099
imp 3850 6100
imp 742 6101
imp 1379 6102
imp 3846 6103
all 6104
all 6105
all 6106
all 6107
all 6108
= 1612 278
imp 6110 13
all 6111
imp 6112 13
imp 1625 3856
all 6114
= 2456 1636
imp 6116 13
all 6117
imp 6118 13
imp 6119 13
imp 1634 6120
imp 6121 13
imp 6122 819
imp 6123 13
imp 6124 13
all 6125
imp 6126 13
imp 6127 13
all 6128
imp 6129 13
imp 6130 13
all 6131
imp 6132 13
imp 6122 1454
imp 6134 13
imp 6135 13
all 6136
imp 6137 13
imp 6138 13
all 6139
imp 6140 13
imp 6141 13
all 6142
imp 6143 13
imp 6144 1597
imp 6133 6145
imp 1410 6146
imp 6115 6147
imp 3850 6148
imp 742 6149
imp 1620 6150
imp 6113 6151
all 6152
all 6153
all 6154
all 6155
all 6156
imp 6109 6157
imp 1371 6158
imp 1365 6159
imp 6067 6160
imp 6058 6161
imp 1290 6162
imp 1286 6163
imp 4013 6164
imp 6042 6165
imp 1698 6166
all 6167
all 6168
all 6169
all 6170
all 6171
all 6172
imp 2863 4135
all 6174
all 6175
imp 6176 13
imp 1079 6177
imp 6178 13
imp 6179 13
all 6180
imp 6181 13
imp 6182 13
all 6183
imp 6184 13
= 192 60
imp 6186 13
all 6187
imp 6188 13
s 3654
= 9 6190
imp 6191 13
all 6192
imp 6193 13
= 262 3654
imp 6195 13
all 6196
imp 6197 13
imp 6198 271
imp 6199 13
imp 6200 13
imp 261 6201
imp 6202 13
imp 6203 419
imp 6203 13
imp 6205 470
imp 6206 13
imp 6204 6207
imp 6208 13
imp 35 6209
imp 6194 6210
all 6211
all 6212
imp 6213 13
imp 235 6214
imp 6215 13
imp 6216 13
imp 234 6217
imp 6218 13
imp 6219 13
all 6220
imp 6221 13
imp 6222 13
all 6223
imp 6224 13
imp 6225 13
all 6226
imp 6227 13
imp 6228 13
all 6229
imp 6230 13
imp 1184 6231
imp 1169 6232
imp 6189 6233
all 6234
all 6235
all 6236
* 2228 181
s 6238
= 174 6239
imp 6240 13
all 6241
imp 6242 13
* 2 6239
+ 6244 172
= 55 6245
imp 6246 13
all 6247
imp 6248 13
imp 6249 13
imp 6243 6250
imp 6251 13
imp 2863 520
all 6253
all 6254
imp 6255 13
imp 6 6256
imp 6257 13
imp 6258 13
all 6259
imp 6260 13
imp 6261 13
all 6262
imp 6263 13
imp 6264 13
imp 6252 6265
imp 6266 13
imp 6267 13
imp 6237 6268
imp 6269 13
imp 6270 13
imp 1150 6271
imp 6272 13
imp 6273 13
imp 6185 6274
imp 6275 13
imp 2776 892
imp 6277 13
imp 6278 13
imp 54 6279
imp 6280 13
imp 6281 13
all 6282
imp 6283 13
imp 6284 13
all 6285
imp 6286 13
imp 6287 700
imp 6288 13
imp 6289 13
all 6290
imp 6291 13
imp 4186 1341
imp 6293 13
imp 6294 13
all 6295
imp 6296 13
imp 6297 13
imp 1299 6298
imp 633 6299
all 6300
= 1135 2859
imp 6302 13
all 6303
imp 6304 13
imp 6305 4071
all 6306
all 6307
all 6308
all 6309
all 6310
= 1612 2859
imp 6312 13
all 6313
imp 6314 13
imp 1625 4065
all 6316
imp 6317 1668
imp 4059 6318
imp 742 6319
imp 1620 6320
imp 6315 6321
all 6322
all 6323
all 6324
all 6325
all 6326
imp 6311 6327
imp 1371 6328
imp 1365 6329
imp 6301 6330
imp 6292 6331
imp 1290 6332
imp 1286 6333
imp 4153 6334
imp 6276 6335
imp 1698 6336
all 6337
all 6338
all 6339
all 6340
all 6341
all 6342
all 6343
v n30
* 1 6345
s 6346
+ 6347 2
= 6348 66
imp 6349 13
all 6350
imp 6351 13
+ 71 6346
= 26 6353
imp 6354 13
all 6355
imp 6356 13
imp 6357 13
imp 6352 6358
imp 6359 13
imp 35 6360
imp 59 6361
all 6362
all 6363
imp 6364 102
imp 6365 13
imp 6366 13
imp 54 6367
imp 6368 13
imp 6369 13
all 6370
imp 6371 13
imp 6372 13
all 6373
imp 6374 13
imp 6375 150
imp 6376 13
imp 6377 13
all 6378
imp 6379 13
imp 6380 13
all 6381
imp 6382 13
imp 35 6383
imp 3160 6384
all 6385
all 6386
imp 6387 13
imp 1079 6388
imp 6389 13
imp 6390 13
all 6391
imp 6392 13
imp 6393 13
all 6394
imp 6395 13
s 3886
= 9 6397
imp 6398 13
all 6399
imp 6400 13
= 262 3886
imp 6402 13
all 6403
imp 6404 13
imp 6405 271
imp 6406 13
imp 6407 13
imp 261 6408
imp 6409 13
imp 6410 419
imp 6410 13
imp 6412 470
imp 6413 13
imp 6411 6414
imp 6415 13
imp 35 6416
imp 6401 6417
all 6418
all 6419
imp 6420 13
imp 235 6421
imp 6422 13
imp 6423 13
imp 234 6424
imp 6425 13
imp 6426 13
all 6427
imp 6428 13
imp 6429 13
all 6430
imp 6431 13
imp 6432 13
all 6433
imp 6434 13
imp 6435 13
all 6436
imp 6437 13
imp 1184 6438
imp 1169 6439
imp 1154 6440
all 6441
all 6442
all 6443
imp 3160 520
all 6445
all 6446
imp 6447 13
imp 6 6448
imp 6449 13
imp 6450 13
all 6451
imp 6452 13
imp 6453 13
all 6454
imp 6455 13
imp 6456 13
imp 1247 6457
imp 6458 13
imp 6459 13
imp 6444 6460
imp 6461 13
imp 6462 13
imp 1150 6463
imp 6464 13
imp 6465 13
imp 6396 6466
imp 6467 13
= 39 60
imp 6469 13
all 6470
imp 6471 13
imp 3074 892
imp 6473 13
imp 6474 13
imp 54 6475
imp 6476 13
imp 6477 13
all 6478
imp 6479 13
imp 6480 13
all 6481
imp 6482 13
imp 6483 700
imp 6484 13
imp 6485 13
all 6486
imp 6487 13
imp 641 3386
all 6489
all 6490
imp 6491 677
imp 6492 13
imp 6493 13
imp 54 6494
imp 6495 13
imp 6496 13
all 6497
imp 6498 13
imp 6499 13
all 6500
imp 6501 13
imp 6502 1341
imp 6503 13
imp 6504 13
all 6505
imp 6506 13
imp 6507 13
imp 1299 6508
imp 633 6509
all 6510
= 1382 3447
imp 6512 13
all 6513
imp 6514 13
= 247 3055
imp 6516 13
all 6517
imp 6518 13
imp 6519 762
imp 724 6520
imp 1390 6521
all 6522
imp 6523 1600
imp 6515 6524
imp 742 6525
imp 1379 6526
imp 1375 6527
all 6528
all 6529
all 6530
all 6531
all 6532
imp 1625 6521
all 6534
imp 6535 1668
imp 6515 6536
imp 742 6537
imp 1620 6538
imp 1616 6539
all 6540
all 6541
all 6542
all 6543
all 6544
imp 6533 6545
imp 1371 6546
imp 1365 6547
imp 6511 6548
imp 6488 6549
imp 1290 6550
imp 1286 6551
imp 6472 6552
imp 6468 6553
imp 1698 6554
all 6555
all 6556
all 6557
all 6558
all 6559
all 6560
all 6561
all 6562
v n31
* 1 6564
s 6565
+ 6566 2
= 6567 66
imp 6568 13
all 6569
imp 6570 13
+ 71 6565
= 26 6572
imp 6573 13
all 6574
imp 6575 13
imp 6576 13
imp 6571 6577
imp 6578 13
imp 35 6579
imp 59 6580
all 6581
all 6582
imp 6583 102
imp 6584 13
imp 6585 13
imp 54 6586
imp 6587 13
imp 6588 13
all 6589
imp 6590 13
imp 6591 13
all 6592
imp 6593 13
imp 6594 150
imp 6595 13
imp 6596 13
all 6597
imp 6598 13
imp 6599 13
all 6600
imp 6601 13
imp 35 6602
imp 1083 6603
all 6604
all 6605
imp 6606 13
imp 1079 6607
imp 6608 13
imp 6609 13
all 6610
imp 6611 13
imp 6612 13
all 6613
imp 6614 13
imp 6615 1269
imp 6616 13
= 39 277
imp 6618 13
all 6619
imp 6620 13
imp 3389 892
imp 6622 13
imp 6623 13
imp 54 6624
imp 6625 13
imp 6626 13
all 6627
imp 6628 13
imp 6629 13
all 6630
imp 6631 13
imp 6632 700
imp 6633 13
imp 6634 13
all 6635
imp 6636 13
imp 641 3670
all 6638
all 6639
imp 6640 677
imp 6641 13
imp 6642 13
imp 54 6643
imp 6644 13
imp 6645 13
all 6646
imp 6647 13
imp 6648 13
all 6649
imp 6650 13
imp 6651 1341
imp 6652 13
imp 6653 13
all 6654
imp 6655 13
imp 6656 13
imp 1299 6657
imp 633 6658
all 6659
imp 6660 1681
imp 6637 6661
imp 1290 6662
imp 1286 6663
imp 6621 6664
imp 6617 6665
imp 1698 6666
all 6667
all 6668
all 6669
all 6670
all 6671
all 6672
all 6673
all 6674
all 6675
spec 1709 205 4212
spec 6676 198 6677
spec 6563 55 6678
spec 6344 181 6679
spec 6173 0 6680
spec 5968 172 6681
spec 5728 26 6682
spec 5537 19 6683
spec 5400 7 6684
spec 5131 1 6685
spec 4961 2 6686
mp 1698 6687 4212
mp 1271 6688 4212
mp 915 6689 4212
mp 1286 6690 4212
mp 1290 6691 4212
mp 1295 6692 4212
mp 1350 6693 4212
mp 1365 6694 4212
mp 1371 6695 4212
mp 1610 6696 4212
intro 6697
gen 6698
mp 4238 4773 6699
intro 6700
intro 6701
intro 6702
intro 6703
intro 6704
intro 6705
intro 6706
intro 6707
intro 6708
intro 6709
gen 6710
gen 6711
gen 6712
gen 6713
gen 6714
gen 6715
gen 6716
gen 6717
gen 6718
gen 6719
mp 1731 4237 6720
intro 6721
all 5129
all 5397
all 6724
all 5533
all 6726
all 6727
all 5723
all 6729
all 6730
all 6731
all 5962
all 6733
all 6734
all 6735
all 6736
all 6166
all 6738
all 6739
all 6740
all 6741
all 6742
all 6336
all 6744
all 6745
all 6746
all 6747
all 6748
all 6749
all 6554
all 6751
all 6752
all 6753
all 6754
all 6755
all 6756
all 6757
all 6666
all 6759
all 6760
all 6761
all 6762
all 6763
all 6764
all 6765
all 6766
spec 1697 205 4212
spec 6767 198 6768
spec 6758 55 6769
spec 6750 181 6770
spec 6743 0 6771
spec 6737 172 6772
spec 6732 26 6773
spec 6728 19 6774
spec 6725 7 6775
spec 6723 1 6776
spec 4960 2 6777
intro 6778
gen 6779
gen 6780
gen 6781
gen 6782
gen 6783
gen 6784
gen 6785
gen 6786
gen 6787
gen 6788
gen 6789
mp 1710 6722 6790
intro 6791
all 4387
all 4457
all 6794
all 4528
all 6796
all 6797
all 4600
all 6799
all 6800
all 6801
all 4665
all 6803
all 6804
all 6805
all 6806
all 4699
all 6808
all 6809
all 6810
all 6811
all 6812
all 4730
all 6814
all 6815
all 6816
all 6817
all 6818
all 6819
all 4744
all 6821
all 6822
all 6823
all 6824
all 6825
all 6826
all 6827
spec 1066 198 4212
spec 6828 55 6829
spec 6820 181 6830
spec 6813 0 6831
spec 6807 172 6832
spec 6802 26 6833
spec 6798 19 6834
spec 6795 7 6835
spec 6793 1 6836
spec 4318 2 6837
intro 6838
gen 6839
gen 6840
gen 6841
gen 6842
gen 6843
gen 6844
gen 6845
gen 6846
gen 6847
gen 6848
mp 1078 6792 6849"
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
