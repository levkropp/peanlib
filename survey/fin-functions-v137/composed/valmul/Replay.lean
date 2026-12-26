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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
+ 1 3
v n4
= 27 28
imp 29 7
all 30
imp 31 7
v n3
= 27 33
imp 34 7
all 35
imp 36 7
v n2
= 27 38
imp 39 7
all 40
imp 41 7
= 27 11
imp 43 7
all 44
imp 45 7
v n8
+ 47 3
= 48 1
imp 49 7
all 50
imp 51 7
= 38 0
imp 52 53
= 13 0
imp 55 53
* 1 11
s 57
= 4 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 1
= 38 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
s 38
+ 72 3
= 73 47
imp 74 7
all 75
imp 76 7
s 11
+ 78 3
* 72 33
s 80
= 79 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 11
= 28 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
v n13
* 11 95
s 96
+ 97 3
s 72
* 99 33
s 100
= 98 101
imp 102 7
all 103
imp 104 7
* 3 101
+ 106 96
= 28 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
imp 94 114
imp 77 115
all 116
all 117
s 33
+ 119 3
s 13
* 121 11
s 122
= 120 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 33
= 38 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 118 137
imp 138 7
imp 139 7
imp 71 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
* 3 11
v n7
= 149 150
imp 151 7
imp 148 152
imp 153 7
imp 154 7
all 155
imp 156 7
= 4 47
imp 158 7
all 159
imp 160 7
imp 55 7
* 47 3
= 163 11
imp 164 7
all 165
imp 166 7
imp 167 7
imp 162 168
imp 161 169
imp 170 7
imp 157 171
imp 172 7
imp 173 7
imp 56 174
imp 175 7
imp 176 7
imp 54 177
imp 178 7
imp 179 7
all 180
imp 181 7
= 11 0
imp 52 183
= 28 0
imp 185 183
= 73 150
imp 187 7
all 188
imp 189 7
imp 190 115
all 191
all 192
s 5
* 194 11
s 195
= 120 196
imp 197 7
all 198
imp 199 7
* 3 196
+ 201 33
= 38 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 200 207
imp 208 7
imp 209 7
imp 193 210
imp 211 7
imp 212 7
imp 71 213
imp 214 7
imp 215 7
all 216
imp 217 7
imp 218 7
all 219
imp 220 7
= 149 5
imp 222 7
imp 221 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 185 7
imp 229 168
imp 161 230
imp 231 7
imp 228 232
imp 233 7
imp 234 7
imp 186 235
imp 236 7
imp 237 7
imp 184 238
imp 239 7
imp 240 7
all 241
imp 242 7
= 11 3
imp 243 244
imp 182 245
all 246
all 247
= 5 0
imp 249 53
= 149 13
imp 251 7
imp 148 252
imp 253 7
imp 254 7
all 255
imp 256 7
imp 249 7
imp 258 168
imp 161 259
imp 260 7
imp 257 261
imp 262 7
imp 263 7
imp 250 264
imp 265 7
imp 266 7
imp 54 267
imp 268 7
imp 269 7
all 270
imp 271 7
= 33 0
imp 273 183
= 149 28
imp 275 7
imp 221 276
imp 277 7
imp 278 7
all 279
imp 280 7
imp 273 7
imp 282 168
imp 161 283
imp 284 7
imp 281 285
imp 286 7
imp 287 7
imp 274 288
imp 289 7
imp 290 7
imp 184 291
imp 292 7
imp 293 7
all 294
imp 295 7
imp 296 244
imp 272 297
all 298
all 299
* 13 5
= 301 0
imp 302 53
* 150 13
= 149 304
imp 305 7
imp 148 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 302 7
imp 312 168
imp 161 313
imp 314 7
imp 311 315
imp 316 7
imp 317 7
imp 303 318
imp 319 7
imp 320 7
imp 54 321
imp 322 7
imp 323 7
all 324
imp 325 7
* 28 33
= 327 0
imp 328 183
* 5 28
= 149 330
imp 331 7
imp 221 332
imp 333 7
imp 334 7
all 335
imp 336 7
imp 328 7
imp 338 168
imp 161 339
imp 340 7
imp 337 341
imp 342 7
imp 343 7
imp 329 344
imp 345 7
imp 346 7
imp 184 347
imp 348 7
imp 349 7
all 350
imp 351 7
imp 352 244
imp 326 353
all 354
all 355
imp 300 356
imp 248 357
imp 46 358
imp 42 359
imp 37 360
imp 32 361
imp 26 362
all 363
all 364
all 365
all 366
all 367"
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
imp 231 89
all 1361
imp 1362 89
imp 1363 206
all 1364
imp 397 397
imp 102 1366
all 1367
imp 1368 89
imp 92 1369
imp 1370 89
imp 1371 89
imp 102 1372
imp 1373 89
all 1374
+ 69 1
= 1376 127
imp 1377 89
imp 532 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 361 1386
all 1387
all 1388
= 1 127
imp 1250 1390
+ 370 5
= 1392 142
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 532 1397
imp 1398 89
imp 602 1399
imp 1400 89
imp 1391 1401
imp 1402 89
imp 1380 1403
all 1404
all 1405
all 1406
all 1407
= 5 0
= 1 17
imp 1409 1410
+ 70 5
= 1412 127
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 349 1417
imp 1418 89
imp 332 1419
imp 1420 89
imp 1411 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
all 1426
all 1427
imp 525 397
imp 606 1429
all 1430
imp 1431 89
imp 397 1432
imp 1433 89
imp 1434 89
imp 525 1435
imp 1436 89
imp 606 397
imp 525 1438
all 1439
imp 1440 89
imp 525 1441
imp 1442 89
imp 1443 89
imp 397 1444
imp 1445 89
imp 1437 1446
all 1447
all 1448
all 1449
= 370 18
imp 1451 89
all 1452
imp 1453 89
imp 1454 1111
imp 374 1455
all 1456
all 1457
all 1458
imp 1454 374
imp 1111 1460
all 1461
all 1462
all 1463
+ 17 163
+ 0 370
= 1465 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 1107
all 1474
all 1475
* 285 5
+ 142 1477
+ 127 1300
= 1478 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
+ 127 1477
+ 17 1300
= 1487 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1478 1488
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1495 1502
imp 1486 1503
all 1504
all 1505
all 1506
all 1507
* 142 5
+ 127 1509
* 142 1
+ 17 1511
= 1510 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
+ 17 1509
+ 127 1511
= 1520 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1519 1528
all 1529
all 1530
all 1531
= 1511 127
imp 1533 89
all 1534
imp 1535 89
imp 1519 1495
imp 1536 1537
all 1538
all 1539
all 1540
all 1541
imp 1107 1473
all 1543
all 1544
imp 481 397
imp 606 1546
all 1547
imp 1548 89
imp 606 1549
imp 1550 89
imp 1551 89
imp 525 1552
imp 1553 89
imp 525 1546
all 1555
imp 1556 89
imp 606 1557
imp 1558 89
imp 1559 89
imp 397 1560
imp 1561 89
imp 1554 1562
imp 1486 1563
all 1564
all 1565
all 1566
all 1567
imp 1250 1409
= 7 142
imp 1570 89
all 1571
imp 1572 89
+ 462 1
= 1574 142
imp 1575 89
imp 1573 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 602 1581
imp 1582 89
imp 1569 1583
imp 1584 89
imp 1380 1585
all 1586
all 1587
all 1588
all 1589
imp 1409 206
imp 332 1383
imp 1592 89
imp 1591 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
all 1598
all 1599
= 769 285
imp 1601 89
all 1602
imp 1603 89
* 142 127
+ 1605 17
= 1606 285
imp 1607 89
imp 1604 1608
imp 1609 89
= 7 285
imp 1611 89
all 1612
imp 1613 89
+ 1509 1
= 1615 285
imp 1616 89
imp 1614 1617
imp 1618 89
= 127 5
= 17 1
imp 1621 89
imp 1620 1622
imp 1623 89
imp 1619 1624
imp 1610 1625
all 1626
all 1627
all 1628
all 1629
all 1630
all 1631
imp 1403 1380
imp 1585 1633
imp 602 1634
all 1635
all 1636
all 1637
all 1638
imp 1403 1377
imp 1585 1640
all 1641
all 1642
all 1643
all 1644
+ 142 370
= 1465 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1423 1653
all 1654
all 1655
all 1656
= 127 0
= 5 17
imp 1658 1659
= 184 142
imp 1661 89
all 1662
imp 1663 89
+ 1511 17
= 1665 127
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
imp 473 1672
imp 1673 89
imp 1660 1674
imp 1675 89
imp 481 1438
all 1677
imp 1678 89
imp 525 1679
imp 1680 89
imp 1681 89
imp 606 1682
imp 1683 89
imp 1562 1684
imp 1676 1685
all 1686
all 1687
all 1688
all 1689
imp 1437 89
all 1691
imp 1692 89
imp 488 1693
all 1694
all 1695
all 1696
all 1693
all 1698
imp 1107 1256
all 1700
all 1701
all 1702
= 370 285
imp 1704 89
all 1705
imp 1706 89
= 370 142
imp 1708 89
all 1709
imp 1710 89
= 59 621
imp 1712 89
all 1713
imp 1714 89
imp 481 606
imp 1715 1716
all 1717
imp 1718 89
imp 1711 1719
imp 1720 89
imp 1721 89
imp 1707 1722
imp 1723 89
* 17 285
= 59 1725
imp 1726 89
all 1727
imp 1728 89
* 17 142
= 59 1730
imp 1731 89
all 1732
imp 1733 89
* 17 127
= 59 1735
imp 1736 89
all 1737
imp 1738 89
imp 1734 1739
imp 1729 1740
imp 1724 1741
all 1742
all 1743
all 1744
all 1745
all 1746
imp 119 1107
all 1748
all 1749
imp 397 979
imp 525 1751
all 1752
= 55 17
imp 1754 89
all 1755
imp 1756 89
= 59 51
imp 1758 89
all 1759
imp 1760 89
imp 397 1761
imp 525 1762
all 1763
imp 1764 89
imp 97 1765
imp 1766 89
imp 1767 89
imp 1757 1768
imp 1769 89
imp 1753 1770
all 1771
all 1772
imp 525 979
imp 397 1774
all 1775
= 59 462
imp 1777 89
all 1778
imp 1779 89
imp 1780 525
imp 525 1780
imp 1782 89
imp 1781 1783
imp 1784 89
imp 1776 1785
all 1786
all 1787
all 1788
imp 606 979
imp 397 1790
all 1791
imp 1780 397
imp 397 1780
imp 1794 89
imp 1793 1795
imp 1796 89
imp 1792 1797
all 1798
all 1799
all 1800
= 250 127
imp 1802 89
all 1803
imp 1804 89
imp 979 89
imp 1806 1390
imp 606 1807
all 1808
imp 1809 89
imp 1805 1810
imp 1811 89
imp 374 89
imp 1111 89
imp 378 89
imp 1814 1815
imp 1813 1816
imp 1812 1817
all 1818
all 1819
all 1820
= 143 51
imp 1822 89
all 1823
imp 1824 89
imp 1825 1409
imp 1297 89
imp 1241 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
= 250 142
imp 1833 89
all 1834
imp 1835 89
= 1511 5
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1251 1841
imp 1836 1842
imp 1843 89
imp 1832 1844
imp 1845 89
imp 1846 89
imp 1569 1847
imp 1848 89
imp 1849 89
imp 1826 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
all 1858
all 1859
+ 285 1
= 1861 51
imp 1862 89
all 1863
imp 1864 89
imp 1865 1250
imp 1658 1250
imp 1197 1282
all 1868
all 1869
= 769 1202
imp 1871 89
all 1872
imp 1873 89
+ 1207 127
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 1882 89
imp 1870 1883
imp 1884 89
imp 1885 89
imp 265 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
* 1 17
= 1895 142
imp 1896 89
imp 1894 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1658 89
= 1300 17
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1903 1908
imp 1265 1909
imp 1910 89
imp 1902 1911
imp 1912 89
imp 1913 89
imp 1867 1914
imp 1915 89
imp 1916 89
imp 1866 1917
imp 1918 89
imp 1241 1297
imp 1919 1920
all 1921
all 1922
all 1923
all 1924
all 1925
all 1920
imp 1852 1927
all 1928
all 1929
all 1930
all 1931
imp 1852 1843
all 1933
all 1934
all 1935
all 1936
imp 1241 606
all 1938
imp 1852 1939
all 1940
all 1941
all 1942
all 1943
= 128 51
imp 1945 89
all 1946
imp 1947 89
imp 1948 1409
= 0 0
imp 1950 1409
= 64 0
imp 1952 89
imp 1056 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1950 89
imp 1959 1814
imp 1805 1960
imp 1961 89
imp 1958 1962
imp 1963 89
imp 1964 89
imp 1951 1965
imp 1966 89
imp 1967 89
imp 1949 1968
imp 1969 89
imp 1970 1409
all 1971
all 1972
all 1973
imp 1852 1826
all 1975
all 1976
all 1977
all 1978
+ 621 1
= 1980 51
imp 1981 89
all 1982
imp 1983 89
imp 1984 1658
= 142 0
imp 1986 1658
v n11
* 5 1988
s 1989
+ 1990 1
= 1991 291
imp 1992 89
all 1993
imp 1994 89
+ 296 1989
= 142 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
imp 284 2003
imp 1309 2004
all 2005
all 2006
imp 2007 1329
imp 2008 89
imp 2009 89
imp 265 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 1057 285
imp 2019 89
imp 2018 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
= 250 621
imp 2026 89
all 2027
imp 2028 89
imp 1986 89
* 621 1
= 2031 127
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2029 2037
imp 2038 89
imp 2025 2039
imp 2040 89
imp 2041 89
imp 1987 2042
imp 2043 89
imp 2044 89
imp 1985 2045
imp 2046 89
imp 1984 1409
imp 1986 1409
imp 1010 2004
all 2050
all 2051
imp 2052 1045
imp 2053 89
imp 2054 89
imp 265 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
= 64 285
imp 2064 89
imp 2063 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
= 2031 5
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2030 2075
imp 2029 2076
imp 2077 89
imp 2070 2078
imp 2079 89
imp 2080 89
imp 2049 2081
imp 2082 89
imp 2083 89
imp 2048 2084
imp 2085 89
imp 2086 1620
imp 2047 2087
all 2088
all 2089
all 2090
all 2091
all 2092
all 2093
imp 2086 89
all 2095
imp 2096 89
imp 2097 1410
all 2098
imp 1852 2099
all 2100
all 2101
all 2102
all 2103
= 250 628
imp 2105 89
all 2106
imp 2107 89
= 59 794
imp 2109 89
all 2110
imp 2111 89
= 1 628
imp 1806 2113
imp 2112 2114
all 2115
imp 2116 89
imp 2108 2117
imp 2118 89
= 285 0
imp 2120 89
+ 628 1
= 2122 51
imp 2123 89
all 2124
imp 2125 89
imp 2126 1658
imp 2120 1658
v n12
* 5 2129
s 2130
+ 2131 1
= 2132 291
imp 2133 89
all 2134
imp 2135 89
+ 296 2130
= 142 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 284 2144
imp 1309 2145
all 2146
all 2147
imp 2148 1329
imp 2149 89
imp 2150 89
imp 265 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 1895 621
imp 2160 89
imp 2159 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
* 628 1
= 2167 17
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2121 2172
imp 2108 2173
imp 2174 89
imp 2166 2175
imp 2176 89
imp 2177 89
imp 2128 2178
imp 2179 89
imp 2180 89
imp 2127 2181
imp 2182 89
imp 2126 1250
imp 1986 1250
imp 1197 2145
all 2186
all 2187
imp 2188 1883
imp 2189 89
imp 2190 89
imp 265 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 2065
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
= 2167 5
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2030 2209
imp 2108 2210
imp 2211 89
imp 2204 2212
imp 2213 89
imp 2214 89
imp 2185 2215
imp 2216 89
imp 2217 89
imp 2184 2218
imp 2219 89
+ 127 17
= 2221 0
imp 2126 2222
* 285 142
= 2224 0
imp 2225 2222
+ 827 794
= 184 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 2145
all 2232
all 2233
+ 628 621
s 2235
* 2236 5
s 2237
= 769 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 127
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2234 2252
imp 2253 89
imp 2254 89
imp 265 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
* 1 69
* 621 285
= 2264 2265
imp 2266 89
imp 2263 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2225 89
= 2167 69
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2273 2278
imp 2108 2279
imp 2280 89
imp 2272 2281
imp 2282 89
imp 2283 89
imp 2226 2284
imp 2285 89
imp 2286 89
imp 2223 2287
imp 2288 89
imp 2220 2289
imp 2183 2290
imp 2030 2291
imp 2121 2292
imp 2119 2293
all 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
imp 1409 89
imp 2225 1658
= 64 2265
imp 2304 89
imp 2159 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2273 2209
imp 2108 2311
imp 2312 89
imp 2310 2313
imp 2314 89
imp 2315 89
imp 2303 2316
imp 2317 89
imp 2318 89
imp 2127 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2120 1250
= 64 621
imp 2326 89
imp 2199 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2121 2209
imp 2108 2333
imp 2334 89
imp 2332 2335
imp 2336 89
imp 2337 89
imp 2325 2338
imp 2339 89
imp 2340 89
imp 2184 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2126 1409
imp 1010 2145
all 2348
all 2349
imp 2350 1045
imp 2351 89
imp 2352 89
imp 265 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 2065
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 2212
imp 2367 89
imp 2368 89
imp 2049 2369
imp 2370 89
imp 2371 89
imp 2347 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
= 17 8
imp 2377 2378
imp 2346 2379
imp 2324 2380
all 2381
all 2382
all 2383
imp 207 2384
imp 2302 2385
imp 1812 2386
all 2387
all 2388
all 2389
= 1 285
imp 1806 2391
imp 1715 2392
all 2393
imp 2394 89
imp 1265 2395
imp 2396 89
+ 794 1
= 2398 51
imp 2399 89
all 2400
imp 2401 89
imp 2402 1250
= 621 0
imp 2404 1250
v n13
* 5 2406
s 2407
+ 2408 1
= 2409 291
imp 2410 89
all 2411
imp 2412 89
+ 296 2407
= 142 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 284 2421
imp 1197 2422
all 2423
all 2424
imp 2425 1883
imp 2426 89
imp 2427 89
imp 265 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
= 64 628
imp 2437 89
imp 2436 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
= 250 794
imp 2444 89
all 2445
imp 2446 89
imp 2404 89
* 794 1
= 2449 5
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2447 2455
imp 2456 89
imp 2443 2457
imp 2458 89
imp 2459 89
imp 2405 2460
imp 2461 89
imp 2462 89
imp 2403 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2402 1409
imp 1010 2422
all 2470
all 2471
imp 2472 1045
imp 2473 89
imp 2474 89
imp 265 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 2065
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2030 2454
imp 2447 2489
imp 2490 89
imp 2488 2491
imp 2492 89
imp 2493 89
imp 2049 2494
imp 2495 89
imp 2496 89
imp 2469 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 119
imp 2468 2503
all 2504
all 2505
imp 2436 2327
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2121 2454
imp 2447 2512
imp 2513 89
imp 2511 2514
imp 2515 89
imp 2516 89
imp 2325 2517
imp 2518 89
imp 2519 89
imp 2403 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 1658 1409
= 64 142
imp 2527 89
imp 2483 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 1903 2454
imp 2447 2534
imp 2535 89
imp 2533 2536
imp 2537 89
imp 2538 89
imp 2526 2539
imp 2540 89
imp 2541 89
imp 2469 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 119
imp 2525 2548
all 2549
all 2550
= 2265 0
imp 2552 1250
* 628 621
= 64 2554
imp 2555 89
imp 2436 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2552 89
imp 2562 2454
imp 2447 2563
imp 2564 89
imp 2561 2565
imp 2566 89
imp 2567 89
imp 2553 2568
imp 2569 89
imp 2570 89
imp 2403 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
= 1605 0
imp 2577 1409
= 64 2224
imp 2579 89
imp 2483 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2577 89
imp 2586 2454
imp 2447 2587
imp 2588 89
imp 2585 2589
imp 2590 89
imp 2591 89
imp 2578 2592
imp 2593 89
imp 2594 89
imp 2469 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 119
imp 2576 2601
all 2602
all 2603
imp 2551 2604
imp 2506 2605
imp 361 2606
imp 332 2607
imp 602 2608
imp 473 2609
imp 2397 2610
all 2611
all 2612
all 2613
all 2614
all 2615
hyp
intro 2617
+ 827 1
= 2619 51
imp 2620 89
all 2621
imp 2622 89
imp 2623 1409
= 628 0
imp 2625 1409
v n14
* 5 2627
s 2628
+ 2629 1
= 2630 291
imp 2631 89
all 2632
imp 2633 89
+ 296 2628
= 142 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2634 2640
imp 2641 89
imp 284 2642
imp 1010 2643
all 2644
all 2645
imp 2646 1045
imp 2647 89
imp 2648 89
imp 265 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
= 64 794
imp 2658 89
imp 2657 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 250 827
imp 2665 89
all 2666
imp 2667 89
imp 2625 89
* 827 1
= 2670 5
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2668 2676
imp 2677 89
imp 2664 2678
imp 2679 89
imp 2680 89
imp 2626 2681
imp 2682 89
imp 2683 89
imp 2624 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
+ 1266 1
= 2692 51
imp 2693 89
all 2694
imp 2695 89
imp 2696 1409
v n15
* 5 2698
s 2699
+ 2700 1
= 2701 291
imp 2702 89
all 2703
imp 2704 89
+ 296 2699
= 142 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 284 2713
imp 1010 2714
all 2715
all 2716
imp 2717 1045
imp 2718 89
imp 2719 89
imp 265 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 1827
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
= 250 1266
imp 2734 89
all 2735
imp 2736 89
* 1266 1
= 2738 5
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 1251 2743
imp 2737 2744
imp 2745 89
imp 2733 2746
imp 2747 89
imp 2748 89
imp 1569 2749
imp 2750 89
imp 2751 89
imp 2697 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
spec 1859 621 2617
spec 2760 285 2761
imp 2728 2659
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2669 2743
imp 2737 2768
imp 2769 89
imp 2767 2770
imp 2771 89
imp 2772 89
imp 2626 2773
imp 2774 89
imp 2775 89
imp 2697 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
+ 1988 1
= 2784 51
imp 2785 89
all 2786
imp 2787 89
imp 2788 1409
v n16
* 5 2790
s 2791
+ 2792 1
= 2793 291
imp 2794 89
all 2795
imp 2796 89
+ 296 2791
= 142 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 284 2805
imp 1010 2806
all 2807
all 2808
imp 2809 1045
imp 2810 89
imp 2811 89
imp 265 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 1827
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
= 250 1988
imp 2826 89
all 2827
imp 2828 89
* 1988 1
= 2830 5
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 1251 2835
imp 2829 2836
imp 2837 89
imp 2825 2838
imp 2839 89
imp 2840 89
imp 1569 2841
imp 2842 89
imp 2843 89
imp 2789 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
spec 1859 628 2617
spec 2852 285 2853
= 127 17
imp 2820 2659
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2669 2835
imp 2829 2861
imp 2862 89
imp 2860 2863
imp 2864 89
imp 2865 89
imp 2626 2866
imp 2867 89
imp 2868 89
imp 2789 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
+ 2129 1
= 2877 51
imp 2878 89
all 2879
imp 2880 89
imp 2881 1409
v n17
* 5 2883
s 2884
+ 2885 1
= 2886 291
imp 2887 89
all 2888
imp 2889 89
+ 296 2884
= 142 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
imp 284 2898
imp 1010 2899
all 2900
all 2901
imp 2902 1045
imp 2903 89
imp 2904 89
imp 265 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 1827
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
= 250 2129
imp 2919 89
all 2920
imp 2921 89
* 2129 1
= 2923 5
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 1251 2928
imp 2922 2929
imp 2930 89
imp 2918 2931
imp 2932 89
imp 2933 89
imp 1569 2934
imp 2935 89
imp 2936 89
imp 2882 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
spec 1859 794 2617
spec 2945 285 2946
= 142 127
imp 2913 2659
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2669 2928
imp 2922 2954
imp 2955 89
imp 2953 2956
imp 2957 89
imp 2958 89
imp 2626 2959
imp 2960 89
imp 2961 89
imp 2882 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
+ 2406 1
= 2970 51
imp 2971 89
all 2972
imp 2973 89
imp 2974 1409
v n18
* 5 2976
s 2977
+ 2978 1
= 2979 291
imp 2980 89
all 2981
imp 2982 89
+ 296 2977
= 142 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2983 2989
imp 2990 89
imp 284 2991
imp 1010 2992
all 2993
all 2994
imp 2995 1045
imp 2996 89
imp 2997 89
imp 265 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 1827
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 250 2406
imp 3012 89
all 3013
imp 3014 89
* 2406 1
= 3016 5
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 1251 3021
imp 3015 3022
imp 3023 89
imp 3011 3024
imp 3025 89
imp 3026 89
imp 1569 3027
imp 3028 89
imp 3029 89
imp 2975 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
spec 1859 827 2617
spec 3038 285 3039
= 285 142
= 621 1
+ 142 127
= 3043 1
imp 2881 1250
= 794 0
imp 3046 1250
imp 1197 2899
all 3048
all 3049
imp 3050 1883
imp 3051 89
imp 3052 89
imp 265 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
= 64 827
imp 3062 89
imp 3061 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3046 89
imp 3069 2928
imp 2922 3070
imp 3071 89
imp 3068 3072
imp 3073 89
imp 3074 89
imp 3047 3075
imp 3076 89
imp 3077 89
imp 3045 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 2881 2120
* 794 628
= 3085 0
imp 3086 2120
= 184 1988
imp 3088 89
all 3089
imp 3090 89
imp 3091 2899
all 3092
all 3093
s 827
* 3095 5
s 3096
= 769 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 127
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
imp 3110 89
imp 3094 3111
imp 3112 89
imp 3113 89
imp 265 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
* 827 794
= 64 3123
imp 3124 89
imp 3122 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3086 89
imp 3131 2928
imp 2922 3132
imp 3133 89
imp 3130 3134
imp 3135 89
imp 3136 89
imp 3087 3137
imp 3138 89
imp 3139 89
imp 3084 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 2974 2404
= 3123 0
imp 3147 2404
= 184 2129
imp 3149 89
all 3150
imp 3151 89
imp 3152 2992
all 3153
all 3154
s 1266
* 3156 5
s 3157
= 769 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 127
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
imp 3155 3172
imp 3173 89
imp 3174 89
imp 265 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
* 1266 827
= 64 3184
imp 3185 89
imp 3183 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3147 89
imp 3192 3021
imp 3015 3193
imp 3194 89
imp 3191 3195
imp 3196 89
imp 3197 89
imp 3148 3198
imp 3199 89
imp 3200 89
imp 3146 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2974 1658
= 827 0
imp 3208 1658
imp 1309 2992
all 3210
all 3211
imp 3212 1329
imp 3213 89
imp 3214 89
imp 265 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 64 1266
imp 3224 89
imp 3223 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3208 89
imp 3231 3021
imp 3015 3232
imp 3233 89
imp 3230 3234
imp 3235 89
imp 3236 89
imp 3209 3237
imp 3238 89
imp 3239 89
imp 3207 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3046 1409
imp 3006 3063
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3069 3021
imp 3015 3252
imp 3253 89
imp 3251 3254
imp 3255 89
imp 3256 89
imp 3246 3257
imp 3258 89
imp 3259 89
imp 2975 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 285 25
imp 3265 3266
imp 3245 3267
imp 3206 3268
+ 2627 1
= 3270 51
imp 3271 89
all 3272
imp 3273 89
imp 3274 2625
= 3184 0
imp 3276 2625
= 184 2406
imp 3278 89
all 3279
imp 3280 89
v n19
* 5 3282
s 3283
+ 3284 1
= 3285 291
imp 3286 89
all 3287
imp 3288 89
+ 296 3283
= 142 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 284 3297
imp 3281 3298
all 3299
all 3300
s 1988
* 3302 5
s 3303
= 769 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 127
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3301 3318
imp 3319 89
imp 3320 89
imp 265 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
* 1988 1266
= 64 3330
imp 3331 89
imp 3329 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 250 2627
imp 3338 89
all 3339
imp 3340 89
imp 3276 89
* 2627 1
= 3343 5
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3342 3348
imp 3341 3349
imp 3350 89
imp 3337 3351
imp 3352 89
imp 3353 89
imp 3277 3354
imp 3355 89
imp 3356 89
imp 3275 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3274 1250
= 1266 0
imp 3364 1250
imp 1197 3298
all 3366
all 3367
imp 3368 1883
imp 3369 89
imp 3370 89
imp 265 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
= 64 1988
imp 3380 89
imp 3379 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3364 89
imp 3387 3348
imp 3341 3388
imp 3389 89
imp 3386 3390
imp 3391 89
imp 3392 89
imp 3365 3393
imp 3394 89
imp 3395 89
imp 3363 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3274 1409
imp 3208 1409
imp 1010 3298
all 3404
all 3405
imp 3406 1045
imp 3407 89
imp 3408 89
imp 265 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 3225
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3231 3348
imp 3341 3423
imp 3424 89
imp 3422 3425
imp 3426 89
imp 3427 89
imp 3403 3428
imp 3429 89
imp 3430 89
imp 3402 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
= 621 8
imp 3436 3437
imp 3401 3438
imp 3362 3439
all 3440
+ 2698 1
= 3442 51
imp 3443 89
all 3444
imp 3445 89
imp 3446 1658
= 3330 0
imp 3448 1658
v n20
* 5 3450
s 3451
+ 3452 1
= 3453 291
imp 3454 89
all 3455
imp 3456 89
+ 296 3451
= 142 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 284 3465
imp 1309 3466
all 3467
all 3468
imp 3469 1329
imp 3470 89
imp 3471 89
imp 265 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
* 2129 1988
= 64 3481
imp 3482 89
imp 3480 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
= 250 2698
imp 3489 89
all 3490
imp 3491 89
imp 3448 89
* 2698 1
= 3494 5
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3492 3500
imp 3501 89
imp 3488 3502
imp 3503 89
imp 3504 89
imp 3449 3505
imp 3506 89
imp 3507 89
imp 3447 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3446 1250
= 1988 0
imp 3515 1250
imp 1197 3466
all 3517
all 3518
imp 3519 1883
imp 3520 89
imp 3521 89
imp 265 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
= 64 2129
imp 3531 89
imp 3530 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3515 89
imp 3538 3499
imp 3492 3539
imp 3540 89
imp 3537 3541
imp 3542 89
imp 3543 89
imp 3516 3544
imp 3545 89
imp 3546 89
imp 3514 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3446 1409
imp 3364 1409
imp 1010 3466
all 3555
all 3556
imp 3557 1045
imp 3558 89
imp 3559 89
imp 265 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 3381
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3387 3499
imp 3492 3574
imp 3575 89
imp 3573 3576
imp 3577 89
imp 3578 89
imp 3554 3579
imp 3580 89
imp 3581 89
imp 3553 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 2378
imp 3552 3588
imp 3513 3589
all 3590
all 3591
= 59 2129
imp 3593 89
all 3594
imp 3595 89
= 1 1988
imp 1806 3597
imp 3596 3598
all 3599
imp 3600 89
imp 2829 3601
imp 3602 89
= 59 2406
imp 3604 89
all 3605
imp 3606 89
= 1 2129
imp 1806 3608
imp 3607 3609
all 3610
imp 3611 89
imp 2922 3612
imp 3613 89
+ 2790 1
= 3615 51
imp 3616 89
all 3617
imp 3618 89
imp 3619 1658
* 2129 142
= 3621 0
imp 3622 1658
v n21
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
imp 1309 3640
all 3641
all 3642
imp 3643 1329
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
* 2406 285
= 64 3655
imp 3656 89
imp 3654 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 250 2790
imp 3663 89
all 3664
imp 3665 89
imp 3622 89
* 2790 1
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
imp 3620 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3619 1250
= 2129 0
imp 3689 1250
imp 1197 3640
all 3691
all 3692
imp 3693 1883
imp 3694 89
imp 3695 89
imp 265 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 64 2406
imp 3705 89
imp 3704 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3689 89
imp 3712 3673
imp 3666 3713
imp 3714 89
imp 3711 3715
imp 3716 89
imp 3717 89
imp 3690 3718
imp 3719 89
imp 3720 89
imp 3688 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3619 1409
imp 1010 3640
all 3728
all 3729
imp 3730 1045
imp 3731 89
imp 3732 89
imp 265 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 2065
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 2030 3673
imp 3666 3747
imp 3748 89
imp 3746 3749
imp 3750 89
imp 3751 89
imp 2049 3752
imp 3753 89
imp 3754 89
imp 3727 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 2378
imp 3726 3761
imp 3687 3762
all 3763
all 3764
all 3765
imp 207 3766
imp 3069 3767
imp 3614 3768
= 59 2627
imp 3770 89
all 3771
imp 3772 89
= 1 2406
imp 1806 3774
imp 3773 3775
all 3776
imp 3777 89
imp 3015 3778
imp 3779 89
+ 2883 1
= 3781 51
imp 3782 89
all 3783
imp 3784 89
imp 3785 1658
v n22
* 5 3787
s 3788
+ 3789 1
= 3790 291
imp 3791 89
all 3792
imp 3793 89
+ 296 3788
= 142 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
imp 284 3802
imp 1309 3803
all 3804
all 3805
imp 3806 1329
imp 3807 89
imp 3808 89
imp 265 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 2305
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
= 250 2883
imp 3823 89
all 3824
imp 3825 89
* 2883 1
= 3827 5
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 2273 3832
imp 3826 3833
imp 3834 89
imp 3822 3835
imp 3836 89
imp 3837 89
imp 2303 3838
imp 3839 89
imp 3840 89
imp 3786 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3785 1250
imp 1197 3803
all 3848
all 3849
imp 3850 1883
imp 3851 89
imp 3852 89
imp 265 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 2327
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 2121 3832
imp 3826 3867
imp 3868 89
imp 3866 3869
imp 3870 89
imp 3871 89
imp 2325 3872
imp 3873 89
imp 3874 89
imp 3847 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3785 1409
imp 1010 3803
all 3882
all 3883
imp 3884 1045
imp 3885 89
imp 3886 89
imp 265 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 2065
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 2030 3832
imp 3826 3901
imp 3902 89
imp 3900 3903
imp 3904 89
imp 3905 89
imp 2049 3906
imp 3907 89
imp 3908 89
imp 3881 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 2378
imp 3880 3915
imp 3846 3916
all 3917
all 3918
all 3919
imp 207 3920
imp 2302 3921
imp 3780 3922
all 3923
spec 2389 1266 2617
spec 3924 628 3925
spec 3769 621 3926
mp 3603 3927 2617
= 0 628
= 328 794
imp 3930 89
all 3931
imp 3932 89
= 0 1
imp 3934 89
imp 361 3935
spec 204 0 2617
spec 3936 628 3937
mp 3933 3938 2617
= 1 794
refl 628
law 3941
subst 3940 628 0 2617 3942
mp 3929 3939 3943
intro 3944
mp 2669 3928 3945
= 0 621
= 328 628
imp 3948 89
all 3949
imp 3950 89
spec 3936 621 3937
mp 3951 3952 2617
refl 621
law 3954
subst 2113 621 0 2617 3955
mp 3947 3953 3956
intro 3957
mp 2448 3946 3958
spec 3592 142 3959
spec 3441 5 3960
spec 3269 1 3961
mp 3145 3962 2617
mp 3083 3963 2617
mp 2967 3964 2617
refl 142
law 3966
subst 2391 142 8 3965 3967
+ 1 127
= 3969 18
= 1 142
imp 2881 1986
imp 3364 1986
= 184 1266
imp 3974 89
all 3975
imp 3976 89
imp 3977 2899
all 3978
all 3979
s 794
* 3981 5
s 3982
= 769 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 127
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
imp 3996 89
imp 3980 3997
imp 3998 89
imp 3999 89
imp 265 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 3381
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3387 2928
imp 2922 4014
imp 4015 89
imp 4013 4016
imp 4017 89
imp 4018 89
imp 3973 4019
imp 4020 89
imp 4021 89
imp 3972 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 2974 2120
imp 3515 2120
imp 3091 2992
all 4030
all 4031
imp 4032 3111
imp 4033 89
imp 4034 89
imp 265 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 3532
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 3538 3021
imp 3015 4049
imp 4050 89
imp 4048 4051
imp 4052 89
imp 4053 89
imp 4029 4054
imp 4055 89
imp 4056 89
imp 4028 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 3006 3225
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 3234
imp 4068 89
imp 4069 89
imp 3403 4070
imp 4071 89
imp 4072 89
imp 2975 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
= 142 1
imp 4078 4079
imp 4062 4080
imp 3379 3706
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 3712 3348
imp 3341 4087
imp 4088 89
imp 4086 4089
imp 4090 89
imp 4091 89
imp 3690 4092
imp 4093 89
imp 4094 89
imp 3363 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 3417 3381
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 3390
imp 4106 89
imp 4107 89
imp 3554 4108
imp 4109 89
imp 4110 89
imp 3402 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 119
imp 4100 4117
all 4118
spec 4119 127 2617
spec 4081 5 4120
mp 4027 4121 2617
mp 3083 4122 2617
refl 127
law 4124
subst 3971 127 5 4123 4125
= 25 18
imp 2881 1658
imp 1309 2899
all 4129
all 4130
imp 4131 1329
imp 4132 89
imp 4133 89
imp 265 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 3225
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 3231 2928
imp 2922 4148
imp 4149 89
imp 4147 4150
imp 4151 89
imp 4152 89
imp 3209 4153
imp 4154 89
imp 4155 89
imp 4128 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 2974 1986
imp 3977 2992
all 4163
all 4164
imp 4165 3997
imp 4166 89
imp 4167 89
imp 265 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 3381
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 3387 3021
imp 3015 4182
imp 4183 89
imp 4181 4184
imp 4185 89
imp 4186 89
imp 3973 4187
imp 4188 89
imp 4189 89
imp 4162 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
= 127 1
imp 3265 4196
imp 4195 4197
imp 3379 3532
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 3538 3348
imp 3341 4204
imp 4205 89
imp 4203 4206
imp 4207 89
imp 4208 89
imp 3516 4209
imp 4210 89
imp 4211 89
imp 3363 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 3436 119
imp 4217 4218
all 4219
spec 4220 17 2617
spec 4198 1 4221
mp 4161 4222 2617
mp 2967 4223 2617
refl 17
law 4225
subst 1390 17 1 4224 4226
refl 8
law 4228
subst 4127 1 17 4227 4229
subst 3970 5 127 4126 4230
subst 3044 8 142 3968 4231
imp 2881 2404
imp 3276 2404
imp 3152 2899
all 4235
all 4236
imp 4237 3172
imp 4238 89
imp 4239 89
imp 265 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 3332
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 3342 2928
imp 2922 4254
imp 4255 89
imp 4253 4256
imp 4257 89
imp 4258 89
imp 4234 4259
imp 4260 89
imp 4261 89
imp 4233 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 2974 2625
imp 3448 2625
imp 3281 2992
all 4270
all 4271
imp 4272 3318
imp 4273 89
imp 4274 89
imp 265 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 3483
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 3493 3021
imp 3015 4289
imp 4290 89
imp 4288 4291
imp 4292 89
imp 4293 89
imp 4269 4294
imp 4295 89
imp 4296 89
imp 4268 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 3006 3381
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 4184
imp 4308 89
imp 4309 89
imp 3554 4310
imp 4311 89
imp 4312 89
imp 2975 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
= 621 143
imp 4318 4319
imp 4062 4320
imp 4302 4321
imp 3274 3046
= 3481 0
imp 4324 3046
= 184 2627
imp 4326 89
all 4327
imp 4328 89
imp 4329 3298
all 4330
all 4331
s 2129
* 4333 5
s 4334
= 769 4335
imp 4336 89
all 4337
imp 4338 89
* 1 4335
+ 4340 127
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4339 4346
imp 4347 89
imp 4348 89
imp 4332 4349
imp 4350 89
imp 4351 89
imp 265 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
* 2406 2129
= 64 4361
imp 4362 89
imp 4360 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4324 89
imp 4369 3348
imp 3341 4370
imp 4371 89
imp 4368 4372
imp 4373 89
imp 4374 89
imp 4325 4375
imp 4376 89
imp 4377 89
imp 4323 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 3515 1409
imp 3417 3532
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 4206
imp 4390 89
imp 4391 89
imp 4384 4392
imp 4393 89
imp 4394 89
imp 3402 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
= 628 8
imp 4400 4401
imp 4100 4402
imp 4383 4403
all 4404
= 4361 0
imp 4406 1658
* 2627 2406
= 64 4408
imp 4409 89
imp 3480 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4406 89
imp 4416 3499
imp 3492 4417
imp 4418 89
imp 4415 4419
imp 4420 89
imp 4421 89
imp 4407 4422
imp 4423 89
imp 4424 89
imp 3447 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
= 2406 0
imp 4431 1250
= 64 2627
imp 4433 89
imp 3530 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4431 89
imp 4440 3499
imp 3492 4441
imp 4442 89
imp 4439 4443
imp 4444 89
imp 4445 89
imp 4432 4446
imp 4447 89
imp 4448 89
imp 3514 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 3689 1409
imp 3568 3706
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 3712 3499
imp 3492 4461
imp 4462 89
imp 4460 4463
imp 4464 89
imp 4465 89
imp 4455 4466
imp 4467 89
imp 4468 89
imp 3553 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 2378
imp 4454 4475
imp 4430 4476
all 4477
all 4478
* 2627 142
= 4480 0
imp 4481 1658
* 2698 285
= 64 4483
imp 4484 89
imp 3654 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4481 89
imp 4491 3673
imp 3666 4492
imp 4493 89
imp 4490 4494
imp 4495 89
imp 4496 89
imp 4482 4497
imp 4498 89
imp 4499 89
imp 3620 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
= 2627 0
imp 4506 1250
= 64 2698
imp 4508 89
imp 3704 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4506 89
imp 4515 3673
imp 3666 4516
imp 4517 89
imp 4514 4518
imp 4519 89
imp 4520 89
imp 4507 4521
imp 4522 89
imp 4523 89
imp 3688 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 3761
imp 4505 4530
all 4531
all 4532
all 4533
imp 207 4534
imp 3387 4535
imp 3614 4536
spec 3924 827 3925
spec 4537 794 4538
mp 3603 4539 2617
= 0 827
= 328 1266
imp 4542 89
all 4543
imp 4544 89
spec 3936 827 3937
mp 4545 4546 2617
= 1 1266
refl 827
law 4549
subst 4548 827 0 2617 4550
mp 4541 4547 4551
intro 4552
mp 3231 4540 4553
= 0 794
= 328 827
imp 4556 89
all 4557
imp 4558 89
spec 3936 794 3937
mp 4559 4560 2617
= 1 827
refl 794
law 4563
subst 4562 794 0 2617 4564
mp 4555 4561 4565
intro 4566
mp 3069 4554 4567
spec 4479 285 4568
spec 4405 127 4569
spec 4322 17 4570
mp 4267 4571 2617
mp 4027 4572 2617
mp 4161 4573 2617
subst 3042 2221 142 4232 4574
mp 3041 2617 4575
intro 4576
gen 4577
mp 2969 3040 4578
intro 4579
dne 4580
mp 2948 2617 4581
intro 4582
gen 4583
mp 2876 2947 4584
intro 4585
dne 4586
mp 2855 2617 4587
intro 4588
gen 4589
mp 2783 2854 4590
intro 4591
dne 4592
mp 37 2617 4593
intro 4594
gen 4595
mp 2691 2762 4596
intro 4597
dne 4598
intro 4599
intro 4600
gen 4601
gen 4602
intro 4603
intro 4604
intro 4605
intro 4606
intro 4607
intro 4608
intro 4609
gen 4610
gen 4611
gen 4612
gen 4613
gen 4614
mp 2616 2618 4615
intro 4616
= 127 18
= 142 2221
imp 2623 2120
= 2554 0
imp 4621 2120
imp 3091 2643
all 4623
all 4624
imp 4625 3111
imp 4626 89
imp 4627 89
imp 265 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
= 64 3085
imp 4637 89
imp 4636 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4621 89
imp 4644 2675
imp 2668 4645
imp 4646 89
imp 4643 4647
imp 4648 89
imp 4649 89
imp 4622 4650
imp 4651 89
imp 4652 89
imp 4620 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 3086 1409
imp 2728 3125
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 3131 2743
imp 2737 4665
imp 4666 89
imp 4664 4667
imp 4668 89
imp 4669 89
imp 4659 4670
imp 4671 89
imp 4672 89
imp 2697 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
= 1 3043
imp 4678 4679
imp 2402 2222
imp 2552 2222
imp 2231 2422
all 4683
all 4684
imp 4685 2252
imp 4686 89
imp 4687 89
imp 265 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
= 2264 2554
imp 4697 89
imp 4696 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
= 2449 69
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 2562 4708
imp 2447 4709
imp 4710 89
imp 4703 4711
imp 4712 89
imp 4713 89
imp 4682 4714
imp 4715 89
imp 4716 89
imp 4681 4717
imp 4718 89
= 3043 0
imp 2623 4720
imp 4621 4720
+ 1266 827
= 184 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 2643
all 4728
all 4729
+ 794 628
s 4731
* 4732 5
s 4733
= 769 4734
imp 4735 89
all 4736
imp 4737 89
* 1 4734
+ 4739 127
= 17 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4738 4745
imp 4746 89
imp 4747 89
imp 4730 4748
imp 4749 89
imp 4750 89
imp 265 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 4638
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 4647
imp 4765 89
imp 4766 89
imp 4722 4767
imp 4768 89
imp 4769 89
imp 4721 4770
imp 4771 89
imp 3147 1409
imp 2820 3186
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 3192 2835
imp 2829 4779
imp 4780 89
imp 4778 4781
imp 4782 89
imp 4783 89
imp 4773 4784
imp 4785 89
imp 4786 89
imp 2789 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
+ 285 142
= 1 4793
imp 4792 4794
all 4795
imp 4772 4796
imp 3276 1409
imp 2913 3332
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 4256
imp 4804 89
imp 4805 89
imp 4798 4806
imp 4807 89
imp 4808 89
imp 2882 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 1410
all 4815
imp 4675 4816
all 4817
imp 3006 2065
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 2030 3021
imp 3015 4824
imp 4825 89
imp 4823 4826
imp 4827 89
imp 4828 89
imp 2049 4829
imp 4830 89
imp 4831 89
imp 2975 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 1410
all 4838
imp 2846 4839
all 4840
all 4841
spec 2103 628 2617
spec 4842 2265 4843
spec 4818 2221 4844
spec 4797 59 4845
imp 2402 1658
imp 2404 1658
imp 1309 2422
all 4849
all 4850
imp 4851 1329
imp 4852 89
imp 4853 89
imp 265 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
= 1895 628
imp 4863 89
imp 4862 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
= 2449 17
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 2448 4874
imp 2447 4875
imp 4876 89
imp 4869 4877
imp 4878 89
imp 4879 89
imp 4848 4880
imp 4881 89
imp 4882 89
imp 4847 4883
imp 4884 89
= 59 827
imp 4886 89
all 4887
imp 4888 89
imp 1806 3940
imp 4889 4890
all 4891
imp 4892 89
imp 2447 4893
imp 4894 89
= 59 1266
imp 4896 89
all 4897
imp 4898 89
imp 1806 4562
imp 4899 4900
all 4901
imp 4902 89
imp 2668 4903
imp 4904 89
imp 2623 1986
imp 2625 1986
imp 3977 2643
all 4908
all 4909
imp 4910 3997
imp 4911 89
imp 4912 89
imp 265 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
= 1057 794
imp 4922 89
imp 4921 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
= 2670 127
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 2669 4933
imp 2668 4934
imp 4935 89
imp 4928 4936
imp 4937 89
imp 4938 89
imp 4907 4939
imp 4940 89
imp 4941 89
imp 4906 4942
imp 4943 89
imp 2623 1658
imp 1309 2643
all 4946
all 4947
imp 4948 1329
imp 4949 89
imp 4950 89
imp 265 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 2438
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 2448 2675
imp 2668 4965
imp 4966 89
imp 4964 4967
imp 4968 89
imp 4969 89
imp 4848 4970
imp 4971 89
imp 4972 89
imp 4945 4973
imp 4974 89
* 1 163
= 4976 3085
imp 4977 89
imp 4759 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
= 2670 163
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4644 4988
imp 2668 4989
imp 4990 89
imp 4983 4991
imp 4992 89
imp 4993 89
imp 4722 4994
imp 4995 89
imp 4996 89
imp 4721 4997
imp 4998 89
imp 4975 4999
imp 4944 5000
imp 2448 5001
imp 2669 5002
imp 4905 5003
= 59 1988
imp 5005 89
all 5006
imp 5007 89
imp 1806 4548
imp 5008 5009
all 5010
imp 5011 89
imp 2737 5012
imp 5013 89
imp 2696 2120
imp 3046 2120
imp 3091 2714
all 5017
all 5018
imp 5019 3111
imp 5020 89
imp 5021 89
imp 265 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
= 1895 827
imp 5031 89
imp 5030 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
= 2738 17
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 3069 5042
imp 2737 5043
imp 5044 89
imp 5037 5045
imp 5046 89
imp 5047 89
imp 5016 5048
imp 5049 89
imp 5050 89
imp 5015 5051
imp 5052 89
imp 2696 1986
imp 3977 2714
all 5055
all 5056
imp 5057 3997
imp 5058 89
imp 5059 89
imp 265 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 2659
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 2770
imp 5074 89
imp 5075 89
imp 4907 5076
imp 5077 89
imp 5078 89
imp 5054 5079
imp 5080 89
= 4793 0
imp 2696 5082
imp 3086 5082
+ 1988 1266
= 184 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 2714
all 5090
all 5091
s 2227
* 5093 5
s 5094
= 769 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 127
= 17 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
imp 5108 89
imp 5092 5109
imp 5110 89
imp 5111 89
imp 265 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
= 2264 3123
imp 5121 89
imp 5120 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 2738 69
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 3131 5132
imp 2737 5133
imp 5134 89
imp 5127 5135
imp 5136 89
imp 5137 89
imp 5084 5138
imp 5139 89
imp 5140 89
imp 5083 5141
imp 5142 89
imp 5081 5143
imp 5053 5144
imp 2669 5145
imp 3069 5146
imp 5014 5147
all 5148
imp 2788 2404
imp 3208 2404
imp 3152 2806
all 5152
all 5153
imp 5154 3172
imp 5155 89
imp 5156 89
imp 265 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
= 1895 1266
imp 5166 89
imp 5165 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
= 2830 17
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 3231 5177
imp 2829 5178
imp 5179 89
imp 5172 5180
imp 5181 89
imp 5182 89
imp 5151 5183
imp 5184 89
imp 5185 89
imp 5150 5186
imp 5187 89
imp 2788 1250
imp 1197 2806
all 5190
all 5191
imp 5192 1883
imp 5193 89
imp 5194 89
imp 265 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 3063
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 3069 2835
imp 2829 5209
imp 5210 89
imp 5208 5211
imp 5212 89
imp 5213 89
imp 3047 5214
imp 5215 89
imp 5216 89
imp 5189 5217
imp 5218 89
+ 621 17
= 5220 0
imp 2788 5221
imp 3147 5221
+ 2129 794
= 184 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 2806
all 5229
all 5230
+ 1266 621
s 5232
* 5233 5
s 5234
= 769 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 127
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
imp 5248 89
imp 5231 5249
imp 5250 89
imp 5251 89
imp 265 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
= 2264 3184
imp 5261 89
imp 5260 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
= 2830 69
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 3192 5272
imp 2829 5273
imp 5274 89
imp 5267 5275
imp 5276 89
imp 5277 89
imp 5223 5278
imp 5279 89
imp 5280 89
imp 5222 5281
imp 5282 89
imp 5219 5283
imp 5188 5284
imp 3069 5285
imp 3231 5286
imp 3603 5287
all 5288
all 5289
imp 3364 1658
= 1895 1988
imp 5292 89
imp 4142 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
= 2923 17
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 3387 5303
imp 2922 5304
imp 5305 89
imp 5298 5306
imp 5307 89
imp 5308 89
imp 5291 5309
imp 5310 89
imp 5311 89
imp 4128 5312
imp 5313 89
imp 3208 1250
imp 3061 3225
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 4150
imp 5321 89
imp 5322 89
imp 5315 5323
imp 5324 89
imp 5325 89
imp 3045 5326
imp 5327 89
imp 2881 2222
imp 3276 2222
imp 2231 2899
all 5331
all 5332
imp 5333 2252
imp 5334 89
imp 5335 89
imp 265 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
= 2264 3330
imp 5345 89
imp 5344 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
= 2923 69
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 3342 5356
imp 2922 5357
imp 5358 89
imp 5351 5359
imp 5360 89
imp 5361 89
imp 5330 5362
imp 5363 89
imp 5364 89
imp 5329 5365
imp 5366 89
imp 5328 5367
imp 5314 5368
imp 3231 5369
imp 3387 5370
imp 3614 5371
all 5372
all 5373
all 5374
imp 3515 1658
= 1895 2129
imp 5377 89
imp 3223 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
= 3016 17
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 3538 5388
imp 3015 5389
imp 5390 89
imp 5383 5391
imp 5392 89
imp 5393 89
imp 5376 5394
imp 5395 89
imp 5396 89
imp 3207 5397
imp 5398 89
imp 2974 1250
imp 1197 2992
all 5401
all 5402
imp 5403 1883
imp 5404 89
imp 5405 89
imp 265 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 2065
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 4826
imp 5420 89
imp 5421 89
imp 2185 5422
imp 5423 89
imp 5424 89
imp 5400 5425
imp 5426 89
imp 2974 2222
* 1988 142
= 5429 0
imp 5430 2222
imp 2231 2992
all 5432
all 5433
imp 5434 2252
imp 5435 89
imp 5436 89
imp 265 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
* 2129 285
= 2264 5446
imp 5447 89
imp 5445 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5430 89
= 3016 69
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5454 5459
imp 3015 5460
imp 5461 89
imp 5453 5462
imp 5463 89
imp 5464 89
imp 5431 5465
imp 5466 89
imp 5467 89
imp 5428 5468
imp 5469 89
imp 5427 5470
imp 5399 5471
imp 2030 5472
imp 3538 5473
imp 3780 5474
all 5475
all 5476
all 5477
all 5478
= 59 2698
imp 5480 89
all 5481
imp 5482 89
= 1 2627
imp 1806 5484
imp 5483 5485
all 5486
imp 5487 89
imp 3341 5488
imp 5489 89
imp 3274 1658
imp 1309 3298
all 5492
all 5493
imp 5494 1329
imp 5495 89
imp 5496 89
imp 265 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 2161
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
= 3343 17
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 2121 5515
imp 3341 5516
imp 5517 89
imp 5510 5518
imp 5519 89
imp 5520 89
imp 2128 5521
imp 5522 89
imp 5523 89
imp 5491 5524
imp 5525 89
imp 3379 2065
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 2030 3348
imp 3341 5532
imp 5533 89
imp 5531 5534
imp 5535 89
imp 5536 89
imp 2185 5537
imp 5538 89
imp 5539 89
imp 3363 5540
imp 5541 89
imp 3274 2222
imp 2231 3298
all 5544
all 5545
imp 5546 2252
imp 5547 89
imp 5548 89
imp 265 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 2267
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
= 3343 69
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 2273 5567
imp 3341 5568
imp 5569 89
imp 5562 5570
imp 5571 89
imp 5572 89
imp 2226 5573
imp 5574 89
imp 5575 89
imp 5543 5576
imp 5577 89
imp 5542 5578
imp 5526 5579
imp 2030 5580
imp 2121 5581
imp 5490 5582
all 5583
all 5584
all 5585
all 5586
all 5587
spec 2300 628 2617
spec 5588 621 5589
spec 5479 285 5590
spec 5375 127 5591
spec 5290 17 5592
spec 5149 5 5593
spec 5004 1 5594
mp 4895 5595 2617
mp 2448 5596 2617
mp 2121 5597 2617
mp 4885 5598 2617
mp 2522 5599 2617
mp 4719 4846 5600
spec 4680 142 5601
mp 4658 5602 2617
mp 4619 2617 5603
intro 5604
gen 5605
mp 2524 2617 5606
intro 5607
dne 5608
mp 4618 2617 5609
intro 5610
gen 5611
mp 2345 2617 5612
intro 5613
dne 5614
intro 5615
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
intro 5621
intro 5622
intro 5623
gen 5624
gen 5625
gen 5626
mp 2390 4617 5627
intro 5628
imp 2402 4720
imp 2552 4720
imp 4727 2422
all 5632
all 5633
imp 5634 4748
imp 5635 89
imp 5636 89
imp 265 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
* 1 462
= 5646 2554
imp 5647 89
imp 5645 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
= 2449 462
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 2562 5658
imp 2447 5659
imp 5660 89
imp 5653 5661
imp 5662 89
imp 5663 89
imp 5631 5664
imp 5665 89
imp 5666 89
imp 5630 5667
imp 5668 89
imp 4862 2161
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 2121 4874
imp 2447 5675
imp 5676 89
imp 5674 5677
imp 5678 89
imp 5679 89
imp 2128 5680
imp 5681 89
imp 5682 89
imp 4847 5683
imp 5684 89
imp 2623 5082
imp 4621 5082
imp 5089 2643
all 5688
all 5689
imp 5690 5109
imp 5691 89
imp 5692 89
imp 265 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
* 1 1605
= 5702 3085
imp 5703 89
imp 5701 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
= 2670 1605
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 4644 5714
imp 2668 5715
imp 5716 89
imp 5709 5717
imp 5718 89
imp 5719 89
imp 5687 5720
imp 5721 89
imp 5722 89
imp 5686 5723
imp 5724 89
= 250 51
imp 5726 89
all 5727
imp 5728 89
spec 196 51 2617
= 2692 5
imp 5731 89
all 5732
imp 5733 89
= 250 5
imp 5735 89
all 5736
imp 5737 89
imp 5734 5738
imp 2737 5739
= 250 17
imp 5741 89
all 5742
imp 5743 89
imp 123 5738
imp 5744 5745
all 5746
spec 140 249 2617
spec 5747 794 5748
spec 5740 51 5749
mp 2668 2617 2617
intro 5751
intro 5752
mp 4904 2617 5753
intro 5754
dne 5755
mp 2668 5750 5756
mp 2623 5757 2617
mp 5729 5730 5758
intro 5759
dne 5760
intro 5761
mp 5686 2617 5762
= 0 2554
= 328 3085
imp 5765 89
all 5766
imp 5767 89
spec 3936 2554 3937
* 827 5
= 328 5770
imp 5771 89
all 5772
imp 5773 89
imp 361 5774
imp 4559 5775
spec 368 628 2617
spec 5776 621 5777
imp 3929 89
= 2 794
imp 5780 89
all 5781
imp 5782 89
imp 3935 361
imp 112 5784
spec 225 0 2617
spec 5785 628 5786
spec 112 628 2617
mp 5783 5787 5788
refl 0
law 5790
subst 206 0 628 2617 5791
mp 2625 2617 5792
intro 5793
mp 5779 5789 5794
mp 3933 5778 5795
imp 3947 89
= 2 628
imp 5798 89
all 5799
imp 5800 89
spec 5785 621 5786
spec 112 621 2617
mp 5801 5802 5803
subst 206 0 621 2617 5791
mp 2404 2617 5805
intro 5806
mp 5797 5804 5807
mp 3951 5796 5808
mp 5768 5769 5809
= 1 3085
refl 2554
law 5812
subst 5811 2554 0 2617 5813
mp 5764 5810 5814
intro 5815
mp 4621 5816 2617
intro 5817
dne 5818
intro 5819
mp 5687 2617 5820
s 1605
+ 5822 1
= 5823 4734
imp 5824 89
all 5825
imp 5826 89
+ 4739 1605
= 17 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5827 5833
imp 5834 89
imp 5835 89
imp 5634 5836
imp 5837 89
imp 5838 89
imp 265 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
* 59 462
= 5848 2554
imp 5849 89
imp 5847 5850
imp 5851 89
spec 5707 59 2617
= 1157 5095
imp 5854 89
all 5855
imp 5856 89
+ 5100 1155
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
imp 5865 89
imp 5690 5866
imp 5867 89
imp 5868 89
imp 265 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 4921 5877
imp 787 2714
all 5879
all 5880
imp 5881 881
imp 5882 89
imp 5883 89
imp 265 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
+ 2129 621
= 184 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 2714
all 5898
all 5899
* 621 127
s 5901
+ 5902 1
+ 1266 142
s 5904
* 5905 5
s 5906
= 5903 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 5901
= 17 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
imp 5920 89
imp 5900 5921
imp 5922 89
imp 5923 89
imp 265 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5892 5932
all 5933
imp 3977 2422
all 5935
all 5936
= 323 3983
imp 5938 89
all 5939
imp 5940 89
+ 3988 142
= 17 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5949 89
imp 5937 5950
imp 5951 89
imp 5952 89
imp 265 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 787 2806
all 5962
all 5963
imp 5964 881
imp 5965 89
imp 5966 89
imp 265 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
+ 2406 621
= 184 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 2806
all 5981
all 5982
+ 1988 142
s 5984
* 5985 5
s 5986
= 1157 5987
imp 5988 89
all 5989
imp 5990 89
* 1 5987
+ 5992 1155
= 17 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5991 5998
imp 5999 89
imp 6000 89
imp 5983 6001
imp 6002 89
imp 6003 89
imp 265 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 5975 6012
all 6013
all 6014
imp 4636 6015
imp 787 2899
all 6017
all 6018
imp 6019 881
imp 6020 89
imp 6021 89
imp 265 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 1151 2899
all 6031
all 6032
imp 6033 1175
imp 6034 89
imp 6035 89
imp 265 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6030 6044
all 6045
all 6046
imp 5892 6047
all 6048
spec 1192 794 2617
spec 6049 285 6050
spec 6016 5 6051
mp 5961 6052 2617
spec 5934 142 6053
spec 5878 1 6054
mp 4862 6055 2617
mp 5847 2617 6056
* 69 1605
= 6058 1
* 5 127
* 6060 1895
* 1730 6060
= 6062 1
* 628 1895
* 794 6060
= 6065 2449
refl 6064
law 6067
subst 6066 1895 621 2617 6068
* 1 6060
= 6062 6070
refl 6061
law 6072
subst 6071 6060 628 2617 6073
subst 6063 6064 2554 6069 6074
* 5 1735
* 1 6076
= 1 6062
* 1 1735
* 5 6079
* 127 142
* 5 6081
* 17 6082
= 6083 1
* 64 1735
* 5 17
* 6086 1
* 5 70
= 6087 6088
spec 86 1 2617
spec 85 5 6090
spec 6089 1735 6091
* 59 1735
* 69 6081
* 1 6081
= 6094 6095
= 70 1895
spec 66 5 2617
spec 6097 1 6098
refl 6093
law 6100
subst 6096 59 64 6099 6101
= 1 6094
* 163 1
* 127 59
= 6104 6105
all 6106
spec 86 5 2617
spec 6107 1 6108
spec 84 1735 6109
subst 6103 6093 6080 6110 6101
subst 6084 6093 6085 6102 6111
subst 6084 6085 6077 6092 6112
* 127 1895
* 5 6114
* 142 6060
* 17 6116
= 6117 70
= 6116 1
* 5 1605
= 6120 59
* 1 142
= 1511 6122
spec 66 127 2617
spec 6123 17 6124
refl 5646
law 6126
subst 6121 462 1735 6125 6127
* 1057 17
* 5 142
* 6130 1
* 5 1511
= 6131 6132
spec 85 127 6090
spec 6133 17 6134
* 370 17
* 1509 127
= 6137 1057
spec 6123 1 6124
refl 6136
law 6140
subst 6138 370 1057 6139 6141
= 1 6137
* 1509 1
* 142 59
= 6144 6145
* 1477 1
* 285 59
= 6147 6148
all 6149
spec 86 127 2617
spec 6150 1 6151
spec 6146 17 6152
subst 6143 6136 6114 6153 6141
subst 6119 6136 6129 6142 6154
subst 6119 6129 5646 6135 6155
subst 6119 5646 6079 6128 6156
refl 6115
law 6158
subst 6118 6114 6079 6157 6159
* 1730 1
* 17 1511
= 6161 6162
spec 6107 127 6108
spec 6163 1895 6164
subst 6063 6115 6080 6160 6165
subst 6063 6080 6077 6113 6166
subst 6078 6061 6077 6167 6073
* 64 462
* 6086 1605
= 6170 6087
refl 6169
law 6172
subst 6171 462 1735 6125 6173
= 6058 5702
refl 5848
law 6176
subst 6175 59 64 6099 6177
subst 6059 6169 6085 6174 6178
subst 6059 6085 6077 6092 6179
subst 6059 6077 6061 6168 6180
subst 6059 6061 2554 6075 6181
mp 5849 6057 6182
intro 6183
mp 5852 5853 6184
intro 6185
mp 5709 2617 6186
= 2670 142
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
= 2738 285
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
= 2738 1477
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 2743 6202
imp 6197 6203
imp 5014 6204
imp 2835 5272
imp 5177 6206
imp 3603 6207
all 6208
spec 1820 794 2617
spec 6209 127 6210
spec 6205 17 6211
mp 4905 6212 2617
imp 2625 2120
= 6122 794
imp 6215 89
imp 4636 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 2669 6192
imp 2668 6222
imp 6223 89
imp 6221 6224
imp 6225 89
imp 6226 89
imp 6214 6227
imp 6228 89
imp 6229 89
imp 4620 6230
imp 6231 89
imp 2696 2404
imp 3046 2404
imp 3152 2714
all 6235
all 6236
imp 6237 3172
imp 6238 89
imp 6239 89
imp 265 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 3063
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 3069 2743
imp 2737 6254
imp 6255 89
imp 6253 6256
imp 6257 89
imp 6258 89
imp 6234 6259
imp 6260 89
imp 6261 89
imp 6233 6262
imp 6263 89
imp 6264 6255
imp 2820 3225
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 3231 2835
imp 2829 6271
imp 6272 89
imp 6270 6273
imp 6274 89
imp 6275 89
imp 3403 6276
imp 6277 89
imp 6278 89
imp 2789 6279
imp 6280 89
imp 6281 6272
all 6282
imp 2939 2930
all 6284
all 6285
spec 1936 794 2617
spec 6286 628 6287
spec 6283 285 6288
spec 6265 127 6289
mp 6232 6290 2617
mp 2668 6291 5756
mp 2669 6292 2617
mp 6192 6213 6293
imp 2404 1986
= 1057 628
imp 6296 89
imp 4921 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 2448 4933
imp 2668 6303
imp 6304 89
imp 6302 6305
imp 6306 89
imp 6307 89
imp 6295 6308
imp 6309 89
imp 6310 89
imp 4906 6311
imp 6312 89
imp 5030 2659
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 2770
imp 6319 89
imp 6320 89
imp 6214 6321
imp 6322 89
imp 6323 89
imp 5015 6324
imp 6325 89
imp 6326 2769
imp 2820 3063
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 5211
imp 6333 89
imp 6334 89
imp 3246 6335
imp 6336 89
imp 6337 89
imp 2789 6338
imp 6339 89
imp 6340 5210
all 6341
spec 6286 621 6287
spec 6342 142 6343
spec 6327 17 6344
mp 6313 6345 2617
mp 2668 6346 5756
mp 2448 6347 2617
mp 4933 6294 6348
intro 6349
intro 6350
mp 5716 6187 6351
intro 6352
mp 5719 5821 6353
intro 6354
mp 5722 5763 6355
intro 6356
intro 6357
mp 2160 2617 2617
intro 6359
intro 6360
mp 5670 2617 6361
intro 6362
dne 6363
mp 2160 6358 6364
intro 6365
mp 4862 2617 2617
intro 6367
intro 6368
mp 5670 2617 6369
intro 6370
dne 6371
mp 4862 6366 6372
intro 6373
mp 5671 6374 2617
mp 5725 2617 6375
intro 6376
gen 6377
mp 5673 2617 6378
intro 6379
dne 6380
intro 6381
mp 5676 2617 2617
intro 6383
intro 6384
mp 5678 2617 6385
intro 6386
dne 6387
mp 5676 6382 6388
intro 6389
mp 5674 2617 2617
intro 6391
intro 6392
mp 5678 2617 6393
intro 6394
dne 6395
mp 5674 6390 6396
intro 6397
mp 5679 2617 2617
intro 6399
intro 6400
mp 5681 2617 6401
intro 6402
dne 6403
mp 5679 6398 6404
intro 6405
mp 2128 2617 2617
intro 6407
intro 6408
mp 5681 2617 6409
intro 6410
dne 6411
mp 2128 6406 6412
intro 6413
mp 5682 2617 2617
intro 6415
intro 6416
mp 5684 2617 6417
intro 6418
dne 6419
mp 5682 6414 6420
intro 6421
mp 4847 2617 2617
intro 6423
intro 6424
mp 5684 2617 6425
intro 6426
dne 6427
mp 4847 6422 6428
intro 6429
mp 5685 6430 2617
intro 6431
mp 2162 2617 6361
intro 6433
dne 6434
mp 2160 6432 6435
intro 6436
mp 2159 2617 2617
intro 6438
intro 6439
mp 2162 2617 6440
intro 6441
dne 6442
mp 2159 6437 6443
intro 6444
mp 2163 6445 2617
mp 5669 2617 6446
intro 6447
gen 6448
mp 2165 2617 6449
intro 6450
dne 6451
intro 6452
mp 2174 2617 2617
intro 6454
intro 6455
mp 2176 2617 6456
intro 6457
dne 6458
mp 2174 6453 6459
intro 6460
mp 2166 2617 2617
intro 6462
intro 6463
mp 2176 2617 6464
intro 6465
dne 6466
mp 2166 6461 6467
intro 6468
mp 2177 2617 2617
intro 6470
intro 6471
mp 2179 2617 6472
intro 6473
dne 6474
mp 2177 6469 6475
intro 6476
mp 2179 2617 6409
intro 6478
dne 6479
mp 2128 6477 6480
intro 6481
mp 2180 2617 2617
intro 6483
intro 6484
mp 2182 2617 6485
intro 6486
dne 6487
mp 2180 6482 6488
intro 6489
mp 2127 2617 2617
intro 6491
intro 6492
mp 2182 2617 6493
intro 6494
dne 6495
mp 2127 6490 6496
intro 6497
mp 2183 6498 2617
intro 6499
intro 6500
intro 6501
intro 6502
intro 6503
gen 6504
gen 6505
gen 6506
gen 6507
gen 6508
gen 6509
gen 6510
mp 2301 5629 6511
intro 6512
= 5 127
imp 2199 2161
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 2175
imp 6520 89
imp 6521 89
imp 2325 6522
imp 6523 89
imp 6524 89
imp 2184 6525
imp 6526 89
imp 2126 1986
imp 2120 1986
imp 3977 2145
all 6530
all 6531
imp 6532 3997
imp 6533 89
imp 6534 89
imp 265 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 2327
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 2335
imp 6549 89
imp 6550 89
imp 6529 6551
imp 6552 89
imp 6553 89
imp 6528 6554
imp 6555 89
= 17 142
imp 6556 6557
imp 6527 6558
imp 4862 6297
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
= 2449 127
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 2448 6569
imp 2447 6570
imp 6571 89
imp 6564 6572
imp 6573 89
imp 6574 89
imp 4848 6575
imp 6576 89
imp 6577 89
imp 4847 6578
imp 6579 89
imp 2404 1409
imp 2483 2438
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 2457
imp 6587 89
imp 6588 89
imp 6581 6589
imp 6590 89
imp 6591 89
imp 2469 6592
imp 6593 89
imp 6594 1620
imp 6580 6595
all 6596
= 142 5
imp 2686 6598
imp 4944 6599
all 6600
all 6601
imp 2696 1658
imp 3046 1658
imp 1309 2714
all 6605
all 6606
imp 6607 1329
imp 6608 89
imp 6609 89
imp 265 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
= 1057 827
imp 6619 89
imp 6618 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
= 2738 127
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 3069 6630
imp 2737 6631
imp 6632 89
imp 6625 6633
imp 6634 89
imp 6635 89
imp 6604 6636
imp 6637 89
imp 6638 89
imp 6603 6639
imp 6640 89
imp 2728 3063
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 6256
imp 6647 89
imp 6648 89
imp 3246 6649
imp 6650 89
imp 6651 89
imp 2697 6652
imp 6653 89
imp 6654 1620
imp 6641 6655
all 6656
all 6657
all 6658
imp 2788 1658
imp 1309 2806
all 6661
all 6662
imp 6663 1329
imp 6664 89
imp 6665 89
imp 265 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 2020
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
= 2830 127
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 2030 6684
imp 2829 6685
imp 6686 89
imp 6679 6687
imp 6688 89
imp 6689 89
imp 1987 6690
imp 6691 89
imp 6692 89
imp 6660 6693
imp 6694 89
imp 2820 2065
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 2030 2835
imp 2829 6701
imp 6702 89
imp 6700 6703
imp 6704 89
imp 6705 89
imp 2049 6706
imp 6707 89
imp 6708 89
imp 2789 6709
imp 6710 89
imp 6711 1620
imp 6695 6712
all 6713
all 6714
all 6715
all 6716
spec 2093 285 2617
spec 6717 142 6718
spec 6659 5 6719
spec 6602 1 6720
spec 6597 127 6721
spec 6559 17 6722
mp 2086 6723 2617
mp 2047 6724 2617
mp 6514 2617 6725
intro 6726
gen 6727
mp 2096 2617 6728
intro 6729
dne 6730
intro 6731
gen 6732
intro 6733
gen 6734
gen 6735
gen 6736
gen 6737
mp 2104 6513 6738
intro 6739
imp 1984 89
= 25 142
imp 6742 89
all 6743
imp 6744 89
= 1861 5
imp 6746 89
all 6747
imp 6748 89
= 8 285
imp 6750 89
all 6751
imp 6752 89
imp 6753 4079
imp 6749 6754
spec 229 127 2617
spec 6755 5 6756
imp 2018 1715
all 6758
imp 6759 1346
imp 1346 6759
imp 6761 89
imp 6760 6762
imp 2063 2064
all 6764
imp 2199 2326
all 6766
= 59 628
imp 6768 89
all 6769
imp 6770 89
imp 6543 6771
all 6772
= 1861 127
imp 6774 89
all 6775
imp 6776 89
imp 6773 6777
imp 6777 6773
imp 6779 89
imp 6778 6780
imp 6781 89
imp 2209 6782
imp 6767 6783
imp 2121 6784
imp 2108 6785
imp 2483 2437
all 6787
imp 3091 2422
all 6789
all 6790
imp 6791 3111
imp 6792 89
imp 6793 89
imp 265 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 2112
all 6803
= 1980 17
imp 6805 89
all 6806
imp 6807 89
imp 6804 6808
imp 6808 6804
imp 6810 89
imp 6809 6811
imp 6812 89
imp 2454 6813
imp 6788 6814
imp 2448 6815
imp 2447 6816
all 6817
imp 2657 1297
all 6819
imp 3152 2643
all 6821
all 6822
imp 6823 3172
imp 6824 89
imp 6825 89
imp 265 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 606
all 6835
= 2122 17
imp 6837 89
all 6838
imp 6839 89
imp 6836 6840
imp 6840 6836
imp 6842 89
imp 6841 6843
imp 6844 89
imp 2675 6845
imp 6820 6846
imp 1251 6847
imp 2668 6848
all 6849
all 6850
imp 2728 1297
all 6852
imp 6618 606
all 6854
imp 6855 1346
imp 1346 6855
imp 6857 89
imp 6856 6858
imp 6859 89
imp 2743 6860
imp 6853 6861
imp 1251 6862
imp 2737 6863
all 6864
all 6865
all 6866
spec 1359 285 2617
spec 6867 127 6868
spec 6851 142 6869
spec 6818 5 6870
spec 6786 1 6871
= 2122 5
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
= 7 628
imp 6878 89
all 6879
imp 6880 89
imp 6877 6881
spec 351 285 2617
spec 6882 51 6883
mp 6741 6884 2617
mp 2029 6872 6885
mp 2030 6886 2617
imp 2343 6767
imp 6594 6788
all 6889
imp 2657 1827
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 1251 2675
imp 2668 6896
imp 6897 89
imp 6895 6898
imp 6899 89
imp 6900 89
imp 1569 6901
imp 6902 89
imp 6903 89
imp 2624 6904
imp 6905 89
imp 6906 6820
all 6907
all 6908
spec 1931 285 2617
spec 6909 142 6910
spec 6890 5 6911
spec 6888 1 6912
mp 2086 6913 2617
mp 6765 6887 6914
imp 2343 2334
imp 6594 2456
all 6917
imp 6906 6897
all 6919
all 6920
spec 1936 285 2617
spec 6921 142 6922
spec 6918 5 6923
spec 6916 1 6924
mp 2086 6925 2617
mp 2029 6926 6885
mp 2030 6927 2617
mp 2075 6915 6928
mp 6760 2617 2617
intro 6930
intro 6931
mp 6763 6929 6932
intro 6933
dne 6934
imp 6556 6773
imp 2483 2112
all 6937
imp 6594 6938
all 6939
imp 2657 606
all 6941
imp 6906 6942
all 6943
all 6944
spec 1943 285 2617
spec 6945 142 6946
spec 6940 127 6947
spec 6936 17 6948
mp 2047 6949 2617
mp 6759 6935 6950
mp 1346 6757 6951
imp 2063 1715
all 6953
imp 6954 6745
imp 6745 6954
imp 6956 89
imp 6955 6957
imp 2018 2019
all 6959
imp 6543 2326
all 6961
imp 2199 6771
all 6963
= 128 285
imp 6965 89
all 6966
imp 6967 89
imp 6964 6968
imp 6968 6964
imp 6970 89
imp 6969 6971
imp 6972 89
imp 2209 6973
imp 6962 6974
imp 2121 6975
imp 2108 6976
imp 4862 2112
all 6978
imp 6979 1346
imp 1346 6979
imp 6981 89
imp 6980 6982
imp 6983 89
imp 2454 6984
imp 6788 6985
imp 2448 6986
imp 2447 6987
all 6988
imp 4921 606
all 6990
= 1861 17
imp 6992 89
all 6993
imp 6994 89
imp 6991 6995
imp 6995 6991
imp 6997 89
imp 6996 6998
imp 6999 89
imp 2675 7000
imp 6820 7001
imp 1251 7002
imp 2668 7003
all 7004
all 7005
spec 6867 5 6868
spec 7006 142 7007
spec 6989 127 7008
spec 6977 17 7009
mp 2029 7010 6885
mp 2030 7011 2617
imp 6556 6962
spec 6890 127 6911
spec 7013 17 7014
mp 2047 7015 2617
mp 6960 7012 7016
imp 6556 2334
spec 6918 127 6923
spec 7018 17 7019
mp 2047 7020 2617
mp 2029 7021 6885
mp 2030 7022 2617
mp 2036 7017 7023
mp 6955 2617 2617
intro 7025
intro 7026
mp 6958 7024 7027
intro 7028
dne 7029
imp 2343 6964
spec 6940 5 6947
spec 7031 1 7032
mp 2086 7033 2617
mp 6954 7030 7034
mp 6745 6952 7035
mp 1620 2617 7036
intro 7037
imp 2063 1953
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 1959 2075
imp 2029 7044
imp 7045 89
imp 7043 7046
imp 7047 89
imp 7048 89
imp 1951 7049
imp 7050 89
imp 7051 89
imp 2048 7052
imp 7053 89
imp 1950 1250
imp 2199 1953
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 1959 2209
imp 2108 7061
imp 7062 89
imp 7060 7063
imp 7064 89
imp 7065 89
imp 7055 7066
imp 7067 89
imp 7068 89
imp 2184 7069
imp 7070 89
imp 7071 1250
imp 2483 1953
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 1959 2454
imp 2447 7078
imp 7079 89
imp 7077 7080
imp 7081 89
imp 7082 89
imp 1951 7083
imp 7084 89
imp 7085 89
imp 2469 7086
imp 7087 89
imp 7088 1409
all 7089
spec 1973 285 2617
spec 7090 5 7091
spec 7072 1 7092
imp 206 1250
= 1895 5
imp 7095 89
imp 2199 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 207 2172
imp 2108 7102
imp 7103 89
imp 7101 7104
imp 7105 89
imp 7106 89
imp 7094 7107
imp 7108 89
imp 7109 89
imp 2184 7110
imp 7111 89
subst 7112 142 0 2617 2617
mp 7054 7093 7113
refl 5
law 7115
subst 1410 5 0 7114 7116
imp 1950 1658
= 1057 0
imp 7119 89
imp 2018 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 1959 2036
imp 2029 7126
imp 7127 89
imp 7125 7128
imp 7129 89
imp 7130 89
imp 7118 7131
imp 7132 89
imp 7133 89
imp 1985 7134
imp 7135 89
imp 1950 1986
imp 6543 1953
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 7063
imp 7143 89
imp 7144 89
imp 7137 7145
imp 7146 89
imp 7147 89
imp 6528 7148
imp 7149 89
imp 7150 1986
spec 7090 127 7091
spec 7151 17 7152
imp 206 1986
= 6122 5
imp 7155 89
imp 6543 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
= 2167 142
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 207 7166
imp 2108 7167
imp 7168 89
imp 7161 7169
imp 7170 89
imp 7171 89
imp 7154 7172
imp 7173 89
imp 7174 89
imp 6528 7175
imp 7176 89
subst 7177 142 0 2617 2617
mp 7136 7153 7178
subst 4079 0 5 7117 7179
mp 1620 2617 7180
intro 7181
mp 2030 7038 7182
intro 7183
dne 7184
mp 1620 2617 7185
intro 7186
imp 2343 2184
imp 6594 2469
all 7189
imp 6906 2624
all 7191
all 7192
spec 1978 285 2617
spec 7193 142 7194
spec 7190 5 7195
spec 7188 1 7196
mp 2086 7197 2617
mp 1984 7198 2617
subst 1410 5 0 7199 7116
imp 6556 6528
spec 7190 127 7195
spec 7201 17 7202
mp 2047 7203 2617
mp 1984 7204 2617
subst 4079 0 5 7200 7205
mp 1620 2617 7206
intro 7207
mp 6741 7187 7208
intro 7209
dne 7210
intro 7211
intro 7212
gen 7213
gen 7214
gen 7215
gen 7216
gen 7217
gen 7218
mp 2094 6740 7219
intro 7220
mp 1825 2617 2617
intro 7222
mp 1843 2617 2617
intro 7224
intro 7225
mp 1845 2617 7226
intro 7227
dne 7228
mp 1843 7223 7229
intro 7230
mp 1832 2617 2617
intro 7232
intro 7233
mp 1845 2617 7234
intro 7235
dne 7236
mp 1832 7231 7237
intro 7238
mp 1846 2617 2617
intro 7240
intro 7241
mp 1848 2617 7242
intro 7243
dne 7244
mp 1846 7239 7245
intro 7246
mp 1569 2617 2617
intro 7248
intro 7249
mp 1848 2617 7250
intro 7251
dne 7252
mp 1569 7247 7253
intro 7254
mp 1849 2617 2617
intro 7256
intro 7257
mp 1851 2617 7258
intro 7259
dne 7260
mp 1849 7255 7261
intro 7262
mp 1826 2617 2617
intro 7264
intro 7265
mp 1851 2617 7266
intro 7267
dne 7268
mp 1826 7263 7269
intro 7270
mp 1852 7271 2617
intro 7272
intro 7273
gen 7274
gen 7275
gen 7276
gen 7277
mp 1979 7221 7278
intro 7279
mp 1950 2617 5791
intro 7281
mp 1961 2617 2617
intro 7283
intro 7284
mp 1963 2617 7285
intro 7286
dne 7287
mp 1961 7282 7288
intro 7289
mp 1958 2617 2617
intro 7291
intro 7292
mp 1963 2617 7293
intro 7294
dne 7295
mp 1958 7290 7296
intro 7297
mp 1964 2617 2617
intro 7299
intro 7300
mp 1966 2617 7301
intro 7302
dne 7303
mp 1964 7298 7304
intro 7305
mp 1951 2617 2617
intro 7307
intro 7308
mp 1966 2617 7309
intro 7310
dne 7311
mp 1951 7306 7312
intro 7313
mp 1967 2617 2617
intro 7315
intro 7316
mp 1969 2617 7317
intro 7318
dne 7319
mp 1967 7314 7320
intro 7321
mp 1949 2617 2617
intro 7323
intro 7324
mp 1969 2617 7325
intro 7326
dne 7327
mp 1949 7322 7328
intro 7329
mp 1970 7330 2617
intro 7331
gen 7332
gen 7333
gen 7334
mp 1974 7280 7335
intro 7336
spec 604 5 2617
imp 1894 1896
imp 2047 7339
imp 6543 2161
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 2175
imp 7346 89
imp 7347 89
imp 6529 7348
imp 7349 89
imp 7350 89
imp 6528 7351
imp 7352 89
imp 2018 2064
imp 7353 7354
all 7355
imp 2436 4864
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 4877
imp 7362 89
imp 7363 89
imp 2405 7364
imp 7365 89
imp 7366 89
imp 2403 7367
imp 7368 89
imp 2361 2326
imp 7369 7370
all 7371
all 7372
imp 2623 1250
imp 1197 2643
all 7375
all 7376
imp 7377 1883
imp 7378 89
imp 7379 89
imp 265 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 1897
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
= 2670 17
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 1903 7398
imp 2668 7399
imp 7400 89
imp 7393 7401
imp 7402 89
imp 7403 89
imp 1867 7404
imp 7405 89
imp 7406 89
imp 7374 7407
imp 7408 89
imp 2483 1297
imp 7409 7410
all 7411
all 7412
all 7413
spec 1925 142 2617
spec 7414 127 7415
spec 7373 17 7416
spec 7356 5 7417
spec 7340 1 7418
mp 1919 7419 2617
mp 1241 7420 2617
mp 1297 7338 7421
intro 7422
intro 7423
gen 7424
intro 7425
gen 7426
gen 7427
gen 7428
gen 7429
mp 1944 7337 7430
intro 7431
mp 1836 2617 2617
mp 1251 7433 2617
intro 7434
mp 1843 7435 7229
intro 7436
mp 1832 7437 7237
intro 7438
mp 1846 7439 7245
intro 7440
mp 1569 7441 7253
intro 7442
mp 1849 7443 7261
intro 7444
mp 1826 7445 7269
intro 7446
mp 1852 7447 2617
intro 7448
intro 7449
intro 7450
gen 7451
gen 7452
gen 7453
gen 7454
mp 1937 7432 7455
intro 7456
intro 7421
gen 7458
intro 7459
gen 7460
gen 7461
gen 7462
gen 7463
mp 1932 7457 7464
intro 7465
= 6086 142
imp 1870 1216
imp 7468 89
imp 7469 89
imp 265 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
= 323 1315
imp 7479 89
all 7480
imp 7481 89
+ 1320 142
= 17 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 89
imp 2007 7491
imp 7492 89
imp 7493 89
imp 265 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 2018 119
imp 7502 7503
imp 6532 5950
imp 7505 89
imp 7506 89
imp 265 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 6543 119
imp 7515 7516
all 7517
imp 2472 1081
imp 7519 89
imp 7520 89
imp 265 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 2483 119
imp 7529 7530
all 7531
all 7532
spec 1097 285 2617
spec 7533 127 7534
spec 7518 1 7535
spec 7504 5 7536
mp 1894 7537 2617
mp 7478 7538 2617
subst 2019 1 5 7539 2617
intro 7540
mp 1896 2617 2617
intro 7542
intro 7543
mp 1898 2617 7544
intro 7545
dne 7546
mp 1896 7541 7547
intro 7548
mp 1894 2617 2617
intro 7550
intro 7551
mp 1898 2617 7552
intro 7553
dne 7554
mp 1894 7549 7555
intro 7556
mp 1899 7557 2617
mp 7467 2617 7558
intro 7559
gen 7560
mp 1901 2617 7561
intro 7562
dne 7563
intro 7564
mp 1910 2617 2617
intro 7566
intro 7567
mp 1912 2617 7568
intro 7569
dne 7570
mp 1910 7565 7571
intro 7572
mp 1902 2617 2617
intro 7574
intro 7575
mp 1912 2617 7576
intro 7577
dne 7578
mp 1902 7573 7579
intro 7580
mp 1913 2617 2617
intro 7582
intro 7583
mp 1915 2617 7584
intro 7585
dne 7586
mp 1913 7581 7587
intro 7588
mp 1867 2617 2617
intro 7590
intro 7591
mp 1915 2617 7592
intro 7593
dne 7594
mp 1867 7589 7595
intro 7596
mp 1916 2617 2617
intro 7598
intro 7599
mp 1918 2617 7600
intro 7601
dne 7602
mp 1916 7597 7603
intro 7604
mp 1866 2617 2617
intro 7606
intro 7607
mp 1918 2617 7608
intro 7609
dne 7610
mp 1866 7605 7611
intro 7612
mp 1919 7613 2617
intro 7614
intro 7615
gen 7616
gen 7617
gen 7618
gen 7619
gen 7620
mp 1926 7466 7621
intro 7622
imp 1865 1409
imp 1296 1827
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 1251 1305
imp 1265 7630
imp 7631 89
imp 7629 7632
imp 7633 89
imp 7634 89
imp 1569 7635
imp 7636 89
imp 7637 89
imp 7624 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
spec 1859 5 2617
spec 7646 1 7647
imp 1296 2528
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 1903 1305
imp 1265 7654
imp 7655 89
imp 7653 7656
imp 7657 89
imp 7658 89
imp 2526 7659
imp 7660 89
imp 7661 89
imp 7624 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 2097 89
all 7671
imp 7672 89
imp 1894 2528
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 7656
imp 7679 89
imp 7680 89
imp 1867 7681
imp 7682 89
imp 7683 89
imp 1866 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
spec 7671 5 2617
spec 7687 1 2617
mp 1852 7691 2617
intro 7692
mp 7689 7690 7693
intro 7694
mp 7673 2617 7695
intro 7696
gen 7697
mp 1854 2617 7698
intro 7699
dne 7700
mp 7670 2617 7701
intro 7702
gen 7703
mp 1857 7648 7704
intro 7705
dne 7706
gen 7707
gen 7708
mp 1860 7623 7709
intro 7710
imp 349 7646
all 7712
all 7713
= 7 6
imp 7715 89
all 7716
imp 7717 89
= 7 183
imp 7719 89
all 7720
imp 7721 89
imp 7722 7646
imp 2063 1827
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 1251 2075
imp 2029 7729
imp 7730 89
imp 7728 7731
imp 7732 89
imp 7733 89
imp 1569 7734
imp 7735 89
imp 7736 89
imp 2048 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 349 7745
all 7746
spec 7747 208 2617
spec 7723 1 7748
spec 107 208 2617
mp 7718 7749 7750
gen 7751
intro 7752
all 7723
imp 7713 7754
all 7755
= 7 0
imp 7757 89
all 7758
imp 7759 89
imp 7760 1858
all 7761
ind 7713
spec 196 1 2617
imp 112 201
imp 269 7765
= 769 17
imp 7767 89
all 7768
imp 7769 89
= 769 5
imp 7771 89
all 7772
imp 7773 89
imp 123 7774
imp 7770 7775
all 7776
spec 140 208 2617
spec 7777 0 7778
spec 7766 1 7779
mp 7760 7780 2617
spec 112 1 2617
mp 112 7781 7782
mp 195 7764 7783
intro 7784
dne 7785
intro 7786
gen 7787
mp 7762 7763 7788
imp 1948 89
imp 1825 1950
imp 1409 1950
imp 269 1132
all 7793
all 7794
imp 7795 967
imp 7796 89
imp 7797 89
imp 265 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
= 64 17
imp 7807 89
imp 7806 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 2302 1841
imp 1836 7814
imp 7815 89
imp 7813 7816
imp 7817 89
imp 7818 89
imp 7792 7819
imp 7820 89
imp 7821 89
imp 7791 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
spec 7644 0 2617
imp 1948 1950
imp 206 1950
imp 269 1026
all 7831
all 7832
imp 7833 967
imp 7834 89
imp 7835 89
imp 265 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
= 64 5
imp 7845 89
imp 7844 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 207 1814
imp 1805 7852
imp 7853 89
imp 7851 7854
imp 7855 89
imp 7856 89
imp 7830 7857
imp 7858 89
imp 7859 89
imp 7829 7860
imp 7861 89
spec 7825 1 2617
intro 5791
mp 7829 2617 7864
mp 7830 2617 7864
imp 269 877
all 7867
all 7868
imp 7869 309
imp 7870 89
imp 7871 89
imp 265 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 56 89
imp 7880 7881
imp 7882 89
spec 7849 51 2617
spec 320 17 2617
mp 7880 2617 7885
spec 56 1 2617
mp 56 7886 7887
intro 7888
mp 7883 7884 7889
intro 7890
mp 7851 2617 7891
intro 2618
mp 7853 7892 7893
intro 7894
mp 7856 7866 7895
intro 7896
mp 7859 7865 7897
intro 7898
mp 7862 7863 7899
intro 7900
mp 7827 7828 7901
intro 7902
mp 7646 2617 7903
intro 7904
imp 2063 2528
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 1903 2075
imp 2029 7911
imp 7912 89
imp 7910 7913
imp 7914 89
imp 7915 89
imp 2526 7916
imp 7917 89
imp 7918 89
imp 2048 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 2361 1827
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 1251 2209
imp 2108 7933
imp 7934 89
imp 7932 7935
imp 7936 89
imp 7937 89
imp 1569 7938
imp 7939 89
imp 7940 89
imp 2347 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 532 7949
spec 7950 1 2617
+ 252 1
= 7952 17
imp 7953 89
all 7954
imp 7955 89
= 7 252
imp 7957 89
all 7958
imp 7959 89
* 51 17
s 7961
= 184 7962
imp 7963 89
all 7964
imp 7965 89
+ 7962 1
= 7967 5
imp 7968 89
all 7969
imp 7970 89
imp 7971 201
imp 7966 7972
s 55
spec 7777 7974 7778
spec 7973 5 7975
= 208 7974
= 6 1
imp 7978 201
spec 125 208 2617
spec 7979 7974 7980
= 1 252
= 252 1
+ 1 51
spec 15 1 2617
spec 14 51 7985
+ 5 51
= 1 7987
= 7987 1
+ 1 0
s 7990
+ 5 0
s 7992
= 7993 208
add0 1
law 7995
refl 7991
law 7997
subst 7994 7990 1 7996 7998
addS 1 0
law 8000
subst 7989 7991 208 7999 8001
refl 7984
law 8003
subst 7988 7984 208 8002 8004
= 252 208
refl 7974
law 8007
subst 8006 55 1 7887 8008
subst 7983 208 7984 8005 8009
subst 7983 7984 328 7986 8010
subst 7982 7974 328 8011 8008
subst 7978 7984 328 7986 8005
subst 7978 328 7974 8012 8013
mp 7977 7981 8014
mp 7960 7976 8015
= 1615 17
imp 8017 89
all 8018
imp 8019 89
= 7952 1509
imp 8021 89
all 8022
imp 8023 89
* 285 17
= 7967 8025
imp 8026 89
all 8027
imp 8028 89
+ 8025 1
= 8030 5
imp 8031 89
all 8032
imp 8033 89
imp 8034 7971
imp 8029 8035
* 51 127
s 8037
+ 8038 1
= 8039 17
imp 8040 89
all 8041
imp 8042 89
= 8039 5
imp 8044 89
all 8045
imp 8046 89
imp 123 8047
imp 8043 8048
all 8049
spec 140 7974 2617
spec 8050 370 8051
spec 8036 5 8052
= 7967 1477
imp 8054 89
all 8055
imp 8056 89
imp 123 8057
imp 332 8058
imp 1265 8059
* 621 5
= 7967 8061
imp 8062 89
all 8063
imp 8064 89
imp 123 8065
imp 332 8066
imp 2029 8067
all 8068
= 7967 163
imp 8070 89
all 8071
imp 8072 89
imp 123 8073
imp 332 8074
imp 1805 8075
all 8076
all 8077
spec 344 51 2617
spec 8078 127 8079
spec 8069 1 8080
spec 8060 1 8081
imp 1825 89
imp 6749 89
imp 8084 1614
spec 351 127 2617
spec 8085 51 8086
mp 8083 8087 2617
mp 1836 8082 8088
spec 5785 1 5786
mp 112 8090 7782
= 1511 0
= 1 5
refl 1
law 8094
subst 8093 1 0 2617 8095
mul0 127
law 8097
subst 8092 0 1 8096 8098
= 1 1509
refl 370
law 8101
subst 8100 370 5 2617 8102
subst 1621 370 0 8099 8103
mp 1409 2617 8104
intro 8105
subst 206 0 1 2617 5791
mp 206 8106 8107
intro 8108
mp 3935 8091 8109
mp 361 8089 8110
spec 107 1 2617
mp 107 8111 8112
mp 8024 8053 8113
= 1509 1
imp 8115 8034
spec 125 370 2617
spec 8116 5 8117
mp 1108 8118 2617
mp 8020 8114 8119
mp 7956 8016 8120
mp 349 7951 8121
imp 2377 89
all 8123
imp 8124 89
imp 2120 1409
imp 2483 2327
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 2514
imp 8132 89
imp 8133 89
imp 8126 8134
imp 8135 89
imp 8136 89
imp 2469 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 2657 2438
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 4967
imp 8151 89
imp 8152 89
imp 6581 8153
imp 8154 89
imp 8155 89
imp 2624 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
= 412 0
imp 2402 8165
imp 2120 8165
= 184 3095
imp 8168 89
all 8169
imp 8170 89
imp 8171 2422
all 8172
all 8173
s 1313
* 8175 5
s 8176
= 769 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 127
= 17 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
imp 8190 89
imp 8174 8191
imp 8192 89
imp 8193 89
imp 265 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 2327
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 2514
imp 8208 89
imp 8209 89
imp 8167 8210
imp 8211 89
imp 8212 89
imp 8166 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
spec 8162 183 2617
= 183 0
imp 2126 8220
imp 1986 8220
= 184 3981
imp 8223 89
all 8224
imp 8225 89
imp 8226 2145
all 8227
all 8228
s 893
* 8230 5
s 8231
= 769 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 127
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
imp 8245 89
imp 8229 8246
imp 8247 89
imp 8248 89
imp 265 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
= 1895 285
imp 8258 89
imp 8257 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 2030 2172
imp 2108 8265
imp 8266 89
imp 8264 8267
imp 8268 89
imp 8269 89
imp 8222 8270
imp 8271 89
imp 8272 89
imp 8221 8273
imp 8274 89
spec 8216 5 2617
mp 2126 2617 2617
intro 8277
dne 8278
intro 8279
mp 8221 2617 8280
mp 1986 2617 2617
intro 8282
dne 8283
intro 8284
mp 8222 2617 8285
= 184 1313
imp 8287 89
all 8288
imp 8289 89
imp 8290 2004
all 8291
all 8292
* 127 827
s 8294
+ 8295 1
s 667
* 8297 5
s 8298
= 8296 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 8294
= 17 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
imp 8312 89
imp 8293 8313
imp 8314 89
imp 8315 89
imp 265 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
* 1 621
* 8325 5
= 8326 142
imp 8327 89
imp 8324 8328
imp 8329 89
spec 8262 8325 2617
* 127 1266
s 8332
+ 8333 1
= 8334 8232
imp 8335 89
all 8336
imp 8337 89
+ 8237 8332
= 17 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8346 89
imp 8229 8347
imp 8348 89
imp 8349 89
imp 265 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 2199 8358
imp 787 2422
all 8360
all 8361
imp 8362 881
imp 8363 89
imp 8364 89
imp 265 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 897 2422
all 8374
all 8375
* 127 1988
s 8377
+ 8378 1
= 8379 906
imp 8380 89
all 8381
imp 8382 89
+ 911 8377
= 17 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8383 8389
imp 8390 89
imp 8391 89
imp 8376 8392
imp 8393 89
imp 8394 89
imp 265 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8373 8403
all 8404
spec 934 621 2617
spec 8405 17 8406
spec 8359 1 8407
mp 2063 8408 2617
mp 8324 2617 8409
* 862 17
= 8411 1
* 621 64
* 628 6086
= 8414 1
= 8414 2167
refl 8413
law 8417
subst 8416 64 127 2617 8418
subst 8415 5901 142 2617 8419
* 1 936
= 1 8414
* 1 8061
* 628 17
* 5 8424
= 8425 59
* 1 628
= 2167 8427
spec 66 621 2617
spec 8428 5 8429
refl 8423
law 8431
subst 8426 8061 936 8430 8432
* 862 1
* 5 2167
= 8434 8435
spec 85 621 6090
spec 8436 5 8437
* 2031 5
* 628 5
* 8440 17
= 8441 1895
spec 8428 1 8429
refl 8439
law 8444
subst 8442 2031 8325 8443 8445
= 1 8441
* 8440 1
* 628 59
= 8448 8449
* 794 5
* 8451 1
* 794 59
= 8452 8453
all 8454
spec 86 621 2617
spec 8455 1 8456
spec 8450 5 8457
subst 8447 8439 8413 8458 8445
subst 8415 8439 8326 8446 8459
subst 8415 8326 8423 8438 8460
subst 8415 8423 8421 8433 8461
subst 8422 8413 8421 8462 8418
subst 8412 8423 8421 8433 8438
subst 8412 8421 8413 8463 8464
subst 8412 8413 142 8420 8465
mp 8327 8410 8466
intro 8467
mp 8330 8331 8468
intro 8469
mp 8264 2617 8470
mp 2108 2617 2617
= 285 1
= 2167 0
subst 3971 127 0 2617 4125
mul0 621
law 8476
subst 8474 0 127 8475 8477
* 628 142
= 1 8479
refl 5901
law 8481
subst 8480 5901 142 2617 8482
subst 8473 5901 0 8478 8483
mp 1986 2617 8484
intro 8485
mp 1903 8472 8486
intro 8487
intro 8488
mp 8266 8471 8489
intro 8490
mp 8269 8286 8491
intro 8492
mp 8272 8281 8493
intro 8494
mp 8275 8276 8495
intro 8496
mp 8218 8219 8497
intro 8498
intro 8499
mp 1297 2617 2617
intro 8501
intro 8502
mp 7724 2617 8503
intro 8504
dne 8505
mp 1297 8500 8506
intro 8507
mp 2063 2617 2617
intro 8509
intro 8510
mp 7724 2617 8511
intro 8512
dne 8513
mp 2063 8508 8514
intro 8515
mp 7725 8516 2617
mp 8164 2617 8517
intro 8518
gen 8519
mp 7727 2617 8520
intro 8521
dne 8522
intro 8523
mp 7730 2617 2617
intro 8525
intro 8526
mp 7732 2617 8527
intro 8528
dne 8529
mp 7730 8524 8530
intro 8531
mp 7728 2617 2617
intro 8533
intro 8534
mp 7732 2617 8535
intro 8536
dne 8537
mp 7728 8532 8538
intro 8539
mp 7733 2617 2617
intro 8541
intro 8542
mp 7735 2617 8543
intro 8544
dne 8545
mp 7733 8540 8546
intro 8547
mp 7735 2617 7250
intro 8549
dne 8550
mp 1569 8548 8551
intro 8552
mp 7736 2617 2617
intro 8554
intro 8555
mp 7738 2617 8556
intro 8557
dne 8558
mp 7736 8553 8559
intro 8560
mp 2048 2617 2617
intro 8562
intro 8563
mp 7738 2617 8564
intro 8565
dne 8566
mp 2048 8561 8567
intro 8568
mp 7739 8569 2617
mp 8145 2617 8570
intro 8571
gen 8572
mp 7741 2617 8573
intro 8574
dne 8575
mp 8125 2617 8576
intro 8577
gen 8578
mp 7744 8122 8579
intro 8580
dne 8581
mp 7927 2617 8582
intro 8583
gen 8584
mp 1110 2617 8585
intro 8586
dne 8587
mp 7646 2617 8588
intro 8589
mp 1814 7905 8590
intro 8591
dne 8592
mp 7646 2617 8593
intro 8594
mp 206 2617 2617
intro 8596
dne 8597
intro 8598
intro 8599
mp 7853 7892 8600
intro 8601
mp 7856 7866 8602
intro 8603
mp 7859 7865 8604
intro 8605
mp 7862 7863 8606
intro 8607
mp 7827 7828 8608
intro 8609
mp 7646 2617 8610
intro 8611
mp 207 8595 8612
intro 8613
dne 8614
mp 7646 2617 8615
intro 8616
imp 739 5738
imp 1836 8618
spec 5747 17 5748
spec 8619 51 8620
mp 1805 8621 2617
mp 1948 8622 2617
mp 5729 5730 8623
intro 8624
dne 8625
intro 8626
intro 8627
mp 7853 7892 8628
intro 8629
mp 7856 7866 8630
intro 8631
mp 7859 7865 8632
intro 8633
mp 7862 7863 8634
intro 8635
mp 7827 7828 8636
intro 8637
mp 7646 2617 8638
intro 8639
mp 7790 8617 8640
intro 8641
dne 8642
intro 8643
imp 1573 7949
spec 8645 1 2617
imp 136 201
imp 844 8647
spec 7777 5 7778
spec 8648 17 8649
mp 349 8650 2617
= 769 6
imp 8652 89
all 8653
imp 8654 89
imp 8655 136
spec 247 5 2617
spec 8656 17 8657
mp 690 8658 2617
mp 488 8651 8659
mp 532 8646 8660
intro 8661
gen 8662
mp 7747 8644 8663
intro 8664
gen 8665
intro 8666
gen 8667
mp 7756 7789 8668
mp 7714 7753 8669
gen 8670
mp 1860 7711 8671
intro 8672
imp 378 1111
imp 1111 378
imp 8675 89
imp 8674 8676
imp 606 1774
all 8678
imp 481 979
imp 397 8680
all 8681
= 59 161
imp 8683 89
all 8684
imp 8685 89
imp 8686 397
imp 397 8686
imp 8688 89
imp 8687 8689
imp 8690 89
imp 8682 8691
all 8692
spec 1800 5 2617
spec 8693 1 8694
spec 1798 17 8695
imp 1806 3971
imp 481 8697
all 8698
imp 8699 89
imp 1836 8700
mp 8699 2617 2617
intro 8702
intro 8703
mp 8701 2617 8704
intro 8705
dne 8706
spec 8698 1 8707
mp 606 8708 2617
mp 1806 8709 2617
subst 606 1 127 8710 2617
mp 1536 2617 8711
intro 8712
dne 8713
intro 8714
intro 8715
gen 8716
mp 8679 8696 8717
mp 8674 2617 2617
intro 8719
intro 8720
mp 8677 8718 8721
intro 8722
dne 8723
mp 378 8724 2617
mp 1111 2617 8725
intro 8726
intro 8727
intro 8728
intro 8729
gen 8730
gen 8731
gen 8732
mp 1821 8673 8733
intro 8734
imp 1739 397
imp 397 1739
imp 8737 89
imp 8736 8738
= 59 6081
imp 8740 89
all 8741
imp 8742 89
imp 8743 525
imp 525 8743
imp 8745 89
imp 8744 8746
imp 8747 89
imp 8682 8748
imp 8686 606
imp 606 8686
imp 8751 89
imp 8750 8752
imp 8753 89
imp 1776 8754
all 8755
spec 1788 5 2617
spec 8756 17 8757
spec 8749 1 8758
mp 1792 8759 2617
mp 8736 2617 2617
intro 8761
intro 8762
mp 8739 8760 8763
intro 8764
dne 8765
= 370 1057
spec 66 17 2617
spec 8767 5 8768
subst 1107 69 6086 8769 2617
mp 1739 8766 8770
intro 8771
mp 1793 2617 8772
= 1 462
refl 69
law 8775
subst 8774 69 6086 8769 8776
= 70 127
imp 8778 89
all 8779
imp 8780 89
= 70 163
imp 8782 89
all 8783
imp 8784 89
imp 8781 8785
spec 381 1 2617
spec 380 5 8787
spec 8786 17 8788
mp 397 8789 2617
subst 1107 6086 69 8777 8790
intro 8791
mp 1794 8773 8792
intro 8793
intro 8794
gen 8795
gen 8796
gen 8797
mp 1801 8735 8798
intro 8799
* 17 51
spec 53 17 2617
= 59 163
imp 8803 89
all 8804
imp 8805 89
imp 525 1761
imp 397 8807
all 8808
imp 8809 89
imp 1757 8810
imp 8811 89
imp 8812 89
imp 97 8813
imp 8814 89
= 55 127
imp 8816 89
all 8817
imp 8818 89
imp 606 1761
imp 525 8820
all 8821
imp 8822 89
imp 8819 8823
imp 8824 89
imp 8825 89
imp 1757 8826
imp 8827 89
= 59 1605
imp 8829 89
all 8830
imp 8831 89
* 142 51
= 59 8833
imp 8834 89
all 8835
imp 8836 89
imp 8832 8837
imp 8686 8838
imp 8828 8839
= 55 142
imp 8841 89
all 8842
imp 8843 89
imp 481 1761
imp 606 8845
all 8846
imp 8847 89
imp 8844 8848
imp 8849 89
imp 8850 89
imp 8819 8851
imp 8852 89
= 59 8801
imp 8854 89
all 8855
imp 8856 89
imp 1734 8857
imp 1739 8858
imp 8853 8859
all 8860
imp 1715 606
imp 481 8862
all 8863
imp 8864 89
imp 1707 8865
imp 8866 89
imp 8867 89
imp 1711 8868
imp 8869 89
imp 1729 1739
imp 1734 8871
imp 8870 8872
all 8873
all 8874
spec 1746 1 2617
spec 1745 5 8876
spec 8875 51 8877
spec 8861 17 8878
spec 8840 1 8879
spec 1772 1 2617
spec 1771 5 8881
mp 1776 8882 2617
mp 8815 8880 8883
= 1895 70
spec 8804 17 2617
= 1 163
spec 8767 1 8768
refl 70
law 8889
subst 8887 70 1895 8888 8890
mp 8885 8886 8891
intro 8892
mp 8806 8884 8893
mp 1780 8894 2617
subst 1107 8801 17 8802 8895
intro 8896
mp 1781 2617 8897
= 70 142
imp 8899 89
all 8900
imp 8901 89
= 70 1509
imp 8903 89
all 8904
imp 8905 89
imp 8902 8906
spec 380 17 8787
spec 8907 5 8908
mp 525 8909 2617
intro 8910
mp 1782 8898 8911
intro 8912
intro 8913
gen 8914
gen 8915
gen 8916
mp 1789 8800 8917
intro 8918
spec 97 5 2617
mp 1757 2617 8920
spec 97 1 2617
mp 97 2617 8922
spec 1749 1 2617
spec 1748 51 8924
spec 8678 1 2617
mp 525 8926 2617
mp 397 8927 2617
mp 979 8925 8928
intro 8929
intro 8930
gen 8931
mp 1764 8923 8932
intro 8933
mp 1767 8921 8934
intro 8935
intro 8936
gen 8937
gen 8938
mp 1773 8919 8939
intro 8940
spec 92 5 2617
subst 1111 5 1 2617 8942
intro 8943
gen 8944
gen 8945
mp 1750 8941 8946
intro 8947
* 127 621
= 59 8949
imp 8950 89
all 8951
imp 8952 89
= 59 901
imp 8954 89
all 8955
imp 8956 89
* 142 628
= 59 8958
imp 8959 89
all 8960
imp 8961 89
* 142 621
= 59 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 397
imp 8962 8968
all 8969
imp 8970 89
imp 8957 8971
imp 8972 89
imp 8973 89
imp 8953 8974
imp 8975 89
imp 8976 89
all 8977
* 285 794
= 59 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 1429
all 8984
imp 8985 89
imp 397 8986
imp 8987 89
imp 8988 89
imp 8962 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
spec 1698 6130 2617
spec 8994 6060 8995
= 70 6081
imp 8997 89
all 8998
imp 8999 89
= 370 901
imp 9001 89
all 9002
imp 9003 89
= 370 8949
imp 9005 89
all 9006
imp 9007 89
mp 8973 2617 2617
intro 9009
intro 9010
mp 8975 2617 9011
intro 9012
dne 9013
mp 8970 2617 2617
intro 9015
intro 9016
mp 8972 9014 9017
intro 9018
dne 9019
spec 8969 17 9020
= 1725 1725
spec 9006 285 2617
refl 1725
law 9024
mp 9022 9023 9025
intro 9026
mp 9008 9021 9027
= 1730 1730
spec 9002 142 2617
refl 1730
law 9031
mp 9029 9030 9032
intro 9033
mp 9004 9028 9034
* 142 285
= 370 9036
imp 9037 89
all 9038
imp 9039 89
= 70 9036
imp 9041 89
all 9042
imp 9043 89
imp 1111 1840
imp 1536 9045
imp 1107 1304
imp 1907 9047
all 9048
spec 1115 17 2617
spec 9049 5 9050
spec 9046 6081 9051
= 370 8963
imp 9053 89
all 9054
imp 9055 89
= 370 8958
imp 9057 89
all 9058
imp 9059 89
* 285 628
= 59 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 525
imp 8983 9066
= 70 8963
imp 9068 89
all 9069
imp 9070 89
all 9067
imp 9072 89
imp 9071 9073
= 70 8958
imp 9075 89
all 9076
imp 9077 89
imp 9074 89
imp 9079 89
imp 9078 9080
mp 9079 2617 2617
intro 9082
intro 9083
mp 9081 2617 9084
intro 9085
dne 9086
mp 9072 2617 2617
intro 9088
intro 9089
mp 9074 9087 9090
intro 9091
dne 9092
spec 9067 17 9093
mp 9060 9094 2617
mp 9056 9095 2617
mp 374 9052 9096
* 285 621
= 59 9098
imp 9099 89
all 9100
imp 9101 89
* 8025 1
= 9103 1477
imp 9104 89
all 9105
imp 9106 89
imp 1107 9107
* 621 17
* 9109 1
= 9110 8061
imp 9111 89
all 9112
imp 9113 89
imp 1107 9114
all 9115
spec 1702 127 2617
spec 9116 1 9117
spec 9108 142 9118
imp 6771 1715
imp 2112 9120
= 1300 621
imp 9122 89
all 9123
imp 9124 89
all 9121
imp 9126 89
imp 9125 9127
= 1300 628
imp 9129 89
all 9130
imp 9131 89
imp 9128 89
imp 9133 89
imp 9132 9134
mp 9133 2617 2617
intro 9136
intro 9137
mp 9135 2617 9138
intro 9139
dne 9140
mp 9126 2617 2617
intro 9142
intro 9143
mp 9128 9141 9144
intro 9145
dne 9146
spec 9121 1 9147
= 6144 8958
imp 9149 89
all 9150
imp 9151 89
imp 9107 1107
imp 2030 9153
imp 9114 1107
imp 2121 9155
all 9156
spec 1260 127 2617
spec 9157 1 9158
spec 9154 621 9159
mp 1903 9160 2617
mp 9078 2617 2617
intro 9162
intro 9163
mp 9081 2617 9164
intro 9165
dne 9166
subst 8983 5 370 8103 9167
mp 9152 9161 9168
mp 6771 9148 9169
= 6144 8963
imp 9171 89
all 9172
imp 9173 89
spec 9154 285 9159
mp 1903 9175 2617
mp 9071 2617 2617
intro 9177
intro 9178
mp 9074 9087 9179
intro 9180
dne 9181
subst 9065 5 370 8103 9182
mp 9174 9176 9183
mp 1715 9170 9184
mp 481 9119 9185
subst 9102 370 5 2617 9186
mp 9044 9097 9187
mp 9040 2617 9188
intro 9189
gen 9190
mp 1110 9035 9191
intro 9192
dne 9193
mp 9000 2617 9194
intro 9195
gen 9196
mp 8978 8996 9197
intro 9198
dne 9199
mp 1739 2617 9200
intro 9201
= 1 1735
subst 1410 5 0 2617 7116
spec 49 17 2617
subst 7119 0 5 9204 9205
refl 6086
law 9207
subst 9203 6086 0 9206 9208
spec 102 1 2617
subst 1107 0 6086 9209 9210
mp 1739 2617 9211
intro 9212
mp 2302 9202 9213
intro 9214
dne 9215
intro 9216
intro 9217
intro 9218
gen 9219
gen 9220
gen 9221
gen 9222
gen 9223
mp 1747 8948 9224
intro 9225
* 1605 1
= 9227 161
imp 9228 89
all 9229
imp 9230 89
spec 9229 1 2617
* 1605 5
= 9233 1
* 127 70
* 142 163
= 9236 1511
refl 9235
law 9238
subst 9237 70 5 2617 9239
= 1 9236
= 9236 1
subst 9237 70 1895 8888 9239
subst 9242 6114 6079 6157 9243
subst 9241 9235 6079 9244 9239
* 1735 1
* 6081 5
= 9247 1
* 17 1057
* 127 6130
= 9250 1
* 1895 127
* 6060 1
* 5 370
= 9253 9254
spec 85 17 6090
spec 9255 127 9256
* 70 127
* 163 142
= 9259 6122
refl 9258
law 9261
subst 9260 70 1895 8888 9262
= 1 9259
all 6146
spec 86 17 2617
spec 9265 1 9266
spec 6106 127 9267
subst 9264 9258 9249 9268 9262
subst 9251 9258 9252 9263 9269
subst 9251 9252 6079 9257 9270
* 17 370
* 127 1509
= 9273 370
refl 9272
law 9275
subst 9274 370 1057 6139 9276
* 6081 1
* 127 1511
= 9278 9279
spec 9265 127 9266
spec 9280 1 9281
subst 9248 9272 9249 9277 9282
subst 9248 9249 6079 9271 9283
= 9233 64
refl 1252
law 9286
subst 9285 462 1735 6125 9287
subst 9234 9246 6079 9284 9288
subst 9234 6079 9235 9245 9289
subst 9234 9235 163 9240 9290
mp 1253 9232 9291
intro 9292
mp 9231 2617 9293
intro 9294
gen 9295
mp 1106 2617 9296
intro 9297
dne 9298
intro 9299
gen 9300
gen 9301
gen 9302
mp 1703 9226 9303
intro 9304
= 25 17
imp 9306 89
all 9307
imp 9308 89
= 128 127
imp 9310 89
all 9311
imp 9312 89
imp 481 1429
all 9314
imp 9315 89
imp 397 9316
imp 9317 89
imp 9318 89
imp 606 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9313 9324
imp 6745 1693
all 9326
spec 1696 5 2617
spec 9327 5 9328
spec 9325 1 9329
spec 107 5 2617
mp 9309 9330 9331
gen 9332
gen 9333
mp 1699 9305 9334
intro 9335
= 25 412
imp 9337 89
all 9338
imp 9339 89
imp 9340 1693
all 9341
all 9342
imp 1696 9343
all 9344
= 25 0
imp 9346 89
all 9347
imp 9348 89
imp 9349 1693
all 9350
all 9351
ind 1696
imp 525 1366
all 9354
imp 9355 89
imp 92 9356
imp 9357 89
imp 9358 89
imp 397 9359
imp 9360 89
spec 1691 1 2617
= 70 17
imp 9363 89
all 9364
imp 9365 89
imp 525 525
imp 397 9367
all 9368
imp 9369 89
imp 9366 9370
imp 9371 89
imp 9372 89
imp 1107 9373
imp 9374 89
spec 1364 5 2617
mp 9349 9376 2617
subst 1410 5 0 9377 7116
spec 1374 1 2617
subst 9375 0 5 9378 9379
mp 9361 9362 9380
intro 9381
intro 9382
gen 9383
gen 9384
mp 9352 9353 9385
imp 1250 8093
= 1392 17
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 532 9392
imp 9393 89
imp 602 9394
imp 9395 89
imp 9387 9396
imp 9397 89
imp 9398 89
all 9399
spec 1427 1 2617
spec 1426 5 9401
imp 1684 89
all 9403
imp 9404 89
imp 1562 89
all 9406
= 25 285
imp 9408 89
all 9409
imp 9410 89
imp 9411 1693
= 25 621
imp 9413 89
all 9414
imp 9415 89
imp 9416 1693
all 9417
spec 9418 1 2617
spec 9412 17 9419
= 7 322
imp 9421 89
all 9422
imp 9423 89
spec 247 1 2617
spec 246 127 9425
= 128 322
imp 9427 89
all 9428
imp 9429 89
imp 739 201
imp 1664 9431
spec 7777 17 7778
spec 9432 412 9433
mp 9395 2617 2617
intro 9435
intro 9436
mp 9397 2617 9437
intro 9438
dne 9439
= 0 17
imp 9441 89
= 2 127
imp 9443 89
all 9444
imp 9445 89
spec 5785 17 5786
spec 112 17 2617
mp 9446 9447 9448
subst 206 0 17 2617 5791
mp 1250 2617 9450
intro 9451
mp 9442 9449 9452
mp 602 9440 9453
mp 532 2617 2617
intro 9455
intro 9456
mp 9393 9454 9457
intro 9458
dne 9459
mp 532 9434 9460
mp 9430 9461 2617
mp 9424 9426 9462
mp 477 9420 9463
imp 1715 1546
all 9465
imp 9466 89
imp 606 9467
imp 9468 89
imp 9469 89
imp 481 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
spec 9473 1 2617
= 17 127
imp 1986 9477
= 328 285
imp 9479 89
all 9480
imp 9481 89
+ 1300 127
= 9483 142
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 1604 9488
imp 9489 89
imp 9482 9490
imp 9491 89
imp 9478 9492
imp 9493 89
imp 1715 397
imp 606 9495
all 9496
imp 9497 89
imp 481 9498
imp 9499 89
imp 9500 89
imp 525 9501
imp 9502 89
imp 9503 9472
imp 9494 9504
= 5 142
imp 2120 9506
= 328 621
imp 9508 89
all 9509
imp 9510 89
+ 2031 17
= 9512 285
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 787 9517
imp 9518 89
imp 9511 9519
imp 9520 89
imp 9507 9521
imp 9522 89
imp 6771 397
imp 525 9524
all 9525
imp 9526 89
imp 1715 9527
imp 9528 89
imp 9529 89
imp 397 9530
imp 9531 89
imp 6771 9495
all 9533
imp 9534 89
imp 481 9535
imp 9536 89
imp 9537 89
imp 1715 9538
imp 9539 89
imp 9532 9540
imp 9523 9541
all 9542
imp 2404 1659
+ 2167 17
= 9545 127
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 1010 9550
imp 9551 89
imp 3951 9552
imp 9553 89
imp 9544 9554
imp 9555 89
imp 2112 397
imp 525 9557
all 9558
imp 9559 89
imp 6771 9560
imp 9561 89
imp 9562 89
imp 397 9563
imp 9564 89
imp 2112 1438
all 9566
imp 9567 89
imp 525 9568
imp 9569 89
imp 9570 89
imp 6771 9571
imp 9572 89
imp 9565 9573
imp 9556 9574
all 9575
all 9576
spec 1689 127 2617
spec 9577 17 9578
spec 9543 5 9579
spec 9505 1 9580
mp 1676 9581 2617
mp 1562 9582 2617
mp 1684 9476 9583
intro 9584
mp 9475 2617 9585
intro 9586
gen 9587
mp 9407 9464 9588
intro 9589
dne 9590
mp 9405 2617 9591
intro 9592
gen 9593
mp 9400 9402 9594
intro 9595
dne 9596
mp 1693 2617 9597
intro 9598
subst 9375 0 5 9204 9379
mp 9361 9362 9600
intro 9601
mp 1693 2617 9602
intro 9603
mp 2302 9599 9604
intro 9605
dne 9606
intro 9607
gen 9608
gen 9609
intro 9610
gen 9611
mp 9345 9386 9612
mp 1697 9336 9613
intro 9614
imp 481 9495
all 9616
imp 9617 89
imp 481 9618
imp 9619 89
imp 9620 89
imp 606 9621
imp 9622 89
imp 9623 9472
imp 1715 1429
all 9625
imp 9626 89
imp 397 9627
imp 9628 89
imp 9629 89
imp 481 9630
imp 9631 89
imp 525 9495
all 9633
imp 9634 89
imp 481 9635
imp 9636 89
imp 9637 89
imp 397 9638
imp 9639 89
imp 9632 9640
all 9641
spec 1449 17 2617
spec 9642 127 9643
spec 9624 1 9644
+ 142 1300
= 1487 9646
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
+ 142 8061
+ 285 2031
= 9654 9655
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9503 9623
imp 9662 9663
+ 285 8440
+ 127 2167
= 9665 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 481 9524
all 9674
imp 9675 89
imp 1715 9676
imp 9677 89
imp 9678 89
imp 606 9679
imp 9680 89
imp 9681 9532
imp 9673 9682
all 9683
+ 142 8451
+ 127 2449
= 9685 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 606 9557
all 9694
imp 9695 89
imp 6771 9696
imp 9697 89
imp 9698 89
imp 525 9699
imp 9700 89
imp 9701 9565
imp 9693 9702
all 9703
all 9704
spec 1567 127 2617
spec 9705 5 9706
spec 9684 17 9707
spec 9664 1 9708
imp 1986 1390
+ 1300 5
= 9711 142
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 1614 9716
imp 9717 89
imp 9482 9718
imp 9719 89
imp 9710 9720
imp 9721 89
+ 17 8061
= 9723 9655
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9722 9730
imp 1409 3971
= 1412 285
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 349 9737
imp 9738 89
imp 332 9739
imp 9740 89
imp 9732 9741
imp 9742 89
+ 621 370
= 1465 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9743 9751
all 9752
spec 1656 17 2617
spec 9753 127 9754
spec 9731 5 9755
mp 1676 9756 2617
mp 9653 9709 9757
mp 1562 9758 2617
mp 1554 9645 9759
intro 9760
intro 9761
gen 9762
gen 9763
gen 9764
gen 9765
mp 1690 9615 9766
intro 9767
imp 1250 206
+ 163 1
= 9770 142
imp 9771 89
imp 1573 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 602 9777
imp 9778 89
imp 9769 9779
imp 9780 89
imp 9781 89
all 9782
= 1376 285
imp 9784 89
imp 532 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 332 9790
imp 9791 89
imp 1591 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
spec 1599 17 2617
spec 9797 5 9798
+ 285 1511
= 1510 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
spec 9805 1 2617
+ 5 70
* 17 0
+ 127 9810
= 9809 9811
spec 1648 0 2617
= 1465 1
+ 163 17
= 9815 1
* 127 0
+ 142 9817
= 1 9818
= 9818 1
+ 127 0
add0 127
law 9822
= 9818 143
mul0 17
law 9825
refl 9811
law 9827
subst 9824 9810 0 9826 9828
subst 9820 9821 127 9823 9829
subst 9819 9811 127 9830 9828
imp 1250 6514
+ 370 17
= 9833 142
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 844 9838
imp 9839 89
imp 602 9840
imp 9841 89
imp 9832 9842
imp 9843 89
= 162 285
imp 9845 89
imp 1614 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 473 9851
imp 9852 89
imp 2526 9853
imp 9854 89
imp 1658 3971
+ 1511 5
= 9857 285
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 1573 9862
imp 9863 89
imp 473 9864
imp 9865 89
imp 9856 9866
imp 9867 89
imp 9868 9771
imp 9855 9869
= 7 621
imp 9871 89
all 9872
imp 9873 89
= 8030 621
imp 9875 89
imp 9874 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9482 9881
imp 9882 89
imp 2049 9883
imp 9884 89
imp 1986 2391
= 9711 621
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 1614 9891
imp 9892 89
imp 9482 9893
imp 9894 89
imp 9886 9895
imp 9896 89
imp 9897 1616
imp 9885 9898
all 9899
= 1574 628
imp 9901 89
imp 1573 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 602 9907
imp 9908 89
imp 1569 9909
imp 9910 89
= 1 621
imp 1250 9912
= 1392 628
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 532 9918
imp 9919 89
imp 602 9920
imp 9921 89
imp 9913 9922
imp 9923 89
= 1376 621
imp 9924 9925
imp 9911 9926
all 9927
all 9928
spec 1644 127 2617
spec 9929 17 9930
spec 9900 1 9931
spec 9870 5 9932
mp 9781 9933 2617
mp 9844 9934 2617
subst 9816 127 9811 9831 9935
+ 1895 5
= 1 9815
= 9815 42
refl 1412
law 9940
subst 9939 70 1895 8888 9941
subst 9938 1412 9937 9942 9941
+ 5 1895
= 25 42
spec 15 5 2617
spec 9945 1895 9946
= 1465 25
refl 9809
law 9949
subst 9948 70 1895 8888 9950
subst 9814 9944 9937 9947 9951
subst 9814 9937 1412 9943 9952
subst 9814 1412 9811 9936 9953
mp 9812 9813 9954
intro 9955
mp 1650 9808 9956
intro 9957
mp 9807 2617 9958
intro 9959
gen 9960
mp 9783 9799 9961
intro 9962
dne 9963
intro 9964
gen 9965
gen 9966
gen 9967
mp 1657 9768 9968
intro 9969
+ 1605 1
= 9971 285
imp 9972 89
imp 1614 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 473 9978
imp 9979 89
imp 1867 9980
imp 9981 89
imp 9868 1578
imp 9982 9983
imp 473 9984
imp 9897 1619
imp 9885 9986
imp 9482 9987
all 9988
imp 9925 89
imp 532 9990
imp 9991 89
imp 9924 9992
imp 9911 9993
imp 602 9994
all 9995
all 9996
spec 1638 127 2617
spec 9997 17 9998
spec 9989 5 9999
spec 9985 1 10000
mp 602 10001 9453
mp 1585 10002 2617
mp 1403 10003 2617
mp 1377 2617 2617
intro 10005
intro 10006
mp 1379 10004 10007
intro 10008
dne 10009
mp 1377 2617 10010
intro 10011
= 554 1
mp 1391 2617 2617
intro 10014
intro 10015
mp 1402 2617 10016
intro 10017
dne 10018
mp 1250 10019 2617
spec 3 1 2617
= 554 13
= 462 1
* 0 5
spec 49 5 2617
= 462 1895
subst 10026 17 0 2617 8776
subst 10023 10024 0 10025 10027
refl 1376
law 10029
subst 10022 69 0 10028 10030
subst 10013 2 1 10021 10031
subst 10013 1 127 10020 10032
mp 1377 2617 10033
intro 10034
mp 1251 10012 10035
intro 10036
dne 10037
intro 10038
intro 10039
gen 10040
gen 10041
gen 10042
gen 10043
mp 1645 9970 10044
intro 10045
mp 1582 2617 2617
intro 10047
intro 10048
mp 1584 2617 10049
intro 10050
dne 10051
mp 602 10052 2617
= 554 142
imp 10054 89
imp 1664 10055
imp 10056 89
= 1665 285
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 1664 10062
imp 10063 89
imp 1604 10059
imp 10065 89
+ 2224 1
= 10067 621
imp 10068 89
imp 9874 10069
imp 10070 89
imp 1659 89
imp 4196 10072
+ 1605 5
= 10074 285
imp 10075 89
imp 620 10076
imp 10077 89
= 769 621
imp 10079 89
all 10080
imp 10081 89
+ 2224 17
= 10083 621
imp 10084 89
imp 10082 10085
imp 10086 89
+ 1477 1
= 10088 621
imp 10089 89
imp 9874 10090
imp 10091 89
imp 6598 1622
imp 10093 89
imp 10092 10094
imp 10087 10095
= 323 628
imp 10097 89
all 10098
imp 10099 89
+ 2265 127
= 10101 628
imp 10102 89
imp 10100 10103
imp 10104 89
+ 8061 1
= 10106 628
imp 10107 89
imp 6881 10108
imp 10109 89
= 285 5
imp 4196 89
imp 10111 10112
imp 10113 89
imp 10110 10114
imp 10105 10115
all 10116
= 769 794
imp 10118 89
all 10119
imp 10120 89
+ 2554 17
= 10122 794
imp 10123 89
imp 10121 10124
imp 10125 89
= 7 794
imp 10127 89
all 10128
imp 10129 89
+ 8440 1
= 10131 794
imp 10132 89
imp 10130 10133
imp 10134 89
= 621 5
imp 10136 1622
imp 10137 89
imp 10135 10138
imp 10126 10139
all 10140
all 10141
= 769 827
imp 10143 89
all 10144
imp 10145 89
* 794 127
+ 10147 17
= 10148 827
imp 10149 89
imp 10146 10150
imp 10151 89
= 7 827
imp 10153 89
all 10154
imp 10155 89
+ 8451 1
= 10157 827
imp 10158 89
imp 10156 10159
imp 10160 89
imp 10161 1624
imp 10152 10162
all 10163
all 10164
all 10165
= 1606 1266
imp 10167 89
imp 1604 10168
imp 10169 89
= 1615 1266
imp 10171 89
imp 1614 10172
imp 10173 89
imp 10174 1624
imp 10170 10175
all 10176
all 10177
all 10178
all 10179
spec 1631 285 2617
spec 10180 142 10181
spec 10166 127 10182
spec 10142 5 10183
spec 10117 1 10184
spec 10096 17 10185
mp 10078 10186 2617
mp 10066 10187 2617
mp 1659 2617 2617
intro 10189
intro 10190
mp 10073 10188 10191
intro 10192
dne 10193
subst 10071 5 17 10194 2617
intro 10195
mp 1604 2617 2617
mp 10058 10197 2617
intro 10198
mp 10066 10196 10199
mp 1610 2617 10200
intro 10201
gen 10202
mp 10060 2617 10203
intro 10204
dne 10205
intro 10206
mp 10061 2617 2617
intro 10208
intro 10209
mp 10063 2617 10210
intro 10211
dne 10212
mp 10061 10207 10213
intro 10214
mp 1664 2617 2617
intro 10216
intro 10217
mp 10063 2617 10218
intro 10219
dne 10220
mp 1664 10215 10221
intro 10222
imp 1658 9506
imp 473 10064
imp 10225 89
imp 10224 10226
mp 10225 2617 2617
intro 10228
intro 10229
mp 10227 2617 10230
intro 10231
dne 10232
mp 473 10233 2617
mp 10064 10223 10234
intro 10235
mp 1575 2617 2617
intro 10237
intro 10238
mp 1577 2617 10239
intro 10240
dne 10241
mp 1575 10236 10242
intro 10243
mp 1573 2617 2617
intro 10245
intro 10246
mp 1577 2617 10247
intro 10248
dne 10249
mp 1573 10244 10250
intro 10251
mp 1578 10252 2617
mp 10057 2617 10253
intro 10254
gen 10255
mp 1580 10053 10256
intro 10257
dne 10258
intro 10259
intro 10260
intro 10261
gen 10262
gen 10263
gen 10264
gen 10265
mp 1639 10046 10266
intro 10267
= 285 208
imp 10269 89
all 10270
spec 451 142 2617
= 328 412
imp 10273 89
all 10274
imp 10275 89
= 328 322
imp 10277 89
all 10278
imp 10279 89
= 323 5
imp 10281 89
all 10282
imp 10283 89
imp 10284 361
imp 10280 10285
imp 123 361
imp 332 10287
all 10288
spec 140 51 2617
spec 10289 183 10290
spec 10286 142 10291
imp 112 356
spec 190 0 2617
spec 10293 17 10294
mp 9446 10295 9448
mp 10276 10292 10296
intro 10197
intro 10298
mp 1609 2617 10299
intro 10300
dne 10301
mp 1604 10297 10302
mp 9482 10272 10303
= 142 17
imp 1620 89
imp 10305 10306
imp 10307 89
= 323 6
imp 10309 89
all 10310
imp 10311 89
* 208 142
+ 10313 127
= 10314 621
imp 10315 89
imp 10312 10316
imp 10317 89
* 208 17
+ 10319 5
= 10320 621
imp 10321 89
imp 188 10322
imp 10323 89
= 1980 5
imp 10325 89
all 10326
imp 10327 89
= 8 621
imp 10329 89
all 10330
imp 10331 89
imp 10332 8473
imp 10328 10333
spec 229 142 2617
spec 10334 17 10335
= 769 183
imp 10337 89
all 10338
imp 10339 89
* 6 127
+ 10341 17
= 10342 628
+ 58 142
= 10344 628
imp 10345 477
imp 10343 10346
imp 10340 10347
= 323 412
imp 10349 89
all 10350
imp 10351 89
* 183 5
+ 10353 127
= 10354 794
* 183 1
+ 10356 285
= 10357 794
imp 10358 219
imp 10355 10359
imp 10352 10360
all 10361
+ 667 1
= 10363 322
imp 10364 89
all 10365
imp 10366 89
* 412 5
+ 10368 142
= 10369 827
= 691 827
imp 10371 219
imp 10370 10372
imp 10367 10373
all 10374
all 10375
= 673 1266
= 676 1266
imp 10378 219
imp 10377 10379
imp 671 10380
all 10381
all 10382
all 10383
= 673 1988
= 676 1988
imp 10386 219
imp 10385 10387
imp 671 10388
all 10389
all 10390
all 10391
all 10392
spec 685 621 2617
spec 10393 1 10394
spec 10384 5 10395
spec 10376 127 10396
spec 10362 17 10397
spec 10348 142 10398
mp 188 10399 2617
mp 10321 10400 2617
mp 10315 10401 2617
mp 6777 10336 10402
= 10363 183
imp 10404 89
all 10405
imp 10406 89
* 6 285
+ 10408 142
= 10409 628
+ 58 17
= 10411 628
imp 10412 10332
imp 10410 10413
imp 10407 10414
+ 893 1
= 10416 412
imp 10417 89
all 10418
imp 10419 89
+ 10353 285
= 10421 794
+ 10356 127
= 10423 794
imp 10424 219
imp 10422 10425
imp 10420 10426
all 10427
+ 1313 1
= 10429 322
imp 10430 89
all 10431
imp 10432 89
+ 10368 621
= 10434 827
imp 10435 10372
imp 10433 10436
all 10437
all 10438
spec 10384 127 10395
spec 10439 5 10440
spec 10428 142 10441
spec 10415 17 10442
mp 10312 10443 2617
mp 10315 10444 2617
mp 10321 10445 2617
mp 6968 10403 10446
mp 10305 2617 10447
+ 10313 5
= 10314 10449
+ 1 142
= 10451 42
imp 10452 10305
+ 1 285
= 10454 13
imp 10455 10111
all 10456
spec 46 127 2617
spec 10457 5 10458
spec 10453 10313 10459
= 10409 1
= 628 1
= 10342 10411
subst 2391 142 17 10447 3967
refl 10320
law 10465
subst 10463 17 142 10464 10466
= 1 10342
subst 10468 10320 621 2617 10466
subst 10462 10320 10449 10467 10469
subst 10461 621 10449 10470 2617
mp 10450 10460 10471
mp 1620 10448 10472
intro 10473
intro 10474
mp 10321 2617 2617
intro 10476
intro 10477
mp 10323 2617 10478
intro 10479
dne 10480
mp 10321 10475 10481
intro 10482
mp 188 2617 2617
intro 10484
intro 10485
mp 10323 2617 10486
intro 10487
dne 10488
mp 188 10483 10489
intro 10490
+ 1057 17
= 10492 628
imp 10493 89
imp 7774 10494
imp 10495 89
subst 10496 285 208 2617 2617
mp 10324 10491 10497
intro 10498
mp 10315 2617 2617
intro 10500
intro 10501
mp 10317 2617 10502
intro 10503
dne 10504
mp 10315 10499 10505
intro 10506
mp 10312 2617 2617
intro 10508
intro 10509
mp 10317 2617 10510
intro 10511
dne 10512
mp 10312 10507 10513
intro 10514
= 10363 5
imp 10516 89
all 10517
imp 10518 89
* 1 285
+ 10520 142
= 10521 628
imp 10522 89
imp 10519 10523
imp 10524 89
subst 10525 285 208 2617 2617
mp 10318 10515 10526
mp 10308 2617 10527
intro 10528
gen 10529
mp 10271 10304 10530
intro 10531
dne 10532
intro 10533
intro 10534
gen 10535
gen 10536
gen 10537
gen 10538
gen 10539
gen 10540
mp 1632 10268 10541
intro 10542
= 1376 142
imp 10544 89
imp 532 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 361 10553
spec 1388 5 2617
spec 10554 1 10555
mp 206 2617 8107
intro 10557
mp 3935 8091 10558
mp 361 10556 10559
imp 9783 89
imp 1658 206
imp 1619 89
all 10563
imp 10564 89
imp 473 10565
imp 10566 89
imp 10562 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
spec 10570 5 2617
imp 1578 9982
imp 1619 9885
all 10575
imp 9992 9911
all 10577
all 10578
spec 1589 127 2617
spec 10579 17 10580
spec 10576 5 10581
spec 10574 1 10582
mp 1380 10583 2617
mp 1585 10573 10584
intro 10585
mp 10572 2617 10586
intro 10587
gen 10588
mp 1382 2617 10589
intro 10590
dne 10591
mp 10561 2617 10592
intro 10593
gen 10594
mp 1385 10560 10595
intro 10596
dne 10597
mp 1598 2617 10598
intro 10599
* 5 0
+ 10601 1
= 10602 17
imp 10603 89
imp 349 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 361 10609
imp 10610 89
imp 7830 10611
imp 10612 89
spec 1596 0 2617
spec 3936 1 3937
mp 361 10615 2617
mp 3934 10616 8096
intro 10617
dne 10618
intro 10619
mp 10610 7866 10620
intro 10621
mp 10613 10614 10622
intro 10623
mp 1598 2617 10624
intro 10625
mp 207 10600 10626
intro 10627
dne 10628
gen 10629
gen 10630
mp 1600 10543 10631
intro 10632
spec 3936 17 3937
= 328 183
imp 10635 89
all 10636
imp 10637 89
imp 201 361
imp 10638 10639
spec 10289 208 10290
spec 10640 17 10641
spec 10293 1 10294
mp 112 10643 7782
mp 356 10642 10644
mp 1379 2617 9457
intro 10646
dne 10647
mp 532 10645 10648
mp 602 10634 10649
subst 1390 17 0 2617 4226
mp 9441 10650 10651
intro 10652
dne 10653
intro 10654
mp 1569 2617 10655
spec 1579 1 2617
mp 1380 10657 2617
intro 10658
intro 10659
mp 1582 10656 10660
intro 10661
intro 10662
gen 10663
gen 10664
gen 10665
gen 10666
mp 1590 10633 10667
intro 10668
+ 127 69
+ 0 70
= 10670 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
spec 1475 1 2617
spec 1474 5 10679
+ 142 69
= 10681 10671
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
+ 142 70
= 10670 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
+ 142 163
+ 285 370
= 10697 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
+ 285 163
+ 17 370
= 10706 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
= 10697 10707
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10714 10721
imp 10705 10722
+ 285 1509
= 10724 1521
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
= 10724 1512
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 1519 10738
imp 10731 10739
all 10740
spec 1507 1 2617
spec 1506 5 10742
spec 10741 17 10743
spec 10723 0 10744
+ 127 70
= 10681 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
= 1465 10698
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10714 10760
spec 1531 1 2617
spec 1530 17 10762
spec 10761 5 10763
= 70 285
imp 10765 89
all 10766
imp 10767 89
+ 285 8061
+ 17 2031
= 10769 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 10714
imp 10768 10778
= 370 621
imp 10780 89
all 10781
imp 10782 89
+ 127 8440
+ 17 2167
= 10784 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 1519
imp 10783 10793
all 10794
spec 1541 1 2617
spec 1540 127 10796
spec 10795 17 10797
spec 10779 5 10798
mp 1551 2617 2617
intro 10800
intro 10801
mp 1553 2617 10802
intro 10803
dne 10804
mp 606 2617 2617
intro 10806
intro 10807
mp 1550 10805 10808
intro 10809
dne 10810
mp 606 10799 10811
mp 1486 10812 2617
mp 10753 10764 10813
mp 10696 10745 10814
spec 1544 1 2617
spec 1543 17 10816
mp 525 2617 2617
intro 10818
intro 10819
mp 1553 2617 10820
intro 10821
dne 10822
mp 525 10817 10823
mp 10688 10815 10824
mp 10678 10680 10825
mp 397 2617 10826
mp 606 2617 10811
imp 1715 525
imp 481 10829
all 10830
imp 10831 89
imp 10768 10832
imp 10833 89
imp 10834 89
imp 8902 10835
mp 10834 2617 2617
intro 10837
intro 10838
mp 10836 2617 10839
intro 10840
dne 10841
mp 10831 2617 2617
intro 10843
intro 10844
mp 10833 10842 10845
intro 10846
dne 10847
spec 10830 1 10848
+ 285 69
= 10850 10671
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
spec 1474 127 10679
= 10850 10689
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
+ 621 163
= 10866 10698
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
= 10866 10707
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10714 10880
imp 10873 10881
+ 628 1509
= 10883 1521
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
= 10883 1512
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 1519 10897
imp 10890 10898
all 10899
spec 1506 127 10742
spec 10900 17 10901
spec 10882 0 10902
+ 285 70
= 10681 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
spec 10761 127 10763
= 70 621
imp 10913 89
all 10914
imp 10915 89
= 9665 10785
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 10714
imp 10916 10924
= 370 628
imp 10926 89
all 10927
imp 10928 89
+ 127 8451
+ 17 2449
= 10930 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 1519
imp 10929 10939
all 10940
spec 1540 142 10796
spec 10941 17 10942
spec 10925 127 10943
mp 481 10944 2617
+ 142 2031
= 10769 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
+ 621 8440
= 10954 10785
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
+ 17 8440
+ 621 2167
= 10962 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10961 10970
+ 17 8451
= 10972 9686
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10938 10979
all 10980
spec 1531 142 2617
spec 10981 127 10982
spec 10971 17 10983
mp 10953 10984 2617
mp 9662 10945 10985
mp 10911 10912 10986
mp 10865 10903 10987
mp 525 10817 2617
mp 10688 10988 10989
mp 10857 10858 10990
mp 606 10849 10991
mp 481 10992 2617
intro 10993
intro 10994
gen 10995
mp 1556 10828 10996
intro 10997
mp 1559 10827 10998
intro 10999
intro 11000
intro 11001
gen 11002
gen 11003
gen 11004
gen 11005
mp 1568 10669 11006
intro 11007
+ 0 1511
= 1510 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
+ 17 9817
= 11017 1466
imp 11018 89
all 11019
imp 11020 89
spec 11014 0 2617
+ 5 9810
= 11023 10671
spec 11019 1 2617
= 11017 1
= 163 1
+ 0 163
= 1 11028
= 11028 1
+ 0 1895
spec 3 1895 2617
= 11028 2
refl 10671
law 11034
subst 11033 70 1895 8888 11035
subst 11030 11031 1895 11032 11036
subst 11029 10671 1895 11037 11035
subst 11027 1895 10671 11038 8888
subst 8887 70 5 2617 8890
subst 1621 70 10671 11039 11040
add0 5
law 11042
= 11017 25
refl 11023
law 11045
subst 11044 9810 0 9826 11046
subst 11026 7992 5 11043 11047
subst 11026 5 10671 11041 11048
mp 11024 11025 11049
intro 11050
mp 11021 11022 11051
intro 11052
mp 11016 2617 11053
intro 11054
gen 11055
mp 1106 2617 11056
intro 11057
dne 11058
intro 11059
gen 11060
gen 11061
mp 1545 11008 11062
intro 11063
+ 127 2031
= 9654 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
+ 142 2167
= 9665 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
+ 621 8451
+ 285 2449
= 11081 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
* 628 462
+ 285 11090
= 11091 11073
imp 11092 89
all 11093
imp 11094 89
spec 11087 69 2617
* 621 69
+ 142 11097
* 621 70
+ 127 11099
= 11098 11100
spec 11093 70 2617
= 11091 1
* 9109 5
+ 142 11104
* 628 127
* 11106 17
+ 285 11107
= 11108 1
+ 285 9109
= 11110 1
= 9654 1
+ 127 9110
* 11106 5
+ 142 11114
= 11115 1
* 17 621
* 1 11117
+ 11118 127
* 628 163
+ 142 11120
= 1 11121
= 11121 1
+ 127 11118
= 143 10451
spec 15 127 2617
spec 11125 11118 11126
= 11121 143
= 11120 1
* 621 1895
* 628 6060
= 11131 1
* 1 9109
* 5 11106
= 11134 59
spec 8428 17 8429
refl 11133
law 11137
subst 11135 9109 11117 11136 11138
* 8325 17
spec 8436 17 8437
* 2031 17
* 8440 127
= 11143 1057
refl 11142
law 11145
subst 11144 2031 8325 8443 11146
= 1 11143
spec 8450 17 8457
subst 11148 11142 11130 11149 11146
subst 11132 11142 11140 11147 11150
subst 11132 11140 11133 11141 11151
subst 11132 11133 11118 11139 11152
= 11120 2167
refl 11099
law 11155
subst 11154 70 1895 8888 11156
subst 11129 11130 11118 11153 11157
refl 11100
law 11159
subst 11128 11099 11118 11158 11160
subst 11123 11124 11119 11127 11161
subst 11122 11100 11119 11162 11160
= 11115 143
= 11114 1
* 11117 1
* 127 628
* 11167 5
= 11168 1
* 17 8325
* 127 862
= 11171 1
* 1895 621
spec 9255 621 9256
* 70 621
* 163 628
= 11176 8427
refl 11175
law 11178
subst 11177 70 1895 8888 11179
= 1 11176
spec 6106 621 9267
subst 11181 11175 11170 11182 11179
subst 11172 11175 11173 11180 11183
subst 11172 11173 11118 11174 11184
* 17 2031
* 127 8440
= 11187 370
refl 11186
law 11189
subst 11188 2031 8325 8443 11190
* 11167 1
* 127 2167
= 11192 11193
spec 9265 621 9266
spec 11194 1 11195
subst 11169 11186 11170 11191 11196
subst 11169 11170 11118 11185 11197
= 11114 64
refl 9110
law 11200
subst 11199 9109 11117 11136 11201
subst 11165 11166 11118 11198 11202
refl 11113
law 11204
subst 11164 9110 11118 11203 11205
subst 11116 11124 11119 11127 11206
subst 11116 11119 11100 11163 11207
+ 142 64
= 9654 11209
= 1 11106
refl 9109
law 11212
subst 11211 9109 285 2617 11213
refl 1479
law 11215
subst 11210 285 9109 11214 11216
subst 11112 11113 11100 11208 11217
subst 11111 1479 11100 11218 2617
+ 285 1895
= 11108 11220
refl 11105
law 11222
subst 11221 9109 285 2617 11223
subst 11109 1478 11100 11219 11224
* 5 11117
+ 11226 142
= 1 11108
+ 142 11226
= 1861 10454
spec 15 142 2617
spec 11230 11226 11231
= 11108 1861
= 11107 1
* 11117 5
* 11167 17
= 11236 1
* 17 936
* 17 628
* 127 11239
= 11240 1
* 6086 621
= 9246 9272
spec 6107 17 6108
spec 11243 621 11244
* 69 621
* 462 628
= 11247 8427
refl 11246
law 11249
subst 11248 69 6086 8769 11250
= 1 11247
= 1252 9235
spec 9265 5 9266
spec 11253 621 11254
subst 11252 11246 11238 11255 11250
subst 11241 11246 11242 11251 11256
subst 11241 11242 11226 11245 11257
* 17 8061
* 127 8424
= 11260 370
refl 11259
law 11262
subst 11261 8061 936 8430 11263
spec 11194 5 11195
subst 11237 11259 11238 11264 11265
subst 11237 11238 11226 11258 11266
= 11107 1895
refl 11104
law 11269
subst 11268 9109 11117 11136 11270
subst 11234 11235 11226 11267 11271
subst 11233 11104 11226 11272 11223
subst 11109 11229 11227 11232 11273
subst 11228 11105 11227 11274 11223
= 11091 1861
= 11090 1
* 621 6086
* 628 1735
= 11279 1
* 5 9109
* 17 11106
= 11282 70
refl 11281
law 11284
subst 11283 9109 11117 11136 11285
* 936 17
* 11239 1
* 17 2167
= 11288 11289
spec 6107 621 6108
spec 11290 17 11291
* 8061 17
* 8424 127
= 11294 1057
refl 11293
law 11296
subst 11295 8061 936 8430 11297
= 1 11294
* 8424 1
* 628 70
= 11300 11301
spec 8455 5 8456
spec 11302 17 11303
subst 11299 11293 11278 11304 11297
subst 11280 11293 11287 11298 11305
subst 11280 11287 11281 11292 11306
subst 11280 11281 11226 11286 11307
= 11090 2167
refl 11097
law 11310
subst 11309 69 6086 8769 11311
subst 11277 11278 11226 11308 11312
refl 11098
law 11314
subst 11276 11097 11226 11313 11315
subst 11103 11229 11227 11232 11316
subst 11103 11227 11105 11275 11317
subst 11103 11105 11100 11225 11318
mp 11101 11102 11319
intro 11320
mp 11095 11096 11321
intro 11322
mp 11089 2617 11323
intro 11324
gen 11325
mp 1482 2617 11326
intro 11327
dne 11328
mp 11080 2617 11329
intro 11330
gen 11331
mp 1485 2617 11332
intro 11333
dne 11334
mp 11072 2617 11335
intro 11336
gen 11337
mp 1535 2617 11338
intro 11339
dne 11340
intro 11341
intro 11342
gen 11343
gen 11344
gen 11345
gen 11346
mp 1542 11064 11347
intro 11348
spec 9660 1 2617
= 1512 1510
spec 9648 5 2617
+ 142 8025
= 1 11353
refl 1510
law 11355
subst 11354 1510 1512 2617 11356
mp 11351 11352 11357
intro 11358
mp 9650 11350 11359
intro 11360
mp 9662 2617 11361
intro 11362
gen 11363
mp 1515 2617 11364
intro 11365
dne 11366
mp 9653 2617 11367
intro 11368
gen 11369
mp 1518 2617 11370
intro 11371
dne 11372
intro 11373
gen 11374
gen 11375
gen 11376
mp 1532 11349 11377
intro 11378
= 10769 11065
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
= 10954 11073
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
+ 628 8451
= 11394 11082
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
+ 794 5770
+ 621 2670
= 11402 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
* 794 148
+ 628 11411
= 11412 11082
imp 11413 89
all 11414
imp 11415 89
spec 11408 150 2617
* 628 150
+ 621 11418
* 628 25
+ 142 11420
= 11419 11421
spec 11414 25 2617
= 11412 1
+ 621 11106
+ 11425 8440
* 794 142
+ 628 11427
* 794 17
+ 11428 11429
= 11430 1
+ 285 8424
+ 11432 8440
+ 621 10147
+ 11434 11429
= 11435 1
+ 9665 8424
+ 621 11429
+ 11438 10147
= 11439 1
+ 11073 8424
+ 285 8451
+ 11442 10147
= 11443 1
+ 11239 142
+ 8427 11445
* 794 150
+ 285 11447
= 1 11448
= 11448 1
+ 8427 11239
+ 142 11451
* 127 794
+ 1011 11453
+ 285 11454
= 11455 1
+ 142 11239
+ 8427 11457
+ 285 11453
+ 1011 11459
+ 1011 1
= 11460 11461
spec 11230 11239 11231
refl 11458
law 11464
subst 11462 11457 11445 11463 11465
+ 285 11461
+ 1011 1861
= 11467 11468
+ 621 8
+ 5 1980
= 11470 11471
all 11472
spec 34 142 2617
spec 11473 8427 11474
spec 11469 11239 11475
subst 11456 11458 11446 11466 11476
= 11448 1861
= 11447 1
* 628 42
+ 5 127
* 794 11481
= 11482 1
+ 2167 8424
+ 8451 10147
= 11485 1
+ 8427 8424
+ 1011 10147
= 11488 11461
* 1 794
= 2449 11490
spec 66 628 2617
spec 11491 17 11492
refl 11487
law 11494
subst 11489 8424 11239 11493 11495
+ 1 10147
= 11485 11497
spec 11491 1 11492
refl 11484
law 11500
subst 11498 2167 8427 11499 11501
subst 11486 11487 11451 11496 11502
* 794 8
+ 8451 2449
= 11504 11505
* 827 8
+ 5770 2670
= 11507 11508
all 11509
spec 74 628 2617
spec 11510 1 11511
spec 11506 17 11512
subst 11483 11484 11451 11503 11513
= 11447 2449
= 128 3969
spec 15 17 2617
spec 11516 1 11517
refl 11420
law 11519
subst 11515 25 42 11518 11520
subst 11479 11480 11451 11514 11521
refl 11421
law 11523
subst 11478 11420 11451 11522 11524
subst 11450 11452 11446 11477 11525
subst 11449 11421 11446 11526 11524
+ 8427 142
+ 11528 11239
+ 1011 285
+ 11530 11453
= 11531 1
+ 11530 1
= 11533 11468
* 17 827
+ 11535 5
+ 11536 1
+ 11535 8
= 11537 11538
all 11539
spec 23 8427 2617
spec 11540 142 11541
spec 11534 11239 11542
subst 11532 11458 11446 11466 11543
+ 11528 8424
+ 11530 10147
= 11546 11533
refl 11545
law 11548
subst 11547 8424 11239 11493 11549
= 11443 11497
= 11442 1
+ 142 8427
spec 11230 8427 11231
= 11442 1861
refl 11073
law 11556
subst 11555 2167 8427 11499 11557
subst 11552 11553 11528 11554 11558
refl 11441
law 11560
subst 11551 11073 11528 11559 11561
subst 11444 11545 11529 11550 11562
subst 11444 11529 11446 11544 11563
subst 11444 11446 11421 11527 11564
= 11439 11497
refl 11437
law 11567
subst 11566 9665 11073 2617 11568
subst 11440 11441 11421 11565 11569
+ 11239 285
+ 862 11571
= 1 11439
+ 862 285
+ 11574 11239
* 17 794
+ 11576 621
+ 11577 11453
= 11578 1
+ 285 11239
+ 862 11580
+ 621 11453
+ 11576 11582
+ 11576 1
= 11583 11584
+ 1 621
= 1980 11586
spec 15 285 2617
spec 11587 11239 11588
refl 11581
law 11590
subst 11585 11580 11571 11589 11591
+ 11577 1
+ 11576 1980
= 11593 11594
+ 8294 5
+ 11596 1
+ 8294 8
= 11597 11598
all 11599
spec 23 862 2617
spec 11600 285 11601
spec 11595 11239 11602
subst 11579 11581 11572 11592 11603
+ 11574 8424
+ 11577 10147
= 11606 11593
refl 11605
law 11608
subst 11607 8424 11239 11493 11609
= 11438 1
+ 285 862
spec 11587 862 11588
= 11438 1980
spec 11491 5 11492
refl 9665
law 11616
subst 11614 8440 862 11615 11617
subst 11611 11612 11574 11613 11618
subst 11566 9665 11574 11619 11568
subst 11440 11605 11575 11610 11620
subst 11440 11575 11572 11604 11621
subst 11573 11437 11572 11622 11568
+ 11571 862
+ 11453 621
+ 11625 11576
= 11626 1
+ 11239 11574
+ 11453 11584
+ 11453 1
+ 11576 11630
= 11629 11631
* 142 827
+ 11633 8
+ 11633 1
+ 5 11635
= 11634 11636
all 11637
spec 34 11239 2617
spec 11638 862 11639
spec 11632 285 11640
+ 11239 11612
+ 621 11576
+ 11453 11643
= 11644 11630
refl 11642
law 11646
subst 11645 11612 11574 11613 11647
+ 11625 1
+ 11453 1980
= 11649 11650
+ 11633 5
+ 11652 1
= 11653 11634
all 11654
spec 23 11239 2617
spec 11655 285 11656
spec 11651 862 11657
subst 11627 11642 11628 11648 11658
subst 11627 11628 11572 11641 11659
+ 11571 8440
+ 11625 11429
= 11662 11649
refl 11661
law 11664
subst 11663 8440 862 11615 11665
+ 1 11429
= 11435 11667
= 11434 1
= 11434 1980
refl 11432
law 11671
subst 11670 8424 11239 11493 11672
subst 11669 11580 11571 11589 11673
refl 11433
law 11675
subst 11668 11432 11571 11674 11676
subst 11436 11661 11624 11666 11677
subst 11436 11624 11572 11660 11678
subst 11436 11572 11437 11623 11679
subst 11436 11437 11421 11570 11680
= 11430 11667
refl 11426
law 11683
subst 11682 11425 11432 2617 11684
subst 11431 11433 11421 11681 11685
+ 11167 621
+ 862 11687
= 1 11430
+ 11687 862
* 142 794
+ 11691 628
+ 11692 11576
= 11693 1
+ 862 621
+ 11167 11695
+ 11691 11584
+ 11691 1
+ 11576 11698
= 11697 11699
* 285 827
+ 11701 8
+ 11701 1
+ 5 11703
= 11702 11704
all 11705
spec 34 11167 2617
spec 11706 862 11707
spec 11700 621 11708
+ 621 862
+ 11167 11710
+ 628 11576
+ 11691 11712
= 11713 11698
+ 1 628
= 2122 11715
spec 15 621 2617
spec 11716 862 11717
refl 11711
law 11719
subst 11714 11710 11695 11718 11720
+ 11692 1
+ 11691 2122
= 11722 11723
+ 11701 5
+ 11725 1
= 11726 11702
all 11727
spec 23 11167 2617
spec 11728 621 11729
spec 11724 862 11730
subst 11694 11711 11696 11721 11731
subst 11694 11696 11688 11709 11732
+ 11687 8440
+ 11692 11429
= 11735 11722
refl 11734
law 11737
subst 11736 8440 862 11615 11738
= 11428 1
+ 621 11167
spec 11716 11167 11717
= 11428 2122
spec 11491 127 11492
refl 11425
law 11745
subst 11743 11106 11167 11744 11746
subst 11740 11741 11687 11742 11747
subst 11682 11425 11687 11748 11684
subst 11431 11734 11690 11739 11749
subst 11431 11690 11688 11733 11750
subst 11689 11426 11688 11751 11684
+ 862 11167
+ 621 11753
+ 11576 11691
+ 628 11755
= 11756 1
+ 862 11741
+ 628 11691
+ 11576 11759
= 11760 11584
refl 11758
law 11762
subst 11761 11741 11687 11742 11763
+ 628 11584
+ 11576 2122
= 11765 11766
+ 794 8
+ 5 2398
= 11768 11769
all 11770
spec 34 621 2617
spec 11771 862 11772
spec 11767 11167 11773
subst 11757 11758 11688 11764 11774
= 11412 2122
= 11411 1
* 628 11481
+ 17 142
* 794 11779
= 11780 1
+ 8440 11106
+ 11429 11427
= 11783 1
+ 862 11106
+ 11576 11427
= 11786 11584
refl 11785
law 11788
subst 11787 11106 11167 11744 11789
+ 1 11427
= 11783 11791
refl 11782
law 11793
subst 11792 8440 862 11615 11794
subst 11784 11785 11753 11790 11795
* 794 25
+ 11429 2449
= 11797 11798
spec 11510 5 11511
spec 11799 127 11800
subst 11781 11782 11753 11796 11801
= 11411 2449
spec 11125 5 11126
refl 11418
law 11805
subst 11803 150 11481 11804 11806
subst 11777 11778 11753 11802 11807
refl 11419
law 11809
subst 11776 11418 11753 11808 11810
subst 11424 11754 11688 11775 11811
subst 11424 11688 11426 11752 11812
subst 11424 11426 11421 11686 11813
mp 11422 11423 11814
intro 11815
mp 11416 11417 11816
intro 11817
mp 11410 2617 11818
intro 11819
gen 11820
mp 11076 2617 11821
intro 11822
dne 11823
mp 11401 2617 11824
intro 11825
gen 11826
mp 11079 2617 11827
intro 11828
dne 11829
mp 11393 2617 11830
intro 11831
gen 11832
mp 1482 2617 11833
intro 11834
dne 11835
mp 11386 2617 11836
intro 11837
gen 11838
mp 1485 2617 11839
intro 11840
dne 11841
intro 11842
intro 11843
gen 11844
gen 11845
gen 11846
gen 11847
mp 1508 11379 11848
intro 11849
+ 127 161
= 1511 11851
imp 11852 89
all 11853
imp 11854 89
= 1511 161
imp 11856 89
all 11857
imp 11858 89
+ 142 5
= 1300 11860
imp 11861 89
all 11862
imp 11863 89
= 1300 142
imp 11865 89
all 11866
imp 11867 89
imp 11864 11868
imp 1304 11869
= 2031 18
imp 11871 89
all 11872
imp 11873 89
= 2031 17
imp 11875 89
all 11876
imp 11877 89
imp 11874 11878
imp 2074 11879
all 11880
spec 1463 127 2617
spec 11881 17 11882
spec 11870 163 11883
= 163 163
spec 11857 5 2617
refl 163
law 11887
mp 11885 11886 11888
intro 11889
mp 11859 11884 11890
= 370 1465
spec 11853 1 2617
= 1 11851
refl 1465
law 11895
subst 11894 1465 1466 2617 11896
+ 0 1509
= 1 11898
= 11898 1
+ 0 1057
spec 3 1057 2617
= 11898 2
refl 1466
law 11904
subst 11903 370 1057 6139 11905
subst 11900 11901 1057 11902 11906
subst 11899 1466 1057 11907 11905
subst 8115 1057 1466 11908 6139
subst 8115 1466 1465 11897 11909
mp 11892 11893 11910
intro 11911
mp 11855 11891 11912
mp 1536 2617 11913
intro 11914
gen 11915
mp 1469 2617 11916
intro 11917
dne 11918
mp 374 2617 11919
intro 11920
gen 11921
mp 1472 2617 11922
intro 11923
dne 11924
intro 11925
gen 11926
gen 11927
mp 1476 11850 11928
intro 11929
+ 5 17
= 370 11931
imp 11932 89
all 11933
imp 11934 89
= 1511 17
imp 11936 89
all 11937
imp 11938 89
= 1511 18
imp 11940 89
all 11941
imp 11942 89
imp 11943 1840
imp 11939 11944
= 1300 18
imp 11946 89
all 11947
imp 11948 89
imp 11949 1304
imp 1907 11950
all 11951
spec 1458 17 2617
spec 11952 1 11953
spec 11945 5 11954
mp 1111 11955 2617
spec 9945 1 9946
subst 1840 8 13 11957 2617
mp 11935 11956 11958
intro 11959
intro 11960
gen 11961
gen 11962
gen 11963
mp 1464 11930 11964
intro 11965
= 1511 2221
imp 11967 89
all 11968
= 1300 127
imp 11970 89
all 11971
imp 11972 89
+ 3043 1
= 11974 142
imp 11975 89
all 11976
imp 11977 89
spec 102 142 2617
subst 2074 0 17 10651 11979
intro 11980
= 128 0
imp 11982 89
all 11983
imp 11984 89
spec 1364 17 2617
+ 127 142
+ 11987 1
+ 0 142
= 11988 11989
imp 11990 89
all 11991
imp 11992 89
+ 11860 1
+ 0 5
= 11994 11995
imp 11996 89
all 11997
imp 11998 89
= 143 0
imp 12000 89
all 12001
imp 12002 89
imp 11999 12003
+ 584 1
= 12005 18
imp 12006 89
all 12007
imp 12008 89
imp 12009 6995
all 12010
spec 181 17 2617
spec 12011 0 12012
spec 12004 127 12013
= 11974 11989
imp 12015 89
all 12016
imp 12017 89
= 11988 3043
imp 12019 89
all 12020
imp 12021 89
+ 142 285
+ 12023 1
= 12024 4793
imp 12025 89
all 12026
imp 12027 89
+ 4793 1
= 12029 5
imp 12030 89
all 12031
imp 12032 89
= 12024 5
imp 12034 89
all 12035
imp 12036 89
imp 12033 12037
imp 12028 12038
+ 0 127
+ 285 621
+ 12041 1
= 12042 17
imp 12043 89
all 12044
imp 12045 89
= 12042 5
imp 12047 89
all 12048
imp 12049 89
imp 123 12050
imp 12046 12051
all 12052
+ 17 127
spec 140 12054 2617
spec 12053 2221 12055
spec 12039 12040 12056
= 12054 2221
= 11987 1
imp 12059 12037
spec 125 12054 2617
spec 12060 2221 12061
spec 11125 17 11126
refl 2221
law 12064
subst 4679 2221 12054 12063 12065
mp 12058 12062 12066
mp 12022 12057 12067
= 143 11989
imp 12069 89
all 12070
imp 12071 89
= 12029 285
imp 12073 89
all 12074
imp 12075 89
imp 6749 12033
imp 12076 12077
+ 621 285
+ 12079 1
= 12080 17
imp 12081 89
all 12082
imp 12083 89
= 12080 5
imp 12085 89
all 12086
imp 12087 89
imp 123 12088
imp 12084 12089
all 12090
spec 140 2221 2617
spec 12091 127 12092
spec 12078 12040 12093
mp 11978 12094 2617
= 127 12040
imp 4079 6749
spec 125 127 2617
spec 12097 12040 12098
= 1 11989
spec 3 127 2617
refl 12040
law 12102
subst 12100 12040 127 12101 12103
mp 12096 12099 12104
mp 12072 12095 12105
mp 12018 12068 12106
mp 11993 12014 12107
mp 11985 11986 12108
mp 1250 11981 12109
intro 12110
= 10088 142
imp 12112 89
all 12113
imp 12114 89
= 11974 1477
imp 12116 89
all 12117
imp 12118 89
= 12029 9109
imp 12120 89
all 12121
imp 12122 89
+ 9109 1
= 12124 5
imp 12125 89
all 12126
imp 12127 89
imp 12128 12033
imp 12123 12129
spec 12091 1511 12092
spec 12130 127 12131
= 2221 1511
imp 3044 12033
spec 125 2221 2617
spec 12134 1511 12135
= 1 1477
refl 1511
law 12138
subst 12137 1511 2221 2617 12139
mp 12133 12136 12140
mp 12119 12132 12141
= 8030 142
imp 12143 89
all 12144
imp 12145 89
= 10088 8025
imp 12147 89
all 12148
imp 12149 89
= 12124 5901
imp 12151 89
all 12152
imp 12153 89
+ 5901 1
= 12155 5
imp 12156 89
all 12157
imp 12158 89
imp 12159 12128
imp 12154 12160
+ 11106 1
= 12162 17
imp 12163 89
all 12164
imp 12165 89
= 12162 5
imp 12167 89
all 12168
imp 12169 89
imp 123 12170
imp 12166 12171
all 12172
spec 140 1511 2617
spec 12173 1509 12174
spec 12161 127 12175
= 1861 285
imp 12177 89
all 12178
imp 12179 89
= 1980 621
imp 12181 89
all 12182
imp 12183 89
= 12124 8061
imp 12185 89
all 12186
imp 12187 89
imp 123 12188
imp 12184 12189
= 2122 628
imp 12191 89
all 12192
imp 12193 89
+ 8424 1
= 12195 8440
imp 12196 89
all 12197
imp 12198 89
imp 123 12199
imp 12194 12200
all 12201
= 2398 127
imp 12203 89
all 12204
imp 12205 89
+ 11429 1
= 12207 163
imp 12208 89
all 12209
imp 12210 89
imp 123 12211
imp 12206 12212
all 12213
all 12214
spec 172 142 2617
spec 12215 142 12216
spec 12202 1 12217
spec 12190 5 12218
spec 107 142 2617
mp 12180 12219 12220
imp 401 393
spec 221 5 2617
spec 12222 1 12223
mp 215 12224 2617
mp 219 12221 12225
mp 12150 12176 12226
= 1509 127
= 8025 1
imp 12229 12159
spec 125 1509 2617
spec 12230 127 12231
mp 12228 12232 2617
mp 12146 12227 12233
mp 12115 12142 12234
mp 11978 12111 12235
mp 11973 2617 12236
intro 12237
= 2031 142
imp 12239 89
all 12240
imp 12241 89
spec 12240 1 2617
= 9646 3043
+ 1 8061
= 12245 10451
= 8061 142
imp 12246 12247
+ 1 8424
= 12249 13
= 8424 5
imp 12250 12251
all 12252
spec 46 1300 2617
spec 12253 127 12254
spec 12248 142 12255
= 10769 1
+ 8025 1300
+ 5901 8061
= 12259 1
* 285 25
* 621 150
= 12262 1
= 12262 2031
refl 12261
law 12265
subst 12264 25 5 2617 12266
subst 12263 1477 3043 2617 12267
= 1 12262
* 621 128
+ 5901 2031
= 12270 12271
* 628 8
+ 8440 2167
= 12273 12274
all 12275
spec 74 285 2617
spec 12276 17 12277
spec 12272 1 12278
subst 12269 12261 12258 12279 12266
subst 12260 12261 3043 12268 12280
= 10769 12245
= 1 5901
refl 8025
law 12284
subst 12283 8025 142 2617 12285
refl 9646
law 12287
subst 12282 142 8025 12286 12288
subst 12257 12258 3043 12281 12289
mp 12244 12256 12290
mp 11970 12243 12291
intro 12292
mp 12242 2617 12293
intro 12294
gen 12295
mp 122 2617 12296
intro 12297
dne 12298
mp 11973 2617 12299
intro 12300
mp 215 12238 12301
intro 12302
dne 12303
mp 11973 2617 12304
intro 12305
gen 12306
mp 11969 2617 12307
intro 12308
dne 12309
mp 11939 2617 12310
intro 12311
gen 12312
mp 373 2617 12313
intro 12314
dne 12315
intro 12316
intro 12317
gen 12318
gen 12319
gen 12320
mp 1459 11966 12321
intro 12322
mp 1434 2617 2617
intro 12324
intro 12325
mp 1436 2617 12326
intro 12327
dne 12328
mp 397 2617 2617
intro 12330
intro 12331
mp 1433 12329 12332
intro 12333
dne 12334
mp 397 2617 12335
mp 1436 2617 10820
intro 12337
dne 12338
mp 525 2617 12339
imp 606 525
imp 481 12341
all 12342
imp 12343 89
imp 8781 12344
imp 12345 89
imp 12346 89
imp 8902 12347
mp 12346 2617 2617
intro 12349
intro 12350
mp 12348 2617 12351
intro 12352
dne 12353
mp 12343 2617 2617
intro 12355
intro 12356
mp 12345 12354 12357
intro 12358
dne 12359
spec 12342 1 12360
mp 606 12361 2617
mp 525 12362 2617
intro 12363
intro 12364
gen 12365
mp 1440 12340 12366
intro 12367
mp 1443 12336 12368
intro 12369
intro 12370
gen 12371
gen 12372
gen 12373
mp 1450 12323 12374
intro 12375
imp 1403 89
all 12377
imp 12378 89
imp 9868 89
all 12380
imp 12381 89
spec 12380 1 2617
imp 1578 9868
imp 1619 9897
all 12385
imp 9992 9924
all 12387
all 12388
spec 1407 127 2617
spec 12389 17 12390
spec 12386 5 12391
spec 12384 1 12392
mp 1380 12393 2617
mp 1403 12383 12394
intro 12395
mp 12382 2617 12396
intro 12397
gen 12398
mp 1382 2617 12399
intro 12400
dne 12401
mp 12379 2617 12402
intro 12403
gen 12404
mp 1385 10560 12405
intro 12406
dne 12407
mp 1426 2617 12408
intro 12409
= 5 5
imp 206 12411
+ 59 17
= 12413 17
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 201 12418
imp 12419 89
imp 361 12420
imp 12421 89
imp 12412 12422
imp 12423 89
spec 1424 5 2617
intro 7116
mp 12412 2617 12426
mp 12421 12427 10620
intro 12428
mp 12424 12425 12429
intro 12430
mp 1426 2617 12431
intro 12432
mp 207 12410 12433
intro 12434
dne 12435
gen 12436
gen 12437
mp 1428 12376 12438
intro 12439
mp 1391 2617 10655
mp 532 2617 10648
spec 1394 5 2617
mp 1379 2617 10007
intro 12444
dne 12445
mp 1377 12443 12446
intro 12447
mp 1396 12442 12448
intro 12449
intro 12450
mp 1400 12441 12451
intro 12452
intro 12453
gen 12454
gen 12455
gen 12456
gen 12457
mp 1408 12440 12458
intro 12459
spec 451 1 2617
mp 361 12461 2617
imp 9777 89
all 12463
imp 12464 89
imp 9790 89
all 12466
imp 12467 89
subst 1410 5 208 2617 7116
+ 10356 5
= 12470 142
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 7722 12475
imp 12476 89
imp 12477 89
all 12478
spec 429 1 2617
spec 428 17 12480
+ 10368 1
= 12482 285
imp 12483 89
imp 9424 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
= 7 667
imp 12493 89
all 12494
imp 12495 89
+ 672 1
= 12497 621
imp 12498 89
imp 12496 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
spec 12505 1 2617
imp 690 12472
imp 12509 89
spec 12487 5 2617
mp 690 2617 2617
mp 12471 12512 2617
intro 12513
mp 12510 12511 12514
intro 12515
mp 12489 12508 12516
intro 12517
mp 12507 2617 12518
intro 12519
gen 12520
mp 12473 2617 12521
intro 12522
dne 12523
intro 12524
mp 12474 2617 2617
intro 12526
intro 12527
mp 12476 2617 12528
intro 12529
dne 12530
mp 12474 12525 12531
intro 12532
mp 7722 2617 2617
intro 12534
intro 12535
mp 12476 2617 12536
intro 12537
dne 12538
mp 7722 12533 12539
intro 12540
mp 12477 12541 2617
mp 12492 2617 12542
intro 12543
gen 12544
mp 12479 12481 12545
intro 12546
dne 12547
subst 12468 208 5 12469 12548
mp 12465 2617 12549
intro 12550
gen 12551
mp 211 12462 12552
intro 12553
dne 12554
intro 12555
gen 12556
gen 12557
mp 1389 12460 12558
intro 12559
mp 102 2617 9210
spec 92 1 2617
mp 92 2617 12562
gen 7893
mp 1368 12563 12564
intro 12565
mp 1371 12561 12566
intro 12567
gen 12568
mp 1375 12560 12569
intro 12570
spec 229 1 2617
spec 228 0 12572
mp 1363 12573 2617
mp 112 12574 7782
intro 12575
gen 12576
mp 1365 12571 12577
intro 12578
imp 1296 89
all 12580
imp 787 2004
all 12582
all 12583
imp 12584 881
imp 12585 89
imp 12586 89
imp 265 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
spec 1102 142 2617
spec 12598 5 12599
imp 3977 2004
all 12601
all 12602
imp 12603 3997
imp 12604 89
imp 12605 89
imp 265 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 787 2145
all 12617
all 12618
imp 12619 881
imp 12620 89
imp 12621 89
imp 265 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
spec 1102 285 2617
spec 12633 142 12634
= 11288 285
imp 12636 89
all 12637
imp 12638 89
= 2167 127
imp 12640 89
all 12641
imp 12642 89
= 11288 1735
imp 12644 89
all 12645
imp 12646 89
* 11453 1
= 12648 163
imp 12649 89
all 12650
imp 12651 89
imp 12652 2453
imp 1251 12653
* 161 1
= 12655 1509
imp 12656 89
all 12657
imp 12658 89
imp 12659 1107
imp 1903 12660
all 12661
spec 1260 5 2617
spec 12662 621 12663
spec 12654 17 12664
subst 9203 6086 142 2617 9208
subst 8473 6086 0 9206 12666
mp 1986 2617 12667
intro 12668
mp 2302 12665 12669
= 12648 5
imp 12671 89
all 12672
imp 12673 89
subst 12674 142 6086 12666 2617
mp 12647 12670 12675
mp 12643 2617 12676
intro 12677
= 11288 5
imp 12679 89
all 12680
imp 12681 89
= 12648 17
imp 12683 89
all 12684
imp 12685 89
imp 1107 12674
imp 12686 12687
* 11633 1
= 12689 17
imp 12690 89
all 12691
imp 12692 89
= 12689 5
imp 12694 89
all 12695
imp 12696 89
imp 1107 12697
imp 12693 12698
all 12699
spec 1115 936 2617
spec 12700 1 12701
spec 12688 142 12702
imp 8226 2004
all 12704
all 12705
s 11633
+ 12707 1
= 12708 8232
imp 12709 89
all 12710
imp 12711 89
+ 8237 11633
= 17 12713
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12712 12718
imp 12719 89
imp 12720 89
imp 12706 12721
imp 12722 89
imp 12723 89
imp 265 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
= 323 621
imp 12733 89
all 12734
imp 12735 89
= 10363 628
imp 12737 89
all 12738
imp 12739 89
imp 8171 2145
all 12741
all 12742
* 285 1266
s 12744
+ 12745 1
= 12746 8177
imp 12747 89
all 12748
imp 12749 89
+ 8182 12744
= 17 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12750 12756
imp 12757 89
imp 12758 89
imp 12743 12759
imp 12760 89
imp 12761 89
imp 265 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 3091 2145
all 12771
all 12772
imp 12773 3111
imp 12774 89
imp 12775 89
imp 265 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 12674
imp 12770 12785
imp 12740 12786
= 10416 794
imp 12788 89
all 12789
imp 12790 89
= 184 3156
imp 12792 89
all 12793
imp 12794 89
imp 12795 2422
all 12796
all 12797
s 3981
* 12799 5
s 12800
= 323 12801
imp 12802 89
all 12803
imp 12804 89
* 1 12801
+ 12806 142
= 17 12807
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 12805 12812
imp 12813 89
imp 12814 89
imp 12798 12815
imp 12816 89
imp 12817 89
imp 265 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 3152 2422
all 12827
all 12828
imp 12829 3172
imp 12830 89
imp 12831 89
imp 265 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 1107
imp 12826 12841
imp 12791 12842
all 12843
= 10429 127
imp 12845 89
all 12846
imp 12847 89
= 184 3302
imp 12849 89
all 12850
imp 12851 89
imp 12852 2643
all 12853
all 12854
s 3095
* 12856 5
s 12857
= 323 12858
imp 12859 89
all 12860
imp 12861 89
* 1 12858
+ 12863 142
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
imp 12871 89
imp 12855 12872
imp 12873 89
imp 12874 89
imp 265 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 2657 1107
imp 12883 12884
imp 12848 12885
all 12886
all 12887
imp 1197 2714
all 12889
all 12890
imp 12891 1216
imp 12892 89
imp 12893 89
imp 265 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 2728 1107
imp 12902 12903
imp 147 12904
all 12905
all 12906
all 12907
spec 1248 621 2617
spec 12908 412 12909
spec 12888 285 12910
spec 12844 936 12911
spec 12787 1 12912
= 1980 142
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
spec 6882 127 6883
mp 12918 12919 2617
mp 12736 12913 12920
imp 1197 2004
all 12922
all 12923
imp 12924 1216
imp 12925 89
imp 12926 89
imp 265 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
= 8334 8177
imp 12936 89
all 12937
imp 12938 89
+ 8182 8332
= 17 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12939 12945
imp 12946 89
imp 12947 89
imp 12743 12948
imp 12949 89
imp 12950 89
imp 265 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 2159 12959
spec 8405 127 8406
spec 12960 5 12961
mp 12935 12962 2617
mp 12732 12921 12963
mp 12614 12964 2617
mp 12682 12703 12965
imp 12784 1715
spec 12967 1 2617
mp 12614 12968 2617
mp 481 12966 12969
mp 12639 12678 12970
intro 12971
imp 2159 2019
spec 12973 5 2617
mp 12935 12974 2617
mp 7467 12972 12975
mp 89 2617 12976
intro 12977
gen 12978
mp 12616 12635 12979
intro 12980
dne 12981
mp 89 2617 12982
intro 12983
gen 12984
mp 12581 12600 12985
intro 12986
dne 12987
intro 12988
dne 12989
intro 12990
mp 1347 2617 12991
imp 12924 1883
imp 12993 89
imp 12994 89
imp 265 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
spec 12633 17 12634
imp 1107 1840
imp 11939 13007
all 13008
spec 1115 5 2617
spec 13009 1 13010
spec 1113 142 13011
imp 12603 5950
imp 13013 89
imp 13014 89
imp 265 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
= 2122 285
imp 13024 89
all 13025
imp 13026 89
= 10363 3097
imp 13028 89
all 13029
imp 13030 89
+ 3102 285
= 17 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13031 13037
imp 13038 89
imp 13039 89
imp 12773 13040
imp 13041 89
imp 13042 89
imp 265 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 2159 1111
imp 13051 13052
imp 13027 13053
= 2398 621
imp 13055 89
all 13056
imp 13057 89
= 323 3158
imp 13059 89
all 13060
imp 13061 89
+ 3163 142
= 17 13063
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 13062 13068
imp 13069 89
imp 13070 89
imp 12829 13071
imp 13072 89
imp 13073 89
imp 265 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 5937 3997
imp 13083 89
imp 13084 89
imp 265 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 1107
imp 13082 13094
imp 13058 13095
all 13096
= 2619 127
imp 13098 89
all 13099
imp 13100 89
imp 3281 2643
all 13102
all 13103
= 323 3304
imp 13105 89
all 13106
imp 13107 89
+ 3309 142
= 17 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13108 13114
imp 13115 89
imp 13116 89
imp 13104 13117
imp 13118 89
imp 13119 89
imp 265 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 12884
imp 13101 13129
all 13130
all 13131
spec 12908 285 12909
spec 13132 127 13133
spec 13097 5 13134
spec 13054 1 13135
mp 12917 13136 2617
mp 13023 13137 2617
mp 13003 13138 2617
mp 1107 13012 13139
spec 479 17 2617
spec 12973 1 2617
mp 13003 13142 2617
mp 1896 13141 13143
intro 13144
mp 481 13140 13145
mp 10768 2617 13146
intro 13147
gen 13148
mp 13005 13006 13149
intro 13150
dne 13151
intro 13152
gen 13153
intro 13154
mp 1348 12992 13155
intro 13156
intro 13157
intro 13158
intro 13159
intro 13160
gen 13161
gen 13162
gen 13163
gen 13164
gen 13165
mp 1360 12579 13166
intro 13167
spec 372 1 2617
= 142 208
imp 13170 89
all 13171
spec 213 127 2617
mp 1903 13173 2617
= 163 17
* 163 208
= 13176 235
* 161 208
* 127 208
= 13178 13179
= 161 127
imp 13180 13181
* 1155 208
= 13183 236
= 1155 5
imp 13184 13185
all 13186
spec 244 163 2617
spec 13187 17 13188
spec 13182 1 13189
= 12655 370
* 161 285
= 13192 1
* 2224 17
= 13194 1
= 1300 10520
spec 66 142 2617
spec 13196 17 13197
subst 13195 161 1730 13198 2617
= 1 13194
* 9036 17
= 13201 1
* 142 1725
= 13203 1
* 6060 142
spec 6163 142 6164
= 13192 10520
spec 6123 5 6124
refl 9259
law 13209
subst 13207 163 6060 13208 13210
= 1 13192
* 142 70
= 12655 13213
spec 6150 5 6151
spec 13214 142 13215
subst 13212 9259 9250 13216 13210
subst 13204 9259 13205 13211 13217
subst 13204 13205 6082 13206 13218
* 142 8025
= 13220 1511
spec 13196 5 13197
refl 9273
law 13223
subst 13221 1509 6130 13222 13224
* 9036 1
* 142 1300
= 13226 13227
spec 6150 142 6151
spec 13228 5 13229
subst 13202 9273 9250 13225 13230
subst 13202 9250 6082 13219 13231
= 13194 1895
spec 13196 127 13197
refl 9233
law 13235
subst 13233 1605 6081 13234 13236
subst 13195 9247 6082 13232 13237
subst 13200 9233 6082 13238 13236
subst 13193 13205 6082 13206 13211
subst 13193 6082 9233 13239 13240
subst 13193 9233 1730 13199 13241
subst 13191 142 208 2617 13242
mp 13177 13190 13243
mp 13175 2617 13244
intro 13245
gen 13246
mp 13172 13174 13247
intro 13248
dne 13249
mp 1104 13169 13250
intro 13251
mp 374 2617 13252
intro 13253
gen 13254
mp 1255 2617 13255
intro 13256
dne 13257
intro 13258
intro 13259
gen 13260
gen 13261
gen 13262
mp 1261 13168 13263
intro 13264
spec 12633 1 12634
= 10363 1315
imp 13267 89
all 13268
imp 13269 89
+ 1320 285
= 17 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13270 13276
imp 13277 89
imp 13278 89
imp 2007 13279
imp 13280 89
imp 13281 89
imp 265 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
= 5903 1315
imp 13291 89
all 13292
imp 13293 89
+ 1320 5901
= 17 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13294 13300
imp 13301 89
imp 13302 89
imp 2007 13303
imp 13304 89
imp 13305 89
imp 265 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
s 8479
+ 13315 1
= 13316 3983
imp 13317 89
all 13318
imp 13319 89
+ 3988 8479
= 17 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13320 13326
imp 13327 89
imp 13328 89
imp 6532 13329
imp 13330 89
imp 13331 89
imp 265 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 6543 8115
imp 13340 13341
= 323 3097
imp 13343 89
all 13344
imp 13345 89
+ 3102 142
= 17 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13346 13352
imp 13353 89
imp 13354 89
imp 6791 13355
imp 13356 89
imp 13357 89
imp 265 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 6802 119
imp 13366 13367
all 13368
imp 2646 1081
imp 13370 89
imp 13371 89
imp 265 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 2657 119
imp 13380 13381
all 13382
all 13383
spec 1097 621 2617
spec 13384 142 13385
spec 13369 370 13386
spec 13342 17 13387
imp 620 2145
all 13389
all 13390
s 10368
= 13316 13392
imp 13393 89
all 13394
imp 13395 89
* 1 13392
+ 13397 8479
= 17 13398
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 13396 13403
imp 13404 89
imp 13405 89
imp 13391 13406
imp 13407 89
imp 13408 89
imp 265 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
+ 1988 628
= 184 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 2145
all 13423
all 13424
s 11106
+ 13426 1
+ 827 285
s 13428
* 13429 5
s 13430
= 13427 13431
imp 13432 89
all 13433
imp 13434 89
* 1 13431
+ 13436 11106
= 17 13437
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 13435 13442
imp 13443 89
imp 13444 89
imp 13425 13445
imp 13446 89
imp 13447 89
imp 265 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 2361 13456
imp 5897 2422
all 13458
all 13459
s 10147
+ 13461 1
= 13462 5907
imp 13463 89
all 13464
imp 13465 89
+ 5912 10147
= 17 13467
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 13466 13472
imp 13473 89
imp 13474 89
imp 13460 13475
imp 13476 89
imp 13477 89
imp 265 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 8373 13486
all 13487
= 10416 3983
imp 13489 89
all 13490
imp 13491 89
+ 3988 621
= 17 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13492 13498
imp 13499 89
imp 13500 89
imp 12603 13501
imp 13502 89
imp 13503 89
imp 265 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 787 2643
all 13513
all 13514
imp 13515 881
imp 13516 89
imp 13517 89
imp 265 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 5980 2643
all 13527
all 13528
imp 13529 6001
imp 13530 89
imp 13531 89
imp 265 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13526 13540
all 13541
all 13542
imp 12784 13543
imp 1151 2714
all 13545
all 13546
imp 13547 1175
imp 13548 89
imp 13549 89
imp 265 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 5892 13558
all 13559
all 13560
imp 8373 13561
all 13562
spec 1192 621 2617
spec 13563 285 13564
spec 13544 127 13565
mp 13512 13566 2617
spec 13488 5 13567
spec 13457 1 13568
mp 12595 13569 2617
subst 13417 584 142 2617 13570
mp 13314 13388 13571
mp 13290 13572 2617
= 370 370
= 1511 1509
imp 13575 89
spec 13576 1 2617
mp 13574 13577 8102
intro 13578
subst 1304 370 17 13573 13579
mp 1536 2617 13580
intro 13581
gen 13582
mp 12597 13266 13583
intro 13584
dne 13585
mp 374 2617 13586
intro 13587
gen 13588
mp 146 2617 13589
intro 13590
dne 13591
intro 13592
intro 13593
intro 13594
gen 13595
gen 13596
gen 13597
gen 13598
gen 13599
mp 1249 13265 13600
intro 13601
imp 897 1132
all 13603
all 13604
imp 13605 995
imp 13606 89
imp 13607 89
imp 265 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
+ 794 893
= 184 13617
imp 13618 89
all 13619
imp 13620 89
imp 13621 1132
all 13622
all 13623
+ 621 322
s 13625
* 13626 5
s 13627
= 1157 13628
imp 13629 89
all 13630
imp 13631 89
* 1 13628
+ 13633 1155
= 17 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13632 13639
imp 13640 89
imp 13641 89
imp 13624 13642
imp 13643 89
imp 13644 89
imp 265 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13616 13653
all 13654
imp 1188 13655
all 13656
+ 628 0
= 184 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 1026
all 13663
all 13664
+ 285 0
s 13666
* 13667 5
s 13668
= 5823 13669
imp 13670 89
all 13671
imp 13672 89
* 1 13669
+ 13674 1605
= 17 13675
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 13673 13680
imp 13681 89
imp 13682 89
imp 13665 13683
imp 13684 89
imp 13685 89
imp 265 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 7844 13694
all 13695
ind 1188
+ 794 0
= 184 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 1132
all 13703
all 13704
+ 621 0
s 13706
* 13707 5
s 13708
= 769 13709
imp 13710 89
all 13711
imp 13712 89
* 1 13709
+ 13714 127
= 17 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13713 13720
imp 13721 89
imp 13722 89
imp 13705 13723
imp 13724 89
imp 13725 89
imp 265 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
= 1 69
imp 7806 979
spec 981 127 2617
spec 13736 1 13737
mp 7844 13738 2617
subst 8093 1 51 13739 8095
spec 53 5 2617
subst 9363 51 1 13740 13741
refl 59
law 13743
subst 13735 59 5 13742 13744
imp 620 1132
all 13746
all 13747
= 10363 13392
imp 13749 89
all 13750
imp 13751 89
+ 13397 285
= 17 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13752 13758
imp 13759 89
imp 13760 89
imp 13748 13761
imp 13762 89
imp 13763 89
imp 265 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
+ 17 0
= 1 9821
add0 17
law 13775
refl 13773
law 13777
subst 13774 13773 17 13776 13778
subst 13772 17 13773 13779 2617
subst 13734 5 59 13745 13780
intro 13781
gen 13782
mp 13696 13697 13783
= 5 10520
imp 13785 89
imp 1296 13786
imp 13787 89
imp 13788 89
all 13789
imp 8290 1282
all 13791
all 13792
= 769 8299
imp 13794 89
all 13795
imp 13796 89
+ 8304 127
= 17 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13797 13803
imp 13804 89
imp 13805 89
imp 13793 13806
imp 13807 89
imp 13808 89
imp 265 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
= 5 8325
imp 13818 89
imp 13003 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 13817 13824
imp 897 2004
all 13826
all 13827
imp 13828 995
imp 13829 89
imp 13830 89
imp 265 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
= 5 8427
imp 13840 89
imp 2361 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13839 13846
all 13847
spec 1067 142 2617
spec 13848 5 13849
spec 13825 1 13850
mp 13616 13851 2617
+ 827 1313
= 184 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 1282
all 13858
all 13859
* 621 142
s 13861
+ 13862 1
+ 628 667
s 13864
* 13865 5
s 13866
= 13863 13867
imp 13868 89
all 13869
imp 13870 89
* 1 13867
+ 13872 13861
= 17 13873
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 13871 13878
imp 13879 89
imp 13880 89
imp 13860 13881
imp 13882 89
imp 13883 89
imp 265 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
+ 1266 3981
= 184 13893
imp 13894 89
all 13895
imp 13896 89
imp 13897 2004
all 13898
all 13899
s 13617
* 13901 5
s 13902
= 769 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 127
= 17 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
imp 13916 89
imp 13900 13917
imp 13918 89
imp 13919 89
imp 265 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
* 370 285
* 1509 621
= 13930 1
* 127 10520
* 142 936
= 13933 1511
subst 1410 5 10520 2617 7116
refl 13932
law 13936
subst 13934 10520 5 13935 13937
* 1 901
= 1 13933
= 13933 1
* 1057 285
spec 6133 285 6134
= 13930 8325
refl 13929
law 13945
subst 13944 370 1057 6139 13946
= 1 13930
spec 6146 285 6152
subst 13948 13929 13932 13949 13946
subst 13941 13929 13942 13947 13950
subst 13941 13942 13939 13943 13951
subst 13940 13932 13939 13952 13937
subst 13931 13942 13939 13943 13947
subst 13931 13939 13932 13953 13954
subst 13931 13932 163 13938 13955
imp 620 2004
all 13957
all 13958
* 8479 827
s 13960
+ 13961 1
= 13962 13392
imp 13963 89
all 13964
imp 13965 89
+ 13397 13960
= 17 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13966 13972
imp 13973 89
imp 13974 89
imp 13959 13975
imp 13976 89
imp 13977 89
imp 265 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
s 148
+ 142 183
+ 285 127
s 13989
= 13990 1
+ 51 11779
+ 285 412
= 1 13993
= 13993 1
+ 51 17
+ 142 13996
+ 51 127
+ 285 13998
= 13999 1
+ 51 148
+ 51 13989
= 14002 328
spec 11230 17 11231
refl 14001
law 14005
subst 14003 148 11779 14004 14006
+ 285 328
+ 51 1861
= 14008 14009
spec 11473 51 11474
spec 14010 17 14011
subst 14000 14001 13992 14007 14012
= 13993 1861
= 412 1
+ 17 51
spec 11516 51 11517
+ 127 51
= 1 14018
= 14018 1
s 13773
s 9821
= 14022 208
refl 14021
law 14024
subst 14023 13773 17 13776 14025
addS 17 0
law 14027
subst 14020 14021 183 14026 14028
refl 14016
law 14030
subst 14019 14016 183 14029 14031
subst 14015 14016 13996 14017 14032
refl 13988
law 14034
subst 14014 183 13996 14033 14035
subst 13995 13997 13992 14013 14036
subst 13994 13988 13992 14037 14035
+ 11779 51
+ 127 285
+ 14040 51
= 14041 1
+ 51 142
+ 17 14043
+ 127 328
+ 51 128
= 14045 14046
+ 142 8
+ 5 143
= 14048 14049
all 14050
spec 34 17 2617
spec 14051 51 14052
spec 14047 142 14053
+ 142 51
+ 17 14055
+ 285 51
+ 127 14057
= 14058 128
spec 11230 51 11231
refl 14056
law 14061
subst 14059 14055 14043 14060 14062
+ 14040 1
+ 127 1861
= 14064 14065
= 11994 14048
all 14067
spec 23 17 2617
spec 14068 142 14069
spec 14066 51 14070
subst 14042 14056 14044 14063 14071
subst 14042 14044 13992 14054 14072
s 11779
= 1 14041
+ 11779 0
s 14076
+ 14040 0
s 14078
= 14079 208
add0 11779
law 14081
refl 14077
law 14083
subst 14080 14076 11779 14082 14084
addS 11779 0
law 14086
subst 14042 14077 14074 14085 14087
refl 14039
law 14089
subst 14075 14039 14074 14088 14090
= 13990 208
refl 13987
law 14093
subst 14092 148 11779 14004 14094
subst 13991 14074 14039 14091 14095
subst 13991 14039 13992 14073 14096
subst 13991 13992 13988 14038 14097
+ 827 628
= 184 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 1282
all 14104
all 14105
+ 628 285
s 14107
* 14108 5
s 14109
= 5903 14110
imp 14111 89
all 14112
imp 14113 89
* 1 14110
+ 14115 5901
= 17 14116
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
imp 14114 14121
imp 14122 89
imp 14123 89
imp 14106 14124
imp 14125 89
imp 14126 89
imp 265 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
+ 1266 794
= 184 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 2004
all 14141
all 14142
s 1147
* 14144 5
s 14145
= 769 14146
imp 14147 89
all 14148
imp 14149 89
* 1 14146
+ 14151 127
= 17 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 14150 14157
imp 14158 89
imp 14159 89
imp 14143 14160
imp 14161 89
imp 14162 89
imp 265 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
s 14136
= 184 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 2004
all 14177
all 14178
s 14144
* 14180 5
s 14181
= 8296 14182
imp 14183 89
all 14184
imp 14185 89
* 1 14182
+ 14187 8294
= 17 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14186 14193
imp 14194 89
imp 14195 89
imp 14179 14196
imp 14197 89
imp 14198 89
imp 265 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14171 14207
imp 897 2145
all 14209
all 14210
= 8334 906
imp 14212 89
all 14213
imp 14214 89
+ 911 8332
= 17 14216
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 14215 14221
imp 14222 89
imp 14223 89
imp 14211 14224
imp 14225 89
imp 14226 89
imp 265 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 12630 14235
all 14236
spec 934 285 2617
spec 14237 148 14238
spec 14208 370 14239
= 13427 14146
imp 14241 89
all 14242
imp 14243 89
+ 14151 11106
= 17 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14244 14250
imp 14251 89
imp 14252 89
imp 14143 14253
imp 14254 89
imp 14255 89
imp 265 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 13003 14264
spec 14265 1 2617
mp 1296 14266 2617
mp 14135 14240 14267
subst 13986 13987 13988 14098 14268
subst 13928 13929 163 13956 14269
intro 14270
mp 13785 2617 2617
intro 14272
intro 14273
mp 13787 2617 14274
intro 14275
dne 14276
mp 13785 14271 14277
intro 14278
mp 1296 2617 2617
intro 14280
intro 14281
mp 13787 2617 14282
intro 14283
dne 14284
mp 1296 14279 14285
intro 14286
mp 13788 14287 2617
mp 13892 2617 14288
intro 14289
gen 14290
mp 13790 13852 14291
intro 14292
dne 14293
intro 14294
gen 14295
intro 14296
gen 14297
mp 13657 13784 14298
intro 14299
gen 14300
gen 14301
gen 14302
mp 1193 13602 14303
intro 14304
= 6145 17
spec 11971 59 2617
* 285 69
= 14308 1
* 8025 5
= 14310 1
= 14310 64
refl 6144
law 14313
subst 14312 1509 127 2617 14314
subst 14311 370 17 2617 14315
= 1 14310
* 285 70
= 9103 14318
* 8061 1
* 621 59
= 14320 14321
all 14322
spec 86 142 2617
spec 14323 5 14324
spec 14319 1 14325
subst 14317 6144 6145 14326 14314
subst 14309 6144 17 14316 14327
mp 14306 14307 14328
intro 14329
mp 11973 2617 14330
intro 14331
gen 14332
mp 373 2617 14333
intro 14334
dne 14335
mp 11939 2617 14336
intro 14337
gen 14338
mp 373 2617 14339
intro 14340
dne 14341
intro 14342
intro 14343
gen 14344
gen 14345
gen 14346
mp 1116 14305 14347
intro 14348
imp 1006 89
all 14350
imp 14351 89
imp 1101 14352
all 14353
imp 978 89
all 14355
imp 14356 89
ind 1101
spec 14355 51 2617
spec 320 1 2617
mp 320 14359 14360
intro 14361
mp 14357 14358 14362
imp 8290 1026
all 14364
all 14365
imp 14366 13806
imp 14367 89
imp 14368 89
imp 265 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
spec 14378 1895 2617
s 8949
+ 14382 1
= 14383 8299
imp 14384 89
all 14385
imp 14386 89
+ 8304 8949
= 17 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14387 14393
imp 14394 89
imp 14395 89
imp 14366 14396
imp 14397 89
imp 14398 89
imp 265 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 1056 14407
s 11167
+ 14409 1
= 14410 906
imp 14411 89
all 14412
imp 14413 89
+ 911 11167
= 17 14415
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
imp 14414 14420
imp 14421 89
imp 14422 89
imp 13605 14423
imp 14424 89
imp 14425 89
imp 265 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 1146 14434
all 14435
spec 934 17 2617
spec 14436 5 14437
spec 14408 1 14438
mp 892 14439 2617
mp 931 14381 14440
intro 14441
mp 14380 2617 14442
intro 14443
gen 14444
mp 1100 2617 14445
intro 14446
dne 14447
intro 14448
gen 14449
mp 14354 14363 14450
gen 14451
mp 1103 14349 14452
intro 14453
= 323 8299
imp 14455 89
all 14456
imp 14457 89
+ 8304 142
= 17 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
imp 14466 89
imp 14366 14467
imp 14468 89
imp 14469 89
imp 265 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 14377 119
imp 14478 14479
all 14480
all 14481
imp 1096 14482
all 14483
= 323 252
imp 14485 89
all 14486
imp 14487 89
+ 257 142
= 17 14489
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 14488 14494
imp 14495 89
imp 14496 89
imp 7869 14497
imp 14498 89
imp 14499 89
imp 265 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 7869 967
imp 14509 89
imp 14510 89
imp 265 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 119
imp 14508 14520
all 14521
all 14522
ind 1096
imp 7844 979
spec 981 17 2617
spec 14525 1 14526
mp 14519 14527 2617
subst 8093 1 51 14528 8095
spec 14525 5 14526
mp 14508 14530 2617
subst 1621 51 1 14529 14531
intro 14532
intro 14533
gen 14534
gen 14535
mp 14523 14524 14536
imp 1200 1883
imp 14538 89
imp 14539 89
imp 265 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
= 17 6122
imp 14549 89
imp 14548 14550
imp 14551 89
imp 14552 89
all 14553
imp 8226 1132
all 14555
all 14556
imp 14557 8246
imp 14558 89
imp 14559 89
imp 265 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 1340 13786
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14568 14573
imp 897 1282
all 14575
all 14576
imp 14577 995
imp 14578 89
imp 14579 89
imp 265 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 2063 13819
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14588 14593
all 14594
spec 1067 127 2617
spec 14595 17 14596
spec 14574 5 14597
mp 14478 14598 2617
= 17 10520
imp 14600 89
imp 1340 14601
imp 14602 89
imp 14603 89
all 14604
= 323 8232
imp 14606 89
all 14607
imp 14608 89
+ 8237 142
= 17 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14609 14615
imp 14616 89
imp 14617 89
imp 14557 14618
imp 14619 89
imp 14620 89
imp 265 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 8171 1282
all 14630
all 14631
imp 14632 8191
imp 14633 89
imp 14634 89
imp 265 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 12614 13819
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14643 14648
spec 13848 127 13849
spec 14649 5 14650
mp 14629 14651 2617
= 11117 1
mp 14600 2617 2617
intro 14654
intro 14655
mp 14602 2617 14656
intro 14657
dne 14658
subst 1390 17 10520 14659 4226
= 11117 8325
imp 1312 7491
imp 14662 89
imp 14663 89
imp 265 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
= 10363 3983
imp 14673 89
all 14674
imp 14675 89
+ 3988 285
= 17 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 14676 14682
imp 14683 89
imp 14684 89
imp 12603 14685
imp 14686 89
imp 14687 89
imp 265 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 12614 1621
imp 14696 14697
imp 12773 13355
imp 14699 89
imp 14700 89
imp 265 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 12784 119
imp 14709 14710
all 14711
spec 14712 5 2617
spec 14698 1 14713
= 127 286
imp 14715 89
imp 14672 14716
mp 14672 2617 2617
intro 14718
intro 14719
mp 14717 2617 14720
intro 14721
dne 14722
mp 14672 14714 14723
mp 1340 2617 2617
intro 14725
intro 14726
mp 14602 2617 14727
intro 14728
dne 14729
mp 1340 14724 14730
refl 286
law 14732
subst 14661 5 1 14731 14733
subst 14653 10520 17 14660 14734
mp 14715 2617 2617
intro 14736
intro 14737
mp 14717 2617 14738
intro 14739
dne 14740
subst 4079 286 17 14735 14741
mp 2855 2617 14742
intro 14743
gen 14744
mp 14605 14652 14745
intro 14746
dne 14747
mp 37 2617 14748
intro 14749
gen 14750
mp 14554 14599 14751
intro 14752
dne 14753
intro 14754
intro 14755
gen 14756
gen 14757
intro 14758
gen 14759
mp 14484 14537 14760
gen 14761
mp 1098 14454 14762
intro 14763
imp 14554 89
= 127 10520
imp 14766 89
imp 1340 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
* 667 17
s 14773
= 7 14774
imp 14775 89
all 14776
imp 14777 89
* 1 14774
+ 14779 5
= 127 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14778 14785
imp 14786 89
imp 14787 89
all 14788
= 285 277
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 275 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
all 14799
spec 449 5 2617
spec 14800 1 14801
spec 447 127 14802
= 142 8325
imp 14804 89
imp 12614 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
spec 14808 1 2617
= 142 258
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 256 14816
imp 14817 89
= 621 277
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 275 14823
imp 14824 89
= 621 1124
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 1123 14830
imp 14831 89
imp 14825 14832
imp 1197 14833
all 14834
all 14835
= 184 1202
imp 14837 89
all 14838
imp 14839 89
+ 1207 17
= 142 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14840 14846
imp 14847 89
imp 14848 89
imp 14836 14849
imp 14850 89
imp 14851 89
imp 14818 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
spec 1338 17 2617
= 250 7962
imp 14859 89
all 14860
imp 14861 89
* 1 7962
+ 14863 51
= 127 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 14862 14869
imp 14870 89
* 289 142
s 14872
= 1013 14873
imp 14874 89
all 14875
imp 14876 89
* 1 14873
+ 14878 1011
= 285 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14877 14884
imp 14885 89
imp 851 14886
imp 1010 14887
all 14888
all 14889
imp 14890 14788
imp 14891 89
imp 14892 89
imp 14871 14893
imp 14894 89
spec 14855 5 2617
mp 14871 2617 2617
= 769 3981
imp 14898 89
all 14899
imp 14900 89
= 7 493
imp 14902 89
all 14903
imp 14904 89
* 1 493
+ 14906 5
= 621 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14905 14912
imp 14913 89
s 412
* 14915 285
s 14916
= 1119 14917
imp 14918 89
all 14919
imp 14920 89
* 1 14917
+ 14922 1117
= 621 14923
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 14921 14928
imp 14929 89
imp 14914 14930
imp 14901 14931
* 289 621
s 14933
= 1269 14934
imp 14935 89
all 14936
imp 14937 89
* 1 14934
+ 14939 1267
= 628 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14938 14945
imp 14946 89
imp 637 14947
imp 8171 14948
all 14949
spec 14950 5 2617
spec 14932 1 14951
= 2122 1313
imp 14953 89
all 14954
imp 14955 89
= 2398 5
imp 14957 89
all 14958
imp 14959 89
imp 14960 7774
imp 10121 14961
= 323 17
imp 14963 89
all 14964
imp 14965 89
imp 123 10284
imp 14966 14967
all 14968
spec 140 6 2617
spec 14969 621 14970
spec 14962 893 14971
mp 1010 14972 2617
spec 117 621 2617
mp 14956 14973 14974
mp 8290 14952 14975
mp 851 14976 2617
intro 14977
intro 14978
gen 14979
gen 14980
mp 14890 2617 14981
mp 14787 14982 2617
intro 14983
mp 14892 14897 14984
intro 14985
mp 14895 14896 14986
intro 14987
mp 14857 14858 14988
intro 14989
mp 1340 2617 14990
* 8297 17
s 14992
= 938 14993
imp 14994 89
all 14995
imp 14996 89
* 1 14993
+ 14998 936
= 127 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14997 15004
imp 15005 89
= 323 14993
imp 15007 89
all 15008
imp 15009 89
+ 14998 142
= 127 15011
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 15010 15016
imp 15017 89
* 8230 127
s 15019
= 10363 15020
imp 15021 89
all 15022
imp 15023 89
* 1 15020
+ 15025 285
= 142 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15024 15031
imp 15032 89
= 7 15020
imp 15034 89
all 15035
imp 15036 89
+ 15025 5
= 142 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15037 15043
imp 15044 89
imp 15045 4079
imp 15033 15046
* 8175 142
s 15048
= 184 15049
imp 15050 89
all 15051
imp 15052 89
* 1 15049
+ 15054 17
= 285 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15053 15060
imp 15061 89
= 7 15049
imp 15063 89
all 15064
imp 15065 89
+ 15054 5
= 285 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15066 15072
imp 15073 89
imp 15074 119
imp 15062 15075
all 15076
= 184 493
imp 15078 89
all 15079
imp 15080 89
+ 14906 17
= 621 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 15081 15087
imp 15088 89
imp 14914 119
imp 15089 15090
all 15091
all 15092
= 628 571
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 569 15098
imp 15099 89
= 628 721
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 720 15105
imp 15106 89
imp 15107 119
imp 15100 15108
all 15109
all 15110
all 15111
spec 734 17 2617
spec 15112 5 15113
spec 15093 322 15114
spec 15077 127 15115
spec 15047 10520 15116
mp 15018 15117 2617
= 10363 667
imp 15119 89
all 15120
imp 15121 89
= 10416 893
imp 15123 89
all 15124
imp 15125 89
* 893 127
s 15127
= 7 15128
imp 15129 89
all 15130
imp 15131 89
* 1 15128
+ 15133 5
= 142 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 15132 15139
imp 15140 89
= 864 15020
imp 15142 89
all 15143
imp 15144 89
+ 15025 862
= 142 15146
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
imp 15145 15151
imp 15152 89
imp 15141 15153
imp 15126 15154
imp 8290 14887
all 15156
spec 15157 142 2617
spec 15155 1 15158
spec 107 322 2617
mp 15122 15159 15160
mp 14787 15161 2617
mp 15006 15118 15162
mp 14766 14991 15163
intro 15164
mp 14769 14811 15165
intro 15166
mp 14810 2617 15167
intro 15168
gen 15169
mp 14789 14803 15170
intro 15171
dne 15172
intro 15173
mp 994 2617 2617
intro 15175
intro 15176
mp 996 2617 15177
intro 15178
dne 15179
mp 994 15174 15180
intro 15181
mp 900 2617 2617
intro 15183
intro 15184
mp 996 2617 15185
intro 15186
dne 15187
mp 900 15182 15188
intro 15189
mp 997 2617 2617
intro 15191
intro 15192
mp 999 2617 15193
intro 15194
dne 15195
mp 997 15190 15196
intro 15197
mp 265 2617 2617
intro 15199
intro 15200
mp 999 2617 15201
intro 15202
dne 15203
mp 265 15198 15204
intro 15205
mp 1000 15206 2617
mp 14772 2617 15207
intro 15208
gen 15209
mp 1002 2617 15210
intro 15211
dne 15212
mp 14765 2617 15213
intro 15214
gen 15215
mp 1005 2617 15216
intro 15217
dne 15218
intro 15219
gen 15220
gen 15221
gen 15222
mp 1068 14764 15223
intro 15224
= 5 51
= 17 51
= 323 7962
imp 15228 89
all 15229
imp 15230 89
+ 14863 142
= 127 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15231 15237
imp 15238 89
= 7 7962
imp 15240 89
all 15241
imp 15242 89
+ 14863 5
= 127 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15243 15249
imp 15250 89
imp 15251 4196
imp 15239 15252
= 184 8038
imp 15254 89
all 15255
imp 15256 89
* 1 8038
+ 15258 17
= 142 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15257 15264
imp 15265 89
= 7 8038
imp 15267 89
all 15268
imp 15269 89
+ 15258 5
= 142 15271
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 15270 15276
imp 15277 89
imp 15278 119
imp 15266 15279
all 15280
= 621 571
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 569 15286
imp 15287 89
= 621 721
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 720 15293
imp 15294 89
imp 15295 119
imp 15288 15296
all 15297
all 15298
all 15299
spec 734 5 2617
spec 15300 1 15301
spec 732 0 15302
spec 15281 17 15303
spec 15253 51 15304
mp 966 15305 2617
mp 265 15306 2617
intro 15307
mp 966 2617 2617
intro 15309
intro 15310
mp 968 2617 15311
intro 15312
dne 15313
mp 966 15308 15314
intro 15315
mp 954 2617 2617
intro 15317
intro 15318
mp 968 2617 15319
intro 15320
dne 15321
mp 954 15316 15322
intro 15323
mp 969 2617 2617
intro 15325
intro 15326
mp 971 2617 15327
intro 15328
dne 15329
mp 969 15324 15330
intro 15331
mp 971 2617 15201
intro 15333
dne 15334
mp 265 15332 15335
intro 15336
mp 972 15337 2617
mp 15227 2617 15338
intro 15339
gen 15340
mp 974 2617 15341
intro 15342
dne 15343
mp 15226 2617 15344
intro 15345
gen 15346
mp 977 2617 15347
intro 15348
dne 15349
intro 15350
gen 15351
gen 15352
mp 982 15225 15353
intro 15354
s 8963
+ 15356 1
= 15357 8299
imp 15358 89
all 15359
imp 15360 89
+ 8304 8963
= 17 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15361 15367
imp 15368 89
imp 15369 89
imp 14366 15370
imp 15371 89
imp 15372 89
imp 265 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
s 9061
+ 15382 1
= 15383 8232
imp 15384 89
all 15385
imp 15386 89
+ 8237 9061
= 17 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15387 15393
imp 15394 89
imp 15395 89
imp 14557 15396
imp 15397 89
imp 15398 89
imp 265 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
= 7 490
imp 15408 89
all 15409
imp 15410 89
* 1 490
+ 15412 5
= 621 15413
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 15411 15418
imp 15419 89
imp 15420 284
imp 8226 15421
all 15422
all 15423
imp 15424 89
imp 15395 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
all 15431
imp 637 284
imp 8171 15433
all 15434
all 15435
imp 15436 89
imp 8190 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
= 827 796
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 793 15450
imp 15451 89
imp 15452 284
imp 787 15453
all 15454
all 15455
imp 15456 89
imp 783 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
all 15465
all 15466
spec 819 5 2617
spec 15467 1 15468
spec 817 412 15469
spec 15445 1730 15470
* 621 794
s 15472
+ 15473 1
= 15474 8177
imp 15475 89
all 15476
imp 15477 89
+ 8182 15472
= 17 15479
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 15478 15484
imp 15485 89
imp 15486 89
imp 14632 15487
imp 15488 89
imp 15489 89
imp 265 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 12795 2004
all 15499
all 15500
* 628 827
s 15502
+ 15503 1
= 15504 12801
imp 15505 89
all 15506
imp 15507 89
+ 12806 15502
= 17 15509
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 15508 15514
imp 15515 89
imp 15516 89
imp 15501 15517
imp 15518 89
imp 15519 89
imp 265 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
= 127 258
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 256 15533
imp 15534 89
= 285 1274
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
imp 1273 15540
imp 15541 89
imp 14796 15542
imp 8171 15543
all 15544
all 15545
= 127 15479
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 15478 15551
imp 15552 89
imp 15553 89
imp 15546 15554
imp 15555 89
imp 15556 89
imp 15535 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
spec 15526 5 2617
spec 15560 1 2617
= 250 8038
imp 15565 89
all 15566
imp 15567 89
+ 15258 51
= 142 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15568 15574
imp 15575 89
= 328 893
imp 15577 89
all 15578
imp 15579 89
= 328 1313
imp 15581 89
all 15582
imp 15583 89
* 51 142
s 15585
= 7 15586
imp 15587 89
all 15588
imp 15589 89
* 1 15586
+ 15591 5
= 285 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15590 15597
imp 15598 89
imp 15599 15251
imp 15584 15600
spec 15423 0 2617
spec 15601 51 15602
spec 356 285 2617
mp 15580 15603 15604
mp 15576 15605 2617
mp 265 2617 15606
= 5 628
imp 15608 89
* 289 285
s 15610
= 1119 15611
imp 15612 89
all 15613
imp 15614 89
* 1 15611
+ 15616 1117
= 621 15617
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 15615 15622
imp 15623 89
+ 289 1
= 15625 3981
imp 15626 89
all 15627
imp 15628 89
+ 14915 1
= 15630 3095
imp 15631 89
all 15632
imp 15633 89
* 14915 621
s 15635
= 7 15636
imp 15637 89
all 15638
imp 15639 89
* 1 15636
+ 15641 5
= 628 15642
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
imp 15640 15647
imp 15648 89
* 14915 142
s 15650
= 7 15651
imp 15652 89
all 15653
imp 15654 89
* 1 15651
+ 15656 5
= 285 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15655 15662
imp 15663 89
imp 15649 15664
imp 15634 15665
imp 803 15420
imp 12795 15667
all 15668
spec 15669 6 2617
spec 15666 11490 15670
= 15630 6
imp 15672 89
all 15673
imp 15674 89
imp 7774 15675
spec 190 6 2617
spec 15676 628 15677
mp 1197 15678 2617
mp 15629 15671 15679
* 412 621
s 15681
= 7 15682
imp 15683 89
all 15684
imp 15685 89
* 1 15682
+ 15687 5
= 628 15688
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
imp 15686 15693
imp 15694 89
= 1269 15636
imp 15696 89
all 15697
imp 15698 89
+ 15641 1267
= 628 15700
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
imp 15699 15705
imp 15706 89
imp 15695 15707
imp 10146 15708
* 289 628
s 15710
= 1991 15711
imp 15712 89
all 15713
imp 15714 89
* 1 15711
+ 15716 1989
= 794 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15715 15722
imp 15723 89
imp 803 15724
imp 3977 15725
all 15726
spec 15727 5 2617
spec 15709 1 15728
mp 1197 15729 2617
all 15669
imp 12852 837
all 15732
all 15733
= 769 3095
imp 15735 89
all 15736
imp 15737 89
imp 728 15695
imp 15738 15739
imp 15734 15740
= 184 4333
imp 15742 89
all 15743
imp 15744 89
* 183 827
s 15746
= 7 15747
imp 15748 89
all 15749
imp 15750 89
* 1 15747
+ 15752 5
= 1266 15753
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 15751 15758
imp 15759 89
imp 15760 803
imp 15745 15761
all 15762
all 15763
imp 15420 803
imp 12795 15765
imp 15764 15766
all 15767
* 183 1266
s 15769
= 7 15770
imp 15771 89
all 15772
imp 15773 89
* 1 15770
+ 15775 5
= 1988 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15774 15781
imp 15782 89
imp 15783 836
imp 620 15784
all 15785
all 15786
imp 637 836
imp 844 15788
imp 15787 15789
all 15790
all 15791
* 183 1988
s 15793
= 7 15794
imp 15795 89
all 15796
imp 15797 89
* 1 15794
+ 15799 5
= 2129 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 15798 15805
imp 15806 89
= 1266 630
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
imp 627 15812
imp 15813 89
imp 15807 15814
imp 620 15815
all 15816
all 15817
= 794 747
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 745 15823
imp 15824 89
imp 15825 15760
imp 844 15826
imp 15818 15827
all 15828
all 15829
all 15830
* 183 2129
s 15832
= 7 15833
imp 15834 89
all 15835
imp 15836 89
* 1 15833
+ 15838 5
= 2406 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15837 15844
imp 15845 89
imp 15846 637
imp 620 15847
all 15848
all 15849
imp 851 15783
imp 844 15851
imp 15850 15852
all 15853
all 15854
all 15855
all 15856
= 2627 829
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 826 15862
imp 15863 89
imp 15864 637
imp 620 15865
all 15866
all 15867
= 2129 630
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 627 15873
imp 15874 89
imp 851 15875
imp 844 15876
imp 15868 15877
all 15878
all 15879
all 15880
all 15881
all 15882
spec 860 285 2617
spec 15883 142 15884
spec 15857 127 15885
spec 15831 17 15886
spec 15792 1313 15887
spec 15768 5 15888
spec 15741 1 15889
mp 15731 15890 2617
mp 8226 15891 2617
mp 284 15892 2617
mp 15420 15730 15893
mp 15624 15680 15894
intro 15895
= 25 794
imp 15897 89
all 15898
imp 15899 89
imp 1622 7774
imp 136 15901
spec 225 5 2617
spec 15902 628 15903
spec 8656 628 8657
mp 8226 15905 2617
mp 15900 15904 15906
mp 15609 15907 2617
mp 1197 15896 15908
mp 1131 2617 15909
intro 15910
* 17 1266
s 15912
+ 15913 1
s 6
* 15915 142
s 15916
= 15914 15917
imp 15918 89
all 15919
imp 15920 89
* 1 15917
+ 15922 15912
= 285 15923
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 15921 15928
imp 15929 89
subst 1410 5 628 2617 7116
* 12856 142
s 15932
= 1269 15933
imp 15934 89
all 15935
imp 15936 89
* 1 15933
+ 15938 1267
= 285 15939
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 15937 15944
imp 15945 89
* 3981 127
s 15947
= 7 15948
imp 15949 89
all 15950
imp 15951 89
* 1 15948
+ 15953 5
= 142 15954
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
imp 15952 15959
imp 15960 89
= 10429 15948
imp 15962 89
all 15963
imp 15964 89
+ 15953 628
= 142 15966
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
imp 15965 15971
imp 15972 89
+ 3981 1
* 3095 142
s 15975
= 15974 15976
imp 15977 89
all 15978
imp 15979 89
* 1 15976
+ 15981 794
= 285 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 15980 15987
imp 15988 89
= 7 15976
imp 15990 89
all 15991
imp 15992 89
+ 15981 5
= 285 15994
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15993 15999
imp 16000 89
imp 16001 10462
imp 15989 16002
* 3156 285
s 16004
= 184 16005
imp 16006 89
all 16007
imp 16008 89
* 1 16005
+ 16010 17
= 621 16011
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
imp 16009 16016
imp 16017 89
= 7 16005
imp 16019 89
all 16020
imp 16021 89
+ 16010 5
= 621 16023
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 16022 16028
imp 16029 89
imp 16030 119
imp 16018 16031
all 16032
= 184 15682
imp 16034 89
all 16035
imp 16036 89
+ 15687 17
= 628 16038
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 16037 16043
imp 16044 89
imp 15695 119
imp 16045 16046
all 16047
all 16048
= 794 571
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 569 16054
imp 16055 89
= 794 721
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
imp 720 16061
imp 16062 89
imp 16063 119
imp 16056 16064
all 16065
all 16066
all 16067
spec 734 127 2617
spec 16068 17 16069
spec 16049 628 16070
spec 16033 621 16071
spec 16003 1 16072
* 3981 285
s 16074
= 10429 16075
imp 16076 89
all 16077
imp 16078 89
* 1 16075
+ 16080 628
= 621 16081
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 16079 16086
imp 16087 89
= 15974 3981
imp 16089 89
all 16090
imp 16091 89
+ 3095 1
= 16093 3095
imp 16094 89
all 16095
imp 16096 89
* 3095 621
s 16098
= 7 16099
imp 16100 89
all 16101
imp 16102 89
* 1 16099
+ 16104 5
= 628 16105
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 16103 16110
imp 16111 89
imp 16112 16001
imp 16097 16113
spec 15669 628 2617
spec 16114 621 16115
spec 107 1313 2617
mp 16092 16116 16117
mp 16088 16118 2617
mp 15973 16073 16119
= 184 534
imp 16121 89
all 16122
imp 16123 89
* 1 534
+ 16125 17
= 285 16126
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
imp 16124 16131
imp 16132 89
subst 16133 5 628 2617 2617
mp 15961 16120 16134
subst 15946 621 1 16135 2617
subst 15930 628 5 15931 16136
mp 1131 2617 16137
intro 16138
mp 15609 15911 16139
intro 16140
dne 16141
intro 16142
intro 16143
gen 16144
gen 16145
mp 14557 2617 16146
mp 15395 16147 2617
intro 16148
mp 15398 15607 16149
intro 16150
mp 15401 15564 16151
intro 16152
mp 15562 15563 16153
intro 16154
intro 16155
mp 15424 2617 2617
intro 16157
intro 16158
mp 15426 2617 16159
intro 16160
dne 16161
mp 15424 16156 16162
intro 16163
mp 15395 2617 2617
intro 16165
intro 16166
mp 15426 2617 16167
intro 16168
dne 16169
mp 15395 16164 16170
intro 16171
mp 15427 16172 2617
mp 15528 2617 16173
intro 16174
gen 16175
mp 15429 2617 16176
intro 16177
dne 16178
mp 15498 2617 16179
intro 16180
gen 16181
mp 15432 15471 16182
intro 16183
dne 16184
intro 16185
mp 783 2617 2617
intro 16187
intro 16188
mp 882 2617 16189
intro 16190
dne 16191
mp 783 16186 16192
intro 16193
mp 880 2617 2617
intro 16195
intro 16196
mp 882 2617 16197
intro 16198
dne 16199
mp 880 16194 16200
intro 16201
mp 883 2617 2617
intro 16203
intro 16204
mp 885 2617 16205
intro 16206
dne 16207
mp 883 16202 16208
intro 16209
mp 885 2617 15201
intro 16211
dne 16212
mp 265 16210 16213
intro 16214
mp 886 16215 2617
mp 15407 2617 16216
intro 16217
gen 16218
mp 888 2617 16219
intro 16220
dne 16221
mp 15381 2617 16222
intro 16223
gen 16224
mp 891 2617 16225
intro 16226
dne 16227
intro 16228
gen 16229
gen 16230
gen 16231
mp 935 15355 16232
intro 16233
* 412 628
s 16235
= 7 16236
imp 16237 89
all 16238
imp 16239 89
* 1 16236
+ 16241 5
= 794 16242
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 16240 16247
imp 16248 89
imp 16249 89
all 16250
imp 836 89
all 16252
imp 16253 89
= 1266 277
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 275 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
all 16264
spec 449 621 2617
spec 16265 285 16266
spec 16254 5 16267
= 184 16236
imp 16269 89
all 16270
imp 16271 89
+ 16241 17
= 794 16273
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 16272 16278
imp 16279 89
* 322 794
s 16281
= 7 16282
imp 16283 89
all 16284
imp 16285 89
* 1 16282
+ 16287 5
= 827 16288
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
imp 16286 16293
imp 16294 89
* 322 621
s 16296
= 184 16297
imp 16298 89
all 16299
imp 16300 89
* 1 16297
+ 16302 17
= 628 16303
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
imp 16301 16308
imp 16309 89
= 7 16297
imp 16311 89
all 16312
imp 16313 89
+ 16302 5
= 628 16315
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 16314 16320
imp 16321 89
imp 16322 119
imp 16310 16323
* 667 628
s 16325
= 184 16326
imp 16327 89
all 16328
imp 16329 89
* 1 16326
+ 16331 17
= 794 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 16330 16337
imp 16338 89
= 7 16326
imp 16340 89
all 16341
imp 16342 89
+ 16331 5
= 794 16344
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
imp 16343 16349
imp 16350 89
imp 16351 119
imp 16339 16352
all 16353
* 412 794
s 16355
= 184 16356
imp 16357 89
all 16358
imp 16359 89
* 1 16356
+ 16361 17
= 827 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
imp 16360 16367
imp 16368 89
= 7 16356
imp 16370 89
all 16371
imp 16372 89
+ 16361 5
= 827 16374
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
imp 16373 16379
imp 16380 89
imp 16381 119
imp 16369 16382
all 16383
all 16384
= 1266 571
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 569 16390
imp 16391 89
= 1266 721
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 720 16397
imp 16398 89
imp 16399 119
imp 16392 16400
all 16401
all 16402
all 16403
spec 734 285 2617
spec 16404 142 16405
spec 16385 17 16406
spec 16354 1 16407
spec 16324 5 16408
= 769 142
imp 16410 89
all 16411
imp 16412 89
= 323 285
imp 16414 89
all 16415
imp 16416 89
imp 16295 16322
imp 16417 16418
imp 787 15761
all 16420
spec 16421 17 2617
spec 16419 1 16422
mp 16413 16423 2617
mp 16249 16424 2617
mp 14914 16409 16425
mp 15089 16426 2617
subst 16295 1 5 16427 2617
mp 16280 2617 16428
intro 16429
gen 16430
mp 16251 16268 16431
intro 16432
dne 16433
intro 16434
intro 16435
intro 16436
gen 16437
gen 16438
gen 16439
gen 16440
gen 16441
gen 16442
gen 16443
mp 861 16234 16444
intro 16445
imp 477 397
imp 361 16447
all 16448
+ 285 17
+ 16450 1
= 16451 5
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
imp 16449 16456
imp 16457 89
imp 16458 89
imp 361 16459
imp 16460 89
imp 16461 89
all 16462
+ 621 127
+ 16464 1
= 16465 5
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 400 16470
imp 16471 89
imp 16472 89
imp 361 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
spec 410 128 2617
spec 16478 5 16479
imp 836 284
imp 1010 16481
all 16482
all 16483
imp 16484 89
imp 1080 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 803 754
imp 787 16494
all 16495
all 16496
imp 16497 89
all 16498
imp 6753 397
imp 361 16500
all 16501
imp 836 754
imp 1010 16503
all 16504
all 16505
imp 16506 89
all 16507
imp 16508 89
imp 10328 16509
imp 16502 16510
imp 361 16511
imp 15760 754
imp 620 16513
all 16514
all 16515
imp 16516 89
all 16517
imp 16518 89
imp 6876 16519
imp 400 16520
imp 361 16521
all 16522
= 1988 630
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 627 16528
imp 16529 89
imp 16530 754
imp 620 16531
all 16532
all 16533
imp 16534 89
all 16535
imp 16536 89
imp 14960 16537
imp 400 16538
imp 361 16539
all 16540
all 16541
spec 767 142 2617
spec 16542 127 16543
spec 16523 17 16544
spec 16512 1 16545
mp 361 16546 2617
mp 16449 16547 2617
= 1861 16450
imp 16549 89
all 16550
imp 16551 89
= 1980 16464
imp 16553 89
all 16554
imp 16555 89
imp 16469 10328
imp 16556 16557
imp 123 6876
imp 6840 16559
all 16560
spec 140 142 2617
spec 16561 11860 16562
spec 16558 1 16563
= 11860 11860
spec 16550 5 2617
refl 11860
law 16567
mp 16565 16566 16568
intro 16569
mp 16552 16564 16570
mp 16455 16571 2617
mp 6749 16548 16572
= 10363 1202
imp 16574 89
all 16575
imp 16576 89
+ 1207 285
= 17 16578
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
imp 16577 16583
imp 16584 89
imp 15760 284
imp 1197 16586
all 16587
all 16588
imp 16589 89
imp 16585 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
* 667 127
s 16599
= 323 16600
imp 16601 89
all 16602
imp 16603 89
* 1 16600
+ 16605 142
= 5 16606
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16604 16611
imp 16612 89
= 142 15413
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
imp 15411 16618
imp 16619 89
= 127 15413
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
imp 15411 16625
imp 16626 89
imp 16620 16627
imp 1010 16628
all 16629
all 16630
imp 16631 89
imp 16613 16632
imp 16633 89
imp 16634 89
all 16635
imp 6753 525
imp 361 16637
all 16638
imp 10332 606
imp 361 16640
all 16641
* 893 142
s 16643
= 184 16644
imp 16645 89
all 16646
imp 16647 89
* 1 16644
+ 16649 17
= 5 16650
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 16648 16655
imp 16656 89
= 285 630
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 627 16662
imp 16663 89
imp 16664 644
imp 1197 16665
all 16666
all 16667
imp 16668 89
imp 16657 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 393 16674
imp 16642 16675
imp 602 16676
imp 393 481
imp 361 16678
all 16679
= 5 15082
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 15081 16685
imp 16686 89
= 621 796
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 793 16692
imp 16693 89
= 127 796
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 793 16699
imp 16700 89
imp 16694 16701
imp 620 16702
all 16703
all 16704
imp 16705 89
imp 16687 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 477 16711
imp 16680 16712
imp 473 16713
all 16714
spec 660 1 2617
spec 659 5 16716
spec 16715 127 16717
spec 16677 17 16718
mp 332 16719 2617
mp 16639 16720 2617
= 16465 17
imp 16722 89
all 16723
imp 16724 89
= 128 16464
imp 16726 89
all 16727
imp 16728 89
+ 628 142
= 143 16730
imp 16731 89
all 16732
imp 16733 89
+ 16730 1
= 16735 5
imp 16736 89
all 16737
imp 16738 89
imp 16739 739
imp 16734 16740
imp 123 6749
imp 6995 16742
all 16743
spec 140 17 2617
spec 16744 16450 16745
spec 16741 5 16746
+ 17 285
= 16748 16450
spec 16727 285 2617
spec 11516 285 11517
mp 16749 16750 16751
intro 16752
mp 16729 16747 16753
mp 16725 16754 2617
mp 132 16721 16755
= 10416 1315
imp 16757 89
all 16758
imp 16759 89
+ 1320 621
= 17 16761
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
imp 16760 16766
imp 16767 89
imp 15783 284
imp 1309 16769
all 16770
all 16771
imp 16772 89
imp 16768 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
spec 16779 1 2617
imp 836 16627
imp 1010 16783
all 16784
all 16785
imp 16786 89
imp 16613 16787
imp 16788 89
spec 16593 17 2617
mp 16613 2617 2617
= 285 15688
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 15686 16796
imp 16797 89
= 142 15688
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 15686 16803
imp 16804 89
imp 16798 16805
imp 10121 16806
= 285 796
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 793 16812
imp 16813 89
imp 16694 16814
imp 1309 16815
all 16816
spec 16817 5 2617
spec 16807 1 16818
mp 1010 16819 2617
* 412 827
s 16821
= 7 16822
imp 16823 89
all 16824
imp 16825 89
* 1 16822
+ 16827 5
= 1266 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16826 16833
imp 16834 89
imp 16835 16798
imp 10121 16836
imp 15783 16694
imp 1309 16838
all 16839
spec 16840 5 2617
spec 16837 1 16841
mp 1010 16842 2617
mp 836 16843 2617
mp 16620 16820 16844
intro 16845
intro 16846
gen 16847
gen 16848
mp 16786 16791 16849
intro 16850
mp 16789 16790 16851
intro 16852
mp 16595 16782 16853
intro 16854
intro 16855
mp 16631 2617 2617
intro 16857
intro 16858
mp 16633 2617 16859
intro 16860
dne 16861
mp 16631 16856 16862
intro 16863
intro 16791
intro 16865
mp 16633 2617 16866
intro 16867
dne 16868
mp 16613 16864 16869
intro 16870
mp 16634 16871 2617
mp 16781 2617 16872
intro 16873
gen 16874
mp 16636 16756 16875
intro 16876
dne 16877
mp 16598 2617 16878
intro 16879
gen 16880
mp 16499 16573 16881
intro 16882
dne 16883
intro 16884
mp 16455 2617 2617
intro 16886
intro 16887
mp 16457 2617 16888
intro 16889
dne 16890
mp 16455 16885 16891
intro 16892
mp 16449 2617 2617
intro 16894
intro 16895
mp 16457 2617 16896
intro 16897
dne 16898
mp 16449 16893 16899
intro 16900
mp 16458 2617 2617
intro 16902
intro 16903
mp 16460 2617 16904
intro 16905
dne 16906
mp 16458 16901 16907
intro 16908
mp 361 2617 2617
intro 16910
intro 16911
mp 16460 2617 16912
intro 16913
dne 16914
mp 361 16909 16915
intro 16916
mp 16461 16917 2617
mp 16493 2617 16918
intro 16919
gen 16920
mp 16463 16480 16921
intro 16922
dne 16923
gen 16924
gen 16925
gen 16926
gen 16927
mp 820 16446 16928
intro 16929
imp 803 16627
imp 1664 16931
all 16932
all 16933
imp 16934 89
all 16935
imp 16936 89
imp 393 16937
all 16938
spec 16938 5 2617
mp 9309 16940 9331
intro 16941
= 184 322
imp 16943 89
all 16944
imp 16945 89
imp 16946 16931
all 16947
all 16948
imp 16949 89
all 16950
imp 16951 89
imp 532 16952
imp 16938 16953
all 16954
= 2 17
imp 16956 89
all 16957
imp 16958 89
imp 269 755
all 16960
all 16961
imp 16962 89
all 16963
imp 16964 89
imp 16959 16965
ind 16938
= 0 277
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 275 16972
imp 16973 89
imp 15420 16974
imp 269 16975
all 16976
all 16977
spec 16963 0 2617
= 184 17
imp 16980 89
all 16981
imp 16982 89
spec 196 5 2617
= 769 0
imp 16985 89
all 16986
imp 16987 89
imp 112 7774
imp 16988 16989
spec 14969 0 14970
spec 16990 5 16991
mp 269 16992 2617
spec 112 5 2617
mp 16959 16993 16994
mp 16983 16984 16995
intro 16996
dne 16997
intro 16998
intro 16999
gen 17000
gen 17001
mp 16978 16979 17002
intro 17003
intro 17004
mp 16966 16967 17005
mp 393 2617 2617
= 184 667
imp 17008 89
all 17009
imp 17010 89
imp 836 644
imp 17011 17012
all 17013
all 17014
imp 17015 89
all 17016
imp 17017 89
imp 15695 89
all 17019
imp 803 89
all 17021
imp 17022 89
= 827 277
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
imp 275 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
all 17033
spec 449 285 2617
spec 17034 142 17035
spec 17023 5 17036
imp 15760 16701
imp 897 17038
all 17039
all 17040
imp 17041 89
all 17042
imp 17043 89
* 322 285
s 17045
= 184 17046
imp 17047 89
all 17048
imp 17049 89
* 1 17046
+ 17051 17
= 5 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17050 17057
imp 17058 89
imp 16814 16701
imp 787 17060
all 17061
all 17062
imp 17063 89
imp 17059 17064
imp 17065 89
imp 17066 89
all 17067
imp 6753 1715
imp 361 17069
all 17070
* 667 621
s 17072
= 184 17073
imp 17074 89
all 17075
imp 17076 89
* 1 17073
+ 17078 17
= 5 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
= 621 829
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 826 17091
imp 17092 89
= 127 829
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 826 17098
imp 17099 89
imp 17093 17100
imp 1010 17101
all 17102
all 17103
imp 17104 89
imp 17086 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 6753 17110
imp 17071 17111
imp 9482 17112
imp 393 6771
imp 361 17114
all 17115
= 5 16273
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 16272 17121
imp 17122 89
= 628 15753
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
imp 15751 17128
imp 17129 89
= 127 15753
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 15751 17135
imp 17136 89
imp 17130 17137
imp 620 17138
all 17139
all 17140
imp 17141 89
imp 17123 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 10332 17147
imp 17116 17148
imp 9511 17149
all 17150
= 794 630
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
imp 627 17156
imp 17157 89
imp 17158 644
imp 620 17159
all 17160
all 17161
imp 17162 89
imp 616 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 393 17168
imp 609 17169
imp 602 17170
all 17171
all 17172
spec 660 5 2617
spec 17173 127 17174
spec 17151 17 17175
spec 17113 1 17176
mp 473 17177 2617
= 8 628
imp 17179 89
all 17180
imp 17181 89
imp 17182 1715
imp 361 17183
spec 17184 1 2617
mp 361 17185 2617
= 143 621
imp 17187 89
all 17188
imp 17189 89
imp 6749 123
imp 9411 17191
spec 140 1 2617
spec 139 127 17193
spec 17192 285 17194
mp 477 17195 2617
mp 17190 17196 2617
mp 10332 17186 17197
intro 17198
intro 17199
gen 17200
mp 484 17178 17201
= 2122 142
imp 17203 89
all 17204
imp 17205 89
imp 14960 123
imp 15900 17207
spec 139 621 17193
spec 17208 127 17209
* 322 628
s 17211
= 7 17212
imp 17213 89
all 17214
imp 17215 89
* 1 17212
+ 17217 5
= 794 17218
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 17216 17223
imp 17224 89
= 8 794
imp 17226 89
all 17227
imp 17228 89
imp 17225 17229
= 8 827
imp 17231 89
all 17232
imp 17233 89
imp 836 17234
all 17235
= 8 1266
imp 17237 89
all 17238
imp 17239 89
imp 16261 17240
all 17241
all 17242
spec 665 621 2617
spec 17243 285 17244
spec 17236 17 17245
spec 17230 1 17246
mp 15695 17247 2617
mp 17182 17210 17248
mp 17206 17249 2617
mp 477 17202 17250
imp 15783 17100
imp 8290 17252
all 17253
all 17254
imp 17255 89
all 17256
imp 17257 89
spec 17256 1 2617
= 5 285
imp 17260 89
= 769 628
imp 17262 89
all 17263
imp 17264 89
= 621 16374
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 16373 17270
imp 17271 89
= 142 16374
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
imp 16373 17277
imp 17278 89
imp 17272 17279
imp 17265 17280
= 285 15753
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
imp 15751 17286
imp 17287 89
imp 17130 17288
imp 1197 17289
all 17290
spec 17291 5 2617
spec 17281 1 17292
mp 787 17293 2617
* 412 1266
s 17295
= 7 17296
imp 17297 89
all 17298
imp 17299 89
* 1 17296
+ 17301 5
= 1988 17302
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 17300 17307
imp 17308 89
imp 17309 17272
imp 17265 17310
imp 15807 17130
imp 1197 17312
all 17313
spec 17314 5 2617
spec 17311 1 17315
mp 787 17316 2617
mp 15760 17317 2617
mp 16814 17294 17318
intro 17319
spec 15902 285 15903
spec 8656 285 8657
mp 897 17322 2617
mp 9416 17321 17323
mp 17261 17324 2617
mp 787 17320 17325
mp 16701 2617 17326
intro 17327
* 6 794
s 17329
= 184 17330
imp 17331 89
all 17332
imp 17333 89
* 1 17330
+ 17335 17
= 142 17336
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
imp 17334 17341
imp 17342 89
subst 1410 5 285 2617 7116
* 893 827
s 17345
= 7 17346
imp 17347 89
all 17348
imp 17349 89
* 1 17346
+ 17351 5
= 1266 17352
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17350 17357
imp 17358 89
* 1313 794
s 17360
= 7 17361
imp 17362 89
all 17363
imp 17364 89
* 1 17361
+ 17366 5
= 142 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 17365 17372
imp 17373 89
= 323 17346
imp 17375 89
all 17376
imp 17377 89
+ 17351 142
= 1266 17379
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17378 17384
imp 17385 89
* 1313 1266
s 17387
= 10363 17388
imp 17389 89
all 17390
imp 17391 89
* 1 17388
+ 17393 285
= 1988 17394
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
imp 17392 17399
imp 17400 89
= 7 17388
imp 17402 89
all 17403
imp 17404 89
+ 17393 5
= 1988 17406
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
imp 17405 17411
imp 17412 89
imp 17413 4079
imp 17401 17414
* 3981 1988
s 17416
= 184 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 17
= 2129 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
= 7 17417
imp 17431 89
all 17432
imp 17433 89
+ 17422 5
= 2129 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
imp 17434 17440
imp 17441 89
imp 17442 119
imp 17430 17443
all 17444
* 412 2129
s 17446
= 184 17447
imp 17448 89
all 17449
imp 17450 89
* 1 17447
+ 17452 17
= 2406 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17451 17458
imp 17459 89
= 7 17447
imp 17461 89
all 17462
imp 17463 89
+ 17452 5
= 2406 17465
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
imp 17464 17470
imp 17471 89
imp 17472 119
imp 17460 17473
all 17474
all 17475
= 2627 571
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 569 17481
imp 17482 89
= 2627 721
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
imp 720 17488
imp 17489 89
imp 17490 119
imp 17483 17491
all 17492
all 17493
all 17494
spec 734 827 2617
spec 17495 794 17496
spec 17476 285 17497
spec 17445 127 17498
spec 17415 1 17499
mp 17386 17500 2617
mp 17359 17501 2617
subst 17374 127 1 17502 2617
intro 17503
* 6 1266
s 17505
= 184 17506
imp 17507 89
all 17508
imp 17509 89
* 1 17506
+ 17511 17
= 1988 17512
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 17510 17517
imp 17518 89
refl 285
law 17520
subst 9912 285 5 17344 17521
subst 17519 5 285 17522 2617
mp 17359 17504 17523
subst 17343 285 5 17344 17524
mp 16701 2617 17525
intro 17526
mp 17261 17328 17527
intro 17528
dne 17529
intro 17530
intro 17531
gen 17532
gen 17533
mp 17041 17259 17534
intro 17535
intro 17536
mp 17063 2617 2617
intro 17538
intro 17539
mp 17065 2617 17540
intro 17541
dne 17542
mp 17063 17537 17543
intro 17544
mp 17059 2617 2617
intro 17546
intro 17547
mp 17065 2617 17548
intro 17549
dne 17550
mp 17059 17545 17551
intro 17552
mp 17066 17553 2617
mp 17258 2617 17554
intro 17555
gen 17556
mp 17068 17251 17557
intro 17558
dne 17559
mp 17044 2617 17560
intro 17561
gen 17562
mp 17020 17037 17563
intro 17564
dne 17565
mp 17018 2617 17566
intro 17567
gen 17568
mp 16936 17007 17569
intro 17570
dne 17571
intro 17572
= 25 183
imp 17574 89
all 17575
imp 17576 89
imp 201 123
imp 17577 17578
spec 139 208 17193
spec 17579 17 17580
spec 117 1 2617
mp 117 17581 17582
mp 532 17583 2617
mp 393 17573 17584
intro 17585
intro 17586
gen 17587
mp 16955 17006 17588
mp 16939 16942 17589
intro 17590
intro 17591
intro 17592
gen 17593
gen 17594
gen 17595
gen 17596
mp 768 16930 17597
intro 17598
+ 579 5
= 17600 285
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 720 17605
imp 17606 89
+ 579 17
= 17608 285
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 569 17613
imp 17614 89
= 769 17046
imp 17616 89
all 17617
imp 17618 89
* 17046 1
+ 17620 127
= 17621 621
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
imp 17619 17626
imp 17627 89
= 7 17046
imp 17629 89
all 17630
imp 17631 89
+ 17620 5
= 17633 621
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
imp 17632 17638
imp 17639 89
imp 17640 1621
imp 17628 17641
* 17073 1
+ 17643 17
= 17644 628
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
imp 17077 17649
imp 17650 89
= 7 17073
imp 17652 89
all 17653
imp 17654 89
+ 17643 5
= 17656 628
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17655 17661
imp 17662 89
imp 17663 119
imp 17651 17664
all 17665
= 691 794
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 690 17671
imp 17672 89
= 418 794
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 416 17678
imp 17679 89
imp 17680 119
imp 17673 17681
all 17682
all 17683
spec 710 142 2617
spec 17684 270 17685
spec 17666 5 17686
spec 17642 1 17687
+ 17051 5
= 621 17689
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 17632 17694
imp 17695 89
imp 17696 17640
* 623 1
+ 17698 5
= 17699 628
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 627 17704
imp 17705 89
imp 637 17706
all 17707
= 794 277
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 275 17713
imp 17714 89
= 432 794
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
imp 275 17720
imp 17721 89
imp 17715 17722
all 17723
all 17724
spec 715 142 2617
spec 17725 127 17726
spec 17708 17 17727
spec 17697 5 17728
mp 578 17729 2617
mp 17615 17688 17730
spec 17697 1 17728
mp 728 17732 2617
mp 17607 17731 17733
intro 17734
intro 17735
gen 17736
gen 17737
gen 17738
gen 17739
gen 17740
mp 735 17599 17741
intro 17742
mp 275 2617 2617
intro 17744
intro 17745
mp 283 2617 17746
intro 17747
dne 17748
mp 275 2617 17749
mp 281 2617 2617
intro 17751
intro 17752
mp 283 2617 17753
intro 17754
dne 17755
spec 17610 1 2617
* 537 5
+ 17758 17
= 17759 1
subst 2391 142 277 2617 3967
= 17759 42
= 579 570
spec 66 271 2617
spec 17763 1 17764
refl 432
law 17766
subst 17762 431 276 17765 17767
subst 17760 277 142 17761 17768
mp 433 17757 17769
intro 17770
mp 17612 2617 17771
intro 17772
gen 17773
mp 280 17756 17774
intro 17775
dne 17776
mp 436 17750 17777
intro 17778
intro 17779
gen 17780
gen 17781
gen 17782
gen 17783
mp 716 17743 17784
intro 17785
imp 677 89
all 17787
+ 672 17
= 673 17789
= 10451 3969
imp 17791 2948
spec 10457 17 10458
spec 17792 672 17793
+ 14773 142
= 17795 1
* 667 1
+ 17797 127
+ 14773 127
= 17798 17799
imp 393 1621
imp 136 17801
spec 229 5 2617
spec 17802 1 17803
= 769 667
imp 17805 89
all 17806
imp 17807 89
= 323 893
imp 17809 89
all 17810
imp 17811 89
+ 1030 127
= 17813 621
+ 17797 142
= 17815 621
imp 17816 219
imp 17814 17817
imp 17812 17818
= 10363 1313
imp 17820 89
all 17821
imp 17822 89
+ 1201 142
= 17824 628
* 893 1
+ 17826 285
= 17827 628
imp 17828 219
imp 17825 17829
imp 17823 17830
all 17831
= 10416 3981
imp 17833 89
all 17834
imp 17835 89
+ 1314 285
= 17837 794
* 1313 1
+ 17839 17
= 17840 794
imp 17841 219
imp 17838 17842
imp 17836 17843
all 17844
all 17845
= 323 3095
imp 17847 89
all 17848
imp 17849 89
+ 3982 127
= 17851 827
* 3981 1
+ 17853 17
= 17854 827
imp 17855 219
imp 17852 17856
imp 17850 17857
all 17858
all 17859
all 17860
all 10384
spec 685 285 2617
spec 17862 142 17863
spec 17861 17 17864
spec 17846 127 17865
spec 17832 1 17866
spec 17819 5 17867
mp 17808 17868 2617
mp 677 17869 2617
mp 674 17870 2617
mp 123 17804 17871
= 10363 893
imp 17873 89
all 17874
imp 17875 89
= 17795 621
= 17798 621
imp 17878 393
imp 17877 17879
imp 17876 17880
= 10416 1313
imp 17882 89
all 17883
imp 17884 89
+ 1201 285
= 17886 628
+ 17826 142
= 17888 628
imp 17889 219
imp 17887 17890
imp 17885 17891
all 17892
= 10429 3981
imp 17894 89
all 17895
imp 17896 89
+ 1314 621
= 17898 794
imp 17899 17842
imp 17897 17900
all 17901
all 17902
spec 17861 127 17864
spec 17903 17 17904
spec 17893 5 17905
spec 17881 1 17906
mp 671 17907 2617
mp 674 17908 2617
mp 677 17909 2617
mp 219 17872 17910
subst 1410 5 1 17911 7116
subst 8093 1 5 17912 8095
refl 17789
law 17914
subst 17800 5 1 17913 17915
= 1 17813
refl 676
law 17918
subst 17917 676 285 2617 17919
subst 3042 676 17789 17916 17920
subst 17796 285 17789 17921 2617
mp 17790 17794 17922
mp 2855 2617 17923
intro 17924
gen 17925
mp 17788 2617 17926
intro 17927
dne 17928
mp 37 2617 17929
intro 17930
gen 17931
mp 694 2617 17932
intro 17933
dne 17934
intro 17935
mp 702 2617 2617
intro 17937
intro 17938
mp 704 2617 17939
intro 17940
dne 17941
mp 702 17936 17942
intro 17943
mp 416 2617 2617
intro 17945
intro 17946
mp 704 2617 17947
intro 17948
dne 17949
mp 416 17944 17950
intro 17951
mp 705 17952 2617
intro 17953
mp 695 2617 2617
intro 17955
intro 17956
mp 697 2617 17957
intro 17958
dne 17959
mp 695 17954 17960
intro 17961
intro 12512
intro 17963
mp 697 2617 17964
intro 17965
dne 17966
mp 690 17962 17967
intro 17968
mp 698 17969 2617
intro 17970
intro 17971
gen 17972
gen 17973
gen 17974
gen 17975
mp 711 17786 17976
intro 17977
s 17795
+ 17979 1
= 17980 17795
imp 17981 89
all 17982
imp 17983 89
spec 196 673 2617
+ 17813 1
= 17986 17795
imp 17987 89
all 17988
imp 17989 89
= 17980 17813
imp 17991 89
all 17992
imp 17993 89
+ 15127 285
s 17995
+ 17996 1
* 893 17
+ 17998 142
= 17997 17999
imp 18000 89
all 18001
imp 18002 89
+ 17999 1
= 18004 5
imp 18005 89
all 18006
imp 18007 89
= 17997 5
imp 18009 89
all 18010
imp 18011 89
imp 18008 18012
imp 18003 18013
* 1313 142
+ 18015 621
s 18016
+ 18017 1
= 18018 17
imp 18019 89
all 18020
imp 18021 89
= 18018 5
imp 18023 89
all 18024
imp 18025 89
imp 123 18026
imp 18022 18027
all 18028
s 673
spec 140 18030 2617
spec 18029 676 18031
spec 18014 673 18032
+ 14773 667
+ 18034 1
= 18035 17813
imp 18036 89
all 18037
imp 18038 89
= 17980 18034
imp 18040 89
all 18041
imp 18042 89
+ 15127 893
= 17997 18044
imp 18045 89
all 18046
imp 18047 89
+ 18044 1
= 18049 5
imp 18050 89
all 18051
imp 18052 89
imp 18053 18012
imp 18048 18054
+ 672 322
spec 18029 18056 18031
spec 18055 676 18057
+ 14773 322
+ 18059 1
= 18060 18034
imp 18061 89
all 18062
imp 18063 89
= 17980 18059
imp 18065 89
all 18066
imp 18067 89
+ 15127 667
= 17997 18069
imp 18070 89
all 18071
imp 18072 89
+ 18069 1
= 18074 5
imp 18075 89
all 18076
imp 18077 89
imp 18078 18012
imp 18073 18079
+ 672 412
spec 18029 18081 18031
spec 18080 18056 18082
= 18030 18081
= 17979 1
imp 18085 18012
spec 125 18030 2617
spec 18086 18081 18087
= 1 18059
addS 672 127
law 18090
refl 18081
law 18092
subst 18089 18081 18030 18091 18093
mp 18084 18088 18094
mp 18068 18083 18095
+ 14773 1
= 18097 14773
imp 18098 89
all 18099
imp 18100 89
+ 15127 1
= 18102 15127
imp 18103 89
all 18104
imp 18105 89
+ 15127 5
= 18074 18107
imp 18108 89
all 18109
imp 18110 89
imp 10519 18111
imp 18106 18112
+ 18015 1
= 18114 18015
imp 18115 89
all 18116
imp 18117 89
+ 18015 17
+ 18119 1
+ 18015 5
= 18120 18121
imp 18122 89
all 18123
imp 18124 89
imp 123 18125
imp 18118 18126
all 18127
+ 16074 1
= 18129 127
imp 18130 89
all 18131
imp 18132 89
+ 16074 17
+ 18134 1
= 18135 150
imp 18136 89
all 18137
imp 18138 89
imp 123 18139
imp 18133 18140
all 18141
all 18142
spec 159 672 2617
spec 18143 672 18144
spec 18128 412 18145
spec 18113 322 18146
spec 107 672 2617
mp 18101 18147 18148
mp 671 18149 2617
mp 18064 18096 18150
mp 18043 18058 18151
+ 1030 1
= 18153 17813
imp 18154 89
all 18155
imp 18156 89
= 18035 1030
imp 18158 89
all 18159
imp 18160 89
= 18049 17998
imp 18162 89
all 18163
imp 18164 89
+ 17998 1
= 18166 5
imp 18167 89
all 18168
imp 18169 89
imp 18170 18053
imp 18165 18171
+ 18015 1313
+ 18173 1
= 18174 17
imp 18175 89
all 18176
imp 18177 89
= 18174 5
imp 18179 89
all 18180
imp 18181 89
imp 123 18182
imp 18178 18183
all 18184
spec 140 18056 2617
spec 18185 675 18186
spec 18172 676 18187
* 667 183
+ 18189 1
= 18190 1030
imp 18191 89
all 18192
imp 18193 89
= 18035 18189
imp 18195 89
all 18196
imp 18197 89
* 893 412
= 18049 18199
imp 18200 89
all 18201
imp 18202 89
+ 18199 1
= 18204 5
imp 18205 89
all 18206
imp 18207 89
imp 18208 18053
imp 18203 18209
* 322 6
spec 18185 18211 18186
spec 18210 675 18212
= 18056 18211
= 18034 1
imp 18215 18053
spec 125 18056 2617
spec 18216 18211 18217
= 1 18189
mulS 322 5
law 18220
refl 18211
law 18222
subst 18219 18211 18056 18221 18223
mp 18214 18218 18224
mp 18198 18213 18225
= 18204 1201
imp 18227 89
all 18228
imp 18229 89
imp 7774 18230
imp 15126 18231
= 10429 1313
imp 18233 89
all 18234
imp 18235 89
* 1313 17
+ 18237 1
= 18238 1314
imp 18239 89
all 18240
imp 18241 89
imp 123 18242
imp 18236 18243
all 18244
= 15974 127
imp 18246 89
all 18247
imp 18248 89
* 3981 17
+ 18250 1
= 18251 163
imp 18252 89
all 18253
imp 18254 89
imp 123 18255
imp 18249 18256
all 18257
all 18258
spec 172 322 2617
spec 18259 322 18260
spec 18245 6 18261
spec 18232 1 18262
mp 15122 18263 15160
mp 201 18264 2617
mp 18194 18226 18265
mp 18161 18188 18266
= 676 676
spec 18155 17 2617
mp 18268 18269 17919
intro 18270
mp 18157 18267 18271
mp 18039 18152 18272
mp 17994 18033 18273
= 676 673
= 17813 1
imp 18276 18008
spec 125 676 2617
spec 18277 673 18278
= 1 17795
refl 673
law 18281
subst 18280 673 285 2617 18282
subst 18276 285 673 18283 2617
mp 18275 18279 18284
mp 17990 18274 18285
mp 17984 17985 18286
intro 18287
imp 219 89
spec 351 1 2617
spec 350 5 18290
mp 18289 18291 2617
mp 201 18288 18292
intro 18293
dne 18294
intro 18295
intro 18296
intro 18297
gen 18298
gen 18299
gen 18300
gen 18301
gen 18302
gen 18303
mp 686 17978 18304
intro 18305
+ 5 276
= 18307 142
spec 9409 276 2617
* 5 537
+ 17 18310
= 18311 1
spec 9945 276 9946
subst 18312 277 142 17761 18313
mp 18308 18309 18314
intro 18315
mp 9411 2617 18316
intro 18317
gen 18318
mp 280 17756 18319
intro 18320
dne 18321
intro 18322
gen 18323
gen 18324
gen 18325
gen 18326
mp 666 18306 18327
intro 18328
s 10408
* 18330 1
* 17046 17
s 18332
= 18331 18333
imp 18334 89
all 18335
imp 18336 89
imp 1573 18337
all 18338
imp 18339 89
all 18340
imp 219 481
imp 361 18342
all 18343
* 6 621
s 18345
* 18346 1
* 15682 17
s 18348
= 18347 18349
imp 18350 89
all 18351
imp 18352 89
imp 532 18353
all 18354
imp 18355 89
all 18356
imp 18357 89
imp 18344 18358
imp 473 18359
spec 551 17 2617
spec 18360 5 18361
mp 602 18362 2617
mp 609 18363 2617
+ 17051 127
= 5 18365
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
imp 17619 18370
imp 18371 89
imp 803 16701
imp 787 18373
all 18374
all 18375
imp 18376 89
imp 18372 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
s 17758
* 536 285
+ 18384 17
* 18383 18385
+ 285 18386
= 18387 571
imp 18388 89
all 18389
imp 18390 89
imp 18391 89
imp 569 18392
imp 18393 89
* 17073 127
s 18395
* 17072 628
+ 18397 142
* 18396 18398
+ 628 18399
= 18400 630
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 627 18405
imp 18406 89
imp 637 18407
imp 620 18408
all 18409
all 18410
imp 18411 89
imp 18394 18412
imp 18413 89
s 431
* 270 142
+ 18416 5
* 18415 18417
+ 142 18418
spec 18380 18419 2617
= 25 536
imp 18421 89
all 18422
imp 18423 89
imp 136 8655
spec 190 5 2617
spec 18425 270 18426
= 143 536
imp 18428 89
all 18429
imp 18430 89
imp 6749 136
imp 6968 18432
imp 123 739
imp 1346 18434
all 18435
spec 140 5 2617
spec 18436 127 18437
spec 18433 270 18438
mp 6745 18439 2617
+ 15585 1
= 18441 536
imp 18442 89
all 18443
imp 18444 89
= 143 15585
imp 18446 89
all 18447
imp 18448 89
* 51 285
= 1861 18450
imp 18451 89
all 18452
imp 18453 89
+ 18450 1
= 18455 5
imp 18456 89
all 18457
imp 18458 89
imp 18459 6749
imp 18454 18460
imp 123 10328
imp 6808 18462
all 18463
spec 140 127 2617
spec 18464 8037 18465
spec 18461 270 18466
= 127 8037
spec 12097 8037 12098
= 1 15585
spec 56 127 2617
refl 8037
law 18472
subst 18470 8037 127 18471 18473
mp 18468 18469 18474
mp 18449 18467 18475
= 143 142
imp 18477 89
all 18478
imp 18479 89
= 18455 672
imp 18481 89
all 18482
imp 18483 89
imp 6749 18484
imp 10280 18485
= 328 667
imp 18487 89
all 18488
imp 18489 89
+ 7961 1
= 18491 1030
imp 18492 89
all 18493
imp 18494 89
imp 123 18495
imp 18490 18496
all 18497
= 18491 163
imp 18499 89
all 18500
imp 18501 89
imp 123 18502
imp 602 18503
all 18504
all 18505
spec 172 51 2617
spec 18506 183 18507
spec 18498 127 18508
spec 18486 127 18509
spec 356 17 2617
mp 10276 18510 18511
spec 107 127 2617
mp 18480 18512 18513
mp 18445 18476 18514
mp 18431 18440 18515
mp 18424 18427 18516
mp 569 2617 18517
* 1 18417
+ 18519 142
* 18520 271
+ 18521 5
= 18419 18522
spec 18389 18520 2617
s 579
* 18525 18385
+ 285 18526
* 1 18385
+ 18528 285
* 18529 537
+ 18530 17
= 18527 18531
s 17620
* 17045 621
+ 18534 5
* 18533 18535
+ 621 18536
* 1 18535
+ 18538 621
* 18539 17046
+ 18540 5
= 18537 18541
all 18542
s 17643
* 17072 17
+ 18545 5
* 18544 18546
+ 17 18547
* 1 18546
+ 18549 17
* 18550 17073
+ 18551 5
= 18548 18552
all 18553
all 18554
spec 564 270 2617
spec 18555 142 18556
spec 18543 5 18557
spec 18532 1 18558
mp 18523 18524 18559
intro 18560
mp 18391 18518 18561
intro 18562
mp 18394 2617 18563
= 17698 18399
imp 18565 89
all 18566
imp 18567 89
* 16236 1
= 18569 5
imp 18570 89
all 18571
imp 18572 89
+ 794 5
= 18574 16273
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
imp 16272 18579
imp 18580 89
imp 18573 18581
imp 16280 18582
+ 18534 127
* 18333 18584
= 184 16282
imp 18586 89
all 18587
imp 18588 89
+ 16287 17
= 827 18590
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
imp 18589 18595
imp 18596 89
* 16282 1
= 18598 5
imp 18599 89
all 18600
imp 18601 89
+ 827 5
= 18603 18590
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 18589 18608
imp 18609 89
imp 18602 18610
imp 18597 18611
all 18612
= 184 16822
imp 18614 89
all 18615
imp 18616 89
+ 16827 17
= 1266 18618
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
imp 18617 18623
imp 18624 89
* 16822 1
= 18626 5
imp 18627 89
all 18628
imp 18629 89
+ 1266 5
= 18631 18618
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
imp 18617 18636
imp 18637 89
imp 18630 18638
imp 18625 18639
all 18640
all 18641
= 1988 571
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
imp 569 18647
imp 18648 89
+ 1988 5
= 18650 571
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
imp 569 18655
imp 18656 89
imp 583 18657
imp 18649 18658
all 18659
all 18660
all 18661
spec 597 621 2617
spec 18662 285 18663
spec 18642 5 18664
spec 18613 1 18665
spec 18583 18585 18666
mp 637 18667 2617
= 17698 18396
imp 18669 89
all 18670
imp 18671 89
* 893 628
s 18673
* 18674 142
s 18675
= 18569 18676
imp 18677 89
all 18678
imp 18679 89
* 18676 5
= 18569 18681
imp 18682 89
all 18683
imp 18684 89
imp 18680 18685
= 18598 17
imp 18687 89
all 18688
imp 18689 89
= 18598 69
imp 18691 89
all 18692
imp 18693 89
imp 18690 18694
all 18695
spec 381 18330 2617
spec 18696 18333 18697
spec 18686 18584 18698
* 6 628
s 18700
* 18701 1
= 18702 18676
imp 18703 89
all 18704
imp 18705 89
imp 9874 18706
spec 18707 5 2617
mp 620 18708 2617
mp 18672 18699 18709
mp 18568 18668 18710
intro 18711
intro 18712
gen 18713
gen 18714
mp 18411 18564 18715
intro 18716
mp 18414 18420 18717
intro 18718
mp 18382 2617 18719
intro 18720
gen 18721
mp 18341 18364 18722
intro 18723
dne 18724
intro 18725
intro 18726
intro 18727
gen 18728
gen 18729
gen 18730
gen 18731
mp 661 18329 18732
intro 18733
mp 569 2617 2617
intro 18735
intro 18736
mp 577 2617 18737
intro 18738
dne 18739
mp 569 2617 18740
mp 575 2617 2617
intro 18742
intro 18743
mp 577 2617 18744
intro 18745
dne 18746
= 5220 18365
imp 18748 89
all 18749
imp 18750 89
= 17620 17
imp 18752 89
all 18753
+ 628 127
+ 17078 142
= 18755 18756
imp 18757 89
all 18758
imp 18759 89
* 8 17046
+ 18761 127
= 5220 18762
spec 18758 8 2617
* 18 17073
+ 18765 142
= 3969 18766
* 5 17046
+ 18768 127
subst 2113 621 18769 2617 3955
* 17 17073
+ 18771 142
+ 18772 1
= 18773 18766
* 17073 5
= 1 18775
refl 17620
law 18777
subst 18776 17620 17 2617 18778
subst 1390 17 17620 18779 4226
+ 18772 18775
= 18781 1
* 1 9036
* 5 9036
+ 286 127
+ 18784 18785
+ 5 18786
+ 10520 18787
+ 18783 18788
+ 1 18789
= 1 18766
= 18766 1
+ 18784 286
+ 5 18793
+ 10520 18794
+ 18783 18795
+ 1 18796
+ 18797 127
* 5 9098
* 17 9098
+ 18800 11117
+ 17 18801
+ 936 18802
+ 18799 18803
+ 5 18804
+ 18805 142
= 18806 1
+ 18796 127
+ 1 18808
+ 18804 142
+ 5 18810
= 18811 8
= 18810 1
+ 18795 127
+ 18783 18814
+ 18803 142
+ 18799 18816
+ 18799 1
= 18817 18818
= 18816 1
+ 18794 127
+ 10520 18821
+ 18802 142
+ 936 18823
+ 936 1
= 18824 18825
= 18823 1
+ 18793 127
+ 5 18828
+ 18801 142
+ 17 18830
= 18831 25
+ 18801 1
+ 11117 1
+ 18800 18834
= 18833 18835
* 621 628
* 127 18837
+ 18838 5
+ 18839 1
+ 18838 8
= 18840 18841
all 18842
spec 23 18784 2617
spec 18843 286 18844
spec 18836 127 18845
refl 18829
law 18847
subst 18832 18828 18786 18846 18848
+ 18802 1
+ 17 18833
= 18850 18851
+ 127 8
= 174 18853
all 18854
spec 23 5 2617
spec 18855 18793 18856
spec 18852 127 18857
subst 18827 18829 18787 18849 18858
refl 18822
law 18860
subst 18826 18821 18787 18859 18861
+ 18803 1
+ 936 18850
= 18863 18864
+ 11239 5
+ 18866 1
+ 11239 8
= 18867 18868
all 18869
spec 23 10520 2617
spec 18870 18794 18871
spec 18865 127 18872
subst 18820 18822 18788 18862 18873
refl 18815
law 18875
subst 18819 18814 18788 18874 18876
+ 18804 1
+ 18799 18863
= 18878 18879
* 17 18837
+ 18881 5
+ 18882 1
+ 18881 8
= 18883 18884
all 18885
spec 23 18783 2617
spec 18886 18795 18887
spec 18880 127 18888
subst 18813 18815 18789 18877 18889
refl 18809
law 18891
subst 18812 18808 18789 18890 18892
+ 18805 1
+ 5 18878
= 18894 18895
spec 23 1 2617
spec 22 18796 18897
spec 18896 127 18898
subst 18807 18809 18790 18893 18899
= 18766 10451
= 18765 1
+ 9036 285
+ 51 18903
* 13 18904
+ 9098 621
+ 51 18906
* 11931 18907
= 18908 1
+ 18783 10520
+ 1 18910
+ 18911 18794
+ 18799 936
+ 5 18913
+ 18914 18802
= 18915 1
+ 18910 18794
+ 1 18917
+ 18913 18802
+ 5 18919
= 18920 8
+ 18913 1
+ 18799 18825
= 18922 18923
spec 18886 10520 18887
spec 18924 18794 18925
refl 18918
law 18927
subst 18921 18917 18796 18926 18928
+ 18914 1
+ 5 18922
= 18930 18931
spec 22 18910 18897
spec 18932 18794 18933
subst 18916 18918 18797 18929 18934
* 1 18904
* 5 18904
+ 18936 18937
* 5 18907
* 17 18907
+ 18939 18940
= 18941 1
+ 18911 18937
+ 18914 18940
= 18944 18930
= 18940 1
* 5 51
* 5 18903
+ 18947 18948
* 17 18906
+ 8801 18950
= 18951 1
+ 5 18948
+ 17 18950
= 18954 25
+ 9098 1
* 17 18956
+ 18800 70
= 18957 18958
* 127 8
+ 163 370
= 18960 18961
all 18962
spec 74 5 2617
spec 18963 9036 18964
spec 18959 285 18965
refl 18953
law 18967
subst 18955 18948 18793 18966 18968
+ 1 18950
= 18951 18970
refl 18949
law 18972
subst 18971 18947 5 13741 18973
subst 18952 18953 18794 18969 18974
* 17 328
+ 8801 70
= 18976 18977
spec 18963 51 18964
spec 18978 18903 18979
subst 18946 18949 18794 18975 18980
refl 18943
law 18982
subst 18945 18937 18794 18981 18983
+ 1 18940
= 18941 18985
= 18939 1
* 1 18903
+ 52 18988
* 5 18906
+ 18947 18990
= 18991 1
+ 1 18988
+ 5 18990
= 18994 8
* 5 18956
+ 18799 59
= 18996 18997
spec 74 1 2617
spec 73 9036 18999
spec 18998 285 19000
refl 18993
law 19002
subst 18995 18988 18910 19001 19003
+ 1 18990
= 18991 19005
spec 53 1 2617
refl 18989
law 19008
subst 19006 52 1 19007 19009
subst 18992 18993 18911 19004 19010
* 5 328
+ 18947 59
= 19012 19013
spec 73 51 18999
spec 19014 18903 19015
subst 18987 18989 18911 19011 19016
refl 18938
law 19018
subst 18986 18936 18911 19017 19019
subst 18942 18943 18912 18984 19020
* 11931 1
+ 59 70
= 19022 19023
spec 80 1 2617
spec 79 5 19025
spec 19024 18904 19026
subst 18909 18938 18912 19021 19027
subst 18909 18912 18797 18935 19028
* 13 17046
* 11931 17073
= 19031 19022
= 17073 1
+ 18903 51
+ 18906 51
= 19035 1
+ 51 285
+ 9036 19037
+ 9098 328
+ 51 18956
= 19039 19040
+ 18837 8
+ 18837 1
+ 5 19043
= 19042 19044
all 19045
spec 34 9036 2617
spec 19046 51 19047
spec 19041 285 19048
+ 9036 14057
+ 621 51
+ 9098 19051
= 19052 18956
spec 11587 51 11588
refl 19050
law 19055
subst 19053 14057 19037 19054 19056
+ 18906 1
+ 9098 1980
= 19058 19059
+ 18837 5
+ 19061 1
= 19062 19042
all 19063
spec 23 9036 2617
spec 19064 285 19065
spec 19060 51 19066
subst 19036 19050 19038 19057 19067
subst 19036 19038 18904 19049 19068
s 18903
= 1 19035
+ 18903 0
s 19072
+ 18906 0
s 19074
= 19075 208
add0 18903
law 19077
refl 19073
law 19079
subst 19076 19072 18903 19078 19080
addS 18903 0
law 19082
subst 19036 19073 19070 19081 19083
refl 19034
law 19085
subst 19071 19034 19070 19084 19086
= 17073 208
= 17072 1
* 14043 285
* 19037 621
= 19091 1
+ 285 9036
spec 11587 9036 11588
+ 18450 9036
* 51 621
+ 19096 9098
+ 1 9098
= 19097 19098
spec 56 285 2617
refl 19095
law 19101
subst 19099 18450 285 19100 19102
* 19037 1
+ 55 1300
= 19104 19105
+ 51 5
* 19107 1
+ 55 59
= 19108 19109
all 19110
spec 80 51 2617
spec 19111 142 19112
spec 19106 285 19113
subst 19092 19095 19093 19103 19114
subst 19092 19093 18903 19094 19115
= 17072 8325
= 667 1
= 1 14057
= 14057 1
+ 142 0
s 19121
= 13667 208
add0 142
law 19124
refl 19122
law 19126
subst 19123 19121 142 19125 19127
addS 142 0
law 19129
subst 19120 19122 322 19128 19130
refl 14055
law 19132
subst 19119 14055 322 19131 19133
subst 19118 14055 14043 14060 19134
refl 17045
law 19136
subst 19117 322 14043 19135 19137
subst 19089 19090 18903 19116 19138
refl 17046
law 19140
subst 19088 17045 18903 19139 19141
subst 19033 19070 19034 19087 19142
subst 19033 19034 18904 19069 19143
refl 19030
law 19145
subst 19032 17046 18904 19144 19146
= 18765 17078
refl 18761
law 19149
subst 19148 8 13 11957 19150
subst 18902 19030 18905 19147 19151
subst 18902 18905 18797 19029 19152
refl 18762
law 19154
subst 18901 18761 18797 19153 19155
subst 18792 18798 18790 18900 19156
subst 18791 18762 18790 19157 19155
+ 18787 18911
+ 11117 142
+ 18800 19160
+ 17 19161
+ 19162 18914
= 19163 1
+ 10520 18786
+ 18783 19165
+ 1 19166
+ 5 19167
+ 936 19161
+ 18799 19169
+ 5 19170
+ 17 19171
= 19172 1
+ 5 19166
+ 1 19174
+ 17 19170
+ 5 19176
= 19177 8
= 19176 1
+ 5 19165
+ 18783 19180
+ 17 19169
+ 18799 19182
= 19183 18818
+ 17 18825
+ 936 25
= 19185 19186
+ 5 128
= 18853 19188
all 19189
spec 34 5 2617
spec 19190 10520 19191
spec 19187 18786 19192
refl 19181
law 19194
subst 19184 19180 18788 19193 19195
+ 17 18818
+ 18799 25
= 19197 19198
spec 19190 18783 19191
spec 19199 19165 19200
subst 19179 19181 18789 19196 19201
refl 19175
law 19203
subst 19178 19174 18789 19202 19204
spec 19190 1 19191
spec 32 19166 19206
subst 19173 19175 18790 19205 19207
+ 18786 18911
+ 5 19209
+ 19161 18914
+ 17 19211
= 19212 25
= 19211 1
+ 10520 18785
+ 18783 19215
+ 1 19216
+ 18784 19217
+ 936 19160
+ 18799 19219
+ 5 19220
+ 18800 19221
= 19222 1
+ 18784 19216
+ 1 19224
+ 18800 19220
+ 5 19226
= 19227 8
= 19226 1
+ 18784 19215
+ 18783 19230
+ 18800 19219
+ 18799 19232
= 19233 18818
+ 18800 18825
+ 18800 1
+ 936 19236
= 19235 19237
+ 18838 1
+ 5 19239
= 18841 19240
all 19241
spec 34 18784 2617
spec 19242 10520 19243
spec 19238 18785 19244
refl 19231
law 19246
subst 19234 19230 19165 19245 19247
+ 18800 18818
+ 18799 19236
= 19249 19250
spec 19242 18783 19243
spec 19251 19215 19252
subst 19229 19231 19166 19248 19253
refl 19225
law 19255
subst 19228 19224 19166 19254 19256
+ 18800 8
+ 5 19236
= 19258 19259
spec 19242 1 19243
spec 19260 19216 19261
subst 19223 19225 19167 19257 19262
+ 18785 18911
+ 18784 19264
+ 19160 18914
+ 18800 19266
= 19267 19236
= 19266 1
+ 10520 127
+ 18783 19270
+ 1 19271
+ 286 19272
+ 936 142
+ 18799 19274
+ 5 19275
+ 11117 19276
= 19277 1
+ 286 19271
+ 1 19279
+ 11117 19275
+ 5 19281
= 19282 8
= 19281 1
+ 286 19270
+ 18783 19285
+ 11117 19274
+ 18799 19287
= 19288 18818
+ 11117 18825
+ 936 18834
= 19290 19291
+ 11167 8
+ 11167 1
+ 5 19294
= 19293 19295
all 19296
spec 34 286 2617
spec 19297 10520 19298
spec 19292 127 19299
refl 19286
law 19301
subst 19289 19285 19215 19300 19302
+ 11117 18818
+ 18799 18834
= 19304 19305
spec 19297 18783 19298
spec 19306 19270 19307
subst 19284 19286 19216 19303 19308
refl 19280
law 19310
subst 19283 19279 19216 19309 19311
+ 11117 8
+ 5 18834
= 19313 19314
spec 19297 1 19298
spec 19315 19271 19316
subst 19278 19280 19217 19312 19317
+ 127 18911
+ 286 19319
+ 142 18914
+ 11117 19321
= 19322 18834
= 19321 1
+ 127 18910
+ 1 19325
+ 142 18913
+ 5 19327
= 19328 8
= 19327 1
+ 127 10520
+ 18783 19331
+ 142 936
+ 18799 19333
= 19334 18818
spec 11125 10520 11126
refl 19332
law 19337
subst 19335 19331 19270 19336 19338
+ 142 18818
+ 18799 143
= 19340 19341
+ 285 8
+ 5 1861
= 19343 19344
all 19345
spec 34 127 2617
spec 19346 18783 19347
spec 19342 10520 19348
subst 19330 19332 19271 19339 19349
refl 19326
law 19351
subst 19329 19325 19271 19350 19352
spec 19346 1 19347
spec 14050 18910 19354
subst 19324 19326 19272 19353 19355
refl 19320
law 19357
subst 19323 19319 19272 19356 19358
+ 19160 1
+ 11117 143
= 19360 19361
+ 11167 5
+ 19363 1
= 19364 19293
all 19365
spec 23 286 2617
spec 19366 127 19367
spec 19362 18911 19368
subst 19269 19320 19273 19359 19369
subst 19269 19273 19217 19318 19370
refl 19265
law 19372
subst 19268 19264 19217 19371 19373
+ 19161 1
+ 18800 19360
= 19375 19376
spec 18843 18785 18844
spec 19377 18911 19378
subst 19214 19265 19218 19374 19379
subst 19214 19218 19167 19263 19380
refl 19210
law 19382
subst 19213 19209 19167 19381 19383
+ 19162 1
+ 17 19375
= 19385 19386
spec 18855 18786 18856
spec 19387 18911 19388
subst 19164 19210 19168 19384 19389
subst 19164 19168 18790 19208 19390
+ 18787 17620
+ 19162 18775
= 19393 19385
= 18775 1
* 18904 1
* 18907 5
= 19397 1
* 18903 1
+ 55 19399
* 18906 5
+ 251 19401
= 19402 1
+ 1 19399
+ 5 19401
= 19405 8
= 19401 1
+ 13226 1300
* 9098 5
+ 19409 8061
= 19410 1
+ 18783 1300
+ 18799 8061
= 19413 18818
= 2031 8325
spec 66 285 2617
spec 19415 1 19416
refl 19412
law 19418
subst 19414 1300 10520 19417 19419
= 19410 12245
= 19409 1
* 142 10520
* 285 936
= 19424 1
* 6122 285
* 286 1
* 5 1300
= 19427 19428
spec 85 142 6090
spec 19429 285 19430
* 1511 285
* 1477 621
= 19433 8325
spec 13196 1 13197
refl 19432
law 19436
subst 19434 1511 6122 19435 19437
= 1 19433
spec 14323 1 14324
spec 6149 285 19440
subst 19439 19432 19423 19441 19437
subst 19425 19432 19426 19438 19442
subst 19425 19426 18783 19431 19443
* 285 8061
= 19445 1300
refl 13227
law 19447
subst 19446 1300 10520 19417 19448
* 9098 1
* 285 2031
= 19450 19451
spec 14323 285 14324
spec 19452 1 19453
subst 19422 13227 19423 19449 19454
subst 19422 19423 18783 19444 19455
refl 19408
law 19457
subst 19421 13226 18783 19456 19458
subst 19411 19412 18910 19420 19459
* 18906 1
+ 19450 2031
= 19461 19462
* 19061 1
* 18837 1
+ 19465 59
= 19464 19466
all 19467
spec 80 9036 2617
spec 19468 285 19469
spec 19463 1 19470
subst 19407 19408 18910 19460 19471
refl 19404
law 19473
subst 19406 19399 18910 19472 19474
+ 1 19401
= 19402 19476
refl 19400
law 19478
subst 19477 55 1 7887 19479
subst 19403 19404 18911 19475 19480
* 18907 1
+ 55 19461
= 19482 19483
spec 19111 18903 19112
spec 19484 1 19485
subst 19398 19400 18911 19481 19486
= 18775 64
subst 19488 17046 18904 19144 18778
subst 19395 19396 18911 19487 19489
refl 19392
law 19491
subst 19394 17620 18911 19490 19492
+ 1 18775
= 18781 19494
= 18772 1
= 18772 10451
= 18771 1
= 18771 70
refl 18768
law 19500
subst 19499 17046 18904 19144 19501
subst 19498 18937 18794 18981 19502
refl 18769
law 19504
subst 19497 18768 18794 19503 19505
subst 19496 18821 18787 18859 19506
+ 18769 17620
refl 19508
law 19509
subst 19495 18769 18787 19507 19510
subst 18782 19392 19159 19493 19511
subst 18782 19159 18790 19391 19512
subst 18782 18790 18762 19158 19513
subst 18774 17620 17 18780 19514
subst 18767 18769 621 18770 19515
mp 18763 18764 19516
intro 19517
mp 18760 2617 19518
intro 19519
gen 19520
mp 18754 2617 19521
intro 19522
dne 19523
mp 18751 2617 19524
intro 19525
gen 19526
mp 574 18747 19527
intro 19528
dne 19529
mp 588 18741 19530
intro 19531
intro 19532
intro 19533
gen 19534
gen 19535
gen 19536
gen 19537
gen 19538
mp 598 18734 19539
intro 19540
* 770 1606
+ 127 19542
= 19543 1
* 127 127
* 17 19545
* 1 19546
+ 17 1735
+ 5 19548
+ 19547 19549
+ 6079 19550
+ 6070 19551
+ 64 19552
* 5 1606
+ 19554 127
* 19555 322
+ 19556 17
= 1 19557
= 19557 1
+ 19547 19548
+ 6079 19560
+ 6070 19561
+ 64 19562
+ 19563 5
* 5 1730
* 142 142
* 127 19566
* 5 19567
+ 127 6081
+ 19568 19569
+ 6082 19570
+ 19565 19571
+ 6086 19572
+ 19573 17
= 19574 1
+ 19562 5
+ 64 19576
+ 19572 17
+ 6086 19578
+ 6086 1
= 19579 19580
= 19578 1
+ 19561 5
+ 6070 19583
+ 19571 17
+ 19565 19585
+ 19565 1
= 19586 19587
= 19585 1
+ 19560 5
+ 6079 19590
+ 19570 17
+ 6082 19592
+ 6082 1
= 19593 19594
= 19592 1
+ 19548 5
+ 19547 19597
+ 19569 17
+ 19568 19599
+ 19568 1
= 19600 19601
= 19599 1
+ 5 1735
+ 17 19604
+ 127 25
+ 17 128
= 19606 19607
spec 14051 5 14052
spec 19608 1735 19609
+ 1735 5
+ 17 19611
+ 6081 17
+ 127 19613
= 19614 128
+ 6081 1
+ 1 6081
= 19616 19617
spec 15 1735 2617
spec 19618 5 19619
refl 19612
law 19621
subst 19615 19611 19604 19620 19622
+ 19569 1
+ 127 19616
= 19624 19625
spec 14068 1735 14069
spec 19626 5 19627
subst 19603 19612 19605 19623 19628
subst 19603 19605 19549 19610 19629
refl 19598
law 19631
subst 19602 19597 19549 19630 19632
+ 19570 1
+ 19568 19624
= 19634 19635
* 285 285
* 142 19637
* 17 19638
+ 19639 5
+ 19640 1
+ 19639 8
= 19641 19642
all 19643
spec 23 19547 2617
spec 19644 19548 19645
spec 19636 5 19646
subst 19596 19598 19550 19633 19647
refl 19591
law 19649
subst 19595 19590 19550 19648 19650
+ 19571 1
+ 6082 19634
= 19652 19653
* 17 9036
+ 19655 5
+ 19656 1
+ 19655 8
= 19657 19658
all 19659
spec 23 6079 2617
spec 19660 19560 19661
spec 19654 5 19662
subst 19589 19591 19551 19651 19663
refl 19584
law 19665
subst 19588 19583 19551 19664 19666
+ 19572 1
+ 19565 19652
= 19668 19669
* 17 901
+ 19671 5
+ 19672 1
+ 19671 8
= 19673 19674
all 19675
spec 23 6070 2617
spec 19676 19561 19677
spec 19670 5 19678
subst 19582 19584 19552 19667 19679
refl 19577
law 19681
subst 19581 19576 19552 19680 19682
+ 19573 1
+ 6086 19668
= 19684 19685
+ 19611 1
+ 1735 8
= 19687 19688
all 19689
spec 23 64 2617
spec 19690 19562 19691
spec 19686 5 19692
subst 19575 19577 19553 19683 19693
= 19557 42
= 19556 1
+ 6079 17
+ 64 19697
* 19698 13998
+ 6082 127
+ 6086 19700
* 19701 14043
= 19702 1
+ 64 6070
+ 19704 19561
+ 6086 19565
+ 19706 1
+ 6086 19587
= 19707 19708
spec 19690 6070 19691
spec 19709 19561 19710
* 64 13998
* 19697 13998
+ 19712 19713
* 6086 14043
* 19700 14043
+ 19715 19716
= 19717 1
+ 19704 19713
+ 19706 19716
= 19720 19707
= 19716 1
+ 6079 19547
+ 19723 19548
+ 6082 19568
+ 19725 1
+ 6082 19601
= 19726 19727
spec 19660 19547 19661
spec 19728 19548 19729
* 6079 13998
* 17 13998
+ 19731 19732
* 6082 14043
* 127 14043
+ 19734 19735
= 19736 1
+ 19723 19732
+ 19725 19735
= 19739 19726
= 19735 1
+ 8801 1735
* 127 51
+ 19743 6081
= 19744 19617
refl 19742
law 19746
subst 19745 8801 17 8802 19747
* 127 328
+ 19743 370
= 19749 19750
* 142 8
+ 1509 1511
= 19752 19753
all 19754
spec 74 17 2617
spec 19755 51 19756
spec 19751 127 19757
subst 19741 19742 19548 19748 19758
refl 19738
law 19760
subst 19740 19732 19548 19759 19761
+ 1 19735
= 19736 19763
= 19734 1
* 6079 51
* 6079 127
+ 19766 19767
* 6082 51
* 6082 142
+ 19769 19770
= 19771 1
+ 6079 19767
+ 6082 19770
= 19774 19594
= 19770 1
* 1735 127
* 1 19777
* 6081 142
* 5 19779
= 19780 59
spec 9280 127 9281
refl 19778
law 19783
subst 19781 19777 19546 19782 19784
* 6082 1
* 5 9278
= 19786 19787
spec 85 1735 6090
spec 19788 127 19789
subst 19776 19778 19547 19785 19790
refl 19773
law 19792
subst 19775 19767 19547 19791 19793
+ 1 19770
= 19771 19795
spec 53 6079 2617
refl 19768
law 19798
subst 19796 19766 6079 19797 19799
subst 19772 19773 19723 19794 19800
* 6082 328
+ 19769 19786
= 19802 19803
* 19655 8
* 19655 5
* 19655 1
+ 19806 19807
= 19805 19808
all 19809
spec 74 6079 2617
spec 19810 51 19811
spec 19804 127 19812
subst 19765 19768 19723 19801 19813
refl 19733
law 19815
subst 19764 19731 19723 19814 19816
subst 19737 19738 19724 19762 19817
* 19700 1
+ 19786 370
= 19819 19820
* 19656 1
+ 19807 59
= 19822 19823
all 19824
spec 80 6079 2617
spec 19825 17 19826
spec 19821 13998 19827
subst 19722 19733 19724 19818 19828
subst 19722 19724 19561 19730 19829
refl 19719
law 19831
subst 19721 19713 19561 19830 19832
+ 1 19716
= 19717 19834
= 19715 1
* 64 51
* 64 127
+ 19837 19838
* 6086 51
* 6086 142
+ 19840 19841
= 19842 1
+ 64 19838
+ 6086 19841
= 19845 19580
spec 6089 127 6091
refl 19844
law 19848
subst 19846 19838 6070 19847 19849
+ 1 19841
= 19842 19851
spec 53 64 2617
refl 19839
law 19854
subst 19852 19837 64 19853 19855
subst 19843 19844 19704 19850 19856
* 6086 328
+ 19840 6087
= 19858 19859
* 1735 8
* 1735 5
+ 19862 9246
= 19861 19863
all 19864
spec 74 64 2617
spec 19865 51 19866
spec 19860 127 19867
subst 19836 19839 19704 19857 19868
refl 19714
law 19870
subst 19835 19712 19704 19869 19871
subst 19718 19719 19705 19833 19872
* 19701 1
+ 6087 19819
= 19874 19875
* 19611 1
+ 9246 59
= 19877 19878
all 19879
spec 80 64 2617
spec 19880 19697 19881
spec 19876 13998 19882
subst 19703 19714 19705 19873 19883
subst 19703 19705 19563 19711 19884
* 19698 412
* 19701 322
= 19887 19874
= 322 1
spec 11125 51 11126
= 1 14055
= 14055 1
= 19122 208
refl 14022
law 19894
subst 19893 9821 127 9823 19895
addS 127 0
law 19897
subst 19892 14022 412 19896 19898
refl 14018
law 19900
subst 19891 14018 412 19899 19901
subst 19889 14018 13998 19890 19902
refl 19886
law 19904
subst 19888 412 13998 19903 19905
* 1 322
= 19556 19907
= 19555 1
+ 64 6079
+ 19910 17
+ 6086 6082
+ 19912 1
+ 6086 19594
= 19913 19914
spec 19690 6079 19691
spec 19915 17 19916
= 19555 3969
= 19554 1
* 1 19604
* 5 25
+ 6086 59
= 19921 19922
spec 73 5 18999
spec 19923 1735 19924
= 19554 59
= 1606 1
= 1606 42
refl 554
law 19929
subst 19928 462 1735 6125 19930
subst 19927 19611 19604 19620 19931
refl 557
law 19933
subst 19926 554 19604 19932 19934
subst 19919 19920 19910 19925 19935
refl 558
law 19937
subst 19918 557 19910 19936 19938
subst 19909 19911 19698 19917 19939
refl 559
law 19941
subst 19908 558 19698 19940 19942
subst 19696 19886 19699 19906 19943
subst 19696 19699 19563 19885 19944
refl 560
law 19946
subst 19695 559 19563 19945 19947
subst 19559 19564 19553 19694 19948
subst 19558 560 19553 19949 19947
+ 19547 19604
+ 6079 19951
+ 6070 19952
+ 64 19953
+ 17 19954
+ 17 6081
+ 19568 19956
+ 6082 19957
+ 19565 19958
+ 6086 19959
+ 127 19960
= 19961 1
+ 17 19953
+ 64 19963
+ 127 19959
+ 6086 19965
= 19966 19580
= 19965 1
+ 17 19952
+ 6070 19969
+ 127 19958
+ 19565 19971
= 19972 19587
= 19971 1
+ 17 19951
+ 6079 19975
+ 127 19957
+ 6082 19977
= 19978 19594
= 19977 1
+ 19547 19605
+ 127 19956
+ 19568 19982
= 19983 19601
refl 19981
law 19985
subst 19984 19605 19549 19610 19986
+ 127 19601
+ 19568 128
= 19988 19989
spec 14051 19547 14052
spec 19990 19604 19991
subst 19980 19981 19550 19987 19992
refl 19976
law 19994
subst 19979 19975 19550 19993 19995
+ 127 19594
+ 6082 128
= 19997 19998
spec 14051 6079 14052
spec 19999 19951 20000
subst 19974 19976 19551 19996 20001
refl 19970
law 20003
subst 19973 19969 19551 20002 20004
+ 127 19587
+ 19565 128
= 20006 20007
spec 14051 6070 14052
spec 20008 19952 20009
subst 19968 19970 19552 20005 20010
refl 19964
law 20012
subst 19967 19963 19552 20011 20013
+ 127 19580
+ 6086 128
= 20015 20016
spec 14051 64 14052
spec 20017 19953 20018
subst 19962 19964 19553 20014 20019
= 19543 128
= 19542 1
+ 1 1057
+ 51 20023
* 20024 19604
+ 5 6130
+ 51 20026
* 20027 19956
= 20028 1
+ 6070 19723
+ 64 20030
+ 19604 20031
+ 19565 19725
+ 6086 20033
+ 19956 20034
= 20035 1
+ 19547 1735
+ 6079 20037
+ 6070 20038
+ 64 20039
+ 5 20040
+ 19568 6081
+ 6082 20042
+ 19565 20043
+ 6086 20044
+ 17 20045
= 20046 1
+ 5 20039
+ 64 20048
+ 17 20044
+ 6086 20050
= 20051 19580
= 20050 1
+ 5 20038
+ 6070 20054
+ 17 20043
+ 19565 20056
= 20057 19587
= 20056 1
+ 5 20037
+ 6079 20060
+ 17 20042
+ 6082 20062
= 20063 19594
+ 17 19601
+ 19568 25
= 20065 20066
spec 19190 19547 19191
spec 20067 1735 20068
refl 20061
law 20070
subst 20064 20060 19951 20069 20071
+ 17 19594
+ 6082 25
= 20073 20074
spec 19190 6079 19191
spec 20075 20037 20076
subst 20059 20061 19952 20072 20077
refl 20055
law 20079
subst 20058 20054 19952 20078 20080
+ 17 19587
+ 19565 25
= 20082 20083
spec 19190 6070 19191
spec 20084 20038 20085
subst 20053 20055 19953 20081 20086
refl 20049
law 20088
subst 20052 20048 19953 20087 20089
+ 17 19580
+ 6086 25
= 20091 20092
spec 19190 64 19191
spec 20093 20039 20094
subst 20047 20049 19954 20090 20095
+ 1735 20031
+ 5 20097
+ 6081 20034
+ 17 20099
= 20100 25
= 20099 1
+ 1735 20030
+ 64 20103
+ 6081 20033
+ 6086 20105
= 20106 19580
= 20105 1
+ 1735 19723
+ 6070 20109
+ 6081 19725
+ 19565 20111
= 20112 19587
= 20111 1
+ 1735 19547
+ 6079 20115
+ 6081 19568
+ 6082 20117
= 20118 19594
spec 19618 19547 19619
refl 20116
law 20121
subst 20119 20115 20037 20120 20122
+ 6081 19594
+ 6082 19616
= 20124 20125
+ 9036 8
+ 9036 1
+ 5 20128
= 20127 20129
all 20130
spec 34 1735 2617
spec 20131 6079 20132
spec 20126 19547 20133
subst 20114 20116 20038 20123 20134
refl 20110
law 20136
subst 20113 20109 20038 20135 20137
+ 6081 19587
+ 19565 19616
= 20139 20140
spec 20131 6070 20132
spec 20141 19723 20142
subst 20108 20110 20039 20138 20143
refl 20104
law 20145
subst 20107 20103 20039 20144 20146
+ 6081 19580
+ 6086 19616
= 20148 20149
spec 20131 64 20132
spec 20150 20030 20151
subst 20102 20104 20040 20147 20152
refl 20098
law 20154
subst 20101 20097 20040 20153 20155
+ 19956 1
+ 17 19616
= 20157 20158
spec 18855 1735 18856
spec 20159 20031 20160
subst 20036 20098 20041 20156 20161
subst 20036 20041 19954 20096 20162
* 51 19604
* 20023 19604
+ 20164 20165
* 51 19956
* 20026 19956
+ 20167 20168
= 20169 1
+ 19604 20165
+ 19956 20168
= 20172 20157
= 20168 1
+ 6070 19547
+ 19910 20175
+ 19565 19568
+ 19912 20177
= 20178 1
+ 6079 20175
+ 64 20180
+ 6082 20177
+ 6086 20182
= 20183 19580
+ 6082 19587
+ 19565 19594
= 20185 20186
+ 19655 1
+ 5 20188
= 19658 20189
all 20190
spec 34 6079 2617
spec 20191 6070 20192
spec 20187 19547 20193
refl 20181
law 20195
subst 20184 20180 20030 20194 20196
spec 19915 20175 19916
subst 20179 20181 20031 20197 20198
* 1057 19604
+ 19920 20200
* 5 19956
* 6130 19956
+ 20202 20203
= 20204 1
+ 19910 20200
+ 19912 20203
= 20207 19913
= 20203 1
* 1057 5
* 1057 1735
+ 20210 20211
* 6130 17
* 6130 6081
+ 20213 20214
= 20215 1
+ 6070 20211
+ 19565 20214
= 20218 19587
= 20214 1
* 127 1735
* 1 20221
* 142 6081
* 5 20223
= 20224 59
= 20223 1
* 462 127
* 1605 142
= 20228 6122
refl 20227
law 20230
subst 20229 462 1735 6125 20231
= 1 20228
* 142 370
= 9227 20234
spec 6150 17 6151
spec 20235 127 20236
subst 20233 20227 20221 20237 20231
subst 20226 20227 19777 20232 20238
subst 20226 19777 19546 19782 20239
refl 20222
law 20241
subst 20225 20221 19546 20240 20242
spec 6133 1735 6134
subst 20220 20222 19547 20243 20244
refl 20217
law 20246
subst 20219 20211 19547 20245 20247
+ 1 20214
= 20215 20249
= 20213 1
* 5 161
= 20252 59
refl 4976
law 20254
subst 20253 163 6060 13208 20255
spec 6133 5 6134
subst 20251 4976 6070 20256 20257
refl 20212
law 20259
subst 20250 20210 6070 20258 20260
subst 20216 20217 20175 20248 20261
* 6130 25
+ 20213 6131
= 20263 20264
* 1725 8
* 1725 5
* 1725 1
+ 20267 20268
= 20266 20269
all 20270
spec 74 1057 2617
spec 20271 5 20272
spec 20265 1735 20273
subst 20209 20212 20175 20262 20274
refl 20206
law 20276
subst 20208 20200 20175 20275 20277
+ 1 20203
= 20204 20279
refl 20201
law 20281
subst 20280 19920 19910 19925 20282
subst 20205 20206 20176 20278 20283
* 20026 1
+ 59 6131
= 20285 20286
spec 79 1057 19025
spec 20287 19604 20288
subst 20174 20201 20176 20284 20289
subst 20174 20176 20031 20199 20290
refl 20171
law 20292
subst 20173 20165 20031 20291 20293
+ 1 20168
= 20169 20295
= 20167 1
* 51 1735
+ 251 20298
* 51 6081
+ 7961 20300
= 20301 1
+ 5 20298
+ 17 20300
= 20304 25
spec 56 1735 2617
refl 20303
law 20307
subst 20305 20298 1735 20306 20308
+ 1 20300
= 20301 20310
spec 56 5 2617
refl 20299
law 20313
subst 20311 251 5 20312 20314
subst 20302 20303 19604 20309 20315
* 51 25
+ 7961 55
= 20317 20318
* 51 8
+ 251 55
= 20320 20321
all 20322
spec 74 51 2617
spec 20323 5 20324
spec 20319 1735 20325
subst 20297 20299 19604 20316 20326
refl 20166
law 20328
subst 20296 20164 19604 20327 20329
subst 20170 20171 20032 20294 20330
* 20027 1
+ 55 20285
= 20332 20333
spec 19111 20023 19112
spec 20334 19604 20335
subst 20029 20166 20032 20331 20336
subst 20029 20032 19954 20163 20337
* 20024 554
* 20027 1606
= 20340 20332
refl 20339
law 20342
subst 20341 554 19604 19932 20343
* 1 1606
= 19542 20345
= 770 1
+ 20023 51
+ 20026 51
= 20349 1
+ 51 1057
+ 1 20351
+ 5 328
+ 51 8
= 20353 20354
spec 34 1 2617
spec 33 51 20356
spec 20355 1057 20357
+ 1057 51
+ 1 20359
+ 6130 51
+ 5 20361
= 20362 8
+ 6130 1
+ 1 6130
= 20364 20365
spec 15 1057 2617
spec 20366 51 20367
refl 20360
law 20369
subst 20363 20359 20351 20368 20370
+ 20026 1
+ 5 20364
= 20372 20373
spec 22 1057 18897
spec 20374 51 20375
subst 20350 20360 20352 20371 20376
subst 20350 20352 20024 20358 20377
s 20023
= 1 20349
+ 20023 0
s 20381
+ 20026 0
s 20383
= 20384 208
add0 20023
law 20386
refl 20382
law 20388
subst 20385 20381 20023 20387 20389
addS 20023 0
law 20391
subst 20350 20382 20379 20390 20392
refl 20348
law 20394
subst 20380 20348 20379 20393 20395
= 770 208
= 672 1
* 13998 1
* 14043 5
= 20400 1
+ 55 370
+ 251 1509
= 20403 1
+ 1 370
+ 5 1509
= 20406 8
refl 20405
law 20408
subst 20407 370 1057 6139 20409
+ 1 1509
= 20403 20411
refl 20402
law 20413
subst 20412 55 1 7887 20414
subst 20404 20405 20023 20410 20415
* 14043 1
+ 55 1511
= 20417 20418
spec 19111 127 19112
spec 20419 1 20420
subst 20401 20402 20023 20416 20421
= 672 64
refl 417
law 20424
subst 20423 412 13998 19903 20425
subst 20398 20399 20023 20422 20426
refl 553
law 20428
subst 20397 417 20023 20427 20429
subst 20347 20379 20348 20396 20430
subst 20347 20348 20024 20378 20431
refl 555
law 20433
subst 20346 553 20024 20432 20434
subst 20022 20339 20025 20344 20435
subst 20022 20025 19954 20338 20436
refl 556
law 20438
subst 20021 555 19954 20437 20439
subst 19544 19955 19553 20020 20440
subst 19544 19553 560 19950 20441
gen 20442
gen 20443
gen 20444
gen 20445
mp 565 19541 20446
intro 20447
imp 532 18337
all 20449
imp 20450 89
all 20451
imp 20452 89
imp 219 20453
all 20454
spec 20454 1 2617
mp 107 20456 8112
intro 20457
imp 416 18337
all 20459
imp 20460 89
all 20461
imp 20462 89
imp 349 20463
imp 20454 20464
all 20465
imp 7760 543
all 20467
imp 20468 89
all 20469
imp 20470 89
imp 112 20471
ind 20454
s 10341
* 20474 1
* 271 0
s 20476
= 20475 20477
imp 20478 89
all 20479
imp 20480 89
imp 7760 20481
all 20482
spec 20469 0 2617
mp 20483 20484 7788
intro 20485
intro 20486
mp 20472 20473 20487
spec 17579 5 17580
mp 117 20489 17582
mp 349 20490 2617
mp 219 2617 20491
* 17073 17
s 20493
= 18347 20494
imp 20495 89
all 20496
imp 20497 89
imp 9424 20498
all 20499
imp 20500 89
all 20501
imp 20502 89
* 493 5
= 20504 18533
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
all 20509
* 623 5
= 20511 18544
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 1573 20518
imp 18480 20519
imp 17071 20520
imp 9482 20521
imp 10332 6771
imp 361 20523
all 20524
* 789 5
s 18569
= 20526 20527
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 349 20534
imp 9411 20535
imp 20525 20536
imp 9511 20537
all 20538
imp 477 2112
imp 361 20540
all 20541
* 822 5
* 16356 1
s 20544
= 20543 20545
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 349 20552
imp 488 20553
imp 20542 20554
imp 3951 20555
all 20556
all 20557
spec 509 127 2617
spec 20558 17 20559
spec 20539 17 20560
spec 20522 5 20561
mp 473 20562 2617
mp 484 20563 2617
spec 107 17 2617
mp 9313 20564 20565
mp 844 20566 2617
* 18674 17
s 20568
= 18702 20569
imp 20570 89
all 20571
imp 20572 89
imp 12496 20573
all 20574
imp 20575 89
all 20576
imp 20577 89
= 7 893
imp 20579 89
all 20580
imp 20581 89
* 17330 1
* 17361 17
s 20584
= 20583 20585
imp 20586 89
all 20587
imp 20588 89
imp 20582 20589
all 20590
imp 20591 89
all 20592
imp 20593 89
* 142 20569
+ 20595 17
* 18674 20596
s 20597
= 18702 20598
imp 20599 89
all 20600
imp 20601 89
imp 12496 20602
all 20603
* 17 18533
+ 20605 1
spec 20592 20606 2617
* 822 1
= 20608 5
imp 20609 89
all 20610
imp 20611 89
s 18775
* 18396 20613
* 127 20613
+ 20615 5
* 17073 20616
s 20617
= 1 20598
* 18674 1
s 20620
* 142 20621
+ 20622 1
* 18674 20623
s 20624
* 18676 20621
= 20625 20626
* 17361 1
s 20628
* 5 20629
+ 20630 1
* 17361 20631
s 20632
* 17361 5
s 20634
* 20635 20629
= 20633 20636
all 20637
spec 520 17073 2617
spec 20638 127 20639
spec 20627 5 20640
refl 20618
law 20642
subst 20619 20618 20614 20641 20643
imp 3971 89
* 18676 20569
= 18702 20646
imp 20647 89
all 20648
imp 20649 89
* 17361 285
s 20651
= 20608 20652
imp 20653 89
all 20654
imp 20655 89
* 20652 5
= 20608 20657
imp 20658 89
all 20659
imp 20660 89
imp 20656 20661
= 18626 17
imp 20663 89
all 20664
imp 20665 89
= 18626 69
imp 20667 89
all 20668
imp 20669 89
imp 20666 20670
all 20671
* 208 621
s 20673
spec 381 20674 2617
spec 20672 18396 20675
spec 20662 20613 20676
= 20583 20652
imp 20678 89
all 20679
imp 20680 89
imp 9874 20681
spec 20682 1 2617
spec 225 1 2617
spec 224 142 20684
spec 246 142 9425
mp 12496 20686 2617
mp 6753 20685 20687
mp 20645 20688 2617
mp 1614 20683 20689
mp 18706 20677 20690
mp 20650 2617 20691
intro 20692
* 17361 127
s 20694
* 20652 20695
= 20583 20696
imp 20697 89
all 20698
imp 20699 89
subst 8093 1 142 2617 8095
* 893 794
s 20702
* 20703 1
= 20704 5
imp 20705 89
all 20706
imp 20707 89
* 20613 18396
= 1 20646
* 18676 1
* 1 18676
= 20711 20712
spec 66 18396 2617
spec 20713 20613 20714
refl 20614
law 20716
subst 20710 20614 20709 20715 20717
* 16326 1
= 20719 20569
imp 20720 89
all 20721
imp 20722 89
= 20704 20695
imp 20724 89
all 20725
imp 20726 89
* 20695 5
= 20704 20728
imp 20729 89
all 20730
imp 20731 89
imp 20727 20732
* 1313 827
s 20734
* 20735 1
= 20736 17
imp 20737 89
all 20738
imp 20739 89
= 20736 69
imp 20741 89
all 20742
imp 20743 89
imp 20740 20744
all 20745
spec 381 16297 2617
spec 20746 20613 20747
spec 20733 18396 20748
* 16297 17
= 20750 20613
spec 20721 17 2617
mp 20751 20752 2617
intro 20753
mp 20723 20749 20754
subst 20708 20709 20614 20718 20755
subst 20700 142 1 20701 20756
mp 20650 2617 20757
intro 20758
mp 20645 20693 20759
intro 20760
dne 20761
subst 20612 20614 20618 20644 20762
intro 20763
gen 20764
mp 20604 20607 20765
intro 20766
mp 20594 2617 20767
intro 20768
gen 20769
mp 20507 2617 20770
intro 20771
dne 20772
mp 20578 2617 20773
intro 20774
gen 20775
mp 20510 20567 20776
intro 20777
dne 20778
mp 20503 2617 20779
intro 20780
gen 20781
mp 20452 20492 20782
intro 20783
dne 20784
intro 20785
intro 20786
gen 20787
mp 20466 20488 20788
mp 20455 20458 20789
intro 20790
intro 20791
gen 20792
gen 20793
mp 552 20448 20794
intro 20795
s 163
* 17 20797
+ 20798 5
* 127 20799
s 20800
= 20801 1
* 17 17
* 5 20803
* 1 20804
+ 1895 6086
+ 20805 20806
+ 51 20807
s 462
* 20809 20797
= 1 20810
= 20810 1
+ 51 6086
+ 51 1895
* 20813 20814
+ 51 1735
+ 51 6060
* 20816 20817
= 20818 1
+ 20805 6086
+ 20814 20820
* 5 19546
+ 20822 1735
+ 20817 20823
= 20824 1
+ 1895 20820
+ 51 20826
+ 6060 20823
+ 51 20828
= 20829 328
+ 20822 1
+ 6060 20831
+ 6060 1
+ 20822 20833
= 20832 20834
+ 1730 8
+ 1730 1
+ 5 20837
= 20836 20838
all 20839
spec 34 1895 2617
spec 20840 20805 20841
spec 20835 6086 20842
refl 20827
law 20844
subst 20830 20826 20807 20843 20845
+ 20817 1
+ 51 20833
= 20847 20848
+ 19107 1
= 20850 20354
all 20851
spec 23 51 2617
spec 20852 1895 20853
spec 20849 20820 20854
subst 20825 20827 20808 20846 20855
* 51 20814
* 6086 20814
+ 20857 20858
* 51 20817
* 1735 20817
+ 20860 20861
= 20862 1
+ 20814 20858
+ 20817 20861
= 20865 20847
= 20861 1
+ 6086 20805
+ 1735 1
+ 1 1735
= 20869 20870
spec 15 6086 2617
spec 20871 20805 20872
* 6086 1895
+ 19840 20874
* 1735 51
* 1735 6060
+ 20876 20877
= 20878 1
+ 6086 20874
+ 1735 20877
= 20881 20869
= 20877 1
* 1 20803
* 5 20884
* 5 19545
* 17 20886
= 20887 1
* 64 20803
spec 6089 20803 6091
* 59 20803
* 69 19545
* 1 19545
= 20892 20893
refl 20891
law 20895
subst 20894 59 64 6099 20896
= 1 20892
spec 84 20803 6109
subst 20898 20891 20885 20899 20896
subst 20888 20891 20889 20897 20900
subst 20888 20889 20805 20890 20901
* 17 1895
* 5 20903
* 127 6060
* 17 20905
= 20906 70
= 20905 1
* 1895 17
spec 9255 17 9256
* 70 17
* 163 127
= 20912 1057
refl 20911
law 20914
subst 20913 70 1895 8888 20915
= 1 20912
spec 6106 17 9267
subst 20917 20911 20903 20918 20915
subst 20908 20911 20909 20916 20919
subst 20908 20909 20884 20910 20920
refl 20904
law 20922
subst 20907 20903 20884 20921 20923
spec 11243 1895 11244
subst 20883 20904 20885 20924 20925
subst 20883 20885 20805 20902 20926
refl 20880
law 20928
subst 20882 20874 20805 20927 20929
+ 1 20877
= 20878 20931
spec 53 6086 2617
refl 20875
law 20934
subst 20932 19840 6086 20933 20935
subst 20879 20880 20868 20930 20936
* 1735 328
+ 20876 9246
= 20938 20939
* 6081 8
+ 9247 9278
= 20941 20942
all 20943
spec 74 6086 2617
spec 20944 51 20945
spec 20940 1895 20946
subst 20867 20875 20868 20937 20947
subst 20867 20868 20820 20873 20948
refl 20864
law 20950
subst 20866 20858 20820 20949 20951
+ 1 20861
= 20862 20953
= 20860 1
* 51 51
* 51 1895
+ 20956 20957
* 51 6060
+ 20956 20959
= 20960 1
+ 51 20957
+ 51 20959
= 20963 328
spec 56 1895 2617
refl 20962
law 20966
subst 20964 20957 1895 20965 20967
+ 1 20959
= 20960 20969
spec 56 51 2617
refl 20958
law 20972
subst 20970 20956 51 20971 20973
subst 20961 20962 20814 20968 20974
* 51 328
+ 20956 55
= 20976 20977
spec 20323 51 20324
spec 20978 1895 20979
subst 20955 20958 20814 20975 20980
refl 20859
law 20982
subst 20954 20857 20814 20981 20983
subst 20863 20864 20821 20952 20984
* 20816 1
+ 55 9246
= 20986 20987
spec 19111 6086 19112
spec 20988 20814 20989
subst 20819 20859 20821 20985 20990
subst 20819 20821 20808 20856 20991
* 20813 511
* 20816 20797
= 20994 20986
= 20797 1
+ 1895 51
+ 1 6060
= 20833 20998
spec 15 1895 2617
spec 20999 51 21000
s 1895
+ 6060 51
= 1 21003
= 21003 1
+ 1895 0
s 21006
+ 6060 0
s 21008
= 21009 208
add0 1895
law 21011
refl 21007
law 21013
subst 21010 21006 1895 21012 21014
addS 1895 0
law 21016
subst 21005 21007 21002 21015 21017
refl 20997
law 21019
subst 21004 20997 21002 21018 21020
= 20797 208
refl 511
law 21023
subst 21022 70 1895 8888 21024
subst 20996 21002 20997 21021 21025
subst 20996 20997 20814 21001 21026
refl 20993
law 21028
subst 20995 511 20814 21027 21029
* 1 20797
= 20810 21031
= 20809 1
+ 6086 51
spec 20871 51 20872
s 6086
+ 1735 51
= 1 21037
= 21037 1
+ 6086 0
s 21040
+ 1735 0
s 21042
= 21043 208
add0 6086
law 21045
refl 21041
law 21047
subst 21044 21040 6086 21046 21048
addS 6086 0
law 21050
subst 21039 21041 21036 21049 21051
refl 21034
law 21053
subst 21038 21034 21036 21052 21054
= 20809 208
refl 516
law 21057
subst 21056 69 6086 8769 21058
subst 21033 21036 21034 21055 21059
subst 21033 21034 20813 21035 21060
refl 517
law 21062
subst 21032 516 20813 21061 21063
subst 20812 20993 20815 21030 21064
subst 20812 20815 20808 20992 21065
subst 20811 517 20808 21066 21063
+ 20807 51
+ 6060 1735
+ 20822 21069
+ 21070 51
= 21071 1
+ 51 20806
+ 20805 21073
+ 20822 328
+ 51 20831
= 21075 21076
* 17 19567
+ 21078 8
+ 21078 1
+ 5 21080
= 21079 21081
all 21082
spec 34 20805 2617
spec 21083 51 21084
spec 21077 20806 21085
+ 20806 51
+ 20805 21087
+ 21069 51
+ 20822 21089
= 21090 20831
= 21089 1
+ 1895 20813
+ 6060 328
= 21094 20848
spec 20840 51 20841
spec 21095 6086 21096
+ 1895 21034
+ 6060 21037
= 21099 20833
refl 21098
law 21101
subst 21100 21034 20813 21035 21102
+ 21069 1
+ 6060 20869
= 21104 21105
+ 1730 5
+ 21107 1
= 21108 20836
all 21109
spec 23 1895 2617
spec 21110 6086 21111
spec 21106 51 21112
subst 21092 21098 21093 21103 21113
subst 21092 21093 21073 21097 21114
refl 21088
law 21116
subst 21091 21087 21073 21115 21117
+ 21070 1
+ 20822 21104
= 21119 21120
+ 21078 5
+ 21122 1
= 21123 21079
all 21124
spec 23 20805 2617
spec 21125 20806 21126
spec 21121 51 21127
subst 21072 21088 21074 21118 21128
subst 21072 21074 20808 21086 21129
s 20807
= 1 21071
+ 20807 0
s 21133
+ 21070 0
s 21135
= 21136 208
add0 20807
law 21138
refl 21134
law 21140
subst 21137 21133 20807 21139 21141
addS 20807 0
law 21143
subst 21072 21134 21131 21142 21144
refl 21068
law 21146
subst 21132 21068 21131 21145 21147
= 20801 208
= 20800 1
* 1 6086
+ 21151 5
+ 1 21152
* 17 21153
+ 6076 17
+ 5 21155
* 127 21156
= 21157 1
* 17 21152
+ 70 21159
* 127 21155
+ 163 21161
= 21162 1
+ 1895 21159
+ 6060 21161
= 21165 20833
= 21161 1
* 17 21151
+ 21168 69
* 127 6076
+ 21170 462
= 21171 1
+ 20805 69
+ 20822 462
= 21174 20831
refl 21173
law 21176
subst 21175 69 6086 8769 21177
+ 1 462
= 21171 21179
= 21170 1
* 17 6086
* 1 21182
* 5 20221
= 21184 59
= 20221 1
* 6086 17
spec 11243 17 11244
* 69 17
= 20227 1057
refl 21189
law 21191
subst 21190 69 6086 8769 21192
= 1 20227
spec 11253 17 11254
subst 21194 21189 21182 21195 21192
subst 21186 21189 21187 21193 21196
subst 21186 21187 20804 21188 21197
refl 21183
law 21199
subst 21185 21182 20804 21198 21200
* 1895 6086
spec 9255 6086 9256
* 70 6086
* 163 1735
= 21205 6079
refl 21204
law 21207
subst 21206 70 1895 8888 21208
= 1 21205
spec 6106 6086 9267
subst 21210 21204 21168 21211 21208
subst 21181 21204 21202 21209 21212
subst 21181 21202 21183 21203 21213
subst 21181 21183 20805 21201 21214
refl 21169
law 21216
subst 21180 21168 20805 21215 21217
subst 21172 21173 20820 21178 21218
+ 6076 1
* 127 21220
+ 21170 370
= 21221 21222
spec 19755 21151 19756
spec 21223 5 21224
subst 21167 21169 20820 21219 21225
refl 21164
law 21227
subst 21166 21159 20820 21226 21228
+ 1 21161
= 21162 21230
refl 21160
law 21232
subst 21231 70 1895 8888 21233
subst 21163 21164 20826 21229 21234
spec 19755 1 19756
spec 18962 21152 21236
subst 21158 21160 20826 21235 21237
subst 21158 20826 20807 20843 21238
= 20800 370
= 20799 1
+ 21152 1
+ 21155 5
= 21243 1
+ 21151 13
+ 6076 8
+ 5 21220
= 21246 21247
* 17 6081
+ 21249 8
+ 21249 1
+ 5 21251
= 21250 21252
all 21253
spec 34 21151 2617
spec 21254 1 21255
spec 21248 5 21256
+ 21151 8
+ 6076 18
= 21259 21220
refl 21258
law 21261
subst 21260 8 13 11957 21262
+ 21155 1
+ 6076 25
= 21264 21265
+ 21249 5
+ 21267 1
= 21268 21250
all 21269
spec 23 21151 2617
spec 21270 5 21271
spec 21266 1 21272
subst 21244 21258 21245 21263 21273
subst 21244 21245 21153 21257 21274
= 20799 13
= 20798 1
* 5 20814
* 17 20817
= 21279 1
+ 5 21151
spec 9945 21151 9946
* 5 1895
+ 18947 21283
* 17 6060
+ 8801 21285
= 21286 1
+ 5 21283
+ 17 21285
= 21289 25
= 21285 1
* 64 17
spec 6089 17 6091
* 59 17
* 69 127
= 21295 1057
refl 21294
law 21297
subst 21296 59 64 6099 21298
= 1 21295
spec 84 17 6109
subst 21300 21294 21283 21301 21298
subst 21291 21294 21292 21299 21302
subst 21291 21292 21151 21293 21303
refl 21288
law 21305
subst 21290 21283 21151 21304 21306
+ 1 21285
= 21286 21308
refl 21284
law 21310
subst 21309 18947 5 13741 21311
subst 21287 21288 21281 21307 21312
spec 18978 1895 18979
subst 21280 21284 21281 21313 21314
subst 21280 21281 21152 21282 21315
= 20798 70
refl 512
law 21318
subst 21317 511 20814 21027 21319
subst 21277 21278 21152 21316 21320
refl 513
law 21322
subst 21276 512 21152 21321 21323
subst 21241 21242 21153 21275 21324
refl 514
law 21326
subst 21240 513 21153 21325 21327
subst 21150 21154 20807 21239 21328
refl 515
law 21330
subst 21149 514 20807 21329 21331
subst 20802 21131 21068 21148 21332
subst 20802 21068 20808 21130 21333
subst 20802 20808 517 21067 21334
gen 21335
gen 21336
gen 21337
mp 521 20796 21338
intro 21339
* 15682 5
* 16297 1
s 21342
= 21341 21343
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
= 58 285
imp 21351 89
all 21352
spec 17070 208 2617
spec 356 1 2617
mp 356 21354 21355
= 128 142
imp 21357 89
all 21358
imp 21359 89
spec 9432 127 9433
+ 208 5
= 21362 17
spec 530 5 2617
+ 6 17
= 21365 1
+ 51 13
+ 183 5
= 1 21368
= 21368 1
+ 13996 5
= 21371 1
+ 51 18
= 21373 328
refl 20354
law 21375
subst 21374 8 13 11957 21376
+ 13996 1
+ 51 25
= 21378 21379
spec 20852 5 20853
spec 21380 1 21381
subst 21372 20354 21367 21377 21382
= 21368 13
= 183 1
spec 9945 51 9946
= 1 14016
= 14016 1
= 14021 208
refl 7993
law 21390
subst 21389 7992 5 11043 21391
addS 5 0
law 21393
subst 21388 7993 6 21392 21394
refl 7987
law 21396
subst 21387 7987 6 21395 21397
subst 21385 7987 19107 21386 21398
refl 7
law 21400
subst 21384 6 19107 21399 21401
subst 21370 20850 21367 21383 21402
subst 21369 7 21367 21403 21401
+ 328 5
spec 20852 1 20853
spec 20851 5 21406
= 21365 42
refl 21362
law 21409
subst 21408 208 328 8013 21410
subst 21366 21405 21367 21407 21411
subst 21366 21367 7 21404 21412
subst 21366 7 17 2617 21413
mp 21363 21364 21414
intro 21415
mp 532 21361 21416
mp 21360 21417 2617
mp 1573 21356 21418
* 17212 5
s 20719
= 21420 21421
imp 21422 89
all 21423
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
* 15682 1
* 15681 15681
* 15681 21430
s 21431
= 21429 21432
imp 21433 89
all 21434
= 328 15681
imp 21436 89
all 21437
imp 21438 89
spec 460 489 2617
= 328 672
imp 21441 89
all 21442
imp 21443 89
imp 361 21444
imp 10280 21445
spec 368 183 2617
spec 21446 285 21447
mp 10276 21448 18511
mp 9511 21449 2617
mp 21439 21440 21450
* 667 794
s 21452
* 21453 5
s 20704
= 21454 21455
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
all 21460
imp 21461 89
* 322 17
* 322 17211
* 21463 21464
+ 21465 5
* 17212 21466
= 21467 21421
imp 21468 89
all 21469
imp 21470 89
* 412 15681
* 10368 21472
+ 21473 1
spec 21460 21474 2617
* 15682 21474
* 16297 21473
s 21477
= 21476 21478
spec 21469 21473 2617
= 21467 1
* 15682 21473
+ 21482 21429
* 17212 21465
+ 21484 21420
= 21485 1
+ 21482 21432
* 17211 17211
* 17211 21488
s 21489
+ 21484 21490
= 21491 1
* 622 21473
s 21493
+ 21482 21494
* 16235 21465
s 21496
+ 21484 21497
= 21498 1
+ 15682 622
* 21500 21473
s 21501
+ 17212 16235
* 21503 21465
s 21504
* 1 21465
s 21506
= 21505 21507
= 1 16326
= 16326 1
+ 412 183
* 21511 621
s 21512
+ 322 412
* 21514 628
s 21515
= 21516 1
+ 15681 622
s 21518
= 1 21503
+ 17212 1
+ 17211 1
s 21522
= 21521 21523
spec 11 15681 2617
spec 21524 622 21525
refl 21500
law 21527
subst 21520 21500 21519 21526 21528
= 21516 208
* 21514 1
+ 675 417
= 21531 21532
+ 667 5
* 21534 1
+ 17797 59
= 21535 21536
all 21537
spec 80 412 2617
spec 21538 183 21539
spec 21533 621 21540
refl 21513
law 21542
subst 21530 21512 21518 21541 21543
subst 21517 21519 21500 21529 21544
s 8427
= 16326 21546
+ 412 17
s 21548
= 1 21514
addS 412 17
law 21551
refl 21511
law 21553
subst 21550 21511 21549 21552 21554
= 667 208
+ 322 127
= 1 21557
refl 21548
law 21559
subst 21558 21548 142 2617 21560
refl 322
law 21562
subst 21556 142 21548 21561 21563
subst 19118 21549 21511 21555 21564
refl 16297
law 21566
subst 21547 322 21511 21565 21567
subst 21510 21513 21500 21545 21568
subst 21509 16297 21500 21569 21567
refl 21502
law 21571
subst 21508 21500 16297 21570 21572
+ 21482 21493
s 21574
+ 21484 21496
s 21576
= 21577 208
= 1 21504
* 21503 1
* 17212 1
* 16235 1
+ 21581 21582
= 21580 21583
+ 21453 5
* 21585 1
* 21453 1
+ 21587 59
= 21586 21588
all 21589
spec 80 15682 2617
spec 21590 622 21591
spec 21584 21473 21592
refl 21501
law 21594
subst 21579 21501 21574 21593 21595
refl 21575
law 21597
subst 21578 21574 21501 21596 21598
addS 21482 21493
law 21600
subst 21499 21575 21502 21599 21601
subst 21499 21502 21478 21573 21602
+ 21484 208
= 21491 21604
= 1 21496
= 21496 1
* 183 10368
* 621 21472
* 21608 21609
* 628 21464
* 1 21611
= 21612 21489
* 412 21463
= 1 21614
= 21614 1
* 412 10353
* 412 17
* 322 21618
= 21619 675
refl 21617
law 21621
subst 21620 10353 621 2617 21622
+ 6076 6060
+ 6086 21624
+ 5 21625
= 1 21619
= 21619 1
+ 5 6086
* 13998 21629
* 14043 19548
= 21631 1
+ 21629 21624
+ 19548 1
+ 17 20869
= 21634 21635
spec 18855 6086 18856
spec 21636 21624 21637
* 51 21629
* 127 21629
+ 21639 21640
* 51 19548
* 142 19548
+ 21642 21643
= 21644 1
+ 21629 21640
+ 19548 21643
= 21647 21634
= 21643 1
+ 6060 6076
+ 1 1730
= 20837 21651
spec 15 6060 2617
spec 21652 6076 21653
* 127 6086
+ 163 21655
* 142 1735
+ 161 21657
= 21658 1
+ 6060 21655
+ 1730 21657
= 21661 20837
= 21657 1
* 5 462
* 17 1605
= 21665 70
refl 21664
law 21667
subst 21666 462 1735 6125 21668
* 6060 17
spec 6163 17 6164
* 163 17
* 161 127
= 21673 1057
refl 21672
law 21675
subst 21674 163 6060 13208 21676
= 1 21673
spec 13214 17 13215
subst 21678 21672 21655 21679 21676
subst 21663 21672 21670 21677 21680
subst 21663 21670 21664 21671 21681
subst 21663 21664 6076 21669 21682
refl 21660
law 21684
subst 21662 21655 6076 21683 21685
+ 1 21657
= 21658 21687
refl 21656
law 21689
subst 21688 163 6060 13208 21690
subst 21659 21660 21650 21686 21691
* 142 25
+ 161 1511
= 21693 21694
* 285 8
+ 1477 1300
= 21696 21697
all 21698
spec 74 127 2617
spec 21699 5 21700
spec 21695 6086 21701
subst 21649 21656 21650 21692 21702
subst 21649 21650 21624 21654 21703
refl 21646
law 21705
subst 21648 21640 21624 21704 21706
+ 1 21643
= 21644 21708
= 21642 1
* 51 6086
+ 251 21711
+ 7961 20298
= 21713 1
+ 5 21711
+ 17 20298
= 21716 25
spec 56 6086 2617
refl 21715
law 21719
subst 21717 21711 6086 21718 21720
+ 1 20298
= 21713 21722
refl 21712
law 21724
subst 21723 251 5 20312 21725
subst 21714 21715 21629 21721 21726
spec 20319 6086 20325
subst 21710 21712 21629 21727 21728
refl 21641
law 21730
subst 21709 21639 21629 21729 21731
subst 21645 21646 21633 21707 21732
spec 20419 21629 20420
subst 21632 21641 21633 21733 21734
subst 21632 21633 21626 21638 21735
* 13998 10353
* 14043 21618
= 21738 20417
= 21618 1
* 13996 5
* 13998 17
= 21742 1
+ 251 69
+ 7961 462
= 21745 1
+ 5 69
+ 17 462
= 21748 25
refl 21747
law 21750
subst 21749 69 6086 8769 21751
= 21745 21179
refl 21744
law 21754
subst 21753 251 5 20312 21755
subst 21746 21747 21629 21752 21756
= 20399 20402
spec 19111 17 19112
spec 21758 5 21759
subst 21743 21744 21629 21757 21760
= 21618 1895
refl 10353
law 21763
subst 21762 183 13996 14033 21764
subst 21740 21741 21629 21761 21765
refl 21737
law 21767
subst 21739 10353 21629 21766 21768
* 1 21618
= 21619 21770
subst 21771 412 13998 19903 21622
subst 21628 21737 21630 21769 21772
subst 21628 21630 21626 21736 21773
subst 21627 21617 21626 21774 21622
+ 5 6060
* 13996 21776
+ 17 1730
* 13998 21778
= 21779 1
+ 6086 6076
+ 21776 21781
+ 1735 21249
+ 21778 21783
= 21784 1
+ 6060 21781
+ 5 21786
+ 1730 21783
+ 17 21788
= 21789 25
= 21788 1
+ 6086 21650
+ 1730 21249
+ 1735 21793
= 21794 20869
refl 21792
law 21796
subst 21795 21650 21624 21654 21797
+ 1730 20869
+ 1735 20837
= 21799 21800
+ 901 8
+ 901 1
+ 5 21803
= 21802 21804
all 21805
spec 34 6060 2617
spec 21806 6086 21807
spec 21801 6076 21808
subst 21791 21792 21625 21798 21809
refl 21787
law 21811
subst 21790 21786 21625 21810 21812
+ 21778 1
+ 17 20837
= 21814 21815
spec 18855 6060 18856
spec 21816 21781 21817
subst 21785 21787 21626 21813 21818
* 51 21776
* 17 21776
+ 21820 21821
* 51 21778
* 127 21778
+ 21823 21824
= 21825 1
+ 21776 21821
+ 21778 21824
= 21828 21814
= 21824 1
+ 69 21285
* 127 1730
+ 462 21832
= 21833 1
+ 6086 21285
+ 1735 21832
= 21836 20869
= 21832 1
* 6086 127
spec 11243 127 11244
* 462 142
= 21841 6122
refl 21295
law 21843
subst 21842 69 6086 8769 21844
= 1 21841
spec 11253 127 11254
subst 21846 21295 21285 21847 21844
subst 21838 21295 21839 21845 21848
subst 21838 21839 6076 21840 21849
refl 21835
law 21851
subst 21837 21285 6076 21850 21852
+ 1 21832
= 21833 21854
refl 21831
law 21856
subst 21855 69 6086 8769 21857
subst 21834 21835 21781 21853 21858
* 127 25
+ 462 370
= 21860 21861
spec 19755 5 19756
spec 21862 6060 21863
subst 21830 21831 21781 21859 21864
refl 21827
law 21866
subst 21829 21821 21781 21865 21867
+ 1 21824
= 21825 21869
= 21823 1
+ 251 20959
* 51 1730
+ 7961 21873
= 21874 1
+ 5 20959
+ 17 21873
= 21877 25
spec 56 6060 2617
refl 21876
law 21880
subst 21878 20959 6060 21879 21881
+ 1 21873
= 21874 21883
refl 21872
law 21885
subst 21884 251 5 20312 21886
subst 21875 21876 21776 21882 21887
spec 20319 6060 20325
subst 21871 21872 21776 21888 21889
refl 21822
law 21891
subst 21870 21820 21776 21890 21892
subst 21826 21827 21782 21868 21893
spec 21758 21776 21759
subst 21780 21822 21782 21894 21895
subst 21780 21782 21626 21819 21896
* 13996 10368
* 13998 21463
= 21899 20399
= 21463 1
* 13998 5
* 14043 17
= 21903 1
+ 251 163
+ 7961 161
= 21906 1
+ 5 163
+ 17 161
= 21909 25
refl 21908
law 21911
subst 21910 163 6060 13208 21912
+ 1 161
= 21906 21914
refl 21905
law 21916
subst 21915 251 5 20312 21917
subst 21907 21908 21776 21913 21918
spec 20419 5 20420
subst 21904 21905 21776 21919 21920
= 21463 1895
refl 10368
law 21923
subst 21922 412 13998 19903 21924
subst 21901 21902 21776 21921 21925
refl 21898
law 21927
subst 21900 10368 21776 21926 21928
* 1 21463
= 21614 21930
refl 21608
law 21932
subst 21931 183 13996 14033 21933
subst 21616 21898 21777 21929 21934
subst 21616 21777 21626 21897 21935
subst 21616 21626 21617 21775 21936
subst 21616 21617 15681 21623 21937
subst 21615 21608 15681 21938 21933
* 17211 1
= 21940 21489
= 1 21611
= 21611 1
* 621 412
* 21944 15681
* 628 322
* 21946 17211
* 1 17211
= 21947 21948
spec 8428 412 8429
refl 21945
law 21951
subst 21949 21944 15681 21950 21952
= 1 21947
* 21946 1
* 628 675
= 21955 21956
spec 8455 412 8456
spec 21957 15681 21958
subst 21954 21945 21609 21959 21952
subst 21943 21945 21430 21953 21960
refl 21609
law 21962
subst 21942 21609 21430 21961 21963
refl 21431
law 21965
subst 21941 21430 21609 21964 21966
subst 21613 15681 21608 21939 21967
* 21463 1
* 16235 21969
* 21614 2167
= 21970 21971
* 16281 59
* 672 2449
= 21973 21974
all 21975
* 14773 59
* 1030 70
= 21977 21978
all 21979
all 21980
spec 468 183 2617
spec 21981 621 21982
spec 21976 10368 21983
spec 21972 21472 21984
subst 21607 21610 21431 21968 21985
refl 21493
law 21987
subst 21606 21493 21431 21986 21988
refl 21487
law 21990
subst 21605 21431 21493 21989 21991
subst 21492 21495 21478 21603 21992
+ 21484 1
= 21485 21994
refl 21483
law 21996
subst 21995 21429 21432 2617 21997
subst 21486 21487 21478 21993 21998
+ 21465 1
* 17212 22000
+ 21484 21581
= 22001 22002
* 21453 8
+ 21454 21587
= 22004 22005
all 22006
spec 74 15682 2617
spec 22007 21473 22008
spec 22003 1 22009
subst 21481 21483 21478 21999 22010
mp 21479 21480 22011
intro 22012
mp 21471 21475 22013
intro 22014
mp 21462 2617 22015
intro 22016
gen 22017
mp 21435 21451 22018
intro 22019
dne 22020
mp 21428 2617 22021
intro 22022
gen 22023
mp 21353 21419 22024
intro 22025
dne 22026
mp 21350 2617 22027
intro 22028
gen 22029
mp 348 2617 22030
intro 22031
dne 22032
intro 22033
intro 22034
intro 22035
intro 22036
gen 22037
gen 22038
gen 22039
gen 22040
mp 510 21340 22041
intro 22042
* 1605 69
= 22044 1
* 127 83
* 127 69
* 142 22047
= 22048 1
* 127 6088
* 161 163
= 1 22051
spec 13214 70 13215
refl 464
law 22054
subst 22052 464 22050 22053 22055
= 22048 1511
= 22047 1
* 17 163
= 1 22059
= 22059 1
= 22059 70
refl 6088
law 22063
subst 22062 70 1895 8888 22064
subst 22061 21283 21151 21304 22065
subst 22060 6088 21151 22066 22064
* 17 64
= 21655 1
= 21664 59
refl 2264
law 22071
subst 22070 69 6086 8769 22072
* 1895 5
spec 9255 5 9256
* 70 5
= 21672 1895
refl 22076
law 22078
subst 22077 70 1895 8888 22079
= 1 21672
spec 6106 5 9267
subst 22081 22076 22068 22082 22079
subst 22069 22076 22074 22080 22083
subst 22069 22074 2264 22075 22084
subst 22069 2264 21151 22073 22085
= 22047 370
refl 83
law 22088
subst 22087 59 64 6099 22089
subst 22058 22068 21151 22086 22090
subst 22058 21151 6088 22067 22091
refl 22046
law 22093
subst 22057 83 6088 22092 22094
subst 22049 22050 464 22056 22095
spec 20235 59 20236
subst 22045 22046 464 22096 22097
gen 22098
gen 22099
gen 22100
gen 22101
mp 469 22043 22102
intro 22103
* 17 20803
s 22105
= 10356 22106
imp 22107 89
all 22108
imp 22109 89
s 59
* 6 22111
= 22112 455
spec 22108 22111 2617
s 64
* 208 22115
* 1 1
* 1 22117
s 22118
= 22116 22119
* 6 5
s 22121
* 15915 22122
= 22123 1
+ 22117 22118
+ 22117 22125
+ 22117 22126
+ 1 22127
+ 1 22128
+ 1 22129
+ 51 22130
+ 51 22131
* 208 208
* 208 22133
s 22134
* 6 6
* 6 22136
s 22137
= 1 22138
= 22138 1
+ 22131 51
+ 453 454
+ 453 22142
+ 453 22143
+ 5 22144
+ 5 22145
+ 5 22146
+ 51 22147
+ 22148 51
= 22149 1
+ 22130 51
+ 51 22151
+ 22147 51
+ 51 22153
= 22154 328
= 22153 1
+ 51 22129
+ 1 22157
spec 20355 22129 20357
+ 22129 51
+ 1 22160
+ 22146 51
+ 5 22162
= 22163 8
= 22162 1
+ 51 22128
+ 1 22166
spec 20355 22128 20357
+ 22128 51
+ 1 22169
+ 22145 51
+ 5 22171
= 22172 8
= 22171 1
+ 51 22127
+ 1 22175
spec 20355 22127 20357
+ 22127 51
+ 1 22178
+ 22144 51
+ 5 22180
= 22181 8
= 22180 1
+ 51 22126
+ 22117 22184
+ 453 328
+ 453 1
+ 51 22187
= 22186 22188
+ 20803 8
+ 20803 1
+ 5 22191
= 22190 22192
all 22193
spec 34 22117 2617
spec 22194 51 22195
spec 22189 22126 22196
+ 22126 51
+ 22117 22198
+ 22143 51
+ 453 22200
= 22201 22187
= 22200 1
+ 51 22125
+ 22117 22204
spec 22189 22125 22196
+ 22125 51
+ 22117 22207
+ 22142 51
+ 453 22209
= 22210 22187
= 22209 1
+ 51 22118
+ 22117 22213
spec 22189 22118 22196
+ 22118 51
+ 22117 22216
+ 454 51
+ 453 22218
= 22219 22187
+ 454 1
+ 1 454
= 22221 22222
spec 15 22118 2617
spec 22223 51 22224
refl 22217
law 22226
subst 22220 22216 22213 22225 22227
+ 22142 1
+ 453 22221
= 22229 22230
+ 20803 5
+ 22232 1
= 22233 22190
all 22234
spec 23 22117 2617
spec 22235 22118 22236
spec 22231 51 22237
subst 22212 22217 22214 22228 22238
subst 22212 22214 22204 22215 22239
refl 22208
law 22241
subst 22211 22207 22204 22240 22242
+ 22143 1
+ 453 22229
= 22244 22245
spec 22235 22125 22236
spec 22246 51 22247
subst 22203 22208 22205 22243 22248
subst 22203 22205 22184 22206 22249
refl 22199
law 22251
subst 22202 22198 22184 22250 22252
+ 22144 1
+ 453 22244
= 22254 22255
spec 22235 22126 22236
spec 22256 51 22257
subst 22183 22199 22185 22253 22258
subst 22183 22185 22175 22197 22259
refl 22179
law 22261
subst 22182 22178 22175 22260 22262
+ 22145 1
+ 5 22254
= 22264 22265
spec 22 22127 18897
spec 22266 51 22267
subst 22174 22179 22176 22263 22268
subst 22174 22176 22166 22177 22269
refl 22170
law 22271
subst 22173 22169 22166 22270 22272
+ 22146 1
+ 5 22264
= 22274 22275
spec 22 22128 18897
spec 22276 51 22277
subst 22165 22170 22167 22273 22278
subst 22165 22167 22157 22168 22279
refl 22161
law 22281
subst 22164 22160 22157 22280 22282
+ 22147 1
+ 5 22274
= 22284 22285
spec 22 22129 18897
spec 22286 51 22287
subst 22156 22161 22158 22283 22288
subst 22156 22158 22131 22159 22289
refl 22152
law 22291
subst 22155 22151 22131 22290 22292
+ 22148 1
+ 51 22284
= 22294 22295
spec 20852 22130 20853
spec 22296 51 22297
subst 22150 22152 22132 22293 22298
s 22131
= 1 22149
+ 22131 0
s 22302
+ 22148 0
s 22304
= 22305 208
add0 22131
law 22307
refl 22303
law 22309
subst 22306 22302 22131 22308 22310
addS 22131 0
law 22312
subst 22150 22303 22300 22311 22313
refl 22141
law 22315
subst 22301 22141 22300 22314 22316
= 22138 208
= 22137 1
+ 1 22117
+ 1 22320
+ 51 22321
* 328 22322
+ 5 453
+ 5 22324
+ 51 22325
* 19107 22326
= 22327 1
+ 1 22126
+ 22322 22329
+ 5 22143
+ 22326 22331
= 22332 1
+ 22321 22329
+ 51 22334
+ 22325 22331
+ 51 22336
= 22337 328
= 22336 1
+ 22320 22329
+ 1 22340
+ 22324 22331
+ 5 22342
= 22343 8
= 22342 1
+ 22117 22329
+ 1 22346
+ 453 22331
+ 5 22348
= 22349 8
+ 453 8
+ 5 22187
= 22351 22352
spec 22194 1 22195
spec 22353 22126 22354
refl 22347
law 22356
subst 22350 22346 22128 22355 22357
+ 22324 1
= 22359 22352
spec 22 22117 18897
spec 22360 22329 22361
subst 22345 22347 22129 22358 22362
refl 22341
law 22364
subst 22344 22340 22129 22363 22365
+ 22325 1
+ 5 22359
= 22367 22368
spec 22 22320 18897
spec 22369 22329 22370
subst 22339 22341 22130 22366 22371
refl 22335
law 22373
subst 22338 22334 22130 22372 22374
+ 22326 1
+ 51 22367
= 22376 22377
spec 20852 22321 20853
spec 22378 22329 22379
subst 22333 22335 22131 22375 22380
* 51 22322
* 1 22322
+ 22382 22383
* 51 22326
* 5 22326
+ 22385 22386
= 22387 1
+ 22322 22383
+ 22326 22386
= 22390 22376
= 22386 1
* 1 22321
+ 52 22393
* 5 22325
+ 18947 22395
= 22396 1
+ 1 22393
+ 5 22395
= 22399 8
= 22395 1
* 1 22320
+ 22117 22402
* 5 22324
+ 453 22404
= 22405 22187
* 5 8
+ 453 59
= 22407 22408
spec 73 1 18999
spec 22409 22117 22410
refl 22403
law 22412
subst 22406 22402 22125 22411 22413
spec 22409 22320 22410
subst 22401 22403 22126 22414 22415
refl 22398
law 22417
subst 22400 22393 22126 22416 22418
+ 1 22395
= 22396 22420
refl 22394
law 22422
subst 22421 52 1 19007 22423
subst 22397 22398 22329 22419 22424
spec 19014 22321 19015
subst 22392 22394 22329 22425 22426
refl 22389
law 22428
subst 22391 22383 22329 22427 22429
+ 1 22386
= 22387 22431
= 22385 1
* 51 22321
+ 20956 22434
* 51 22325
+ 20956 22436
= 22437 1
+ 51 22434
+ 51 22436
= 22440 328
= 22436 1
* 51 22320
+ 55 22443
* 51 22324
+ 251 22445
= 22446 1
+ 1 22443
+ 5 22445
= 22449 8
= 22445 1
* 51 22117
+ 55 22452
* 51 453
+ 251 22454
= 22455 1
+ 1 22452
+ 5 22454
= 22458 8
spec 56 22117 2617
refl 22457
law 22461
subst 22459 22452 22117 22460 22462
+ 1 22454
= 22455 22464
refl 22453
law 22466
subst 22465 55 1 7887 22467
subst 22456 22457 22320 22463 22468
spec 20323 1 20324
spec 20322 22117 22470
subst 22451 22453 22320 22469 22471
refl 22448
law 22473
subst 22450 22443 22320 22472 22474
+ 1 22445
= 22446 22476
refl 22444
law 22478
subst 22477 55 1 7887 22479
subst 22447 22448 22321 22475 22480
spec 20322 22320 22470
subst 22442 22444 22321 22481 22482
refl 22439
law 22484
subst 22441 22434 22321 22483 22485
+ 1 22436
= 22437 22487
refl 22435
law 22489
subst 22488 20956 51 20971 22490
subst 22438 22439 22322 22486 22491
spec 20978 22321 20979
subst 22433 22435 22322 22492 22493
refl 22384
law 22495
subst 22432 22382 22322 22494 22496
subst 22388 22389 22330 22430 22497
spec 19111 1 19112
spec 19110 22322 22499
subst 22328 22384 22330 22498 22500
subst 22328 22330 22131 22381 22501
* 328 22133
* 19107 22136
= 22504 19108
= 22136 1
* 328 328
* 19107 19107
= 22508 1
+ 328 22320
spec 20851 22320 21406
* 1 328
+ 20976 22512
* 51 19107
* 5 19107
+ 22514 22515
= 22516 1
+ 328 22512
+ 19107 22515
= 22519 20850
= 22515 1
+ 52 22117
+ 18947 453
+ 1 453
= 22523 22524
refl 22522
law 22526
subst 22525 52 1 19007 22527
spec 19014 1 19015
subst 22521 22522 22320 22528 22529
refl 22518
law 22531
subst 22520 22512 22320 22530 22532
+ 1 22515
= 22516 22534
= 22514 1
+ 20956 251
= 22537 1
+ 51 55
+ 51 251
= 22540 328
refl 22539
law 22542
subst 22541 55 1 7887 22543
+ 1 251
= 22537 22545
refl 20977
law 22547
subst 22546 20956 51 20971 22548
subst 22538 22539 328 22544 22549
spec 20978 1 20979
subst 22536 20977 328 22550 22551
refl 22513
law 22553
subst 22535 20976 328 22552 22554
subst 22517 22518 22510 22533 22555
spec 19110 328 22499
subst 22509 22513 22510 22556 22557
subst 22509 22510 22322 22511 22558
* 328 208
* 19107 6
= 22561 19108
refl 22560
law 22563
subst 22562 208 328 8013 22564
* 1 6
= 22136 22566
refl 22133
law 22568
subst 22567 208 328 8013 22569
subst 22506 22560 22507 22565 22570
subst 22506 22507 22322 22559 22571
refl 22503
law 22573
subst 22505 22133 22322 22572 22574
* 1 22136
= 22137 22576
refl 22134
law 22578
subst 22577 208 328 8013 22579
subst 22319 22503 22323 22575 22580
subst 22319 22323 22131 22502 22581
refl 22135
law 22583
subst 22318 22134 22131 22582 22584
subst 22140 22300 22141 22317 22585
subst 22140 22141 22132 22299 22586
subst 22139 22135 22132 22587 22584
+ 51 328
+ 51 22320
* 22589 22590
+ 51 19107
+ 51 22324
* 22592 22593
= 22594 1
+ 1 22329
+ 51 22596
+ 22590 22597
+ 5 22331
+ 51 22599
+ 22593 22600
= 22601 1
+ 22320 22597
+ 51 22603
+ 22324 22600
+ 51 22605
= 22606 328
= 22605 1
+ 22117 22597
+ 1 22609
+ 453 22600
+ 5 22611
= 22612 8
= 22611 1
+ 22117 22596
+ 51 22615
+ 453 22599
+ 51 22617
= 22618 328
= 22617 1
spec 22353 22329 22354
subst 22620 22347 22129 22358 22621
refl 22616
law 22623
subst 22619 22615 22129 22622 22624
spec 22189 22596 22196
subst 22614 22616 22157 22625 22626
refl 22610
law 22628
subst 22613 22609 22157 22627 22629
spec 22360 22597 22361
subst 22608 22610 22158 22630 22631
subst 22608 22158 22131 22159 22632
refl 22604
law 22634
subst 22607 22603 22131 22633 22635
+ 22593 1
+ 51 22359
= 22637 22638
spec 20852 22320 20853
spec 22639 22597 22640
subst 22602 22604 22132 22636 22641
* 51 22590
* 328 22590
+ 22643 22644
* 51 22593
* 19107 22593
+ 22646 22647
= 22648 1
+ 22590 22644
+ 22593 22647
= 22651 22637
= 22647 1
+ 1 22125
+ 22590 22654
+ 5 22142
+ 22593 22656
= 22657 1
+ 22320 22654
+ 51 22659
+ 22324 22656
+ 51 22661
= 22662 328
= 22661 1
+ 22117 22654
+ 1 22665
+ 453 22656
+ 5 22667
= 22668 8
spec 22353 22125 22354
refl 22666
law 22671
subst 22669 22665 22329 22670 22672
spec 22360 22654 22361
subst 22664 22666 22596 22673 22674
refl 22660
law 22676
subst 22663 22659 22596 22675 22677
spec 22639 22654 22640
subst 22658 22660 22597 22678 22679
* 1 22590
+ 22643 22681
* 5 22593
+ 22646 22683
= 22684 1
+ 22590 22681
+ 22593 22683
= 22687 22637
= 22683 1
+ 52 22402
+ 18947 22404
= 22691 1
+ 1 22402
+ 5 22404
= 22694 8
refl 22693
law 22696
subst 22695 22402 22125 22411 22697
+ 1 22404
= 22691 22699
refl 22690
law 22701
subst 22700 52 1 19007 22702
subst 22692 22693 22654 22698 22703
spec 19014 22320 19015
subst 22689 22690 22654 22704 22705
refl 22686
law 22707
subst 22688 22681 22654 22706 22708
+ 1 22683
= 22684 22710
= 22646 1
+ 20956 22443
+ 20956 22445
= 22714 1
+ 51 22443
+ 51 22445
= 22717 328
refl 22716
law 22719
subst 22718 22443 22320 22472 22720
= 22714 22476
refl 22713
law 22723
subst 22722 20956 51 20971 22724
subst 22715 22716 22590 22721 22725
spec 20978 22320 20979
subst 22712 22713 22590 22726 22727
refl 22682
law 22729
subst 22711 22643 22590 22728 22730
subst 22685 22686 22655 22709 22731
spec 19110 22590 22499
subst 22653 22682 22655 22732 22733
subst 22653 22655 22597 22680 22734
refl 22650
law 22736
subst 22652 22644 22597 22735 22737
+ 1 22647
= 22648 22739
refl 22645
law 22741
subst 22740 22643 22590 22728 22742
subst 22649 22650 22598 22738 22743
* 22592 1
+ 55 19108
= 22745 22746
spec 19111 328 19112
spec 22747 22590 22748
subst 22595 22645 22598 22744 22749
subst 22595 22598 22132 22642 22750
* 208 1
s 22752
* 22589 22753
* 22592 22122
= 22755 22745
= 22122 1
+ 22320 51
+ 22324 51
= 22759 1
+ 51 22117
+ 1 22761
spec 20355 22117 20357
+ 22117 51
+ 1 22764
+ 453 51
+ 5 22766
= 22767 8
= 22187 22524
spec 15 22117 2617
spec 22769 51 22770
refl 22765
law 22772
subst 22768 22764 22761 22771 22773
spec 22360 51 22361
subst 22760 22765 22762 22774 22775
subst 22760 22762 22590 22763 22776
s 22320
= 1 22759
+ 22320 0
s 22780
+ 22324 0
s 22782
= 22783 208
add0 22320
law 22785
refl 22781
law 22787
subst 22784 22780 22320 22786 22788
addS 22320 0
law 22790
subst 22760 22781 22778 22789 22791
refl 22758
law 22793
subst 22779 22758 22778 22792 22794
= 22122 208
= 22121 1
* 328 1
* 19107 5
= 22799 1
+ 55 22117
+ 251 453
= 22802 22524
refl 22801
law 22804
subst 22803 55 1 7887 22805
spec 19110 1 22499
subst 22800 22801 22320 22806 22807
= 22121 64
refl 22752
law 22810
subst 22809 208 328 8013 22811
subst 22797 22798 22320 22808 22812
refl 22753
law 22814
subst 22796 22752 22320 22813 22815
subst 22757 22778 22758 22795 22816
subst 22757 22758 22590 22777 22817
refl 22754
law 22819
subst 22756 22753 22590 22818 22820
* 1 22122
= 22123 22822
s 208
= 15915 1
+ 328 51
+ 19107 51
= 22827 1
+ 51 7984
+ 51 7987
= 22830 328
refl 22829
law 22832
subst 22831 7984 328 7986 22833
spec 20851 51 21406
subst 22828 22829 22589 22834 22835
s 328
= 1 22827
+ 328 0
s 22839
+ 19107 0
s 22841
= 22842 208
add0 328
law 22844
refl 22840
law 22846
subst 22843 22839 328 22845 22847
addS 328 0
law 22849
subst 22828 22840 22837 22848 22850
refl 22826
law 22852
subst 22838 22826 22837 22851 22853
= 15915 208
refl 22824
law 22856
subst 22855 208 328 8013 22857
subst 22825 22837 22826 22854 22858
subst 22825 22826 22589 22836 22859
* 22824 22753
refl 22861
law 22862
subst 22823 22824 22589 22860 22863
subst 22124 22754 22591 22821 22864
subst 22124 22591 22132 22751 22865
subst 22124 22132 22135 22588 22866
subst 22120 208 5 12469 22867
mp 22113 22114 22868
intro 22869
mp 22110 2617 22870
intro 22871
gen 22872
mp 211 12462 22873
intro 22874
dne 22875
intro 22876
gen 22877
mp 461 22104 22878
intro 22879
spec 213 1 2617
mp 207 22881 10618
intro 22882
gen 22883
mp 452 22880 22884
intro 22885
imp 439 89
all 22887
= 17600 17
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 720 22893
imp 22894 89
imp 22895 89
all 22896
imp 22897 89
* 208 5
spec 429 22899 2617
spec 22898 17 22900
imp 728 89
all 22902
imp 22903 89
spec 22902 1 2617
imp 17607 728
* 490 1
+ 22907 5
= 22908 621
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
imp 15411 22913
imp 22914 89
imp 22915 15420
all 22916
= 432 628
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
imp 275 22922
imp 22923 89
= 628 277
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 275 22929
imp 22930 89
imp 22924 22931
all 22932
all 22933
spec 443 127 2617
spec 22934 17 22935
spec 22917 5 22936
spec 22906 1 22937
mp 439 22938 2617
mp 284 22905 22939
intro 22940
mp 22904 2617 22941
intro 22942
gen 22943
mp 22888 22901 22944
intro 22945
dne 22946
gen 22947
gen 22948
gen 22949
mp 450 22886 22950
intro 22951
mp 438 2617 17746
intro 22953
dne 22954
mp 275 2617 22955
mp 436 2617 2617
intro 22957
intro 22958
mp 438 2617 22959
intro 22960
dne 22961
spec 573 1 2617
= 1 17759
subst 22964 432 142 2617 17767
subst 8473 432 277 17768 22965
mp 278 22963 22966
intro 22967
mp 575 2617 22968
intro 22969
gen 22970
mp 435 22962 22971
intro 22972
dne 22973
mp 281 22956 22974
intro 22975
intro 22976
gen 22977
gen 22978
gen 22979
gen 22980
mp 444 22952 22981
intro 22982
= 418 183
imp 22984 89
all 22985
imp 22986 89
imp 22987 89
imp 416 22988
imp 22989 89
imp 22990 89
all 22991
imp 22992 89
imp 428 22993
all 22994
= 12470 0
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 7722 23000
imp 23001 89
imp 23002 89
all 23003
imp 23004 89
ind 428
+ 58 0
= 23007 0
imp 23008 89
all 23009
imp 23010 89
imp 23011 89
imp 356 23012
imp 23013 89
spec 23003 0 2617
mp 356 2617 21355
* 208 0
+ 23017 0
= 23018 0
spec 23009 0 2617
* 6 0
+ 23021 0
= 23022 1
mul0 208
law 23024
add0 23017
law 23026
subst 23023 23017 0 23025 23027
mp 23019 23020 23028
intro 23029
mp 23011 23016 23030
intro 23031
mp 23014 23015 23032
intro 23033
mp 23005 23006 23034
+ 675 5
= 23036 412
imp 23037 89
all 23038
imp 23039 89
imp 23040 89
imp 9424 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
mp 422 2617 2617
intro 23047
intro 23048
mp 424 2617 23049
intro 23050
dne 23051
+ 17797 5
= 23053 322
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
imp 12496 23058
imp 23059 89
imp 23060 89
all 23061
imp 23062 89
= 6 412
imp 23064 89
= 15625 322
imp 23066 89
all 23067
imp 23068 89
+ 675 183
= 23070 412
imp 23071 89
all 23072
imp 23073 89
imp 23074 89
imp 23069 23075
imp 23076 89
spec 23061 6 2617
imp 21385 89
= 15630 5
imp 23080 89
all 23081
imp 23082 89
imp 23079 23083
imp 7774 23084
spec 225 6 2617
spec 23085 412 23086
mp 16946 23087 2617
mp 23065 23088 2617
mp 23069 2617 23089
+ 417 6
= 23091 183
spec 23072 1 2617
+ 672 183
= 23094 1
s 418
s 17789
= 23097 208
refl 23096
law 23099
subst 23098 418 17 2617 23100
addS 417 5
law 23102
subst 23095 23096 183 23101 23103
mp 23092 23093 23104
intro 23105
mp 23074 23090 23106
intro 23107
mp 23077 23078 23108
intro 23109
mp 23063 2617 23110
intro 23111
+ 675 0
= 23113 412
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 10280 23118
imp 23119 89
spec 23061 0 2617
spec 356 127 2617
mp 10280 2617 23122
* 412 208
+ 23124 0
= 23125 183
spec 23115 208 2617
+ 18211 0
= 23128 1
+ 417 412
= 18056 1
+ 64 1
+ 64 183
= 23132 23133
= 1 322
= 1 183
refl 6
law 23137
subst 23136 6 412 2617 23138
refl 412
law 23140
subst 23135 412 6 23139 23141
+ 58 6
refl 23143
law 23144
subst 23134 6 412 23142 23145
subst 23131 23091 183 23104 23146
mulS 412 1
law 23148
add0 23124
law 23150
subst 23129 23124 23130 23149 23151
subst 23129 23130 183 23147 23152
mp 23126 23127 23153
intro 23154
mp 23117 23123 23155
intro 23156
mp 23120 23121 23157
intro 23158
mp 23063 2617 23159
intro 23160
mp 23065 23112 23161
intro 23162
dne 23163
mp 23063 2617 23164
intro 23165
gen 23166
mp 421 23052 23167
intro 23168
dne 23169
intro 23170
mp 424 2617 17947
intro 23172
dne 23173
mp 416 23171 23174
mp 23046 2617 23175
intro 23176
gen 23177
mp 427 2617 23178
intro 23179
dne 23180
intro 23181
gen 23182
mp 22995 23035 23183
gen 23184
mp 430 22983 23185
intro 23186
= 8 412
imp 23188 89
all 23189
imp 23190 89
imp 23191 397
imp 361 23192
all 23193
imp 23194 401
imp 23195 89
imp 23196 89
imp 361 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 409 23202
all 23203
imp 1363 397
imp 361 23205
all 23206
imp 23207 215
imp 23208 89
imp 23209 89
imp 361 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
ind 409
= 59 183
imp 23217 89
all 23218
imp 23219 89
imp 1363 23220
imp 361 23221
all 23222
imp 117 89
imp 23223 23224
imp 23225 89
imp 23226 89
imp 356 23227
imp 23228 89
spec 23213 208 2617
= 328 0
imp 23231 89
all 23232
imp 23233 89
spec 196 0 2617
spec 10289 1 10290
spec 10288 0 23236
mp 361 23237 2617
mp 1363 23238 2617
mp 23234 23235 23239
intro 23240
dne 23241
intro 23242
intro 23243
gen 23244
mp 23223 2617 23245
mp 117 23246 17582
intro 23247
mp 23226 23016 23248
intro 23249
mp 23229 23230 23250
intro 23251
mp 23215 23216 23252
= 8 322
imp 23254 89
all 23255
imp 23256 89
imp 23257 397
imp 361 23258
all 23259
imp 739 89
imp 23260 23261
imp 23262 89
imp 23263 89
imp 361 23264
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
* 5 183
= 328 23270
imp 23271 89
all 23272
imp 23273 89
* 17 412
= 59 23275
imp 23276 89
all 23277
imp 23278 89
imp 23191 23279
imp 361 23280
all 23281
= 128 23270
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
imp 23282 23287
imp 23288 89
imp 23289 89
imp 23274 23290
imp 23291 89
spec 23267 22566 2617
spec 368 1 2617
spec 367 6 23294
mp 361 23295 2617
spec 356 5 2617
mp 10638 23296 23297
mp 23274 2617 23298
imp 23136 89
spec 8786 183 8788
imp 477 525
imp 361 23302
spec 23303 1 2617
mp 361 23304 2617
spec 246 17 9425
spec 224 183 20684
mp 23191 23307 2617
mp 23300 23308 2617
mp 416 23306 23309
mp 393 23305 23310
mp 397 23301 23311
mp 23279 2617 23312
intro 23313
= 64 23270
spec 23277 5 2617
= 1895 23275
subst 8093 1 183 2617 8095
* 1 412
= 417 23319
spec 66 183 2617
spec 23320 5 23321
subst 23317 183 1 23318 23322
mp 23315 23316 23323
intro 23324
mp 23279 2617 23325
intro 23326
mp 23300 23314 23327
intro 23328
dne 23329
intro 23330
intro 23331
gen 23332
mp 23282 2617 23333
= 8 23270
imp 23335 89
all 23336
imp 23337 89
spec 16744 1 16745
spec 18435 22566 23339
mp 136 23340 2617
spec 388 1 2617
spec 387 6 23342
mp 10638 23343 23297
mp 23338 23341 23344
mp 23286 23334 23345
intro 23346
mp 23289 23299 23347
intro 23348
mp 23292 23293 23349
intro 23350
intro 23351
mp 136 2617 2617
intro 23353
intro 23354
mp 402 2617 23355
intro 23356
dne 23357
mp 136 23352 23358
intro 23359
mp 400 2617 2617
intro 23361
intro 23362
mp 402 2617 23363
intro 23364
dne 23365
mp 400 23360 23366
intro 23367
mp 403 2617 2617
intro 23369
intro 23370
mp 405 2617 23371
intro 23372
dne 23373
mp 403 23368 23374
intro 23375
mp 405 2617 16912
intro 23377
dne 23378
mp 361 23376 23379
intro 23380
mp 406 23381 2617
mp 23269 2617 23382
intro 23383
gen 23384
mp 408 2617 23385
intro 23386
dne 23387
intro 23388
gen 23389
mp 23204 23253 23390
gen 23391
mp 411 23187 23392
intro 23393
+ 8801 1
= 23395 69
imp 23396 89
all 23397
imp 23398 89
= 25 8801
imp 23400 89
all 23401
imp 23402 89
= 128 19743
imp 23404 89
all 23405
imp 23406 89
+ 19743 1
= 23408 5
imp 23409 89
all 23410
imp 23411 89
imp 23412 136
imp 23407 23413
spec 18436 18947 18437
spec 23414 59 23415
= 5 18947
imp 1621 136
spec 125 5 2617
spec 23418 18947 23419
= 1 8801
refl 18947
law 23422
subst 23421 18947 5 13741 23423
mp 23417 23420 23424
mp 23403 23416 23425
= 23408 163
imp 23427 89
all 23428
imp 23429 89
imp 361 23430
imp 9313 23431
= 162 1509
imp 23433 89
all 23434
imp 23435 89
imp 123 23436
imp 18480 23437
all 23438
= 8030 163
imp 23440 89
all 23441
imp 23442 89
imp 123 23443
imp 6777 23444
all 23445
all 23446
spec 172 5 2617
spec 23447 5 23448
spec 23439 51 23449
spec 23432 1 23450
mp 9309 23451 9331
mp 361 23452 2617
mp 23399 23426 23453
intro 23454
gen 23455
gen 23456
mp 389 23394 23457
intro 23458
= 1511 462
imp 23460 89
all 23461
imp 23462 89
* 127 64
= 23464 69
spec 23461 64 2617
* 142 6086
= 23467 1
* 370 5
* 1509 17
= 23470 1895
refl 23469
law 23472
subst 23471 370 17 2617 23473
= 1 23470
spec 6146 5 6152
subst 23475 23469 23464 23476 23473
subst 23468 23469 69 23474 23477
mp 23465 23466 23478
intro 23479
mp 23463 2617 23480
intro 23481
gen 23482
mp 373 2617 23483
intro 23484
dne 23485
intro 23486
gen 23487
gen 23488
gen 23489
mp 382 23459 23490
intro 23491
+ 20956 1
= 23493 69
imp 23494 89
all 23495
imp 23496 89
= 328 20956
imp 23498 89
all 23499
imp 23500 89
= 23493 5
imp 23502 89
all 23503
imp 23504 89
imp 23505 361
imp 23501 23506
spec 10289 20956 10290
spec 23507 59 23508
= 51 20956
= 51 1
imp 23511 361
spec 125 51 2617
spec 23512 20956 23513
= 1 20956
refl 20956
law 23516
subst 23515 20956 51 20971 23517
mp 23510 23514 23518
mp 23501 23509 23519
= 23493 163
imp 23521 89
all 23522
imp 23523 89
imp 361 23524
imp 602 23525
= 18491 1509
imp 23527 89
all 23528
imp 23529 89
imp 123 23530
imp 473 23531
all 23532
spec 18506 5 18507
spec 23533 51 23534
spec 23526 1 23535
mp 332 23536 2617
mp 361 23537 2617
mp 23497 23520 23538
intro 23539
intro 23540
gen 23541
gen 23542
mp 369 23492 23543
intro 23544
gen 10644
mp 357 23545 23546
intro 23547
imp 8093 89
spec 224 5 20684
mp 219 23550 12225
spec 23418 1 23419
subst 8093 1 5 2617 8095
mp 119 23552 23553
mp 123 2617 23554
intro 23555
mp 23549 23551 23556
intro 23557
gen 23558
gen 23559
mp 352 23548 23560
intro 23561
+ 21463 1
= 23563 163
imp 23564 89
all 23565
imp 23566 89
= 334 21463
imp 23568 89
all 23569
imp 23570 89
= 1157 16599
imp 23572 89
all 23573
imp 23574 89
+ 16599 1
= 23576 5
imp 23577 89
all 23578
imp 23579 89
= 1157 5
imp 23581 89
all 23582
imp 23583 89
imp 23580 23584
imp 23575 23585
= 13863 17
imp 23587 89
all 23588
imp 23589 89
= 13863 5
imp 23591 89
all 23592
imp 23593 89
imp 123 23594
imp 23590 23595
all 23596
spec 140 20797 2617
spec 23597 10368 23598
spec 23586 70 23599
+ 161 51
+ 23601 1
= 23602 21463
imp 23603 89
all 23604
imp 23605 89
= 334 23601
imp 23607 89
all 23608
imp 23609 89
+ 1155 51
= 1157 23611
imp 23612 89
all 23613
imp 23614 89
+ 23611 1
= 23616 5
imp 23617 89
all 23618
imp 23619 89
imp 23620 23584
imp 23615 23621
+ 163 51
spec 23597 23623 23598
spec 23622 10368 23624
= 20797 23623
= 333 1
imp 23627 23584
spec 125 20797 2617
spec 23628 23623 23629
= 1 23601
= 23601 1
spec 21652 51 21653
= 23601 7984
refl 23623
law 23635
subst 23634 163 6060 13208 23636
subst 23632 21003 20817 23633 23637
subst 23631 23623 20817 23638 23636
s 6060
+ 1730 51
= 1 23641
= 23641 1
+ 1730 0
s 23644
= 23645 208
add0 6060
law 23647
refl 21009
law 23649
subst 23646 21008 6060 23648 23650
addS 6060 0
law 23652
subst 23643 21009 23640 23651 23653
refl 21003
law 23655
subst 23642 21003 23640 23654 23656
= 333 208
refl 20797
law 23659
subst 23658 163 6060 13208 23660
subst 23627 23640 21003 23657 23661
subst 23627 21003 20817 23633 23662
subst 23627 20817 23623 23639 23663
mp 23626 23630 23664
mp 23610 23625 23665
+ 161 17
+ 23667 1
= 23668 21463
imp 23669 89
all 23670
imp 23671 89
= 23602 23667
imp 23673 89
all 23674
imp 23675 89
+ 1155 127
= 23616 23677
imp 23678 89
all 23679
imp 23680 89
+ 23677 1
= 23682 5
imp 23683 89
all 23684
imp 23685 89
imp 23686 23620
imp 23681 23687
+ 13861 51
+ 23689 1
= 23690 17
imp 23691 89
all 23692
imp 23693 89
= 23690 5
imp 23695 89
all 23696
imp 23697 89
imp 123 23698
imp 23694 23699
all 23700
+ 163 5
spec 140 23623 2617
spec 23701 23702 23703
spec 23688 10368 23704
= 162 161
imp 23706 89
all 23707
imp 23708 89
+ 1155 1
= 23710 1155
imp 23711 89
all 23712
imp 23713 89
+ 1155 5
= 23616 23715
imp 23716 89
all 23717
imp 23718 89
imp 361 23719
imp 23714 23720
+ 13861 1
= 23722 13861
imp 23723 89
all 23724
imp 23725 89
+ 13861 17
+ 23727 1
+ 13861 5
= 23728 23729
imp 23730 89
all 23731
imp 23732 89
imp 123 23733
imp 23726 23734
all 23735
* 628 285
+ 23737 1
= 23738 127
imp 23739 89
all 23740
imp 23741 89
+ 23737 17
+ 23743 1
= 23744 150
imp 23745 89
all 23746
imp 23747 89
imp 123 23748
imp 23742 23749
all 23750
all 23751
spec 159 163 2617
spec 23752 163 23753
spec 23736 51 23754
spec 23721 5 23755
spec 107 163 2617
mp 23709 23756 23757
mp 332 23758 2617
mp 23676 23705 23759
= 23702 10368
= 23667 1
imp 23762 23686
spec 125 23702 2617
spec 23763 10368 23764
= 1 21463
subst 23766 10368 21776 21926 21924
+ 6060 5
spec 21652 5 21653
= 23667 42
refl 23702
law 23771
subst 23770 163 6060 13208 23772
subst 23762 23768 21776 23769 23773
subst 23762 21776 10368 23767 23774
mp 23761 23765 23775
mp 23672 23760 23776
mp 23606 23666 23777
mp 23571 23600 23778
= 10363 142
imp 23780 89
all 23781
imp 23782 89
= 23576 1509
imp 23784 89
all 23785
imp 23786 89
imp 136 23787
imp 23783 23788
= 10416 285
imp 23790 89
all 23791
imp 23792 89
= 18166 1477
imp 23794 89
all 23795
imp 23796 89
imp 123 23797
imp 23793 23798
all 23799
= 18238 163
imp 23801 89
all 23802
imp 23803 89
imp 123 23804
imp 12848 23805
all 23806
all 23807
spec 172 412 2617
spec 23808 17 23809
spec 23800 5 23810
spec 23789 1 23811
mp 327 23812 2617
mp 123 23813 2617
mp 23567 23779 23814
intro 23815
intro 23816
intro 23817
gen 23818
gen 23819
gen 23820
gen 23821
mp 345 23562 23822
intro 23823
= 51 258
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
imp 256 23829
imp 23830 89
= 51 277
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
imp 275 23836
imp 23837 89
s 6130
+ 23839 1
= 23840 291
imp 23841 89
all 23842
imp 23843 89
+ 296 6130
= 51 23845
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
imp 23844 23850
imp 23851 89
imp 23838 23852
imp 269 23853
all 23854
all 23855
imp 23831 89
imp 23856 23857
imp 23858 89
imp 23859 89
imp 23831 23860
imp 23861 89
imp 23862 89
all 23863
imp 23864 89
spec 318 51 2617
s 20956
= 250 23867
imp 23868 89
all 23869
imp 23870 89
* 1 23867
+ 23872 51
= 51 23873
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
imp 23871 23878
imp 23879 89
* 183 51
s 23881
= 7 23882
imp 23883 89
all 23884
imp 23885 89
* 1 23882
+ 23887 5
= 51 23888
imp 23889 89
all 23890
imp 23891 89
imp 23892 89
imp 23886 23893
imp 23894 89
+ 23640 1
* 289 51
s 23897
= 23896 23898
imp 23899 89
all 23900
imp 23901 89
* 1 23898
+ 23903 6060
= 51 23904
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 23902 23909
imp 23910 89
imp 23895 23911
imp 269 23912
all 23913
all 23914
imp 23880 89
imp 23915 23916
imp 23917 89
imp 23918 89
imp 23880 23919
imp 23920 89
spec 23863 51 2617
+ 249 0
= 23923 23867
spec 23869 0 2617
= 23923 1
+ 51 51
= 1 23867
= 23867 1
= 1 23927
= 23927 1
+ 51 0
s 23932
= 23933 208
add0 51
law 23935
refl 23933
law 23937
subst 23934 23932 51 23936 23938
addS 51 0
law 23940
subst 23931 23933 249 23939 23941
refl 23927
law 23943
subst 23930 23927 249 23942 23944
= 23867 208
refl 23867
law 23947
subst 23946 20956 51 20971 23948
subst 23929 249 23927 23945 23949
subst 23928 23867 23927 23950 23948
+ 23927 0
add0 23927
law 23953
= 23923 7990
refl 23923
law 23956
subst 23955 249 23927 23945 23957
subst 23926 23952 23927 23954 23958
subst 23926 23927 23867 23951 23959
mp 23924 23925 23960
intro 23961
mp 23871 2617 23962
* 0 23867
+ 23964 51
= 51 23965
spec 23875 0 2617
= 1 23965
= 23965 1
+ 0 51
spec 3 51 2617
= 23965 7984
= 23964 1
* 0 23927
spec 49 23927 2617
= 23964 48
refl 23964
law 23977
subst 23976 23867 23927 23950 23978
subst 23973 23974 0 23975 23979
refl 23965
law 23981
subst 23972 23964 0 23980 23982
subst 23969 23970 51 23971 23983
subst 23968 23965 51 23984 23982
mp 23966 23967 23985
intro 23986
mp 23877 23963 23987
intro 23988
mp 23880 2617 23989
mp 23915 2617 17002
mp 23880 23991 23989
intro 23992
mp 23918 23990 23993
intro 23994
mp 23921 23922 23995
intro 23996
mp 23865 23866 23997
intro 23998
gen 23999
mp 321 23824 24000
intro 24001
+ 14016 1
= 24003 7987
imp 24004 89
all 24005
imp 24006 89
= 11994 18
imp 24008 89
all 24009
imp 24010 89
imp 24011 1346
all 24012
spec 181 5 2617
spec 24013 1 24014
spec 179 51 24015
= 184 7987
imp 24017 89
all 24018
imp 24019 89
= 24003 183
imp 24021 89
all 24022
imp 24023 89
+ 14018 1
= 24025 412
imp 24026 89
all 24027
imp 24028 89
= 24025 5
imp 24030 89
all 24031
imp 24032 89
imp 7774 24033
imp 24029 24034
+ 14055 1
= 24036 17
imp 24037 89
all 24038
imp 24039 89
= 24036 5
imp 24041 89
all 24042
imp 24043 89
imp 123 24044
imp 24040 24045
all 24046
spec 140 7987 2617
spec 24047 6 24048
spec 24035 7984 24049
= 7987 6
imp 21388 24033
spec 125 7987 2617
spec 24052 6 24053
subst 23136 6 19107 21399 23138
subst 21388 19107 6 24055 21386
mp 24051 24054 24056
mp 24024 24050 24057
= 7 7987
imp 24059 89
all 24060
imp 24061 89
imp 201 7774
imp 10340 24063
spec 14969 208 14970
spec 24064 7984 24065
mp 188 24066 2617
= 208 7984
spec 7979 7984 7980
subst 7988 7984 328 7986 8004
subst 7978 328 7984 24070 8013
mp 24068 24069 24071
mp 24062 24067 24072
mp 24020 24058 24073
mp 24007 24016 24074
intro 24075
gen 24076
gen 24077
mp 248 24002 24078
intro 24079
imp 132 89
= 236 235
= 235 13179
imp 24083 9477
imp 21360 24084
= 13179 236
imp 24086 1620
imp 1346 24087
all 24088
spec 241 5 2617
spec 24089 17 24090
spec 24085 1 24091
imp 23261 477
spec 221 17 2617
spec 24093 5 24094
mp 24081 24095 2617
mp 488 24092 24096
* 127 6
= 1 24098
refl 235
law 24100
subst 24099 235 236 2617 24101
mp 24082 24097 24102
subst 1410 5 17 24103 7116
mp 37 2617 24104
intro 24105
= 13179 235
imp 24107 2855
imp 147 24108
* 142 208
= 24110 236
imp 24111 6598
imp 6995 24112
all 24113
spec 241 17 2617
spec 24114 5 24115
spec 24109 1 24116
mp 132 24117 2617
mp 237 24118 2617
mp 37 2617 24119
intro 24120
mp 24081 24106 24121
intro 24122
dne 24123
intro 24124
gen 24125
gen 24126
gen 24127
mp 245 24080 24128
intro 24129
= 22566 0
= 142 143
= 1 19121
refl 9821
law 24134
subst 24133 9821 127 9823 24135
subst 24132 0 1 8096 24136
subst 4079 128 17 2617 24137
intro 24138
= 23132 0
= 19580 0
imp 24141 206
spec 233 64 2617
spec 24142 1 24143
+ 6086 5
= 24145 1
= 1 23270
mulS 1 5
law 24148
refl 22566
law 24150
subst 24147 22566 23132 24149 24151
subst 24146 22566 0 2617 24152
mp 24140 24144 24153
mp 206 24139 24154
intro 24155
+ 24098 22566
+ 24098 0
= 24157 24158
+ 1 23270
= 24160 7990
= 23270 0
imp 24161 24162
+ 1 23275
= 24164 13
= 23275 5
imp 24165 24166
all 24167
spec 46 22566 2617
spec 24168 0 24169
spec 24163 24098 24170
* 142 183
+ 24172 23270
= 24173 1
* 128 6
* 11860 183
= 24176 1
* 17 6
* 127 183
= 24179 1
+ 24172 0
= 1 24181
add0 24098
law 24183
refl 24158
law 24185
subst 24182 24158 24098 24184 24186
= 1 24172
refl 24098
law 24189
subst 24188 24098 24178 2617 24190
subst 24180 24098 24158 24187 24191
* 1 183
= 24176 24193
refl 24175
law 24195
subst 24194 128 17 2617 24196
subst 24177 24178 24158 24192 24197
+ 6060 127
+ 64 24199
+ 1 24200
= 1 24176
* 3969 19107
+ 5 142
* 24204 13996
= 24205 1
+ 1 64
+ 24207 24199
+ 21629 1
+ 5 19580
= 24209 24210
spec 22 64 18897
spec 24211 24199 24212
* 1 19107
* 127 19107
+ 24214 24215
* 5 13996
* 142 13996
+ 24217 24218
= 24219 1
+ 24207 24215
+ 21629 24218
= 24222 24209
= 24218 1
+ 127 6060
spec 11125 6060 11126
+ 19743 163
+ 8833 161
= 24228 1
+ 127 163
+ 142 161
= 24231 143
refl 24230
law 24233
subst 24232 163 6060 13208 24234
= 24228 21914
spec 53 127 2617
refl 24227
law 24238
subst 24236 19743 127 24237 24239
subst 24229 24230 24225 24235 24240
* 142 328
+ 8833 1511
= 24242 24243
spec 21699 51 21700
spec 24244 5 24245
subst 24224 24227 24225 24241 24246
subst 24224 24225 24199 24226 24247
refl 24221
law 24249
subst 24223 24215 24199 24248 24250
+ 1 24218
= 24219 24252
= 24217 1
+ 52 64
+ 18947 6086
+ 1 6086
= 24256 24257
refl 24255
law 24259
subst 24258 52 1 19007 24260
spec 19014 5 19015
subst 24254 24255 24207 24261 24262
refl 24216
law 24264
subst 24253 24214 24207 24263 24265
subst 24220 24221 24208 24251 24266
* 24204 1
+ 59 1511
= 24268 24269
spec 79 127 19025
spec 24270 19107 24271
subst 24206 24216 24208 24267 24272
subst 24206 24208 24201 24213 24273
* 3969 6
* 24204 183
= 24276 24268
refl 24275
law 24278
subst 24277 6 19107 21399 24279
spec 11125 1 11126
subst 24194 128 3969 24281 24196
subst 24177 24275 24203 24280 24282
subst 24177 24203 24201 24274 24283
subst 24202 24175 24201 24284 24196
+ 24199 24207
+ 1730 142
+ 24287 21629
= 24288 1
+ 64 127
+ 1 24290
+ 6060 24291
+ 6086 142
+ 5 24293
+ 1730 24294
= 24295 1
+ 6060 24290
+ 1 24297
+ 1730 24293
+ 5 24299
= 24300 8
+ 1730 19580
+ 6086 20837
= 24302 24303
spec 21806 64 21807
spec 24304 127 24305
refl 24298
law 24307
subst 24301 24297 24200 24306 24308
spec 21806 1 21807
spec 20839 24290 24310
subst 24296 24298 24201 24309 24311
+ 127 24207
+ 6060 24313
+ 142 21629
+ 1730 24315
= 24316 20837
= 24315 1
+ 127 64
+ 1 24319
+ 142 6086
+ 5 24321
= 24322 8
spec 11125 64 11126
refl 24320
law 24325
subst 24323 24319 24290 24324 24326
spec 14050 64 19354
subst 24318 24320 24291 24327 24328
refl 24314
law 24330
subst 24317 24313 24291 24329 24331
+ 24287 1
+ 1730 143
= 24333 24334
+ 901 5
+ 24336 1
= 24337 21802
all 24338
spec 23 6060 2617
spec 24339 127 24340
spec 24335 24207 24341
subst 24289 24314 24292 24332 24342
subst 24289 24292 24201 24312 24343
+ 24199 22566
+ 24287 23270
= 24346 24333
= 23270 1
= 23270 59
subst 24349 6 19107 21399 24151
subst 24348 24214 24207 24263 24350
refl 24345
law 24352
subst 24347 22566 24207 24351 24353
= 24173 24160
= 24172 1
= 24172 1511
subst 24357 6 19107 21399 24190
subst 24356 24215 24199 24248 24358
refl 24157
law 24360
subst 24355 24098 24199 24359 24361
subst 24174 24345 24286 24354 24362
subst 24174 24286 24201 24344 24363
subst 24174 24201 24175 24285 24364
subst 24174 24175 24158 24198 24365
mp 24159 24171 24366
mp 24131 24156 24367
mp 2855 2617 24368
intro 24369
gen 24370
mp 131 2617 24371
intro 24372
dne 24373
intro 24374
intro 24375
gen 24376
gen 24377
gen 24378
mp 242 24130 24379
intro 24380
+ 5 208
= 24382 0
= 208 0
imp 24383 24384
imp 232 24385
all 24386
= 7990 0
imp 24388 1950
ind 232
mp 24389 24390 7864
= 9 0
nz 8
law 24393
s 18
= 24395 1
+ 17 6
= 1 24397
addS 5 1
law 24399
refl 24382
law 24401
subst 24398 24382 9 24400 24402
subst 24396 24382 0 2617 24403
mp 24392 24394 24404
intro 24405
dne 24406
intro 24407
intro 24408
gen 24409
mp 24387 24391 24410
gen 24411
mp 234 24381 24412
intro 24413
spec 14969 1 14970
spec 7776 5 24415
spec 15902 1 15903
mp 123 24417 2617
mp 202 24418 2617
mp 201 24416 24419
mp 219 24420 2617
mp 16983 16984 24421
intro 24422
dne 24423
intro 24424
intro 24425
gen 24426
gen 24427
mp 230 24414 24428
intro 24429
mp 207 22881 2617
spec 325 1 2617
+ 322 5
= 24433 1
= 1 148
refl 150
law 24436
subst 24435 150 17 2617 24437
subst 1390 17 150 24438 4226
= 24433 143
+ 51 3969
+ 127 208
+ 142 6
= 1 24443
= 24443 1
+ 142 19107
= 24446 1
+ 51 11860
= 24448 328
refl 14046
law 24450
subst 24449 128 3969 24281 24451
+ 142 328
+ 51 143
= 24453 24454
spec 19346 51 19347
spec 24455 1 24456
subst 24447 14046 24441 24452 24457
= 24443 143
refl 24442
law 24460
subst 24459 208 328 8013 24461
subst 24445 14045 24441 24458 24462
subst 24444 24442 24441 24463 24461
+ 13998 1
+ 14043 5
= 24466 1
+ 14043 1
= 24468 24454
spec 20852 127 20853
spec 24469 1 24470
subst 24467 14046 24441 24452 24471
= 24433 13
refl 769
law 24474
subst 24473 412 13998 19903 24475
subst 24434 24465 24441 24472 24476
subst 24434 24441 24442 24464 24477
subst 24440 208 5 12469 24478
subst 24434 150 17 24439 24479
mp 7767 24432 24480
intro 24481
mp 327 2617 24482
intro 24483
gen 24484
mp 211 24431 24485
intro 24486
dne 24487
mp 7770 2617 24488
intro 24489
= 127 128
subst 24491 0 1 8096 13779
subst 4196 25 5 2617 24492
mp 37 2617 24493
intro 24494
dne 24495
mp 7770 2617 24496
intro 24497
mp 207 24490 24498
intro 24499
dne 24500
mp 7770 2617 24501
intro 24502
gen 24503
mp 122 2617 24504
intro 24505
dne 24506
intro 24507
intro 24508
gen 24509
gen 24510
mp 226 24430 24511
intro 24512
imp 201 89
= 8 183
imp 24515 89
all 24516
imp 24517 89
imp 24514 24518
all 24519
imp 221 24520
all 24521
imp 112 89
imp 24523 1363
all 24524
ind 221
mp 112 2617 7782
intro 24527
dne 24528
intro 24529
gen 24530
mp 24525 24526 24531
spec 190 1 2617
spec 189 17 24533
spec 24093 1 2617
imp 739 10312
spec 190 17 2617
spec 24536 1 24537
mp 136 24538 2617
subst 10284 208 5 12469 24539
mp 7770 2617 24540
intro 24541
mp 401 24535 24542
mp 393 24534 24543
subst 23257 208 5 12469 24544
mp 9340 2617 24545
intro 24546
gen 24547
mp 211 24431 24548
intro 24549
dne 24550
mp 24518 2617 24551
intro 24552
spec 112 6 2617
subst 23191 0 1 8096 24554
mp 24518 2617 24555
intro 24556
mp 207 24553 24557
intro 24558
dne 24559
intro 24560
gen 24561
intro 24562
gen 24563
mp 24522 24532 24564
mp 222 24513 24565
intro 24566
imp 24384 89
= 6 208
imp 24569 89
all 24570
imp 24571 89
imp 24568 24572
imp 213 24573
all 24574
= 0 208
imp 24576 89
all 24577
imp 24578 89
imp 1959 24579
ind 213
dne 7282
intro 24582
mp 24580 24581 24583
= 208 208
spec 24570 1 2617
refl 208
law 24587
mp 24585 24586 24588
intro 24589
intro 24590
intro 24591
gen 24592
mp 24575 24584 24593
mp 214 24567 24594
intro 24595
mp 201 24416 2617
spec 125 1 2617
spec 124 5 24598
subst 1410 5 1 2617 7116
mp 8093 24599 24600
mp 219 24597 24601
mp 16983 16984 24602
intro 24603
intro 24604
gen 24605
gen 24606
mp 205 24596 24607
intro 24608
nz 1
law 24610
= 24382 7992
+ 1 6
= 24613 7990
= 6 0
imp 24614 24615
+ 1 183
= 24617 13
= 183 5
imp 24618 24619
all 24620
spec 46 208 2617
spec 24621 0 24622
spec 24616 5 24623
= 24397 1
= 1 13773
refl 7992
law 24627
subst 24626 7992 5 11043 24628
subst 21370 5 7992 24629 2617
+ 17 19107
= 24631 1
+ 17 328
= 24633 21379
spec 19190 51 19191
spec 24634 1 24635
subst 24632 20354 21367 21377 24636
= 24397 25
subst 24638 208 328 8013 24402
subst 24625 20353 21367 24637 24639
subst 24625 21367 7 21404 24640
subst 24625 7 7992 24630 24641
mp 24612 24624 24642
mp 24384 24611 24643
mp 89 2617 24644
intro 24645
gen 24646
mp 194 2617 24647
intro 24648
dne 24649
intro 24650
gen 24651
mp 197 24609 24652
intro 24653
spec 10338 1 2617
+ 412 5
= 24656 208
= 1 150
refl 25
law 24659
subst 24658 25 5 2617 24660
subst 1410 5 25 24661 7116
= 24656 1
+ 51 42
s 25
s 150
= 1 24666
= 24666 1
+ 42 51
+ 11481 51
= 24670 1
+ 1 13996
spec 20355 17 20357
+ 1 14016
+ 5 14018
= 24675 8
refl 24674
law 24677
subst 24676 14016 13996 14017 24678
+ 11481 1
= 24680 19188
spec 22 17 18897
spec 24681 51 24682
subst 24671 24674 24672 24679 24683
subst 24671 24672 24664 24673 24684
s 42
= 1 24670
+ 42 0
s 24688
+ 11481 0
s 24690
= 24691 208
add0 42
law 24693
refl 24689
law 24695
subst 24692 24688 42 24694 24696
addS 42 0
law 24698
subst 24671 24689 24686 24697 24699
refl 24669
law 24701
subst 24687 24669 24686 24700 24702
= 24666 208
refl 24665
law 24705
subst 24704 25 42 11518 24706
subst 24668 24686 24669 24703 24707
subst 24668 24669 24664 24685 24708
subst 24667 24665 24664 24709 24706
+ 13998 5
= 24711 1
+ 51 150
= 24713 328
refl 21379
law 24715
subst 24714 25 42 11518 24716
= 24465 14046
spec 20852 17 20853
spec 24718 1 24719
subst 24712 21379 24664 24717 24720
= 24656 13
refl 184
law 24723
subst 24722 183 13996 14033 24724
subst 24663 21378 24664 24721 24725
subst 24663 24664 24665 24710 24726
subst 24657 25 5 24662 24727
mp 185 24655 24728
intro 24729
mp 10340 2617 24730
intro 24731
gen 24732
mp 122 2617 24733
intro 24734
dne 24735
intro 24736
gen 24737
gen 24738
mp 191 24654 24739
intro 24740
spec 145 1 2617
+ 128 5
= 24743 18
= 11994 128
= 11860 127
imp 24745 24746
= 16451 8
= 16450 5
imp 24748 24749
all 24750
spec 40 128 2617
spec 24751 17 24752
spec 24747 5 24753
+ 11860 17
= 24755 1
+ 1 11481
+ 148 5
= 1 24758
= 24758 1
+ 11779 5
= 24761 1
+ 5 3969
spec 32 127 19206
+ 17 11860
= 24765 25
refl 19188
law 24767
subst 24766 128 3969 24281 24768
+ 11779 1
+ 17 143
= 24770 24771
spec 18855 127 18856
spec 24772 1 24773
subst 24762 19188 24763 24769 24774
subst 24762 24763 24757 24764 24775
= 24758 13
refl 174
law 24778
subst 24777 150 11481 11804 24779
subst 24760 24680 24757 24776 24780
subst 24759 174 24757 24781 24779
+ 3969 5
+ 24204 17
= 24784 1
+ 1 150
+ 5 148
= 24787 8
refl 24786
law 24789
subst 24788 150 11481 11804 24790
+ 24204 1
= 24792 14049
spec 22 127 18897
spec 24793 5 24794
subst 24785 24786 24757 24791 24795
= 24755 42
refl 24743
law 24798
subst 24797 128 3969 24281 24799
subst 24756 24783 24757 24796 24800
subst 24756 24757 174 24782 24801
subst 24756 174 18 2617 24802
mp 24744 24754 24803
mp 129 24742 24804
intro 24805
mp 147 2617 24806
intro 24807
gen 24808
mp 177 2617 24809
intro 24810
dne 24811
intro 24812
gen 24813
gen 24814
gen 24815
mp 182 24741 24816
intro 24817
= 23710 161
imp 24819 89
all 24820
imp 24821 89
= 23722 1155
imp 24823 89
all 24824
imp 24825 89
+ 6060 1511
+ 1155 24827
= 24828 161
spec 24824 24827 2617
+ 1730 64
+ 13861 24831
= 24832 1057
= 1 5220
refl 584
law 24835
subst 24834 584 142 2617 24836
subst 2391 142 584 24837 3967
* 5220 5
+ 1730 24839
+ 13861 24840
* 5220 1
= 24841 24842
= 1 11860
refl 128
law 24845
subst 24844 128 17 2617 24846
subst 1390 17 128 24847 4226
= 24841 1
+ 6060 901
+ 10520 24850
+ 64 24851
* 584 128
* 5220 11860
= 1 24854
= 24854 1
+ 5 285
* 24857 3969
+ 17 621
* 24859 24204
= 24860 1
+ 64 6060
+ 10520 901
+ 24862 24863
+ 6086 1730
+ 936 8963
+ 24865 24866
= 24867 1
+ 6060 24863
+ 64 24869
+ 1730 24866
+ 6086 24871
= 24872 19580
+ 1730 18825
+ 936 20837
= 24874 24875
spec 21806 10520 21807
spec 24876 901 24877
refl 24870
law 24879
subst 24873 24869 24851 24878 24880
+ 24865 1
= 24882 24303
spec 19690 6060 19691
spec 24883 24863 24884
subst 24868 24870 24852 24881 24885
* 5 3969
* 285 3969
+ 24887 24888
* 17 24204
* 621 24204
+ 24890 24891
= 24892 1
+ 24862 24888
+ 24865 24891
= 24895 24882
= 24891 1
+ 1300 1155
+ 8061 13861
= 24899 1
+ 10520 1155
+ 936 13861
= 24902 18825
spec 19415 127 19416
refl 24901
law 24905
subst 24903 1155 901 24904 24906
+ 1 13861
= 24899 24908
refl 24898
law 24910
subst 24909 1300 10520 19417 24911
subst 24900 24901 24863 24907 24912
* 621 8
+ 8061 2031
= 24914 24915
spec 12276 1 12277
spec 24916 127 24917
subst 24897 24898 24863 24913 24918
refl 24894
law 24920
subst 24896 24888 24863 24919 24921
+ 1 24891
= 24892 24923
= 24890 1
+ 59 6060
+ 69 1730
= 24927 21651
refl 24926
law 24929
subst 24928 59 64 6099 24930
spec 18963 1 18964
spec 72 127 24932
subst 24925 24926 24862 24931 24933
refl 24889
law 24935
subst 24924 24887 24862 24934 24936
subst 24893 24894 24864 24922 24937
* 24859 1
+ 70 2031
= 24939 24940
* 150 1
+ 370 59
= 24942 24943
all 24944
spec 80 5 2617
spec 24945 285 24946
spec 24941 3969 24947
subst 24861 24889 24864 24938 24948
subst 24861 24864 24852 24886 24949
* 24857 128
* 24859 11860
= 24952 24939
refl 24951
law 24954
subst 24953 128 3969 24281 24955
* 1 11860
= 24854 24957
spec 11587 5 11588
refl 24853
law 24960
subst 24958 584 24857 24959 24961
subst 24856 24951 24858 24956 24962
subst 24856 24858 24852 24950 24963
subst 24855 24853 24852 24964 24961
+ 10520 6060
+ 64 24966
+ 901 24967
+ 936 1730
+ 6086 24969
+ 8963 24970
= 24971 1
+ 901 24966
+ 64 24973
+ 8963 24969
+ 6086 24975
= 24976 19580
= 24975 1
+ 901 6060
+ 10520 24979
+ 8963 1730
+ 936 24981
= 24982 18825
+ 8963 1
+ 1 8963
= 24984 24985
spec 15 901 2617
spec 24986 6060 24987
refl 24980
law 24989
subst 24983 24979 24850 24988 24990
+ 8963 18825
+ 936 24984
= 24992 24993
+ 9061 8
+ 9061 1
+ 5 24996
= 24995 24997
all 24998
spec 34 901 2617
spec 24999 10520 25000
spec 24994 6060 25001
subst 24978 24980 24851 24991 25002
refl 24974
law 25004
subst 24977 24973 24851 25003 25005
+ 8963 19580
+ 6086 24984
= 25007 25008
spec 24999 64 25000
spec 25009 24966 25010
subst 24972 24974 24852 25006 25011
* 584 1
+ 6060 25013
+ 901 25014
+ 8963 24840
= 25016 24984
= 24840 1
+ 64 10520
+ 6060 25019
+ 6086 936
+ 1730 25021
= 25022 1
+ 6060 10520
+ 64 25024
+ 1730 936
+ 6086 25026
= 25027 19580
spec 21652 10520 21653
refl 25025
law 25030
subst 25028 25024 24966 25029 25031
spec 24304 10520 24305
subst 25023 25025 24967 25032 25033
= 24840 20837
= 24839 1
* 24857 1
* 24859 5
= 25038 1
+ 59 1300
+ 69 8061
= 25041 1
+ 64 1300
+ 6086 8061
= 25044 19580
refl 25043
law 25046
subst 25045 1300 10520 19417 25047
= 25041 12245
refl 25040
law 25050
subst 25049 59 64 6099 25051
subst 25042 25043 25019 25048 25052
spec 24941 1 24947
subst 25039 25040 25019 25053 25054
= 24839 64
refl 25013
law 25057
subst 25056 584 24857 24959 25058
subst 25036 25037 25019 25055 25059
refl 25014
law 25061
subst 25035 25013 25019 25060 25062
subst 25018 25020 24967 25034 25063
refl 25015
law 25065
subst 25017 25014 24967 25064 25066
+ 1 24840
= 24841 25068
+ 1155 25014
refl 25070
law 25071
subst 25069 1155 901 24904 25072
subst 24849 25015 24968 25067 25073
subst 24849 24968 24852 25012 25074
subst 24849 24852 24853 24965 25075
subst 24843 128 17 24848 25076
subst 24833 584 142 24838 25077
mp 24829 24830 25078
intro 25079
mp 24826 2617 25080
intro 25081
gen 25082
mp 131 2617 25083
intro 25084
dne 25085
mp 24822 2617 25086
intro 25087
gen 25088
mp 146 2617 25089
intro 25090
dne 25091
intro 25092
intro 25093
gen 25094
gen 25095
gen 25096
gen 25097
mp 173 24818 25098
intro 25099
+ 13989 1
= 25101 148
imp 25102 89
all 25103
imp 25104 89
+ 1158 1
= 25106 13989
imp 25107 89
all 25108
imp 25109 89
+ 13989 8
= 25111 148
spec 25108 8 2617
+ 1158 18
= 25114 3969
+ 5220 1
= 25114 25116
= 25114 1
+ 5 14040
+ 1 25119
+ 584 128
+ 5220 11860
= 1 25122
= 25122 1
+ 24857 3969
+ 24859 24204
= 25126 1
+ 1 14040
+ 5 25128
spec 32 14040 19206
+ 285 3969
+ 5 25131
+ 621 24204
+ 17 25133
= 25134 25
= 25133 1
+ 1 13989
+ 5 1158
= 25138 8
spec 11587 127 11588
refl 25137
law 25141
subst 25139 13989 14040 25140 25142
+ 628 8
+ 5 2122
= 25144 25145
all 25146
spec 34 285 2617
spec 25147 1 25148
spec 11472 127 25149
subst 25136 25137 25128 25143 25150
refl 25132
law 25152
subst 25135 25131 25128 25151 25153
+ 24859 1
+ 17 1980
= 25155 25156
spec 18855 285 18856
spec 25157 3969 25158
subst 25127 25132 25129 25154 25159
subst 25127 25129 25120 25130 25160
+ 24857 128
+ 24859 11860
= 25163 25155
refl 25162
law 25165
subst 25164 128 3969 24281 25166
+ 1 11860
= 25122 25168
refl 25121
law 25170
subst 25169 584 24857 24959 25171
subst 25124 25162 25125 25167 25172
subst 25124 25125 25120 25161 25173
subst 25123 25121 25120 25174 25171
+ 14040 13
+ 142 621
+ 25177 11931
= 25178 1
+ 1 24857
+ 127 25180
+ 5 24859
+ 142 25182
= 25183 1
+ 127 24857
+ 1 25185
+ 142 24859
+ 5 25187
= 25188 8
+ 142 25
= 25190 24771
spec 19346 5 19347
spec 25191 285 25192
refl 25186
law 25194
subst 25189 25185 25119 25193 25195
spec 14050 24857 19354
subst 25184 25186 25120 25196 25197
+ 285 13
+ 127 25199
+ 621 11931
+ 142 25201
= 25202 143
= 25201 1
+ 1 584
+ 5 5220
= 25206 8
refl 25205
law 25208
subst 25207 584 24857 24959 25209
spec 11472 5 25149
subst 25204 25205 25180 25210 25211
refl 25200
law 25213
subst 25203 25199 25180 25212 25214
+ 25177 1
+ 142 1980
= 25216 25217
= 12005 19343
all 25219
spec 23 127 2617
spec 25220 285 25221
spec 25218 13 25222
subst 25179 25200 25181 25215 25223
subst 25179 25181 25120 25198 25224
+ 14040 8
+ 25177 18
= 25227 25216
refl 25226
law 25229
subst 25228 8 13 11957 25230
+ 1 18
= 25114 25232
refl 25111
law 25234
subst 25233 13989 14040 25140 25235
subst 25118 25226 25176 25231 25236
subst 25118 25176 25120 25225 25237
subst 25118 25120 25121 25175 25238
subst 25117 128 17 24848 25239
subst 25115 584 142 24838 25240
mp 25112 25113 25241
intro 25242
mp 25110 2617 25243
intro 25244
gen 25245
mp 131 2617 25246
intro 25247
dne 25248
mp 25105 2617 25249
intro 25250
gen 25251
mp 146 2617 25252
intro 25253
dne 25254
intro 25255
intro 25256
gen 25257
gen 25258
gen 25259
gen 25260
mp 160 25100 25261
intro 25262
= 14048 17
spec 6775 8 2617
+ 285 18
= 25266 1
= 25266 13
= 1 16450
subst 25269 11860 127 2617 16568
subst 3971 127 11860 25270 4125
+ 1 24204
+ 16450 5
= 1 25273
= 25273 1
+ 16748 5
= 25276 1
+ 5 10451
spec 32 142 19206
+ 17 584
= 25280 25
spec 11230 1 11231
refl 14049
law 25283
subst 25281 143 10451 25282 25284
+ 16748 1
+ 17 1861
= 25286 25287
spec 18855 142 18856
spec 25288 1 25289
subst 25277 14049 25278 25285 25290
subst 25277 25278 25272 25279 25291
= 25273 13
spec 11230 5 11231
refl 11994
law 25295
subst 25293 11860 24204 25294 25296
subst 25275 24792 25272 25292 25297
subst 25274 11994 25272 25298 25296
+ 142 13
+ 285 11931
= 25301 1
+ 5 16450
= 25303 8
refl 25168
law 25305
subst 25304 11860 24204 25294 25306
spec 11473 1 11474
spec 19345 5 25308
subst 25302 25168 25272 25307 25309
= 25266 1861
refl 14048
law 25312
subst 25311 8 13 11957 25313
subst 25267 25300 25272 25310 25314
subst 25267 25272 11994 25299 25315
subst 25268 11860 127 25271 25316
subst 25267 128 17 24848 25317
mp 25264 25265 25318
intro 25319
mp 6777 2617 25320
intro 25321
gen 25322
mp 131 2617 25323
intro 25324
dne 25325
mp 1346 2617 25326
intro 25327
gen 25328
mp 131 2617 25329
intro 25330
dne 25331
intro 25332
intro 25333
gen 25334
gen 25335
gen 25336
mp 141 25263 25337
intro 25338
= 7992 1
spec 121 0 2617
= 13773 1
subst 25342 5 1 2617 11043
mp 25340 25341 25343
intro 25344
intro 25345
gen 25346
gen 25347
mp 126 25339 25348
intro 25349
= 7984 208
spec 115 51 2617
= 1 6
subst 25353 208 328 8013 24588
subst 7989 328 208 25354 7986
mp 25351 25352 25355
intro 25356
gen 25357
mp 118 25350 25358
intro 25359
spec 110 1 2617
mp 3 25361 10021
intro 25362
gen 25363
mp 113 25360 25364
intro 25365
= 7990 1
spec 105 0 2617
mp 25367 25368 7996
intro 25369
gen 25370
mp 108 25366 25371
intro 25372
* 1 0
= 25374 0
spec 100 0 2617
mul0 1
law 25377
mp 25375 25376 25378
intro 25379
gen 25380
mp 103 25373 25381
intro 25382
spec 95 1 2617
mp 56 25384 7887
intro 25385
gen 25386
mp 98 25383 25387
intro 25388
spec 90 51 2617
mp 53 25390 19007
intro 25391
gen 25392
mp 93 25389 25393
intro 25394
* 69 208
* 17 236
= 25396 25397
imp 84 25398
all 25399
* 59 0
* 5 25374
= 25401 25402
ind 84
* 69 0
= 25405 1
= 9810 70
= 1 10601
refl 25374
law 25409
subst 25408 25374 0 25378 25410
refl 10601
law 25412
subst 25407 0 25374 25411 25413
= 1 9810
mul0 5
law 25416
subst 25415 10601 0 25417 25413
subst 3934 10601 25402 25414 25418
mul0 59
law 25420
subst 25406 0 25402 25419 25421
mp 25403 25404 25422
* 462 6
= 25424 1
+ 82 69
* 462 5
+ 25427 462
= 25428 1
+ 83 69
+ 22047 462
= 25431 1
+ 59 5
* 17 25433
+ 69 17
* 127 25435
= 25436 370
= 1 24178
mulS 5 1
law 25439
refl 236
law 25441
subst 25438 236 25433 25440 25442
refl 25434
law 25444
subst 25437 25433 236 25443 25445
= 1 25436
* 127 1376
+ 22047 370
= 25448 25449
spec 19755 59 19756
spec 25450 5 25451
subst 25447 25434 25430 25452 25445
subst 25432 25434 25397 25446 25453
= 25428 21179
refl 25426
law 25456
subst 25455 82 83 2617 25457
subst 25429 25430 25397 25454 25458
mulS 69 1
law 25460
subst 25425 25426 25397 25459 25461
intro 25462
gen 25463
mp 25400 25423 25464
gen 25465
gen 25466
mp 87 25395 25467
intro 25468
* 2221 5
= 25470 1
* 1 18
* 5 2221
= 25473 1
+ 1895 64
+ 6060 6086
= 25476 1
+ 70 64
+ 163 6086
= 25479 9770
spec 66 1 2617
spec 65 5 25481
refl 25478
law 25483
subst 25480 64 59 25482 25484
= 25476 24257
spec 65 17 25481
refl 25475
law 25488
subst 25486 1895 70 25487 25489
subst 25477 25478 77 25485 25490
* 5 128
+ 6060 59
= 25492 25493
spec 73 17 18999
spec 25494 5 25495
subst 25474 25475 77 25491 25496
* 2221 1
* 1 2221
= 25498 25499
spec 66 18 2617
spec 25500 1 25501
subst 25471 25472 77 25497 25502
gen 25503
gen 25504
gen 25505
mp 81 25469 25506
intro 25507
* 17 24382
+ 69 235
= 25509 25510
imp 72 25511
all 25512
* 5 7990
+ 59 10601
= 25514 25515
ind 72
* 17 7992
= 25518 1
= 69 1
+ 59 0
+ 69 0
= 25522 1376
refl 25521
law 25524
subst 25523 0 10601 25418 25525
= 1 25522
add0 59
law 25528
subst 25527 25521 59 25529 25525
subst 25520 25521 25515 25526 25530
= 25518 70
refl 25514
law 25533
subst 25532 7990 1 7996 25534
subst 25519 59 25515 25531 25535
mp 25516 25517 25536
* 127 24397
= 25538 1
* 17 9
* 127 24395
= 25541 1
+ 68 17
* 127 18
+ 25544 127
= 25545 1
+ 71 17
+ 462 163
+ 25548 127
= 25549 1
+ 70 17
+ 69 25551
+ 163 127
+ 462 25553
= 25554 1574
mulS 17 1
law 25556
subst 24099 235 25551 25557 24101
refl 25552
law 25559
subst 25555 25551 235 25558 25560
+ 25548 1
+ 462 9770
= 25562 25563
+ 10074 1
+ 1605 8
= 25565 25566
all 25567
spec 23 69 2617
spec 25568 70 25569
spec 25564 17 25570
subst 25550 25552 25510 25561 25571
= 25545 3969
refl 25543
law 25574
subst 25573 68 71 2617 25575
subst 25546 25547 25510 25572 25576
mulS 17 8
law 25578
subst 25542 25543 25510 25577 25579
= 25538 370
refl 25509
law 25582
subst 25581 24382 9 24400 25583
subst 25539 25540 25510 25580 25584
intro 25585
gen 25586
mp 25513 25537 25587
gen 25588
gen 25589
mp 75 25508 25590
intro 25591
= 236 22899
imp 65 25593
all 25594
= 25374 48
ind 65
= 10601 1
= 1 10024
spec 49 1 2617
refl 48
law 25601
subst 25599 48 0 25600 25602
subst 25598 0 48 25603 25378
mp 25596 25597 25604
= 24178 1
= 25435 1
+ 64 5
* 6 17
= 1 25609
spec 62 1 2617
spec 61 5 25611
refl 22899
law 25613
subst 25610 22899 25608 25612 25614
= 25435 42
refl 25433
law 25617
subst 25616 59 64 2617 25618
subst 25607 25608 22899 25615 25619
subst 25606 25433 22899 25620 25440
intro 25621
gen 25622
mp 25595 25605 25623
gen 25624
mp 67 25592 25625
intro 25626
* 6 208
+ 236 208
= 25628 25629
imp 61 25630
all 25631
+ 25374 0
= 23017 25633
ind 61
= 23021 1
+ 10601 0
= 1 25637
add0 25374
law 25639
refl 25633
law 25641
subst 25638 25633 25374 25640 25642
subst 3934 25374 25633 25643 25411
subst 25636 0 25633 25644 23025
mp 25634 25635 25645
* 183 6
= 25647 1
+ 10353 183
= 25649 1
+ 60 6
+ 69 5
+ 25652 183
= 25653 1
+ 60 5
s 25655
+ 25652 17
s 25657
= 25658 1
+ 25433 1
s 25660
+ 25435 5
s 25662
= 25663 1
+ 25433 208
+ 25435 6
= 25666 24613
refl 25665
law 25668
subst 25667 25433 236 25443 25669
= 1 25666
addS 25433 1
law 25672
subst 25671 25665 25661 25673 25669
subst 25664 25665 25629 25670 25674
= 25658 208
+ 25652 1
+ 1376 5
= 25677 25678
+ 554 1
+ 1574 5
= 25680 25681
all 25682
spec 29 59 2617
spec 25683 1 25684
spec 25679 5 25685
refl 25656
law 25687
subst 25676 25655 25660 25686 25688
subst 25659 25661 25629 25675 25689
addS 60 5
law 25691
subst 25654 25656 25629 25690 25692
= 25649 24617
subst 25694 58 60 2617 23145
subst 25650 25651 25629 25693 25695
mulS 6 1
law 25697
subst 25648 23143 25629 25696 25698
intro 25699
gen 25700
mp 25632 25646 25701
gen 25702
mp 63 25627 25703
intro 25704
* 51 208
= 25706 208
imp 56 25707
all 25708
* 51 0
= 25710 0
ind 56
mul0 51
law 25713
mp 25711 25712 25714
* 51 6
= 25716 1
+ 55 51
+ 251 51
= 25719 1
+ 55 0
s 25721
+ 251 0
s 25723
= 25724 1
subst 8006 55 1 2617 8008
= 25724 208
add0 55
law 25728
refl 25722
law 25730
subst 25727 25721 55 25729 25731
subst 25725 7974 208 25726 25732
addS 55 0
law 25734
subst 25720 25722 208 25733 25735
mulS 51 1
law 25737
subst 25717 25718 208 25736 25738
intro 25739
gen 25740
mp 25709 25715 25741
mp 57 25705 25742
intro 25743
= 18947 1
+ 25374 1
+ 10601 5
= 25747 1
= 25747 13
refl 25746
law 25750
subst 25749 25374 0 25378 25751
subst 25748 2 1 10021 25752
mulS 1 0
law 25754
subst 25745 25746 1 25753 25755
gen 25756
mp 54 25744 25757
intro 25758
* 0 208
= 25760 0
imp 49 25761
all 25762
* 0 0
= 25764 0
ind 49
mul0 0
law 25767
mp 25765 25766 25768
* 0 6
= 25770 1
+ 48 0
+ 10024 0
= 25773 1
add0 48
law 25775
subst 25774 48 0 2617 25776
mulS 0 1
law 25778
subst 25771 25772 0 25777 25779
intro 25780
gen 25781
mp 25763 25769 25782
mp 50 25759 25783
intro 25784
= 128 25
imp 25786 2855
= 143 8
imp 25788 6598
all 25789
spec 40 17 2617
spec 25790 5 25791
spec 25787 1 25792
= 150 1
= 11481 1
spec 14 5 7985
subst 25795 13 8 25796 2617
subst 25794 42 8 25797 11518
mp 36 25793 25798
intro 25799
gen 25800
gen 25801
gen 25802
mp 47 25785 25803
intro 25804
+ 17 208
= 25806 24382
imp 25807 37
imp 38 25808
all 25809
= 7992 7990
imp 25811 119
ind 38
subst 25342 7990 1 7996 2617
subst 1621 7992 1 25814 24629
intro 25815
mp 25812 25813 25816
= 24665 9
inj 25 8
law 25819
+ 127 6
= 25821 1
subst 25822 24382 9 24400 2617
= 1 25821
addS 17 1
law 25825
refl 25806
law 25827
subst 25824 25806 24665 25826 25828
subst 24668 25806 9 25823 25829
mp 25818 25820 25830
mp 36 2617 25831
intro 25832
intro 25833
gen 25834
mp 25810 25817 25835
gen 25836
gen 25837
mp 41 25805 25838
intro 25839
+ 127 18
= 25841 1
+ 2221 5
= 25843 1
+ 11931 1
+ 12054 1
= 25846 19607
spec 18855 17 18856
spec 25847 1 25848
= 25843 13
spec 11516 5 11517
refl 19
law 25852
subst 25850 18 11931 25851 25853
subst 25844 25845 31 25849 25854
= 1 25843
+ 2221 1
= 25857 19606
spec 14068 5 14069
spec 25858 1 25859
subst 25856 19 20 25860 25853
subst 25842 19 31 25855 25861
gen 25862
gen 25863
gen 25864
mp 35 25840 25865
intro 25866
+ 17 13
+ 150 17
= 1 25869
spec 14068 1 14069
spec 18854 5 25871
refl 26
law 25873
subst 25870 26 25868 25872 25874
= 25841 128
refl 20
law 25877
subst 25876 8 13 11957 25878
subst 25842 25868 26 25875 25879
subst 25844 20 26 25880 25860
gen 25881
gen 25882
gen 25883
mp 30 25867 25884
intro 25885
+ 18 208
+ 17 24382
= 25887 25888
imp 21 25889
all 25890
+ 8 0
+ 5 7990
= 25892 25893
ind 21
+ 18 0
= 25896 1
= 18 25
= 1 7992
refl 7990
law 25900
subst 25899 7990 1 7996 25901
subst 25898 1 7990 25902 4229
add0 8
law 25904
subst 25897 8 25893 25903 25905
mp 25894 25895 25906
+ 2221 6
= 25908 1
s 19
s 25843
= 25911 1
s 20
s 25841
= 25914 1
+ 17 9
+ 127 24395
= 25917 128
refl 25916
law 25919
subst 25918 9 24382 24403 25920
= 1 25917
addS 17 8
law 25923
subst 25922 25916 25913 25924 25920
subst 25915 25916 25888 25921 25925
= 25911 208
refl 25910
law 25928
subst 25927 19 20 2617 25929
subst 25912 25913 25888 25926 25930
addS 18 1
law 25932
subst 25909 25910 25888 25931 25933
intro 25934
gen 25935
mp 25891 25907 25936
gen 25937
gen 25938
mp 24 25886 25939
intro 25940
= 24382 21362
imp 14 25942
all 25943
= 7990 2
ind 14
= 1 11995
refl 2
law 25948
subst 25947 2 1 10021 25949
subst 25340 1 2 25950 7996
mp 25945 25946 25951
s 13
= 1 21365
spec 11 1 2617
spec 10 5 25955
subst 25954 21362 25953 25956 21410
= 24395 208
refl 9
law 25959
subst 25958 8 13 2617 25960
subst 24396 25953 21362 25957 25961
subst 24625 9 21362 25962 24400
intro 25963
gen 25964
mp 25944 25952 25965
gen 25966
mp 16 25941 25967
intro 25968
+ 6 208
s 24382
= 25970 25971
imp 10 25972
all 25973
+ 208 0
= 25975 7991
ind 10
+ 6 0
= 25978 1
subst 24569 1 7990 25902 24588
add0 208
law 25981
subst 25979 208 7991 25980 25982
mp 25976 25977 25983
+ 183 6
= 25985 1
s 7
s 21368
= 25988 1
s 9
s 24395
= 25991 208
refl 25990
law 25993
subst 25992 9 24382 24403 25994
= 25988 208
refl 25987
law 25997
subst 25996 7 9 2617 25998
subst 25989 25990 25971 25995 25999
addS 6 1
law 26001
subst 25986 25987 25971 26000 26002
intro 26003
gen 26004
mp 25974 25984 26005
gen 26006
mp 12 25969 26007
intro 26008
+ 0 208
= 26010 208
imp 3 26011
all 26012
+ 0 0
= 26014 0
ind 3
add0 0
law 26017
mp 26015 26016 26018
+ 0 6
= 26020 1
s 2
s 11995
= 26023 208
refl 26022
law 26025
subst 26024 2 1 2617 26026
addS 0 1
law 26028
subst 26021 26022 208 26027 26029
intro 26030
gen 26031
mp 26013 26019 26032
mp 4 26009 26033"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n3 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n3) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = n6))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n4 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n4) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = n6))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((n1 * n2) = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n1 * n2)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((((n1 * n2) = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n3 * n4) = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n3 * n4)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((((n3 * n4) = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = n6))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n3 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n3))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n3 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n5 = n6))))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n4 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n4))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n4 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n5 = n6))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ ((((n1 * n2) = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n1 * n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((((n1 * n2) = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n3 * n4) = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n3 * n4)))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((((n3 * n4) = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n5 = n6))))))))))))))))) :=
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
