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
z
s 82
s 83
+ 84 2
= 85 6
imp 86 10
all 87
imp 88 10
* 6 2
= 90 14
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 6
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
imp 103 89
all 104
= 85 0
imp 106 10
all 107
imp 108 10
= 90 4
imp 110 10
all 111
imp 112 10
= 2 0
imp 96 114
imp 113 115
all 116
imp 117 10
imp 109 118
imp 119 10
* 83 6
s 121
= 85 122
imp 123 10
all 124
imp 125 10
* 2 122
+ 127 83
= 14 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
= 25 33
imp 136 10
all 137
imp 138 10
* 6 40
s 140
+ 141 2
s 24
* 143 0
s 144
= 142 145
imp 146 10
all 147
imp 148 10
* 2 145
+ 150 140
= 4 151
imp 152 10
all 153
imp 154 10
imp 155 10
imp 149 156
imp 157 10
imp 64 158
imp 139 159
all 160
all 161
v n5
s 163
* 164 6
s 165
= 3 166
imp 167 10
all 168
imp 169 10
* 2 166
+ 171 0
= 14 172
imp 173 10
all 174
imp 175 10
imp 176 10
imp 170 177
imp 178 10
imp 179 10
imp 162 180
imp 181 10
imp 182 10
imp 135 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 188 10
all 189
imp 190 10
* 14 2
= 192 6
imp 193 10
all 194
imp 195 10
imp 191 196
all 197
+ 6 2
= 199 0
imp 200 10
all 201
imp 202 10
v n9
* 6 204
s 205
+ 206 2
= 207 145
imp 208 10
all 209
imp 210 10
+ 150 205
= 4 212
imp 213 10
all 214
imp 215 10
imp 216 10
imp 211 217
imp 218 10
imp 64 219
imp 30 220
all 221
all 222
imp 23 10
imp 223 224
imp 225 10
imp 226 10
imp 135 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 232 10
all 233
imp 234 10
= 14 2
imp 235 236
all 237
imp 238 10
imp 203 239
imp 240 10
imp 241 10
all 242
imp 243 10
imp 198 244
imp 244 198
imp 246 10
imp 245 247
imp 248 10
imp 120 249
all 250
all 251
all 252
+ 83 2
= 254 163
imp 255 10
all 256
imp 257 10
+ 4 2
= 259 0
imp 260 10
all 261
imp 262 10
= 25 40
imp 264 10
all 265
imp 266 10
imp 267 220
all 268
all 269
+ 5 2
s 26
* 272 6
s 273
= 271 274
imp 275 10
all 276
imp 277 10
* 2 274
+ 279 4
= 14 280
imp 281 10
all 282
imp 283 10
imp 284 10
imp 278 285
imp 286 10
imp 287 10
imp 270 288
imp 289 10
imp 290 10
imp 135 291
imp 292 10
imp 293 10
all 294
imp 295 10
imp 296 10
all 297
imp 298 10
imp 139 220
all 300
all 301
imp 302 180
imp 303 10
imp 304 10
imp 135 305
imp 306 10
imp 307 10
all 308
imp 309 10
imp 310 10
all 311
imp 312 10
+ 14 2
= 314 6
imp 315 10
all 316
imp 317 10
imp 313 318
imp 299 319
imp 263 320
imp 258 321
all 322
all 323
all 324
all 325
all 326
= 85 163
imp 328 10
all 329
imp 330 10
= 271 0
imp 332 10
all 333
imp 334 10
= 25 6
imp 336 10
all 337
imp 338 10
imp 313 339
imp 299 340
imp 335 341
imp 331 342
all 343
all 344
all 345
all 346
all 347
= 254 6
imp 349 10
all 350
imp 351 10
* 6 33
s 353
+ 354 2
= 355 145
imp 356 10
all 357
imp 358 10
+ 150 353
= 4 360
imp 361 10
all 362
imp 363 10
imp 364 10
imp 359 365
imp 366 10
imp 64 367
imp 30 368
all 369
all 370
imp 371 224
imp 372 10
imp 373 10
imp 135 374
imp 375 10
imp 376 10
all 377
imp 378 10
imp 379 10
all 380
imp 381 10
imp 382 352
all 383
all 384
imp 352 385
all 386
imp 387 10
imp 348 388
imp 389 10
imp 390 10
imp 327 391
imp 392 10
imp 393 10
imp 253 394
imp 395 10
imp 396 10
imp 105 397
imp 398 10
imp 399 10
imp 81 400
imp 401 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
s 51
+ 747 1
= 748 5
imp 749 89
all 750
imp 751 89
= 1 51
imp 753 89
= 1 5
imp 754 755
imp 298 756
all 757
imp 758 89
imp 752 759
imp 760 89
imp 761 752
all 762
* 51 5
s 764
= 748 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 51
= 17 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
= 184 0
imp 779 89
all 780
imp 781 89
* 5 394
s 783
+ 784 1
s 183
* 786 127
s 787
= 785 788
imp 789 89
all 790
imp 791 89
* 1 788
+ 793 783
= 142 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 792 799
imp 800 89
imp 355 801
imp 782 802
all 803
all 804
imp 778 89
imp 805 806
imp 807 89
imp 808 89
imp 778 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
all 817
* 183 720
s 819
= 7 820
imp 821 89
all 822
imp 823 89
v n9
* 1 820
+ 826 5
= 825 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 824 832
imp 833 89
imp 834 558
imp 541 835
all 836
all 837
= 184 127
imp 839 89
all 840
imp 841 89
= 394 673
imp 843 89
all 844
imp 845 89
imp 846 89
imp 671 847
imp 848 89
imp 849 558
imp 842 850
imp 838 851
all 852
all 853
all 854
all 855
all 856
all 857
all 858
* 5 549
s 860
+ 861 1
= 862 788
imp 863 89
all 864
imp 865 89
+ 793 860
= 142 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 866 872
imp 873 89
imp 355 874
imp 713 875
all 876
all 877
imp 709 89
imp 878 879
imp 880 89
imp 881 89
imp 778 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
s 542
= 184 891
imp 892 89
all 893
imp 894 89
imp 895 875
all 896
all 897
* 127 394
s 899
+ 900 1
s 591
* 902 5
s 903
= 901 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 899
= 17 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
imp 917 89
imp 898 918
imp 919 89
imp 920 89
imp 778 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 890 929
all 930
all 931
all 932
imp 890 89
all 934
imp 935 89
all 936
all 937
= 70 5
imp 939 89
all 940
imp 941 89
imp 207 123
imp 942 943
all 944
all 945
= 48 5
imp 947 89
all 948
imp 949 89
imp 950 206
all 951
imp 298 119
imp 942 953
all 954
all 955
= 59 51
imp 957 89
all 958
imp 959 89
imp 960 753
all 961
* 5 542
s 963
+ 964 1
= 965 788
imp 966 89
all 967
imp 968 89
+ 793 963
= 142 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 969 975
imp 976 89
imp 355 977
imp 782 978
all 979
all 980
= 695 765
imp 982 89
all 983
imp 984 89
+ 770 127
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 993 89
imp 981 994
imp 995 89
imp 996 89
imp 778 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 753
all 1006
all 1007
imp 761 89
imp 755 89
imp 1010 89
imp 754 1011
imp 1012 89
imp 1013 89
imp 298 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1009 1019
imp 752 1020
all 1021
= 5 0
imp 1023 89
imp 207 1024
imp 942 1025
all 1026
all 1027
imp 409 89
imp 752 1029
imp 1030 89
imp 1031 89
imp 298 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1009 1037
imp 752 1038
all 1039
= 268 5
imp 1041 89
all 1042
imp 1043 89
imp 942 1044
imp 272 1045
all 1046
all 1047
all 1048
* 0 0
+ 1050 1
= 1051 0
imp 1052 89
all 1053
imp 1054 89
* 51 51
= 246 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 201 89
imp 1064 219
all 1065
all 1066
s 369
+ 1068 1
* 6 6
= 1069 1070
imp 1071 89
all 1072
imp 1073 89
all 1074
+ 369 1
= 1076 369
imp 1077 89
all 1078
imp 1079 89
imp 1074 89
imp 1080 1081
imp 1082 89
all 1083
= 1076 17
imp 1085 89
all 1086
imp 1087 89
= 184 1070
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1088 1093
imp 1094 89
= 1076 313
imp 1096 89
all 1097
imp 1098 89
s 313
+ 1100 1
= 1101 1070
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1095 1111
all 1112
all 1113
imp 1095 89
all 1115
imp 1116 89
all 1117
= 5 51
imp 1119 89
imp 202 1009
imp 1120 1121
imp 942 1122
all 1123
all 1124
= 748 17
imp 1126 89
all 1127
imp 1128 89
imp 201 1009
imp 1129 1130
imp 942 1131
all 1132
all 1133
= 592 127
imp 1135 89
all 1136
imp 1137 89
s 161
+ 1139 1
= 1140 163
imp 1141 89
all 1142
imp 1143 89
imp 123 1144
imp 255 1145
imp 1138 1146
all 1147
all 1148
all 1149
all 1150
= 7 369
imp 1152 89
all 1153
imp 1154 89
imp 752 1155
all 1156
imp 1095 409
imp 1129 1158
all 1159
all 1160
all 1158
imp 752 1162
all 1163
* 17 17
+ 1165 1
= 1166 127
imp 1167 89
all 1168
imp 1169 89
= 1076 127
imp 1171 89
all 1172
imp 1173 89
= 695 1070
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1174 1179
imp 1180 89
imp 1181 123
imp 1170 1182
all 1183
all 1184
all 1185
all 1182
imp 298 89
imp 1187 1188
imp 752 1189
all 1190
imp 1191 89
imp 752 1192
imp 1193 89
imp 761 1194
imp 1194 761
imp 1196 89
imp 1195 1197
imp 1198 89
all 1199
imp 446 89
imp 219 1201
imp 752 1202
all 1203
= 1 17
imp 754 1205
imp 446 1206
all 1207
imp 1208 89
imp 1129 1209
imp 1210 89
imp 1204 1211
imp 1092 1212
imp 1129 1213
all 1214
all 1215
= 748 747
imp 1217 89
all 1218
imp 1219 89
= 59 747
imp 1221 89
all 1222
imp 1223 89
= 1 747
imp 754 1225
imp 1224 1226
all 1227
imp 1228 89
imp 1220 1229
imp 1230 89
imp 761 1188
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 754 1236
all 1237
imp 942 119
imp 119 942
imp 1240 89
imp 1239 1241
imp 1242 89
imp 761 1243
imp 1211 1244
all 1245
all 1246
= 695 904
imp 1248 89
all 1249
imp 1250 89
+ 909 127
= 17 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 1259 89
imp 898 1260
imp 1261 89
imp 1262 89
imp 778 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
= 184 549
imp 1272 89
all 1273
imp 1274 89
* 5 720
s 1276
+ 1277 1
= 1278 788
imp 1279 89
all 1280
imp 1281 89
+ 793 1276
= 142 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 355 1290
imp 1275 1291
all 1292
all 1293
* 593 5
s 1295
= 695 1296
imp 1297 89
all 1298
imp 1299 89
* 1 1296
+ 1301 127
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1300 1307
imp 1308 89
imp 1309 89
imp 1294 1310
imp 1311 89
imp 1312 89
imp 778 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
* 1 127
= 5 1322
imp 1323 89
imp 1321 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1271 1329
all 1330
all 1331
all 1332
imp 231 89
all 1334
imp 1335 89
imp 1336 206
all 1337
imp 298 298
imp 102 1339
all 1340
imp 1341 89
imp 92 1342
imp 1343 89
imp 1344 89
imp 102 1345
imp 1346 89
all 1347
+ 69 1
= 1349 127
imp 1350 89
imp 453 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 259 1359
all 1360
all 1361
= 17 0
= 1 127
imp 1363 1364
+ 268 5
= 1366 142
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 453 1371
imp 1372 89
imp 523 1373
imp 1374 89
imp 1365 1375
imp 1376 89
imp 1353 1377
all 1378
all 1379
all 1380
all 1381
imp 1023 1205
+ 70 5
= 1384 127
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 409 1389
imp 1390 89
imp 255 1391
imp 1392 89
imp 1383 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
all 1398
all 1399
imp 446 298
imp 527 1401
all 1402
imp 1403 89
imp 298 1404
imp 1405 89
imp 1406 89
imp 446 1407
imp 1408 89
imp 527 298
imp 446 1410
all 1411
imp 1412 89
imp 446 1413
imp 1414 89
imp 1415 89
imp 298 1416
imp 1417 89
imp 1409 1418
all 1419
all 1420
all 1421
= 268 18
imp 1423 89
all 1424
imp 1425 89
imp 1426 1044
imp 272 1427
all 1428
all 1429
all 1430
imp 1426 272
imp 1044 1432
all 1433
all 1434
all 1435
+ 17 163
+ 0 268
= 1437 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 942
all 1446
all 1447
* 394 5
+ 142 1449
* 394 1
+ 127 1451
= 1450 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
+ 127 1449
+ 17 1451
= 1460 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 1450 1461
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1468 1475
imp 1459 1476
all 1477
all 1478
all 1479
all 1480
* 142 5
+ 127 1482
* 142 1
+ 17 1484
= 1483 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
+ 17 1482
+ 127 1484
= 1493 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1492 1501
all 1502
all 1503
all 1504
= 1484 127
imp 1506 89
all 1507
imp 1508 89
imp 1492 1468
imp 1509 1510
all 1511
all 1512
all 1513
all 1514
imp 942 1445
all 1516
all 1517
imp 398 298
imp 527 1519
all 1520
imp 1521 89
imp 527 1522
imp 1523 89
imp 1524 89
imp 446 1525
imp 1526 89
imp 446 1519
all 1528
imp 1529 89
imp 527 1530
imp 1531 89
imp 1532 89
imp 298 1533
imp 1534 89
imp 1527 1535
imp 1459 1536
all 1537
all 1538
all 1539
all 1540
imp 1363 1023
= 7 142
imp 1543 89
all 1544
imp 1545 89
+ 378 1
= 1547 142
imp 1548 89
imp 1546 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 523 1554
imp 1555 89
imp 1542 1556
imp 1557 89
imp 1353 1558
all 1559
all 1560
all 1561
all 1562
imp 1023 206
imp 255 1356
imp 1565 89
imp 1564 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
all 1571
all 1572
= 695 394
imp 1574 89
all 1575
imp 1576 89
* 142 127
+ 1578 17
= 1579 394
imp 1580 89
imp 1577 1581
imp 1582 89
= 7 394
imp 1584 89
all 1585
imp 1586 89
+ 1482 1
= 1588 394
imp 1589 89
imp 1587 1590
imp 1591 89
= 127 5
= 17 1
imp 1594 89
imp 1593 1595
imp 1596 89
imp 1592 1597
imp 1583 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
imp 1377 1353
imp 1558 1606
imp 523 1607
all 1608
all 1609
all 1610
all 1611
imp 1377 1350
imp 1558 1613
all 1614
all 1615
all 1616
all 1617
+ 142 268
= 1437 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1395 1626
all 1627
all 1628
all 1629
= 127 0
= 5 17
imp 1631 1632
= 184 142
imp 1634 89
all 1635
imp 1636 89
+ 1484 17
= 1638 127
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 389 1645
imp 1646 89
imp 1633 1647
imp 1648 89
imp 398 1410
all 1650
imp 1651 89
imp 446 1652
imp 1653 89
imp 1654 89
imp 527 1655
imp 1656 89
imp 1535 1657
imp 1649 1658
all 1659
all 1660
all 1661
all 1662
imp 1409 89
all 1664
imp 1665 89
imp 405 1666
all 1667
all 1668
all 1669
all 1666
all 1671
* 378 1
= 1673 163
imp 1674 89
all 1675
imp 1676 89
imp 942 1677
all 1678
all 1679
all 1680
imp 1363 89
imp 1677 942
imp 1682 1683
all 1684
all 1685
all 1686
= 268 394
imp 1688 89
all 1689
imp 1690 89
= 268 142
imp 1692 89
all 1693
imp 1694 89
= 59 542
imp 1696 89
all 1697
imp 1698 89
imp 398 527
imp 1699 1700
all 1701
imp 1702 89
imp 1695 1703
imp 1704 89
imp 1705 89
imp 1691 1706
imp 1707 89
* 17 394
= 59 1709
imp 1710 89
all 1711
imp 1712 89
* 17 142
= 59 1714
imp 1715 89
all 1716
imp 1717 89
* 17 127
= 59 1719
imp 1720 89
all 1721
imp 1722 89
imp 1718 1723
imp 1713 1724
imp 1708 1725
all 1726
all 1727
all 1728
all 1729
all 1730
all 1240
all 1732
imp 298 753
imp 446 1734
all 1735
= 55 17
imp 1737 89
all 1738
imp 1739 89
imp 298 960
imp 446 1741
all 1742
imp 1743 89
imp 97 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1736 1749
all 1750
all 1751
imp 446 753
imp 298 1753
all 1754
= 59 378
imp 1756 89
all 1757
imp 1758 89
imp 1759 446
imp 446 1759
imp 1761 89
imp 1760 1762
imp 1763 89
imp 1755 1764
all 1765
all 1766
all 1767
imp 527 753
imp 298 1769
all 1770
imp 1759 298
imp 298 1759
imp 1773 89
imp 1772 1774
imp 1775 89
imp 1771 1776
all 1777
all 1778
all 1779
= 748 127
imp 1781 89
all 1782
imp 1783 89
imp 754 1364
imp 527 1785
all 1786
imp 1787 89
imp 1784 1788
imp 1789 89
imp 272 89
imp 1791 1044
imp 276 1792
imp 1792 276
imp 1794 89
imp 1793 1795
imp 1796 89
imp 1790 1797
all 1798
all 1799
all 1800
imp 713 1291
all 1802
all 1803
imp 1804 879
imp 1805 89
imp 1806 89
imp 778 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1044 1695
imp 1815 1816
all 1817
all 1818
imp 761 1819
all 1820
all 1821
= 1484 5
imp 1823 89
all 1824
imp 1825 89
imp 1826 1509
imp 890 1827
all 1828
all 1829
imp 1211 1830
all 1831
all 1832
= 592 1296
imp 1834 89
all 1835
imp 1836 89
+ 1301 142
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 1294 1846
imp 1847 89
imp 1848 89
imp 778 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1321 119
imp 1857 1858
all 1859
all 1860
all 1861
all 1862
s 549
= 184 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 1291
all 1869
all 1870
s 593
* 1872 5
s 1873
= 695 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 127
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
imp 1887 89
imp 1871 1888
imp 1889 89
imp 1890 89
imp 778 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
* 5 127
= 1 1900
imp 1899 1901
imp 1857 1902
all 1903
all 1904
all 1905
all 1906
v n10
* 5 1908
s 1909
+ 1910 1
= 1911 788
imp 1912 89
all 1913
imp 1914 89
+ 793 1909
= 142 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1915 1921
imp 1922 89
imp 355 1923
imp 713 1924
all 1925
all 1926
imp 1927 879
imp 1928 89
imp 1929 89
imp 778 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 127 1
imp 1938 1939
all 1940
imp 1941 89
imp 393 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 942 1947
imp 1321 1948
all 1949
all 1950
all 1951
imp 761 1952
all 1953
* 5 825
s 1955
+ 1956 1
= 1957 788
imp 1958 89
all 1959
imp 1960 89
+ 793 1955
= 142 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
imp 355 1969
imp 713 1970
all 1971
all 1972
imp 1973 879
imp 1974 89
imp 1975 89
imp 778 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
+ 720 542
= 184 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 1970
all 1990
all 1991
* 394 127
s 1993
+ 1994 1
+ 542 142
s 1996
* 1997 5
s 1998
= 1995 1999
imp 2000 89
all 2001
imp 2002 89
* 1 1999
+ 2004 1993
= 17 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
imp 2012 89
imp 1992 2013
imp 2014 89
imp 2015 89
imp 778 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1984 2024
all 2025
all 2026
imp 890 2027
all 2028
all 2029
all 2030
= 184 720
imp 2032 89
all 2033
imp 2034 89
imp 2035 1970
all 2036
all 2037
* 891 5
s 2039
= 592 2040
imp 2041 89
all 2042
imp 2043 89
* 1 2040
+ 2045 142
= 17 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2044 2051
imp 2052 89
imp 2053 89
imp 2038 2054
imp 2055 89
imp 2056 89
imp 778 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 1275 1970
all 2066
all 2067
imp 2068 1310
imp 2069 89
imp 2070 89
imp 778 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 942
imp 2065 2080
imp 147 2081
all 2082
all 2083
all 2084
all 2085
all 2086
imp 1321 942
all 2088
imp 1984 1594
all 2090
imp 2091 89
imp 294 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2089 2097
imp 2097 2089
imp 2099 89
imp 2098 2100
imp 2101 89
imp 1790 2102
all 2103
all 2104
all 2105
imp 890 259
all 2107
all 2108
imp 259 2109
all 2110
= 246 394
imp 2112 89
all 2113
imp 2114 89
imp 2079 123
imp 2065 2116
imp 147 2117
imp 2115 2118
all 2119
all 2120
all 2121
all 2122
all 2123
= 748 394
imp 2125 89
all 2126
imp 2127 89
imp 2079 201
imp 2065 2129
imp 1138 2130
imp 2128 2131
all 2132
all 2133
all 2134
all 2135
all 2136
imp 2111 89
imp 2137 2138
imp 2139 89
imp 2140 89
imp 2124 2141
imp 2142 89
imp 2143 89
imp 2106 2144
imp 2145 89
imp 2146 89
imp 763 2147
imp 2148 89
hyp
mp 746 2150 2150
mp 763 2150 2150
mp 2106 2150 2150
mp 2124 2150 2150
mp 2137 2150 2150
mp 2111 2155 2150
intro 2156
mp 2140 2154 2157
intro 2158
mp 2143 2153 2159
intro 2160
mp 2146 2152 2161
intro 2162
mp 2149 2151 2163
intro 2164
intro 2165
+ 1709 1
= 2167 5
imp 2168 89
all 2169
imp 2170 89
= 184 1709
imp 2172 89
all 2173
imp 2174 89
* 127 542
= 695 2176
imp 2177 89
all 2178
imp 2179 89
+ 2176 1
= 2181 5
imp 2182 89
all 2183
imp 2184 89
= 695 5
imp 2186 89
all 2187
imp 2188 89
imp 2185 2189
imp 2180 2190
= 592 17
imp 2192 89
all 2193
imp 2194 89
= 592 5
imp 2196 89
all 2197
imp 2198 89
imp 123 2199
imp 2195 2200
all 2201
* 5 142
spec 140 6 2150
spec 2202 2203 2204
spec 2191 1 2205
* 51 17
s 2207
+ 2208 1
= 2209 1709
imp 2210 89
all 2211
imp 2212 89
= 184 2208
imp 2214 89
all 2215
imp 2216 89
* 51 127
s 2218
= 695 2219
imp 2220 89
all 2221
imp 2222 89
+ 2219 1
= 2224 5
imp 2225 89
all 2226
imp 2227 89
imp 2228 2189
imp 2223 2229
spec 2202 765 2204
spec 2230 2203 2231
= 6 765
= 183 1
imp 2234 2189
spec 125 6 2150
spec 2235 765 2236
+ 51 5
= 1 2208
= 2208 1
+ 5 51
= 25 42
spec 15 5 2150
spec 2242 51 2243
+ 17 51
= 1 2245
= 2245 1
+ 5 0
s 2248
+ 17 0
s 2250
= 2251 208
add0 5
law 2253
refl 2249
law 2255
subst 2252 2248 5 2254 2256
addS 5 0
law 2258
subst 2247 2249 6 2257 2259
refl 2241
law 2261
subst 2246 2241 6 2260 2262
= 2208 208
spec 56 5 2150
refl 765
law 2266
subst 2264 764 5 2265 2267
subst 2240 6 2241 2263 2268
subst 2240 2241 2238 2244 2269
subst 2239 765 2238 2270 2267
subst 2234 2241 2238 2244 2263
subst 2234 2238 765 2271 2272
mp 2233 2237 2273
mp 2217 2232 2274
* 394 17
+ 2276 1
= 2277 1709
imp 2278 89
all 2279
imp 2280 89
= 2209 2276
imp 2282 89
all 2283
imp 2284 89
* 542 127
= 2224 2286
imp 2287 89
all 2288
imp 2289 89
+ 2286 1
= 2291 5
imp 2292 89
all 2293
imp 2294 89
imp 2295 2228
imp 2290 2296
* 51 142
s 2298
+ 2299 1
= 2300 17
imp 2301 89
all 2302
imp 2303 89
= 2300 5
imp 2305 89
all 2306
imp 2307 89
imp 123 2308
imp 2304 2309
all 2310
spec 140 765 2150
spec 2311 1482 2312
spec 2297 2203 2313
= 25 17
imp 2315 89
all 2316
imp 2317 89
= 748 542
imp 2319 89
all 2320
imp 2321 89
* 542 5
= 2224 2323
imp 2324 89
all 2325
imp 2326 89
imp 136 2327
imp 523 2328
imp 2322 2329
= 748 549
imp 2331 89
all 2332
imp 2333 89
* 549 5
= 2209 2335
imp 2336 89
all 2337
imp 2338 89
imp 123 2339
imp 255 2340
imp 2334 2341
all 2342
= 2209 163
imp 2344 89
all 2345
imp 2346 89
imp 123 2347
imp 255 2348
imp 1784 2349
all 2350
all 2351
spec 1150 51 2150
spec 2352 142 2353
spec 2343 5 2354
spec 2330 5 2355
mp 2128 2356 2150
= 184 825
imp 2358 89
all 2359
imp 2360 89
imp 2361 1924
all 2362
all 2363
* 1864 5
s 2365
= 695 2366
imp 2367 89
all 2368
imp 2369 89
* 1 2366
+ 2371 127
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2370 2377
imp 2378 89
imp 2379 89
imp 2364 2380
imp 2381 89
imp 2382 89
imp 778 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 259
v n11
* 5 2393
s 2394
+ 2395 1
= 2396 788
imp 2397 89
all 2398
imp 2399 89
+ 793 2394
= 142 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2400 2406
imp 2407 89
imp 355 2408
imp 713 2409
all 2410
all 2411
imp 2412 879
imp 2413 89
imp 2414 89
imp 778 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 259
all 2424
spec 2110 142 2150
= 246 747
imp 2427 89
all 2428
imp 2429 89
imp 752 259
imp 2430 2431
imp 123 259
imp 255 2433
all 2434
spec 140 51 2150
spec 2435 747 2436
spec 2432 142 2437
spec 117 51 2150
mp 2430 2438 2439
mp 2128 2440 2150
mp 2115 2426 2441
spec 2425 127 2442
spec 2392 5 2443
mp 2065 2444 2150
mp 255 2357 2445
spec 107 5 2150
mp 2318 2446 2447
mp 2285 2314 2448
= 1482 2203
= 2276 1
imp 2451 2295
spec 125 1482 2150
spec 2452 2203 2453
* 1 394
= 1451 2455
spec 66 142 2150
spec 2456 5 2457
mp 2450 2454 2458
mp 2281 2449 2459
mp 2213 2275 2460
mp 2175 2206 2461
s 720
= 184 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 1970
all 2468
all 2469
* 142 549
s 2471
+ 2472 1
s 891
* 2474 5
s 2475
= 2473 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 2471
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
imp 2489 89
imp 2470 2490
imp 2491 89
imp 2492 89
imp 778 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
= 246 542
imp 2502 89
all 2503
imp 2504 89
+ 593 1
= 2506 142
imp 2507 89
all 2508
imp 2509 89
s 825
= 184 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 1924
all 2516
all 2517
* 394 720
s 2519
+ 2520 1
s 1864
* 2522 5
s 2523
= 2521 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 2519
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
imp 2537 89
imp 2518 2538
imp 2539 89
imp 2540 89
imp 778 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2035 1924
all 2550
all 2551
= 695 2040
imp 2553 89
all 2554
imp 2555 89
+ 2045 127
= 17 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2556 2562
imp 2563 89
imp 2564 89
imp 2552 2565
imp 2566 89
imp 2567 89
imp 778 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 2185
imp 2549 2577
imp 2510 2578
imp 2505 2579
= 246 549
imp 2581 89
all 2582
imp 2583 89
+ 891 1
= 2585 394
imp 2586 89
all 2587
imp 2588 89
s 1908
= 184 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 2409
all 2595
all 2596
s 2463
* 2598 5
s 2599
= 592 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 142
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
imp 2613 89
imp 2597 2614
imp 2615 89
imp 2616 89
imp 778 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2361 2409
all 2626
all 2627
imp 2628 2380
imp 2629 89
imp 2630 89
imp 778 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 123
imp 2625 2640
imp 2589 2641
imp 2584 2642
all 2643
= 246 720
imp 2645 89
all 2646
imp 2647 89
+ 1864 1
= 2649 127
imp 2650 89
all 2651
imp 2652 89
s 2393
= 184 2654
imp 2655 89
all 2656
imp 2657 89
v n12
* 5 2659
s 2660
+ 2661 1
= 2662 788
imp 2663 89
all 2664
imp 2665 89
+ 793 2660
= 142 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2666 2672
imp 2673 89
imp 355 2674
imp 2658 2675
all 2676
all 2677
s 2511
* 2679 5
s 2680
= 592 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 142
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 89
imp 2678 2695
imp 2696 89
imp 2697 89
imp 778 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 1275 2675
all 2707
all 2708
imp 2709 1310
imp 2710 89
imp 2711 89
imp 778 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 123
imp 2706 2721
imp 2653 2722
imp 2648 2723
all 2724
all 2725
= 246 825
imp 2727 89
all 2728
imp 2729 89
v n13
* 5 2731
s 2732
+ 2733 1
= 2734 788
imp 2735 89
all 2736
imp 2737 89
+ 793 2732
= 142 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2738 2744
imp 2745 89
imp 355 2746
imp 2035 2747
all 2748
all 2749
imp 2750 2054
imp 2751 89
imp 2752 89
imp 778 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 1275 2747
all 2762
all 2763
imp 2764 1310
imp 2765 89
imp 2766 89
imp 778 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 123
imp 2761 2776
imp 147 2777
imp 2730 2778
all 2779
all 2780
all 2781
spec 2123 142 2150
spec 2782 313 2783
spec 2726 17 2784
spec 2644 2203 2785
spec 2580 1 2786
mp 2115 2787 2441
mp 1138 2788 2150
* 127 720
s 2790
+ 2791 1
= 2792 2524
imp 2793 89
all 2794
imp 2795 89
+ 2529 2790
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2796 2802
imp 2803 89
imp 2804 89
imp 2518 2805
imp 2806 89
imp 2807 89
imp 778 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2391 2816
imp 895 2409
all 2818
all 2819
* 127 825
s 2821
+ 2822 1
= 2823 904
imp 2824 89
all 2825
imp 2826 89
+ 909 2821
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2820 2836
imp 2837 89
imp 2838 89
imp 778 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2423 2847
all 2848
spec 932 142 2150
spec 2849 127 2850
spec 2817 5 2851
mp 2065 2852 2150
mp 2501 2789 2853
mp 2079 2854 2150
mp 2171 2462 2855
intro 2856
intro 2857
intro 2858
intro 2859
gen 2860
gen 2861
gen 2862
gen 2863
gen 2864
mp 2137 2166 2865
intro 2866
imp 207 136
imp 1044 2868
spec 945 5 2150
spec 2869 1 2870
+ 394 1
= 2872 142
imp 2873 89
all 2874
imp 2875 89
= 2506 2366
imp 2877 89
all 2878
imp 2879 89
+ 2371 394
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
imp 2888 89
imp 2364 2889
imp 2890 89
imp 2891 89
imp 778 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2576 1044
imp 2900 2901
imp 2876 2902
+ 542 1
= 2904 394
imp 2905 89
all 2906
imp 2907 89
= 184 1908
imp 2909 89
all 2910
imp 2911 89
imp 2912 2409
all 2913
all 2914
* 2463 5
s 2916
= 592 2917
imp 2918 89
all 2919
imp 2920 89
* 1 2917
+ 2922 142
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2921 2928
imp 2929 89
imp 2930 89
imp 2915 2931
imp 2932 89
imp 2933 89
imp 778 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2639 942
imp 2942 2943
imp 2908 2944
all 2945
+ 549 1
= 2947 127
imp 2948 89
all 2949
imp 2950 89
= 184 2393
imp 2952 89
all 2953
imp 2954 89
imp 2955 2675
all 2956
all 2957
* 2511 5
s 2959
= 592 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 142
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
imp 2973 89
imp 2958 2974
imp 2975 89
imp 2976 89
imp 778 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2720 942
imp 2985 2986
imp 2951 2987
all 2988
all 2989
imp 2775 942
imp 2761 2991
imp 147 2992
all 2993
all 2994
all 2995
spec 2086 142 2150
spec 2996 127 2997
spec 2990 17 2998
spec 2946 5 2999
spec 2903 1 3000
mp 147 3001 2150
mp 2065 3002 2150
mp 2079 3003 2150
mp 942 2871 3004
= 0 1
imp 3006 89
imp 259 3007
spec 204 0 2150
spec 3008 1 3009
imp 2576 259
mp 2115 2426 2150
spec 2425 17 3012
spec 3011 1 3013
mp 2079 3014 2150
mp 259 3010 3015
refl 1
law 3017
subst 755 1 0 2150 3018
mp 3006 3016 3019
intro 3020
mp 207 3005 3021
intro 3022
intro 3023
intro 3024
intro 3025
gen 3026
gen 3027
gen 3028
gen 3029
gen 3030
mp 2124 2867 3031
intro 3032
imp 1271 259
all 3034
imp 2108 3035
all 3036
imp 1005 259
all 3038
ind 2108
imp 782 875
all 3041
all 3042
imp 3043 994
imp 3044 89
imp 3045 89
imp 778 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 753
spec 1007 5 2150
spec 3055 1 3056
mp 1005 3057 2150
subst 755 1 51 3058 3018
spec 107 51 2150
subst 259 51 1 3059 3060
intro 3061
gen 3062
mp 3039 3040 3063
imp 2038 2565
imp 3065 89
imp 3066 89
imp 778 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
* 1 142
= 5 3076
imp 3077 89
imp 3075 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 1899 3083
imp 895 1970
all 3085
all 3086
imp 3087 1260
imp 3088 89
imp 3089 89
imp 778 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 1275 1924
all 3099
all 3100
imp 3101 1310
imp 3102 89
imp 3103 89
imp 778 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
= 5 2455
imp 3113 89
imp 3112 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3098 3119
all 3120
spec 1332 17 2150
spec 3121 5 3122
spec 3084 1 3123
mp 1271 3124 2150
mp 1323 2150 2150
intro 3126
intro 3127
mp 1325 2150 3128
intro 3129
dne 3130
refl 5
law 3132
subst 1205 5 1322 3131 3133
spec 266 1 2150
spec 265 127 3135
imp 3075 259
spec 3137 1 2150
mp 1321 2150 2150
intro 3139
intro 3140
mp 1325 2150 3141
intro 3142
dne 3143
mp 1321 3138 3144
mp 259 3136 3145
mp 389 3146 2150
subst 259 1322 5 3134 3147
mp 255 2150 3148
intro 3149
gen 3150
mp 1328 3125 3151
intro 3152
dne 3153
intro 3154
gen 3155
intro 3156
gen 3157
mp 3037 3064 3158
intro 3159
gen 3160
mp 2111 3033 3161
intro 3162
imp 1321 89
all 3164
imp 1984 89
all 3166
imp 3167 89
spec 937 17 2150
spec 3168 5 3169
= 8 394
imp 3171 89
all 3172
imp 3173 89
= 142 1
imp 2423 3175
all 3176
imp 3177 89
imp 3174 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1044 3183
imp 3075 3184
= 8 542
imp 3186 89
all 3187
imp 3188 89
imp 713 2675
all 3190
all 3191
imp 3192 879
imp 3193 89
imp 3194 89
imp 778 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 1939
all 3204
imp 3205 89
imp 3189 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 942 3211
imp 2391 3212
all 3213
imp 1275 2409
all 3215
all 3216
imp 3217 1310
imp 3218 89
imp 3219 89
imp 778 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 713 2747
all 3229
all 3230
imp 3231 879
imp 3232 89
imp 3233 89
imp 778 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 1939
all 3243
imp 3244 89
imp 393 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 942 3250
imp 3228 3251
all 3252
all 3253
= 748 142
imp 3255 89
all 3256
imp 3257 89
= 1 142
imp 754 3259
imp 398 3260
all 3261
imp 3262 89
imp 3258 3263
imp 3264 89
spec 1953 127 2150
mp 3265 3266 2150
spec 3254 17 3267
spec 3214 5 3268
spec 3185 1 3269
mp 1321 3270 2150
imp 3075 1044
spec 3272 1 2150
mp 1321 3273 2150
mp 942 3271 3274
mp 1947 2150 3275
intro 3276
gen 3277
mp 3165 3170 3278
intro 3279
dne 3280
intro 3281
mp 2098 2150 3282
imp 1938 89
all 3284
imp 2423 89
all 3286
imp 3287 89
spec 937 142 2150
spec 3288 1 3289
imp 3228 3175
spec 3291 1 2150
mp 1938 3292 2150
refl 127
law 3294
subst 3259 127 1 3293 3295
= 25 394
imp 3297 89
all 3298
imp 3299 89
= 128 542
imp 3301 89
all 3302
imp 3303 89
imp 3217 1846
imp 3305 89
imp 3306 89
imp 778 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
= 695 2917
imp 3316 89
all 3317
imp 3318 89
+ 2922 127
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 2915 3328
imp 3329 89
imp 3330 89
imp 778 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 942
imp 3315 3340
imp 3304 3341
= 143 549
imp 3343 89
all 3344
imp 3345 89
imp 2035 2675
all 3347
all 3348
imp 3349 2054
imp 3350 89
imp 3351 89
imp 778 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
= 695 2960
imp 3361 89
all 3362
imp 3363 89
+ 2965 127
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
imp 3372 89
imp 2958 3373
imp 3374 89
imp 3375 89
imp 778 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 942
imp 3360 3385
imp 3346 3386
all 3387
= 2872 127
imp 3389 89
all 3390
imp 3391 89
imp 2361 2747
all 3393
all 3394
= 592 2366
imp 3396 89
all 3397
imp 3398 89
+ 2371 142
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3407 89
imp 3395 3408
imp 3409 89
imp 3410 89
imp 778 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 2991
imp 3392 3420
all 3421
all 3422
v n14
* 5 3424
s 3425
+ 3426 1
= 3427 788
imp 3428 89
all 3429
imp 3430 89
+ 793 3425
= 142 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3431 3437
imp 3438 89
imp 355 3439
imp 2035 3440
all 3441
all 3442
imp 3443 2054
imp 3444 89
imp 3445 89
imp 778 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 1275 3440
all 3455
all 3456
imp 3457 1310
imp 3458 89
imp 3459 89
imp 778 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 942
imp 3454 3469
imp 147 3470
all 3471
all 3472
all 3473
spec 2086 394 2150
spec 3474 5 3475
spec 3423 142 3476
spec 3388 1 3477
spec 3342 17 3478
mp 3300 3479 2150
mp 1938 3480 2150
mp 2900 3481 2150
subst 527 1 127 3296 3482
mp 1509 2150 3483
intro 3484
gen 3485
mp 3285 3290 3486
intro 3487
dne 3488
intro 3489
mp 1941 2150 2150
intro 3491
intro 3492
mp 1943 2150 3493
intro 3494
dne 3495
mp 1941 3490 3496
intro 3497
mp 393 2150 2150
intro 3499
intro 3500
mp 1943 2150 3501
intro 3502
dne 3503
mp 393 3498 3504
intro 3505
mp 1944 3506 2150
mp 272 2150 3507
intro 3508
gen 3509
mp 1946 2150 3510
intro 3511
dne 3512
intro 3513
gen 3514
intro 3515
mp 2099 3283 3516
intro 3517
intro 3518
gen 3519
gen 3520
gen 3521
mp 2106 3163 3522
intro 3523
imp 3203 89
all 3525
imp 3526 89
spec 937 394 2150
spec 3527 1 3528
= 1451 5
imp 3530 89
all 3531
imp 3532 89
imp 2628 2889
imp 3534 89
imp 3535 89
imp 778 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
s 2286
+ 3545 1
= 3546 2366
imp 3547 89
all 3548
imp 3549 89
+ 2371 2286
= 17 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3550 3556
imp 3557 89
imp 3558 89
imp 2628 3559
imp 3560 89
imp 3561 89
imp 778 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 2912 2675
all 3571
all 3572
* 549 142
s 3574
+ 3575 1
= 3576 2917
imp 3577 89
all 3578
imp 3579 89
+ 2922 3574
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 89
imp 3573 3589
imp 3590 89
imp 3591 89
imp 778 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3573 3328
imp 3601 89
imp 3602 89
imp 778 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
= 1482 1
imp 3611 3612
imp 3600 3613
imp 2955 2747
all 3615
all 3616
imp 3617 2974
imp 3618 89
imp 3619 89
imp 778 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3617 3373
imp 3629 89
imp 3630 89
imp 778 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 119
imp 3628 3640
all 3641
imp 3457 1846
imp 3643 89
imp 3644 89
imp 778 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3468 119
imp 3653 3654
all 3655
all 3656
spec 1862 542 2150
spec 3657 142 3658
spec 3642 268 3659
spec 3614 17 3660
imp 541 2675
all 3662
all 3663
* 313 5
s 3665
= 3576 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 3574
= 17 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
imp 3679 89
imp 3664 3680
imp 3681 89
imp 3682 89
imp 778 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
+ 2393 549
= 184 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 2675
all 3697
all 3698
* 549 127
s 3700
+ 3701 1
+ 825 394
s 3703
* 3704 5
s 3705
= 3702 3706
imp 3707 89
all 3708
imp 3709 89
* 1 3706
+ 3711 3700
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
imp 3719 89
imp 3699 3720
imp 3721 89
imp 3722 89
imp 778 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 2720 3731
+ 2659 542
= 184 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 2747
all 3738
all 3739
* 720 127
s 3741
+ 3742 1
+ 1908 142
s 3744
* 3745 5
s 3746
= 3743 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 3741
= 17 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
imp 3760 89
imp 3740 3761
imp 3762 89
imp 3763 89
imp 778 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3242 3772
all 3773
= 2585 2917
imp 3775 89
all 3776
imp 3777 89
+ 2922 542
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 2915 3787
imp 3788 89
imp 3789 89
imp 778 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 713 3440
all 3799
all 3800
imp 3801 879
imp 3802 89
imp 3803 89
imp 778 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
+ 2731 542
= 184 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 3440
all 3818
all 3819
+ 2393 142
s 3821
* 3822 5
s 3823
= 1995 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 1993
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
imp 3820 3838
imp 3839 89
imp 3840 89
imp 778 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3812 3849
all 3850
all 3851
imp 3384 3852
v n15
* 5 3854
s 3855
+ 3856 1
= 3857 788
imp 3858 89
all 3859
imp 3860 89
+ 793 3855
= 142 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
imp 355 3869
imp 713 3870
all 3871
all 3872
imp 3873 879
imp 3874 89
imp 3875 89
imp 778 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 1989 3870
all 3885
all 3886
imp 3887 2013
imp 3888 89
imp 3889 89
imp 778 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3884 3898
all 3899
all 3900
imp 3242 3901
all 3902
spec 2030 542 2150
spec 3903 394 3904
spec 3853 127 3905
mp 3798 3906 2150
spec 3774 5 3907
spec 3732 1 3908
mp 2423 3909 2150
subst 3691 505 142 2150 3910
mp 3570 3661 3911
mp 3544 3912 2150
= 268 268
= 1484 1482
imp 3915 89
spec 3916 1 2150
refl 268
law 3918
mp 3914 3917 3919
intro 3920
subst 3533 268 17 3913 3921
mp 1509 2150 3922
intro 3923
gen 3924
mp 3287 3529 3925
intro 3926
dne 3927
mp 272 2150 3928
intro 3929
gen 3930
mp 146 2150 3931
intro 3932
dne 3933
intro 3934
intro 3935
intro 3936
gen 3937
gen 3938
gen 3939
gen 3940
gen 3941
mp 2087 3524 3942
intro 3943
+ 720 891
= 184 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 1970
all 3950
all 3951
+ 542 591
s 3953
* 3954 5
s 3955
= 1995 3956
imp 3957 89
all 3958
imp 3959 89
* 1 3956
+ 3961 1993
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3960 3967
imp 3968 89
imp 3969 89
imp 3952 3970
imp 3971 89
imp 3972 89
imp 778 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3098 3981
all 3982
imp 2026 3983
all 3984
imp 782 1291
all 3986
all 3987
imp 3988 994
imp 3989 89
imp 3990 89
imp 778 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
+ 549 0
= 184 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 1291
all 4005
all 4006
s 1578
+ 4008 1
+ 394 0
s 4010
* 4011 5
s 4012
= 4009 4013
imp 4014 89
all 4015
imp 4016 89
* 1 4013
+ 4018 1578
= 17 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4017 4024
imp 4025 89
imp 4026 89
imp 4007 4027
imp 4028 89
imp 4029 89
imp 778 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 3999 4038
all 4039
ind 2026
+ 720 0
= 184 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 1970
all 4047
all 4048
+ 542 0
s 4050
* 4051 5
s 4052
= 695 4053
imp 4054 89
all 4055
imp 4056 89
* 1 4053
+ 4058 127
= 17 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4057 4064
imp 4065 89
imp 4066 89
imp 4049 4067
imp 4068 89
imp 4069 89
imp 778 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
= 1 69
= 70 17
imp 782 1970
all 4081
all 4082
imp 4083 994
imp 4084 89
imp 4085 89
imp 778 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 753
spec 1007 127 2150
spec 4095 1 4096
mp 3999 4097 2150
subst 755 1 51 4098 3018
spec 53 5 2150
subst 4080 51 1 4099 4100
refl 59
law 4102
subst 4079 59 5 4101 4103
imp 541 1970
all 4105
all 4106
= 2506 3666
imp 4108 89
all 4109
imp 4110 89
+ 3671 394
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
imp 4119 89
imp 4107 4120
imp 4121 89
imp 4122 89
imp 778 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
+ 127 0
= 1 4132
add0 17
law 4134
refl 2250
law 4136
subst 4133 2250 17 4135 4137
subst 4131 17 2250 4138 2150
subst 4078 5 59 4104 4139
intro 4140
gen 4141
mp 4040 4041 4142
imp 1868 1924
all 4144
all 4145
imp 4146 1888
imp 4147 89
imp 4148 89
imp 778 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 2035 2409
all 4158
all 4159
imp 4160 2565
imp 4161 89
imp 4162 89
imp 778 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
* 1 542
= 5 4172
imp 4173 89
imp 4171 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4157 4179
imp 2820 1260
imp 4181 89
imp 4182 89
imp 778 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
* 1 549
= 5 4192
imp 4193 89
imp 2720 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4191 4199
all 4200
spec 1332 142 2150
spec 4201 5 4202
spec 4180 1 4203
mp 3098 4204 2150
+ 825 1864
= 184 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 1924
all 4211
all 4212
* 542 142
s 4214
+ 4215 1
+ 549 593
s 4217
* 4218 5
s 4219
= 4216 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 4214
= 17 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
imp 4233 89
imp 4213 4234
imp 4235 89
imp 4236 89
imp 778 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
+ 1908 2463
= 184 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 2409
all 4251
all 4252
s 3945
* 4254 5
s 4255
= 695 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 127
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
imp 4269 89
imp 4253 4270
imp 4271 89
imp 4272 89
imp 778 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
* 268 394
* 1482 542
= 4283 1
* 127 2455
* 142 963
= 4286 1484
subst 1205 5 2455 2150 3133
refl 4285
law 4289
subst 4287 2455 5 4288 4290
* 1 899
= 1 4286
= 4286 1
* 1322 394
* 2203 1
* 5 1484
= 4296 4297
spec 86 1 2150
spec 85 127 4299
spec 4298 394 4300
= 4283 4172
= 1484 3076
spec 66 127 2150
spec 4303 1 4304
refl 4282
law 4306
subst 4302 268 1322 4305 4307
= 1 4283
* 1482 1
* 142 59
= 4310 4311
* 1449 1
* 394 59
= 4313 4314
all 4315
spec 86 127 2150
spec 4316 1 4317
spec 4312 394 4318
subst 4309 4282 4285 4319 4307
subst 4294 4282 4295 4308 4320
subst 4294 4295 4292 4301 4321
subst 4293 4285 4292 4322 4290
subst 4284 4295 4292 4301 4308
subst 4284 4292 4285 4323 4324
subst 4284 4285 163 4291 4325
imp 541 2409
all 4327
all 4328
* 3574 825
s 4330
+ 4331 1
= 4332 3666
imp 4333 89
all 4334
imp 4335 89
+ 3671 4330
= 17 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
imp 4344 89
imp 4329 4345
imp 4346 89
imp 4347 89
imp 778 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
s 148
+ 142 183
+ 394 127
s 4359
= 4360 1
+ 17 142
+ 51 4362
+ 394 313
= 1 4364
= 4364 1
+ 51 17
+ 142 4367
+ 51 127
+ 394 4369
= 4370 1
+ 51 148
+ 51 4359
= 4373 246
+ 1 394
= 2872 4375
spec 15 142 2150
spec 4376 17 4377
refl 4372
law 4379
subst 4374 148 4362 4378 4380
+ 394 246
+ 51 2872
= 4382 4383
+ 542 8
+ 5 2904
= 4385 4386
all 4387
spec 34 142 2150
spec 4388 51 4389
spec 4384 17 4390
subst 4371 4372 4363 4381 4391
= 4364 2872
= 313 1
+ 1 127
= 128 4395
spec 15 17 2150
spec 4396 51 4397
+ 127 51
= 1 4399
= 4399 1
s 4132
= 4402 208
refl 2251
law 4404
subst 4403 2250 17 4135 4405
addS 17 0
law 4407
subst 4401 2251 183 4406 4408
refl 2245
law 4410
subst 4400 2245 183 4409 4411
subst 4394 2245 4367 4398 4412
refl 4358
law 4414
subst 4393 183 4367 4413 4415
subst 4366 4368 4363 4392 4416
subst 4365 4358 4363 4417 4415
+ 4362 51
+ 127 394
+ 4420 51
= 4421 1
+ 51 142
+ 17 4423
+ 127 246
+ 51 128
= 4425 4426
+ 142 8
+ 5 143
= 4428 4429
all 4430
spec 34 17 2150
spec 4431 51 4432
spec 4427 142 4433
+ 142 51
+ 17 4435
+ 394 51
+ 127 4437
= 4438 128
spec 4376 51 4377
refl 4436
law 4441
subst 4439 4435 4423 4440 4442
+ 4420 1
+ 127 2872
= 4444 4445
+ 142 5
+ 4447 1
= 4448 4428
all 4449
spec 23 17 2150
spec 4450 142 4451
spec 4446 51 4452
subst 4422 4436 4424 4443 4453
subst 4422 4424 4363 4434 4454
s 4362
= 1 4421
+ 4362 0
s 4458
+ 4420 0
s 4460
= 4461 208
add0 4362
law 4463
refl 4459
law 4465
subst 4462 4458 4362 4464 4466
addS 4362 0
law 4468
subst 4422 4459 4456 4467 4469
refl 4419
law 4471
subst 4457 4419 4456 4470 4472
= 4360 208
refl 4357
law 4475
subst 4474 148 4362 4378 4476
subst 4361 4456 4419 4473 4477
subst 4361 4419 4363 4455 4478
subst 4361 4363 4358 4418 4479
+ 825 549
= 184 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 1924
all 4486
all 4487
+ 549 394
s 4489
* 4490 5
s 4491
= 3546 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 2286
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 89
imp 4488 4506
imp 4507 89
imp 4508 89
imp 778 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
+ 1908 720
= 184 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 2409
all 4523
all 4524
s 1985
* 4526 5
s 4527
= 695 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 127
= 17 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
imp 4541 89
imp 4525 4542
imp 4543 89
imp 4544 89
imp 778 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
s 4518
= 184 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 2409
all 4559
all 4560
s 4526
* 4562 5
s 4563
= 2823 4564
imp 4565 89
all 4566
imp 4567 89
* 1 4564
+ 4569 2821
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4568 4575
imp 4576 89
imp 4577 89
imp 4561 4578
imp 4579 89
imp 4580 89
imp 778 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4553 4589
imp 895 2675
all 4591
all 4592
* 127 1908
s 4594
+ 4595 1
= 4596 904
imp 4597 89
all 4598
imp 4599 89
+ 909 4594
= 17 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
imp 4608 89
imp 4593 4609
imp 4610 89
imp 4611 89
imp 778 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 3203 4620
all 4621
spec 932 394 2150
spec 4622 148 4623
spec 4590 268 4624
= 3702 4528
imp 4626 89
all 4627
imp 4628 89
+ 4533 3700
= 17 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 89
imp 4525 4638
imp 4639 89
imp 4640 89
imp 778 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4171 4649
spec 4650 1 2150
mp 3112 4651 2150
mp 4517 4625 4652
subst 4356 4357 4358 4480 4653
subst 4281 4282 163 4326 4654
intro 4655
mp 3113 2150 2150
intro 4657
intro 4658
mp 3115 2150 4659
intro 4660
dne 4661
mp 3113 4656 4662
intro 4663
mp 3112 2150 2150
intro 4665
intro 4666
mp 3115 2150 4667
intro 4668
dne 4669
mp 3112 4664 4670
intro 4671
mp 3116 4672 2150
mp 4245 2150 4673
intro 4674
gen 4675
mp 3118 4205 4676
intro 4677
dne 4678
intro 4679
gen 4680
intro 4681
gen 4682
mp 3985 4143 4683
intro 4684
gen 4685
gen 4686
gen 4687
mp 2031 3944 4688
intro 4689
= 8 591
imp 4691 89
all 4692
imp 4693 89
imp 4694 1942
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 942 4699
imp 1899 4700
all 4701
all 4702
imp 1951 4703
all 4704
imp 1984 1939
all 4706
imp 4707 89
imp 1336 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 942 4713
imp 3054 4714
all 4715
all 4716
ind 1951
= 2 0
imp 4719 89
all 4720
imp 4721 89
imp 3999 1594
all 4723
imp 4724 89
imp 4722 4725
imp 4726 89
spec 4711 0 2150
spec 112 0 2150
mp 4722 2150 4729
subst 1939 51 1 4099 2150
intro 4731
gen 4732
mp 4724 4730 4733
intro 4734
mp 4727 4728 4735
intro 4736
intro 4737
= 70 51
imp 4739 89
all 4740
imp 4741 89
spec 961 5 2150
imp 3999 753
spec 1007 17 2150
spec 4744 1 4745
mp 3054 4746 2150
subst 1044 1 51 4747 2150
mp 4742 4743 4748
mp 1119 4738 4749
intro 4750
intro 4751
gen 4752
gen 4753
mp 4717 4718 4754
imp 761 1201
imp 4756 89
imp 4757 89
all 4758
spec 1237 5 2150
mp 1120 4760 2150
= 8 593
imp 4762 89
all 4763
imp 4764 89
imp 4765 3178
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
= 1451 127
imp 4771 89
all 4772
imp 398 3259
imp 3259 398
imp 4775 89
imp 4774 4776
= 1 394
imp 754 4778
imp 1699 4779
all 4780
imp 4781 89
imp 2128 4782
imp 4783 89
spec 1246 1 2150
spec 1245 142 4785
mp 761 4786 2150
mp 4784 4787 2150
mp 4774 2150 2150
intro 4789
intro 4790
mp 4777 4788 4791
intro 4792
dne 4793
= 592 2476
imp 4795 89
all 4796
imp 4797 89
+ 2481 142
= 17 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4798 4804
imp 4805 89
imp 4806 89
imp 2470 4807
imp 4808 89
imp 4809 89
imp 778 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
= 695 2524
imp 4819 89
all 4820
imp 4821 89
+ 2529 127
= 17 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4830 89
imp 2518 4831
imp 4832 89
imp 4833 89
imp 778 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
= 70 542
imp 4843 89
all 4844
imp 4845 89
imp 942 4846
imp 4842 4847
= 268 549
imp 4849 89
all 4850
imp 4851 89
imp 1044 4852
imp 2423 4853
all 4854
spec 1832 1 2150
spec 1831 142 4856
mp 761 4857 2150
spec 4855 313 4858
spec 4848 5 4859
mp 4818 4860 2150
= 70 142
imp 4862 89
all 4863
imp 4864 89
imp 1826 942
imp 4865 4866
spec 1048 1 2150
spec 1047 17 4868
spec 4867 5 4869
mp 446 4870 2150
mp 272 4871 2150
mp 298 4861 4872
mp 398 4794 4873
subst 527 1 142 4874 2150
= 8 891
imp 4876 89
all 4877
imp 4878 89
= 394 1
imp 3203 4880
all 4881
imp 4882 89
imp 4879 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 3339 89
all 4889
spec 3527 142 3528
= 8 1864
imp 4892 89
all 4893
imp 4894 89
= 542 1
imp 3242 4896
all 4897
imp 4898 89
imp 4895 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 8 549
imp 4905 89
all 4906
imp 4907 89
imp 4908 3245
imp 4909 89
imp 4910 89
all 4911
= 8 720
imp 4913 89
all 4914
imp 4915 89
imp 3812 3175
all 4917
imp 4918 89
imp 4916 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 1044 4924
imp 3384 4925
= 184 2659
imp 4927 89
all 4928
imp 4929 89
imp 4930 2747
all 4931
all 4932
* 2590 5
s 4934
= 695 4935
imp 4936 89
all 4937
imp 4938 89
* 1 4935
+ 4940 127
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4939 4946
imp 4947 89
imp 4948 89
imp 4933 4949
imp 4950 89
imp 4951 89
imp 778 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
= 8 825
imp 4961 89
all 4962
imp 4963 89
imp 3884 1939
all 4965
imp 4966 89
imp 4964 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 942 4972
imp 4960 4973
all 4974
spec 4975 5 2150
spec 4926 1 4976
mp 3339 4977 2150
= 1451 142
imp 4979 89
all 4980
spec 270 1 2150
= 720 208
imp 4983 89
all 4984
= 549 0
imp 4986 89
spec 213 549 2150
= 0 549
spec 3008 549 3009
= 748 720
imp 4991 89
all 4992
imp 4993 89
spec 2432 549 2437
mp 2430 4995 2439
= 59 825
imp 4997 89
all 4998
imp 4999 89
= 1 720
imp 754 5001
imp 5000 5002
all 5003
imp 5004 89
imp 4994 5005
mp 4994 2150 2150
intro 5007
intro 5008
mp 5006 2150 5009
intro 5010
dne 5011
mp 4994 4996 5012
mp 2648 4990 5013
refl 549
law 5015
subst 5001 549 0 2150 5016
mp 4989 5014 5017
intro 5018
mp 4987 4988 5019
= 163 17
* 163 208
= 5022 235
* 161 208
* 127 208
= 5024 5025
= 161 127
imp 5026 5027
* 1993 208
= 5029 236
= 1993 5
imp 5030 5031
all 5032
spec 244 163 2150
spec 5033 17 5034
spec 5028 1 5035
* 161 1
= 5037 268
* 161 825
= 5039 1
* 3741 5
* 17 720
* 825 142
* 5043 17
= 5044 1
* 549 17
= 5046 1
s 2659
= 184 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 2747
all 5053
all 5054
+ 2463 1
s 2590
* 5057 5
s 5058
= 5056 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 720
= 17 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
imp 5072 89
imp 5055 5073
imp 5074 89
imp 5075 89
imp 778 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
= 2506 4935
imp 5085 89
all 5086
imp 5087 89
+ 4940 394
= 17 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
imp 5096 89
imp 4933 5097
imp 5098 89
imp 5099 89
imp 778 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
= 184 2731
imp 5109 89
all 5110
imp 5111 89
imp 5112 3440
all 5113
all 5114
* 2654 5
s 5116
= 2585 5117
imp 5118 89
all 5119
imp 5120 89
* 1 5117
+ 5122 542
= 17 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5121 5128
imp 5129 89
imp 5130 89
imp 5115 5131
imp 5132 89
imp 5133 89
imp 778 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
s 2731
= 184 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 3440
all 5148
all 5149
s 2654
* 5151 5
s 5152
= 695 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 127
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 89
imp 5150 5167
imp 5168 89
imp 5169 89
imp 778 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
= 1 2821
imp 5178 5179
imp 5142 5180
= 184 3424
imp 5182 89
all 5183
imp 5184 89
imp 5185 3870
all 5186
all 5187
* 5048 5
s 5189
= 592 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 142
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
imp 5203 89
imp 5188 5204
imp 5205 89
imp 5206 89
imp 778 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
s 3424
= 184 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 3870
all 5221
all 5222
s 5048
* 5224 5
s 5225
= 695 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 127
= 17 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
imp 5239 89
imp 5223 5240
imp 5241 89
imp 5242 89
imp 778 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
= 1 1909
imp 5251 5252
imp 5215 5253
all 5254
v n16
* 5 5256
s 5257
+ 5258 1
= 5259 788
imp 5260 89
all 5261
imp 5262 89
+ 793 5257
= 142 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 355 5271
imp 1275 5272
all 5273
all 5274
imp 5275 1846
imp 5276 89
imp 5277 89
imp 778 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 1868 5272
all 5287
all 5288
imp 5289 1888
imp 5290 89
imp 5291 89
imp 778 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 1 2394
imp 5300 5301
imp 5286 5302
all 5303
all 5304
spec 1906 720 2150
spec 5305 549 5306
spec 5255 17 5307
spec 5181 394 5308
mp 5108 5309 2150
mp 5084 5310 2150
subst 5047 394 5042 5311 2150
* 1 17
= 5044 5313
refl 5041
law 5315
subst 5314 3741 542 2150 5316
subst 5045 2323 5042 5312 5317
* 5 2790
= 1 5044
* 2790 5
* 142 825
* 5322 17
= 5323 1
* 127 1276
* 17 825
* 142 5326
= 5327 1
* 1900 720
* 1714 1
* 17 1484
= 5330 5331
* 163 1
* 127 59
= 5333 5334
all 5335
spec 86 5 2150
spec 5336 127 5337
spec 5332 720 5338
* 163 720
* 1 825
= 5039 5341
spec 4303 5 4304
refl 5340
law 5344
subst 5342 163 1900 5343 5345
= 1 5039
* 142 70
= 5037 5348
spec 4316 5 4317
spec 5349 720 5350
subst 5347 5340 5325 5351 5345
subst 5328 5340 5329 5346 5352
subst 5328 5329 5319 5339 5353
* 720 5
* 127 5355
* 825 17
* 142 5357
= 5358 1484
* 825 1
= 5360 5341
spec 66 720 2150
spec 5361 5 5362
refl 5356
law 5364
subst 5359 5355 1276 5363 5365
* 5322 1
* 142 5360
= 5367 5368
spec 4316 720 4317
spec 5369 5 5370
subst 5324 5356 5325 5366 5371
subst 5324 5325 5319 5354 5372
spec 5361 127 5362
subst 5314 3741 2790 5374 5316
subst 5045 5321 5319 5373 5375
subst 5320 5041 5319 5376 5316
subst 5040 5329 5319 5339 5346
subst 5040 5319 5041 5377 5378
subst 5040 5041 5042 5318 5379
subst 5038 720 208 2150 5380
mp 5023 5036 5381
mp 5021 2150 5382
intro 5383
gen 5384
mp 4985 5020 5385
intro 5386
dne 5387
mp 939 4982 5388
intro 5389
mp 272 2150 5390
intro 5391
gen 5392
mp 4981 2150 5393
intro 5394
dne 5395
mp 942 4978 5396
= 8 2463
imp 5398 89
all 5399
imp 5400 89
= 549 1
imp 3812 5402
all 5403
imp 5404 89
imp 5401 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
= 7 1864
imp 5411 89
all 5412
imp 5413 89
imp 895 2747
all 5415
all 5416
imp 5417 1260
imp 5418 89
imp 5419 89
imp 778 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 4896
all 5429
imp 5430 89
imp 5414 5431
imp 5432 89
spec 5408 208 2150
spec 190 1 2150
spec 189 542 5435
mp 4908 5436 2150
mp 5414 2150 5437
imp 3468 89
all 5439
imp 3884 89
all 5441
imp 5442 89
spec 937 720 2150
spec 5443 5 5444
= 549 5
= 720 1
* 1908 394
= 5448 1
* 1908 5
= 5450 1
imp 1868 3440
all 5452
all 5453
= 592 1874
imp 5455 89
all 5456
imp 5457 89
+ 1879 142
= 17 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
imp 5466 89
imp 5454 5467
imp 5468 89
imp 5469 89
imp 778 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 2035 3870
all 5479
all 5480
imp 5481 2054
imp 5482 89
imp 5483 89
imp 778 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 2467 3870
all 5493
all 5494
= 695 2476
imp 5496 89
all 5497
imp 5498 89
+ 2481 127
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
imp 5495 5508
imp 5509 89
imp 5510 89
imp 778 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 5252
imp 5492 5520
imp 2361 5272
all 5522
all 5523
imp 5524 3408
imp 5525 89
imp 5526 89
imp 778 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 2515 5272
all 5536
all 5537
imp 5538 4831
imp 5539 89
imp 5540 89
imp 778 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 5301
imp 5535 5550
all 5551
v n17
* 5 5553
s 5554
+ 5555 1
= 5556 788
imp 5557 89
all 5558
imp 5559 89
+ 793 5554
= 142 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5560 5566
imp 5567 89
imp 355 5568
imp 1275 5569
all 5570
all 5571
imp 5572 1846
imp 5573 89
imp 5574 89
imp 778 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 1868 5569
all 5584
all 5585
imp 5586 1888
imp 5587 89
imp 5588 89
imp 778 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 1 2660
imp 5597 5598
imp 5583 5599
all 5600
all 5601
spec 1906 825 2150
spec 5602 17 5603
spec 5552 1 5604
spec 5521 5 5605
mp 3468 5606 2150
mp 5478 5607 2150
subst 1205 5 5341 5608 3133
* 1908 1
* 1 1908
= 5610 5611
spec 66 825 2150
spec 5612 1 5613
subst 5451 5341 5 5609 5614
= 5448 5610
imp 5481 2565
imp 5617 89
imp 5618 89
imp 778 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 4880
spec 5628 1 2150
mp 3468 5629 2150
refl 5043
law 5631
subst 5616 142 1 5630 5632
subst 5449 5360 5 5615 5633
= 1 5448
subst 5635 5043 549 2150 5632
subst 5447 5043 5 5634 5636
mp 5446 2150 5637
intro 5638
gen 5639
mp 5440 5445 5640
intro 5641
dne 5642
intro 5643
gen 5644
mp 5430 5438 5645
intro 5646
mp 5433 5434 5647
intro 5648
intro 5649
mp 3244 2150 2150
intro 5651
intro 5652
mp 4909 2150 5653
intro 5654
dne 5655
mp 3244 5650 5656
intro 5657
mp 4908 2150 2150
intro 5659
intro 5660
mp 4909 2150 5661
intro 5662
dne 5663
mp 4908 5658 5664
intro 5665
mp 4910 5666 2150
mp 5410 2150 5667
intro 5668
gen 5669
mp 4912 5397 5670
intro 5671
dne 5672
mp 4904 2150 5673
intro 5674
gen 5675
mp 4890 4891 5676
intro 5677
dne 5678
mp 4888 2150 5679
intro 5680
gen 5681
mp 4773 4875 5682
intro 5683
dne 5684
intro 5685
mp 446 2150 2150
intro 5687
intro 5688
mp 4756 2150 5689
intro 5690
dne 5691
mp 446 5686 5692
intro 5693
mp 761 2150 2150
intro 5695
intro 5696
mp 4756 2150 5697
intro 5698
dne 5699
mp 761 5694 5700
intro 5701
mp 4757 5702 2150
mp 4770 2150 5703
intro 5704
gen 5705
mp 4759 4761 5706
intro 5707
dne 5708
mp 4699 2150 5709
intro 5710
= 2 313
imp 5712 89
all 5713
imp 5714 89
imp 4094 1594
all 5716
imp 5717 89
imp 5715 5718
imp 5719 89
spec 4697 0 2150
spec 112 183 2150
mp 5715 2150 5722
imp 782 1924
all 5724
all 5725
imp 5726 994
imp 5727 89
imp 5728 89
imp 778 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 753
spec 1007 142 2150
spec 5738 1 5739
mp 4094 5740 2150
subst 755 1 51 5741 3018
subst 1939 51 1 5742 2150
intro 5743
gen 5744
mp 5717 5723 5745
intro 5746
mp 5720 5721 5747
intro 5748
mp 4699 2150 5749
intro 5750
mp 1120 5711 5751
intro 5752
dne 5753
intro 5754
intro 5755
gen 5756
gen 5757
intro 5758
gen 5759
mp 4705 4755 5760
intro 5761
gen 5762
mp 1954 4690 5763
intro 5764
* 142 542
s 5766
+ 5767 1
= 5768 1874
imp 5769 89
all 5770
imp 5771 89
+ 1879 5766
= 17 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5772 5778
imp 5779 89
imp 5780 89
imp 1871 5781
imp 5782 89
imp 5783 89
imp 778 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 2470 5508
imp 5793 89
imp 5794 89
imp 778 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 119
imp 4818 5804
= 592 2524
imp 5806 89
all 5807
imp 5808 89
+ 2529 142
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 5817 89
imp 2518 5818
imp 5819 89
imp 5820 89
imp 778 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 4842 119
imp 5829 5830
all 5831
imp 3228 119
imp 3315 5833
all 5834
all 5835
spec 1862 127 2150
spec 5836 183 5837
spec 5832 1 5838
spec 5805 1900 5839
mp 1899 5840 2150
* 127 549
s 5842
+ 5843 1
= 5844 2476
imp 5845 89
all 5846
imp 5847 89
+ 2481 5842
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 2470 5857
imp 5858 89
imp 5859 89
imp 778 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 3075 5868
imp 895 1924
all 5870
all 5871
= 2792 904
imp 5873 89
all 5874
imp 5875 89
+ 909 2790
= 17 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 5884 89
imp 5872 5885
imp 5886 89
imp 5887 89
imp 778 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 1938 5896
all 5897
spec 932 127 2150
spec 5898 17 5899
spec 5869 5 5900
mp 1857 5901 2150
mp 5792 5841 5902
intro 5903
intro 5904
gen 5905
gen 5906
gen 5907
gen 5908
mp 1907 5765 5909
intro 5910
imp 1871 5467
imp 5912 89
imp 5913 89
imp 778 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 1899 119
imp 5922 5923
all 5924
all 5925
imp 1861 5926
all 5927
= 592 765
imp 5929 89
all 5930
imp 5931 89
+ 770 142
= 17 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5932 5938
imp 5939 89
imp 5940 89
imp 3043 5941
imp 5942 89
imp 5943 89
imp 778 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 3054 119
imp 5952 5953
all 5954
all 5955
ind 1861
subst 755 1 51 4747 3018
spec 4744 5 4745
mp 5952 5959 2150
subst 1594 51 1 5958 5960
intro 5961
intro 5962
gen 5963
gen 5964
mp 5956 5957 5965
= 17 3076
imp 5967 89
imp 3075 5968
imp 5969 89
imp 5970 89
all 5971
imp 2391 3114
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5803 5977
imp 5872 1260
imp 5979 89
imp 5980 89
imp 778 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 3228 4174
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5989 5994
all 5995
spec 1332 127 2150
spec 5996 17 5997
spec 5978 5 5998
mp 5922 5999 2150
= 17 2455
imp 6001 89
imp 2391 6002
imp 6003 89
imp 6004 89
all 6005
imp 3339 4174
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 4842 6011
spec 4201 127 4202
spec 6012 5 6013
mp 4818 6014 2150
= 127 17
* 17 542
= 6017 1
mp 6001 2150 2150
intro 6019
intro 6020
mp 6003 2150 6021
intro 6022
dne 6023
refl 17
law 6025
subst 1364 17 2455 6024 6026
= 6017 4172
imp 2364 3408
imp 6029 89
imp 6030 89
imp 778 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
= 2506 2917
imp 6040 89
all 6041
imp 6042 89
+ 2922 394
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
imp 6051 89
imp 2915 6052
imp 6053 89
imp 6054 89
imp 778 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 3339 1594
imp 6063 6064
imp 3384 119
imp 2985 6066
all 6067
spec 6068 5 2150
spec 6065 1 6069
= 127 783
imp 6071 89
imp 6039 6072
mp 6039 2150 2150
intro 6074
intro 6075
mp 6073 2150 6076
intro 6077
dne 6078
mp 6039 6070 6079
mp 2391 2150 2150
intro 6081
intro 6082
mp 6003 2150 6083
intro 6084
dne 6085
mp 2391 6080 6086
refl 783
law 6088
subst 6028 5 1 6087 6089
subst 6018 2455 17 6027 6090
mp 6071 2150 2150
intro 6092
intro 6093
mp 6073 2150 6094
intro 6095
dne 6096
subst 3175 783 17 6091 6097
mp 6016 2150 6098
intro 6099
gen 6100
mp 6006 6015 6101
intro 6102
dne 6103
mp 37 2150 6104
intro 6105
gen 6106
mp 5972 6000 6107
intro 6108
dne 6109
intro 6110
intro 6111
gen 6112
gen 6113
intro 6114
gen 6115
mp 5928 5966 6116
gen 6117
mp 1863 5911 6118
intro 6119
spec 1821 1 2150
spec 1820 5 6121
mp 1211 6122 2150
intro 6123
gen 6124
gen 6125
mp 1833 6120 6126
intro 6127
imp 895 1291
all 6129
all 6130
imp 6131 1260
imp 6132 89
imp 6133 89
imp 778 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 1816
all 6143
imp 1818 6144
all 6145
= 70 127
imp 6147 89
all 6148
imp 6149 89
imp 942 6150
imp 3054 6151
all 6152
ind 1818
= 51 5
= 51 1
imp 6156 89
imp 752 6157
spec 204 51 2150
spec 6158 5 6159
mp 1129 2150 2150
intro 6161
intro 6162
mp 1210 2150 6163
intro 6164
dne 6165
mp 1129 6160 6166
subst 1205 5 51 2150 3133
mp 6155 6167 6168
intro 6169
mp 1119 6170 4749
intro 6171
dne 6172
intro 6173
intro 6174
gen 6175
mp 6153 6154 6176
imp 2079 3078
imp 6178 89
imp 6179 89
all 6180
imp 1868 1970
all 6182
all 6183
imp 6184 1888
imp 6185 89
imp 6186 89
imp 778 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 2576 3114
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6195 6200
spec 5996 5 5997
spec 6201 1 6202
mp 6142 6203 2150
= 1484 394
imp 6205 89
all 6206
imp 6207 89
imp 1826 89
= 1484 783
imp 6210 89
all 6211
imp 6212 89
imp 6209 6208
imp 6213 6214
imp 6214 6213
imp 6216 89
imp 6215 6217
= 1451 69
imp 6219 89
all 6220
imp 6221 89
= 1451 17
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6227 3533
imp 6222 6228
imp 6228 6222
imp 6230 89
imp 6229 6231
imp 6232 89
imp 4784 6233
= 59 549
imp 6235 89
all 6236
imp 6237 89
= 1 542
imp 754 6239
imp 6238 6240
all 6241
imp 6242 89
imp 2322 6243
imp 6244 89
* 542 1
= 6246 69
imp 6247 89
all 6248
imp 6249 89
= 6246 17
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
= 6246 5
imp 6256 89
all 6257
imp 6258 89
imp 6255 6259
imp 6250 6260
imp 6260 6250
imp 6262 89
imp 6261 6263
imp 6264 89
imp 6245 6265
all 6266
spec 1800 127 2150
spec 6267 1 6268
spec 6234 142 6269
mp 3265 6270 2150
mp 6215 2150 2150
intro 6272
intro 6273
mp 6218 6271 6274
intro 6275
dne 6276
subst 3533 5 3076 2150 2150
mp 6213 6277 6278
mp 6209 6279 2150
mp 6208 2150 6280
intro 6281
= 1451 542
imp 6283 89
all 6284
imp 6285 89
imp 3533 6286
imp 2576 6287
spec 6288 1 2150
mp 2079 6289 2150
mp 1826 6290 2150
mp 6208 2150 6291
intro 6292
mp 6209 6282 6293
intro 6294
dne 6295
intro 6296
mp 3077 2150 2150
intro 6298
intro 6299
mp 6178 2150 6300
intro 6301
dne 6302
mp 3077 6297 6303
intro 6304
mp 2079 2150 2150
intro 6306
intro 6307
mp 6178 2150 6308
intro 6309
dne 6310
mp 2079 6305 6311
intro 6312
mp 6179 6313 2150
mp 6208 2150 6314
intro 6315
gen 6316
mp 6181 6204 6317
intro 6318
dne 6319
intro 6320
intro 6321
gen 6322
intro 6323
gen 6324
mp 6146 6177 6325
intro 6326
gen 6327
gen 6328
mp 1822 6128 6329
intro 6330
imp 276 1044
imp 1044 276
imp 6333 89
imp 6332 6334
imp 527 1753
all 6336
imp 398 753
imp 298 6338
all 6339
= 59 161
imp 6341 89
all 6342
imp 6343 89
imp 6344 298
imp 298 6344
imp 6346 89
imp 6345 6347
imp 6348 89
imp 6340 6349
all 6350
spec 1779 5 2150
spec 6351 1 6352
spec 1777 17 6353
mp 3262 2150 2150
intro 6355
intro 6356
mp 3264 2150 6357
intro 6358
dne 6359
spec 3261 1 6360
mp 527 6361 2150
mp 754 6362 2150
subst 527 1 127 6363 2150
mp 1509 2150 6364
intro 6365
dne 6366
intro 6367
intro 6368
gen 6369
mp 6337 6354 6370
mp 6332 2150 2150
intro 6372
intro 6373
mp 6335 6371 6374
intro 6375
dne 6376
mp 276 6377 2150
intro 6378
intro 6379
mp 1793 2150 6380
= 70 5313
spec 66 5 2150
spec 6382 1 6383
subst 4079 59 64 6384 4103
= 1484 17
imp 6386 89
all 6387
imp 6388 89
= 1484 69
imp 6390 89
all 6391
imp 6392 89
imp 6389 6393
imp 6226 6222
all 6395
spec 279 17 2150
spec 6396 1 6397
spec 6394 5 6398
mp 1791 2150 2150
mp 1044 6399 6400
subst 1826 64 59 6385 6401
mp 276 2150 6402
intro 6403
= 1484 163
imp 6405 89
all 6406
imp 6407 89
imp 1509 6408
spec 6396 5 6397
spec 6409 1 6410
mp 272 6411 2150
mp 276 2150 6412
intro 6413
mp 1791 6404 6414
intro 6415
dne 6416
intro 6417
mp 1794 6381 6418
intro 6419
intro 6420
gen 6421
gen 6422
gen 6423
mp 1801 6331 6424
intro 6425
imp 1723 298
imp 298 1723
imp 6428 89
imp 6427 6429
* 127 142
= 59 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 446
imp 446 6435
imp 6437 89
imp 6436 6438
imp 6439 89
imp 6340 6440
imp 6344 527
imp 527 6344
imp 6443 89
imp 6442 6444
imp 6445 89
imp 1755 6446
all 6447
spec 1767 5 2150
spec 6448 17 6449
spec 6441 1 6450
mp 1771 6451 2150
mp 6427 2150 2150
intro 6453
intro 6454
mp 6430 6452 6455
intro 6456
dne 6457
* 5 17
= 268 1322
spec 66 17 2150
spec 6460 5 6461
subst 942 69 6459 6462 2150
mp 1723 6458 6463
intro 6464
mp 1772 2150 6465
= 1 378
refl 69
law 6468
subst 6467 69 6459 6462 6469
= 70 163
imp 6471 89
all 6472
imp 6473 89
imp 6150 6474
spec 279 1 2150
spec 278 5 6476
spec 6475 17 6477
mp 298 6478 2150
subst 942 6459 69 6470 6479
intro 6480
mp 1773 6466 6481
intro 6482
intro 6483
gen 6484
gen 6485
gen 6486
mp 1780 6426 6487
intro 6488
* 17 51
spec 53 17 2150
= 59 163
imp 6492 89
all 6493
imp 6494 89
imp 446 960
imp 298 6496
all 6497
imp 6498 89
imp 1740 6499
imp 6500 89
imp 6501 89
imp 97 6502
imp 6503 89
= 55 127
imp 6505 89
all 6506
imp 6507 89
imp 527 960
imp 446 6509
all 6510
imp 6511 89
imp 6508 6512
imp 6513 89
imp 6514 89
imp 1740 6515
imp 6516 89
= 59 1578
imp 6518 89
all 6519
imp 6520 89
* 142 51
= 59 6522
imp 6523 89
all 6524
imp 6525 89
imp 6521 6526
imp 6344 6527
imp 6517 6528
= 55 142
imp 6530 89
all 6531
imp 6532 89
imp 398 960
imp 527 6534
all 6535
imp 6536 89
imp 6533 6537
imp 6538 89
imp 6539 89
imp 6508 6540
imp 6541 89
= 59 6490
imp 6543 89
all 6544
imp 6545 89
imp 1718 6546
imp 1723 6547
imp 6542 6548
all 6549
imp 1699 527
imp 398 6551
all 6552
imp 6553 89
imp 1691 6554
imp 6555 89
imp 6556 89
imp 1695 6557
imp 6558 89
imp 1713 1723
imp 1718 6560
imp 6559 6561
all 6562
all 6563
spec 1730 1 2150
spec 1729 5 6565
spec 6564 51 6566
spec 6550 17 6567
spec 6529 1 6568
spec 1751 1 2150
spec 1750 5 6570
mp 1755 6571 2150
mp 6504 6569 6572
= 5313 70
spec 6493 17 2150
= 1 163
spec 6460 1 6461
refl 70
law 6578
subst 6576 70 5313 6577 6579
mp 6574 6575 6580
intro 6581
mp 6495 6573 6582
mp 1759 6583 2150
subst 942 6490 17 6491 6584
intro 6585
mp 1760 2150 6586
= 70 1482
imp 6588 89
all 6589
imp 6590 89
imp 4865 6591
spec 278 17 6476
spec 6592 5 6593
mp 446 6594 2150
intro 6595
mp 1761 6587 6596
intro 6597
intro 6598
gen 6599
gen 6600
gen 6601
mp 1768 6489 6602
intro 6603
spec 97 5 2150
mp 1740 2150 6605
spec 97 1 2150
mp 97 2150 6607
spec 1732 1 2150
spec 1240 51 6609
spec 6336 1 2150
mp 446 6611 2150
mp 298 6612 2150
mp 753 6610 6613
intro 6614
intro 6615
gen 6616
mp 1743 6608 6617
intro 6618
mp 1746 6606 6619
intro 6620
intro 6621
gen 6622
gen 6623
mp 1752 6604 6624
intro 6625
spec 92 5 2150
subst 1044 5 1 2150 6627
intro 6628
gen 6629
gen 6630
mp 1733 6626 6631
intro 6632
= 59 2176
imp 6634 89
all 6635
imp 6636 89
= 59 899
imp 6638 89
all 6639
imp 6640 89
= 59 2471
imp 6642 89
all 6643
imp 6644 89
= 59 5766
imp 6646 89
all 6647
imp 6648 89
imp 6649 298
imp 6645 6650
all 6651
imp 6652 89
imp 6641 6653
imp 6654 89
imp 6655 89
imp 6637 6656
imp 6657 89
imp 6658 89
all 6659
= 59 2519
imp 6661 89
all 6662
imp 6663 89
imp 6664 1401
all 6665
imp 6666 89
imp 298 6667
imp 6668 89
imp 6669 89
imp 6645 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
spec 1671 2203 2150
spec 6675 1900 6676
= 70 6431
imp 6678 89
all 6679
imp 6680 89
= 268 899
imp 6682 89
all 6683
imp 6684 89
= 268 2176
imp 6686 89
all 6687
imp 6688 89
mp 6655 2150 2150
intro 6690
intro 6691
mp 6657 2150 6692
intro 6693
dne 6694
mp 6652 2150 2150
intro 6696
intro 6697
mp 6654 6695 6698
intro 6699
dne 6700
spec 6651 17 6701
= 1709 1709
spec 6687 394 2150
refl 1709
law 6705
mp 6703 6704 6706
intro 6707
mp 6689 6702 6708
= 1714 1714
spec 6683 142 2150
refl 1714
law 6712
mp 6710 6711 6713
intro 6714
mp 6685 6709 6715
* 142 394
= 268 6717
imp 6718 89
all 6719
imp 6720 89
= 70 6717
imp 6722 89
all 6723
imp 6724 89
imp 1044 1826
imp 1509 6726
imp 942 3533
imp 6226 6728
all 6729
spec 1048 17 2150
spec 6730 5 6731
spec 6727 6431 6732
= 268 5766
imp 6734 89
all 6735
imp 6736 89
= 268 2471
imp 6738 89
all 6739
imp 6740 89
* 394 549
= 59 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 446
imp 6664 6747
= 70 5766
imp 6749 89
all 6750
imp 6751 89
all 6748
imp 6753 89
imp 6752 6754
= 70 2471
imp 6756 89
all 6757
imp 6758 89
imp 6755 89
imp 6760 89
imp 6759 6761
mp 6760 2150 2150
intro 6763
intro 6764
mp 6762 2150 6765
intro 6766
dne 6767
mp 6753 2150 2150
intro 6769
intro 6770
mp 6755 6768 6771
intro 6772
dne 6773
spec 6748 17 6774
mp 6741 6775 2150
mp 6737 6776 2150
mp 272 6733 6777
* 394 542
= 59 6779
imp 6780 89
all 6781
imp 6782 89
* 2276 1
= 6784 1449
imp 6785 89
all 6786
imp 6787 89
imp 942 6788
* 542 17
* 6790 1
= 6791 2323
imp 6792 89
all 6793
imp 6794 89
imp 942 6795
all 6796
spec 1680 127 2150
spec 6797 1 6798
spec 6789 142 6799
= 59 720
imp 6801 89
all 6802
imp 6803 89
imp 6238 1699
imp 6804 6805
all 6806
imp 6807 89
imp 6286 6808
= 1451 549
imp 6810 89
all 6811
imp 6812 89
imp 6809 89
imp 6814 89
imp 6813 6815
mp 6814 2150 2150
intro 6817
intro 6818
mp 6816 2150 6819
intro 6820
dne 6821
mp 6807 2150 2150
intro 6823
intro 6824
mp 6809 6822 6825
intro 6826
dne 6827
spec 6806 1 6828
= 4310 2471
imp 6830 89
all 6831
imp 6832 89
imp 1631 89
= 142 0
imp 6835 89
imp 6788 942
imp 6836 6837
= 394 0
imp 6839 89
imp 6795 942
imp 6840 6841
all 6842
spec 1686 127 2150
spec 6843 1 6844
spec 6838 542 6845
mp 6834 6846 2150
= 1 1482
subst 6848 268 5 2150 3919
mp 6759 2150 2150
intro 6850
intro 6851
mp 6762 2150 6852
intro 6853
dne 6854
subst 6664 5 268 6849 6855
mp 6833 6847 6856
mp 6238 6829 6857
= 4310 5766
imp 6859 89
all 6860
imp 6861 89
spec 6838 394 6845
mp 6834 6863 2150
mp 6752 2150 2150
intro 6865
intro 6866
mp 6755 6768 6867
intro 6868
dne 6869
subst 6746 5 268 6849 6870
mp 6862 6864 6871
mp 1699 6858 6872
mp 398 6800 6873
subst 6783 268 5 2150 6874
mp 6725 6778 6875
mp 6721 2150 6876
intro 6877
gen 6878
mp 1043 6716 6879
intro 6880
dne 6881
mp 6681 2150 6882
intro 6883
gen 6884
mp 6660 6677 6885
intro 6886
dne 6887
mp 1723 2150 6888
intro 6889
= 1 1719
= 1322 0
subst 1205 5 0 2150 3133
spec 49 17 2150
subst 6892 0 5 6893 6894
refl 6459
law 6896
subst 6891 6459 0 6895 6897
spec 102 1 2150
subst 942 0 6459 6898 6899
mp 1723 2150 6900
intro 6901
mp 1024 6890 6902
intro 6903
dne 6904
intro 6905
intro 6906
intro 6907
gen 6908
gen 6909
gen 6910
gen 6911
gen 6912
mp 1731 6633 6913
intro 6914
= 142 208
imp 6916 89
all 6917
spec 213 127 2150
mp 6834 6919 2150
* 161 394
= 6921 1
* 1578 5
* 394 142
* 6924 17
= 6925 1
spec 2456 17 2457
subst 6926 161 1714 6927 2150
* 5 6431
= 1 6925
* 6431 5
* 6717 17
= 6932 1
* 127 2203
* 142 1709
= 6935 1
* 1900 142
spec 5332 142 5338
* 163 142
= 6921 2455
refl 6939
law 6941
subst 6940 163 1900 5343 6942
= 1 6921
spec 5349 142 5350
subst 6944 6939 6934 6945 6942
subst 6936 6939 6937 6943 6946
subst 6936 6937 6929 6938 6947
* 127 1482
* 142 2276
= 6950 1484
refl 6949
law 6952
subst 6951 1482 2203 2458 6953
* 6717 1
* 142 1451
= 6955 6956
spec 4316 142 4317
spec 6957 5 6958
subst 6933 6949 6934 6954 6959
subst 6933 6934 6929 6948 6960
= 6925 5313
spec 2456 127 2457
refl 6923
law 6964
subst 6962 1578 6431 6963 6965
subst 6926 6931 6929 6961 6966
subst 6930 6923 6929 6967 6965
subst 6922 6937 6929 6938 6943
subst 6922 6929 6923 6968 6969
subst 6922 6923 1714 6928 6970
subst 5038 142 208 2150 6971
mp 5023 5036 6972
mp 5021 2150 6973
intro 6974
gen 6975
mp 6918 6920 6976
intro 6977
dne 6978
mp 939 4982 6979
intro 6980
mp 272 2150 6981
intro 6982
gen 6983
mp 1676 2150 6984
intro 6985
dne 6986
intro 6987
intro 6988
gen 6989
gen 6990
gen 6991
mp 1687 6915 6992
intro 6993
* 1578 1
= 6995 161
imp 6996 89
all 6997
imp 6998 89
spec 6997 1 2150
= 6923 1
* 127 70
* 142 163
= 7003 1484
refl 7002
law 7005
subst 7004 70 5 2150 7006
* 1 1719
= 1 7003
= 7003 1
* 127 5313
* 142 1900
= 7012 1
* 1 378
* 5 1578
= 7015 59
spec 4303 17 4304
refl 7014
law 7018
subst 7016 378 1719 7017 7019
* 1322 17
spec 4298 17 4300
* 268 17
* 1482 127
= 7024 1322
refl 7023
law 7026
subst 7025 268 1322 4305 7027
= 1 7024
spec 4312 17 4318
subst 7029 7023 7011 7030 7027
subst 7013 7023 7021 7028 7031
subst 7013 7021 7014 7022 7032
subst 7013 7014 7008 7020 7033
subst 7004 70 5313 6577 7006
subst 7010 7011 7008 7034 7035
subst 7009 7002 7008 7036 7006
* 1719 1
= 6931 1
* 17 1322
= 6934 1
* 5313 127
* 1900 1
* 5 268
= 7043 7044
spec 85 17 4299
spec 7045 127 7046
* 70 127
= 6939 3076
refl 7048
law 7050
subst 7049 70 5313 6577 7051
= 1 6939
all 4312
spec 86 17 2150
spec 7054 1 7055
spec 5335 127 7056
subst 7053 7048 7040 7057 7051
subst 7041 7048 7042 7052 7058
subst 7041 7042 7008 7047 7059
* 17 268
= 6949 268
refl 7061
law 7063
subst 7062 268 1322 4305 7064
* 6431 1
* 127 1484
= 7066 7067
spec 7054 127 7055
spec 7068 1 7069
subst 7039 7061 7040 7065 7070
subst 7039 7040 7008 7060 7071
= 6923 64
refl 1673
law 7074
subst 7073 378 1719 7017 7075
subst 7001 7038 7008 7072 7076
subst 7001 7008 7002 7037 7077
subst 7001 7002 163 7007 7078
mp 1674 7000 7079
intro 7080
mp 6999 2150 7081
intro 7082
gen 7083
mp 941 2150 7084
intro 7085
dne 7086
intro 7087
gen 7088
gen 7089
gen 7090
mp 1681 6994 7091
intro 7092
= 128 127
imp 7094 89
all 7095
imp 7096 89
imp 398 1401
all 7098
imp 7099 89
imp 298 7100
imp 7101 89
imp 7102 89
imp 527 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7097 7108
= 25 142
imp 7110 89
all 7111
imp 7112 89
imp 7113 1666
all 7114
spec 1669 5 2150
spec 7115 5 7116
spec 7109 1 7117
mp 2318 7118 2447
gen 7119
gen 7120
mp 1672 7093 7121
intro 7122
= 25 313
imp 7124 89
all 7125
imp 7126 89
imp 7127 1666
all 7128
all 7129
imp 1669 7130
all 7131
= 25 0
imp 7133 89
all 7134
imp 7135 89
imp 7136 1666
all 7137
all 7138
ind 1669
imp 446 1339
all 7141
imp 7142 89
imp 92 7143
imp 7144 89
imp 7145 89
imp 298 7146
imp 7147 89
spec 1664 1 2150
imp 4080 89
all 7150
imp 7151 89
imp 446 446
imp 298 7153
all 7154
imp 7155 89
imp 7152 7156
imp 7157 89
imp 7158 89
imp 942 7159
imp 7160 89
spec 1337 5 2150
mp 7136 7162 2150
subst 1205 5 0 7163 3133
spec 1347 1 2150
subst 7161 0 5 7164 7165
mp 7148 7149 7166
intro 7167
intro 7168
gen 7169
gen 7170
mp 7139 7140 7171
imp 1363 755
= 1366 17
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 453 7178
imp 7179 89
imp 523 7180
imp 7181 89
imp 7173 7182
imp 7183 89
imp 7184 89
all 7185
spec 1399 1 2150
spec 1398 5 7187
imp 1657 89
all 7189
imp 7190 89
imp 1535 89
all 7192
imp 3300 1666
= 25 542
imp 7195 89
all 7196
imp 7197 89
imp 7198 1666
all 7199
spec 7200 1 2150
spec 7194 17 7201
= 7 591
imp 7203 89
all 7204
imp 7205 89
spec 282 1 2150
spec 281 127 7207
= 128 591
imp 7209 89
all 7210
imp 7211 89
imp 665 201
imp 1637 7213
= 695 17
imp 7215 89
all 7216
imp 7217 89
imp 123 2189
imp 7218 7219
all 7220
spec 140 208 2150
spec 7221 17 7222
spec 7214 313 7223
mp 7181 2150 2150
intro 7225
intro 7226
mp 7183 2150 7227
intro 7228
dne 7229
= 0 17
imp 7231 89
= 2 127
imp 7233 89
all 7234
imp 7235 89
imp 3007 259
imp 112 7237
spec 225 0 2150
spec 7238 17 7239
spec 112 17 2150
mp 7236 7240 7241
refl 0
law 7243
subst 206 0 17 2150 7244
mp 1363 2150 7245
intro 7246
mp 7232 7242 7247
mp 523 7230 7248
mp 453 2150 2150
intro 7250
intro 7251
mp 7179 7249 7252
intro 7253
dne 7254
mp 453 7224 7255
mp 7212 7256 2150
mp 7206 7208 7257
mp 393 7202 7258
imp 1699 1519
all 7260
imp 7261 89
imp 527 7262
imp 7263 89
imp 7264 89
imp 398 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
spec 7268 1 2150
= 17 127
imp 6835 7272
+ 1451 127
= 7274 142
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 1577 7279
imp 7280 89
imp 2115 7281
imp 7282 89
imp 7273 7283
imp 7284 89
imp 1699 298
imp 527 7286
all 7287
imp 7288 89
imp 398 7289
imp 7290 89
imp 7291 89
imp 446 7292
imp 7293 89
imp 7294 7267
imp 7285 7295
= 5 142
imp 6839 7297
+ 6246 17
= 7299 394
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 713 7304
imp 7305 89
imp 2505 7306
imp 7307 89
imp 7298 7308
imp 7309 89
imp 6238 298
imp 446 7311
all 7312
imp 7313 89
imp 1699 7314
imp 7315 89
imp 7316 89
imp 298 7317
imp 7318 89
imp 6238 7286
all 7320
imp 7321 89
imp 398 7322
imp 7323 89
imp 7324 89
imp 1699 7325
imp 7326 89
imp 7319 7327
imp 7310 7328
all 7329
= 542 0
imp 7331 1632
* 549 1
+ 7333 17
= 7334 127
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 1275 7339
imp 7340 89
imp 2584 7341
imp 7342 89
imp 7332 7343
imp 7344 89
imp 6804 298
imp 446 7346
all 7347
imp 7348 89
imp 6238 7349
imp 7350 89
imp 7351 89
imp 298 7352
imp 7353 89
imp 6804 1410
all 7355
imp 7356 89
imp 446 7357
imp 7358 89
imp 7359 89
imp 6238 7360
imp 7361 89
imp 7354 7362
imp 7345 7363
all 7364
all 7365
spec 1662 127 2150
spec 7366 17 7367
spec 7330 5 7368
spec 7296 1 7369
mp 1649 7370 2150
mp 1535 7371 2150
mp 1657 7271 7372
intro 7373
mp 7270 2150 7374
intro 7375
gen 7376
mp 7193 7259 7377
intro 7378
dne 7379
mp 7191 2150 7380
intro 7381
gen 7382
mp 7186 7188 7383
intro 7384
dne 7385
mp 1666 2150 7386
intro 7387
subst 7161 0 5 6893 7165
mp 7148 7149 7389
intro 7390
mp 1666 2150 7391
intro 7392
mp 1024 7388 7393
intro 7394
dne 7395
intro 7396
gen 7397
gen 7398
intro 7399
gen 7400
mp 7132 7172 7401
mp 1670 7123 7402
intro 7403
imp 398 7286
all 7405
imp 7406 89
imp 398 7407
imp 7408 89
imp 7409 89
imp 527 7410
imp 7411 89
imp 7412 7267
imp 1699 1401
all 7414
imp 7415 89
imp 298 7416
imp 7417 89
imp 7418 89
imp 398 7419
imp 7420 89
imp 446 7286
all 7422
imp 7423 89
imp 398 7424
imp 7425 89
imp 7426 89
imp 298 7427
imp 7428 89
imp 7421 7429
all 7430
spec 1421 17 2150
spec 7431 127 7432
spec 7413 1 7433
+ 142 1451
= 1460 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
+ 142 2323
+ 394 6246
= 7443 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7294 7412
imp 7451 7452
+ 394 2335
+ 127 7333
= 7454 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 398 7311
all 7463
imp 7464 89
imp 1699 7465
imp 7466 89
imp 7467 89
imp 527 7468
imp 7469 89
imp 7470 7319
imp 7462 7471
all 7472
+ 142 5355
* 720 1
+ 127 7475
= 7474 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 527 7346
all 7484
imp 7485 89
imp 6238 7486
imp 7487 89
imp 7488 89
imp 446 7489
imp 7490 89
imp 7491 7354
imp 7483 7492
all 7493
all 7494
spec 1540 127 2150
spec 7495 5 7496
spec 7473 17 7497
spec 7453 1 7498
imp 6835 1364
+ 1451 5
= 7501 142
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 1587 7506
imp 7507 89
imp 2115 7508
imp 7509 89
imp 7500 7510
imp 7511 89
+ 17 2323
= 7513 7444
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7512 7520
imp 1023 3259
= 1384 394
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 409 7527
imp 7528 89
imp 255 7529
imp 7530 89
imp 7522 7531
imp 7532 89
+ 542 268
= 1437 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7533 7541
all 7542
spec 1629 17 2150
spec 7543 127 7544
spec 7521 5 7545
mp 1649 7546 2150
mp 7442 7499 7547
mp 1535 7548 2150
mp 1527 7434 7549
intro 7550
intro 7551
gen 7552
gen 7553
gen 7554
gen 7555
mp 1663 7404 7556
intro 7557
imp 1363 206
+ 163 1
= 7560 142
imp 7561 89
imp 1546 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 523 7567
imp 7568 89
imp 7559 7569
imp 7570 89
imp 7571 89
all 7572
= 1349 394
imp 7574 89
imp 453 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 255 7580
imp 7581 89
imp 1564 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
spec 1572 17 2150
spec 7587 5 7588
+ 394 1484
= 1483 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
spec 7595 1 2150
+ 5 70
* 17 0
+ 127 7600
= 7599 7601
spec 1621 0 2150
= 1437 1
+ 163 17
= 7605 1
* 127 0
+ 142 7607
= 1 7608
= 7608 1
add0 127
law 7611
= 7608 143
mul0 17
law 7614
refl 7601
law 7616
subst 7613 7600 0 7615 7617
subst 7610 4132 127 7612 7618
subst 7609 7601 127 7619 7617
= 5 127
imp 1363 7621
+ 268 17
= 7623 142
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 842 7628
imp 7629 89
imp 523 7630
imp 7631 89
imp 7622 7632
imp 7633 89
imp 1631 1023
= 162 394
imp 7636 89
imp 1587 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 389 7642
imp 7643 89
imp 7635 7644
imp 7645 89
imp 1631 3259
+ 1484 5
= 7648 394
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 1546 7653
imp 7654 89
imp 389 7655
imp 7656 89
imp 7647 7657
imp 7658 89
imp 7659 7561
imp 7646 7660
imp 6835 1023
= 7 542
imp 7663 89
all 7664
imp 7665 89
= 2277 542
imp 7667 89
imp 7666 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 2115 7673
imp 7674 89
imp 7662 7675
imp 7676 89
imp 6835 4778
= 7501 542
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 1587 7683
imp 7684 89
imp 2115 7685
imp 7686 89
imp 7678 7687
imp 7688 89
imp 7689 1589
imp 7677 7690
all 7691
= 1547 549
imp 7693 89
imp 1546 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 523 7699
imp 7700 89
imp 1542 7701
imp 7702 89
imp 1363 6239
= 1366 549
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 453 7709
imp 7710 89
imp 523 7711
imp 7712 89
imp 7704 7713
imp 7714 89
= 1349 542
imp 7715 7716
imp 7703 7717
all 7718
all 7719
spec 1617 127 2150
spec 7720 17 7721
spec 7692 1 7722
spec 7661 5 7723
mp 7571 7724 2150
mp 7634 7725 2150
subst 7606 127 7601 7620 7726
+ 5313 5
= 1 7605
= 7605 42
refl 1384
law 7731
subst 7730 70 5313 6577 7732
subst 7729 1384 7728 7733 7732
+ 5 5313
spec 2242 5313 2243
= 1437 25
refl 7599
law 7738
subst 7737 70 5313 6577 7739
subst 7604 7735 7728 7736 7740
subst 7604 7728 1384 7734 7741
subst 7604 1384 7601 7727 7742
mp 7602 7603 7743
intro 7744
mp 1623 7598 7745
intro 7746
mp 7597 2150 7747
intro 7748
gen 7749
mp 7573 7589 7750
intro 7751
dne 7752
intro 7753
gen 7754
gen 7755
gen 7756
mp 1630 7558 7757
intro 7758
imp 1631 1363
+ 1578 1
= 7761 394
imp 7762 89
imp 1587 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 389 7768
imp 7769 89
imp 7760 7770
imp 7771 89
imp 7659 1551
imp 7772 7773
imp 389 7774
imp 7689 1592
imp 7677 7776
imp 2115 7777
all 7778
imp 7716 89
imp 453 7780
imp 7781 89
imp 7715 7782
imp 7703 7783
imp 523 7784
all 7785
all 7786
spec 1611 127 2150
spec 7787 17 7788
spec 7779 5 7789
spec 7775 1 7790
mp 523 7791 7248
mp 1558 7792 2150
mp 1377 7793 2150
mp 1350 2150 2150
intro 7795
intro 7796
mp 1352 7794 7797
intro 7798
dne 7799
mp 1350 2150 7800
intro 7801
= 475 1
mp 1365 2150 2150
intro 7804
intro 7805
mp 1376 2150 7806
intro 7807
dne 7808
mp 1363 7809 2150
spec 3 1 2150
= 475 13
= 378 1
* 0 5
spec 49 5 2150
= 378 5313
subst 7816 17 0 2150 6469
subst 7813 7814 0 7815 7817
refl 1349
law 7819
subst 7812 69 0 7818 7820
subst 7803 2 1 7811 7821
subst 7803 1 127 7810 7822
mp 1350 2150 7823
intro 7824
mp 1682 7802 7825
intro 7826
dne 7827
intro 7828
intro 7829
gen 7830
gen 7831
gen 7832
gen 7833
mp 1618 7759 7834
intro 7835
mp 1555 2150 2150
intro 7837
intro 7838
mp 1557 2150 7839
intro 7840
dne 7841
mp 523 7842 2150
= 475 142
imp 7844 89
imp 1637 7845
imp 7846 89
= 1638 394
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 1637 7852
imp 7853 89
imp 1577 7849
imp 7855 89
+ 6924 1
= 7857 542
imp 7858 89
imp 7666 7859
imp 7860 89
imp 1632 89
imp 1939 7862
+ 1578 5
= 7864 394
imp 7865 89
imp 541 7866
imp 7867 89
= 695 542
imp 7869 89
all 7870
imp 7871 89
+ 6924 17
= 7873 542
imp 7874 89
imp 7872 7875
imp 7876 89
+ 1449 1
= 7878 542
imp 7879 89
imp 7666 7880
imp 7881 89
= 142 5
imp 7883 1595
imp 7884 89
imp 7882 7885
imp 7877 7886
= 592 549
imp 7888 89
all 7889
imp 7890 89
* 542 394
+ 7892 127
= 7893 549
imp 7894 89
imp 7891 7895
imp 7896 89
= 7 549
imp 7898 89
all 7899
imp 7900 89
+ 2323 1
= 7902 549
imp 7903 89
imp 7901 7904
imp 7905 89
= 394 5
imp 1939 89
imp 7907 7908
imp 7909 89
imp 7906 7910
imp 7897 7911
all 7912
= 695 720
imp 7914 89
all 7915
imp 7916 89
* 549 542
+ 7918 17
= 7919 720
imp 7920 89
imp 7917 7921
imp 7922 89
= 7 720
imp 7924 89
all 7925
imp 7926 89
+ 2335 1
= 7928 720
imp 7929 89
imp 7927 7930
imp 7931 89
= 542 5
imp 7933 1595
imp 7934 89
imp 7932 7935
imp 7923 7936
all 7937
all 7938
= 695 825
imp 7940 89
all 7941
imp 7942 89
+ 3741 17
= 7944 825
imp 7945 89
imp 7943 7946
imp 7947 89
= 7 825
imp 7949 89
all 7950
imp 7951 89
+ 5355 1
= 7953 825
imp 7954 89
imp 7952 7955
imp 7956 89
imp 7957 1597
imp 7948 7958
all 7959
all 7960
all 7961
= 1579 1908
imp 7963 89
imp 1577 7964
imp 7965 89
= 1588 1908
imp 7967 89
imp 1587 7968
imp 7969 89
imp 7970 1597
imp 7966 7971
all 7972
all 7973
all 7974
all 7975
spec 1604 394 2150
spec 7976 142 7977
spec 7962 127 7978
spec 7939 5 7979
spec 7913 1 7980
spec 7887 17 7981
mp 7868 7982 2150
mp 7856 7983 2150
mp 1632 2150 2150
intro 7985
intro 7986
mp 7863 7984 7987
intro 7988
dne 7989
subst 7861 5 17 7990 2150
intro 7991
mp 1577 2150 2150
mp 7848 7993 2150
intro 7994
mp 7856 7992 7995
mp 1583 2150 7996
intro 7997
gen 7998
mp 7850 2150 7999
intro 8000
dne 8001
intro 8002
mp 7851 2150 2150
intro 8004
intro 8005
mp 7853 2150 8006
intro 8007
dne 8008
mp 7851 8003 8009
intro 8010
mp 1637 2150 2150
intro 8012
intro 8013
mp 7853 2150 8014
intro 8015
dne 8016
mp 1637 8011 8017
intro 8018
imp 1631 7297
imp 389 7854
imp 8021 89
imp 8020 8022
mp 8021 2150 2150
intro 8024
intro 8025
mp 8023 2150 8026
intro 8027
dne 8028
mp 389 8029 2150
mp 7854 8019 8030
intro 8031
mp 1548 2150 2150
intro 8033
intro 8034
mp 1550 2150 8035
intro 8036
dne 8037
mp 1548 8032 8038
intro 8039
mp 1546 2150 2150
intro 8041
intro 8042
mp 1550 2150 8043
intro 8044
dne 8045
mp 1546 8040 8046
intro 8047
mp 1551 8048 2150
mp 7847 2150 8049
intro 8050
gen 8051
mp 1553 7843 8052
intro 8053
dne 8054
intro 8055
intro 8056
intro 8057
gen 8058
gen 8059
gen 8060
gen 8061
mp 1612 7836 8062
intro 8063
= 394 208
imp 8065 89
all 8066
spec 367 142 2150
= 246 313
imp 8069 89
all 8070
imp 8071 89
= 246 591
imp 8073 89
all 8074
imp 8075 89
imp 2199 259
imp 8076 8077
spec 2435 183 2436
spec 8078 142 8079
imp 112 250
spec 190 0 2150
spec 8081 17 8082
mp 7236 8083 7241
mp 8072 8080 8084
intro 7993
intro 8086
mp 1582 2150 8087
intro 8088
dne 8089
mp 1577 8085 8090
mp 2115 8068 8091
= 142 17
imp 1593 89
imp 8093 8094
imp 8095 89
= 592 6
imp 8097 89
all 8098
imp 8099 89
* 208 142
+ 8101 127
= 8102 542
imp 8103 89
imp 8100 8104
imp 8105 89
* 208 17
+ 8107 5
= 8108 542
imp 8109 89
imp 188 8110
imp 8111 89
= 128 394
imp 8113 89
all 8114
imp 8115 89
= 2904 5
imp 8117 89
all 8118
imp 8119 89
imp 3189 4880
imp 8120 8121
spec 229 142 2150
spec 8122 17 8123
= 695 183
imp 8125 89
all 8126
imp 8127 89
* 6 127
+ 8129 17
= 8130 549
+ 58 142
= 8132 549
imp 8133 393
imp 8131 8134
imp 8128 8135
= 592 313
imp 8137 89
all 8138
imp 8139 89
* 183 5
+ 8141 127
= 8142 720
* 183 1
+ 8144 394
= 8145 720
imp 8146 219
imp 8143 8147
imp 8140 8148
all 8149
= 2506 591
imp 8151 89
all 8152
imp 8153 89
+ 3665 142
= 8155 825
= 617 825
imp 8157 219
imp 8156 8158
imp 8154 8159
all 8160
all 8161
= 599 1908
= 602 1908
imp 8164 219
imp 8163 8165
imp 597 8166
all 8167
all 8168
all 8169
= 599 2393
= 602 2393
imp 8172 219
imp 8171 8173
imp 597 8174
all 8175
all 8176
all 8177
all 8178
spec 611 542 2150
spec 8179 1 8180
spec 8170 5 8181
spec 8162 127 8182
spec 8150 17 8183
spec 8136 142 8184
mp 188 8185 2150
mp 8109 8186 2150
mp 8103 8187 2150
mp 3392 8124 8188
= 2506 183
imp 8190 89
all 8191
imp 8192 89
* 6 394
+ 8194 142
= 8195 549
+ 58 17
= 8197 549
imp 8198 3189
imp 8196 8199
imp 8193 8200
= 2585 313
imp 8202 89
all 8203
imp 8204 89
+ 8141 394
= 8206 720
+ 8144 127
= 8208 720
imp 8209 219
imp 8207 8210
imp 8205 8211
all 8212
= 2649 591
imp 8214 89
all 8215
imp 8216 89
+ 3665 542
= 8218 825
imp 8219 8158
imp 8217 8220
all 8221
all 8222
spec 8170 127 8181
spec 8223 5 8224
spec 8213 142 8225
spec 8201 17 8226
mp 8100 8227 2150
mp 8103 8228 2150
mp 8109 8229 2150
mp 8116 8189 8230
mp 8093 2150 8231
+ 8101 5
= 8102 8233
+ 1 142
= 8235 42
imp 8236 8093
= 4375 13
imp 8238 7907
all 8239
spec 46 127 2150
spec 8240 5 8241
spec 8237 8101 8242
= 8195 1
= 8130 8197
refl 142
law 8246
subst 4778 142 17 8231 8247
refl 8108
law 8249
subst 8245 17 142 8248 8250
= 1 8130
subst 8252 8108 542 2150 8250
subst 5402 8108 8233 8251 8253
subst 8244 542 8233 8254 2150
mp 8234 8243 8255
mp 1593 8232 8256
intro 8257
intro 8258
mp 8109 2150 2150
intro 8260
intro 8261
mp 8111 2150 8262
intro 8263
dne 8264
mp 8109 8259 8265
intro 8266
mp 188 2150 2150
intro 8268
intro 8269
mp 8111 2150 8270
intro 8271
dne 8272
mp 188 8267 8273
intro 8274
+ 1322 17
= 8276 549
imp 8277 89
imp 2189 8278
imp 8279 89
subst 8280 394 208 2150 2150
mp 8112 8275 8281
intro 8282
mp 8103 2150 2150
intro 8284
intro 8285
mp 8105 2150 8286
intro 8287
dne 8288
mp 8103 8283 8289
intro 8290
mp 8100 2150 2150
intro 8292
intro 8293
mp 8105 2150 8294
intro 8295
dne 8296
mp 8100 8291 8297
intro 8298
= 2506 5
imp 8300 89
all 8301
imp 8302 89
+ 2455 142
= 8304 549
imp 8305 89
imp 8303 8306
imp 8307 89
subst 8308 394 208 2150 2150
mp 8106 8299 8309
mp 8096 2150 8310
intro 8311
gen 8312
mp 8067 8092 8313
intro 8314
dne 8315
intro 8316
intro 8317
gen 8318
gen 8319
gen 8320
gen 8321
gen 8322
gen 8323
mp 1605 8064 8324
intro 8325
= 1349 142
imp 8327 89
imp 453 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 259 8336
spec 1361 5 2150
spec 8337 1 8338
spec 7238 1 7239
spec 112 1 2150
mp 112 8340 8341
subst 206 0 1 2150 7244
mp 206 2150 8343
intro 8344
mp 3007 8342 8345
mp 259 8339 8346
imp 7573 89
imp 1631 206
imp 1592 89
all 8350
imp 8351 89
imp 389 8352
imp 8353 89
imp 8349 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
spec 8357 5 2150
imp 1551 7772
imp 1592 7677
all 8362
imp 7782 7703
all 8364
all 8365
spec 1562 127 2150
spec 8366 17 8367
spec 8363 5 8368
spec 8361 1 8369
mp 1353 8370 2150
mp 1558 8360 8371
intro 8372
mp 8359 2150 8373
intro 8374
gen 8375
mp 1355 2150 8376
intro 8377
dne 8378
mp 8348 2150 8379
intro 8380
gen 8381
mp 1358 8347 8382
intro 8383
dne 8384
mp 1571 2150 8385
intro 8386
= 0 0
imp 206 8388
* 5 0
+ 8390 1
= 8391 17
imp 8392 89
imp 409 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 259 8398
imp 8399 89
imp 8389 8400
imp 8401 89
spec 1569 0 2150
intro 7244
mp 8389 2150 8404
mp 259 3010 2150
mp 3006 8406 3019
intro 8407
dne 8408
intro 8409
mp 8399 8405 8410
intro 8411
mp 8402 8403 8412
intro 8413
mp 1571 2150 8414
intro 8415
mp 207 8387 8416
intro 8417
dne 8418
gen 8419
gen 8420
mp 1573 8326 8421
intro 8422
spec 3008 17 3009
= 246 183
imp 8425 89
all 8426
imp 8427 89
imp 201 259
imp 8428 8429
spec 2435 208 2436
spec 8430 17 8431
spec 8081 1 8082
mp 112 8433 8341
mp 250 8432 8434
mp 1352 2150 7252
intro 8436
dne 8437
mp 453 8435 8438
mp 523 8424 8439
subst 1364 17 0 2150 6026
mp 7231 8440 8441
intro 8442
dne 8443
intro 8444
mp 1542 2150 8445
spec 1552 1 2150
mp 1353 8447 2150
intro 8448
intro 8449
mp 1555 8446 8450
intro 8451
intro 8452
gen 8453
gen 8454
gen 8455
gen 8456
mp 1563 8423 8457
intro 8458
+ 127 69
+ 0 70
= 8460 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
spec 1447 1 2150
spec 1446 5 8469
+ 142 69
= 8471 8461
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
+ 142 70
= 8460 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
+ 142 163
+ 394 268
= 8487 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
+ 394 163
+ 17 268
= 8496 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
= 8487 8497
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 8504 8511
imp 8495 8512
+ 394 1482
= 8514 1494
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
= 8514 1485
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 1492 8528
imp 8521 8529
all 8530
spec 1480 1 2150
spec 1479 5 8532
spec 8531 17 8533
spec 8513 0 8534
+ 127 70
= 8471 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
= 1437 8488
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8504 8550
spec 1504 1 2150
spec 1503 17 8552
spec 8551 5 8553
= 70 394
imp 8555 89
all 8556
imp 8557 89
+ 394 2323
+ 17 6246
= 8559 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 8504
imp 8558 8568
= 268 542
imp 8570 89
all 8571
imp 8572 89
+ 127 2335
+ 17 7333
= 8574 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 1492
imp 8573 8583
all 8584
spec 1514 1 2150
spec 1513 127 8586
spec 8585 17 8587
spec 8569 5 8588
mp 1524 2150 2150
intro 8590
intro 8591
mp 1526 2150 8592
intro 8593
dne 8594
mp 527 2150 2150
intro 8596
intro 8597
mp 1523 8595 8598
intro 8599
dne 8600
mp 527 8589 8601
mp 1459 8602 2150
mp 8543 8554 8603
mp 8486 8535 8604
spec 1517 1 2150
spec 1516 17 8606
mp 1526 2150 5689
intro 8608
dne 8609
mp 446 8607 8610
mp 8478 8605 8611
mp 8468 8470 8612
mp 298 2150 8613
mp 527 2150 8601
imp 1699 446
imp 398 8616
all 8617
imp 8618 89
imp 8558 8619
imp 8620 89
imp 8621 89
imp 4865 8622
mp 8621 2150 2150
intro 8624
intro 8625
mp 8623 2150 8626
intro 8627
dne 8628
mp 8618 2150 2150
intro 8630
intro 8631
mp 8620 8629 8632
intro 8633
dne 8634
spec 8617 1 8635
+ 394 69
= 8637 8461
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
spec 1446 127 8469
= 8637 8479
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
+ 542 163
= 8653 8488
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
= 8653 8497
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8504 8667
imp 8660 8668
+ 549 1482
= 8670 1494
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
= 8670 1485
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 1492 8684
imp 8677 8685
all 8686
spec 1479 127 8532
spec 8687 17 8688
spec 8669 0 8689
+ 394 70
= 8471 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
spec 8551 127 8553
= 7454 8575
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 8504
imp 4846 8707
+ 127 5355
+ 17 7475
= 8709 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 1492
imp 4852 8718
all 8719
spec 1513 142 8586
spec 8720 17 8721
spec 8708 127 8722
mp 398 8723 2150
+ 142 6246
= 8559 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
+ 542 2335
= 8733 8575
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
+ 17 2335
+ 542 7333
= 8741 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8740 8749
+ 17 5355
= 8751 7476
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8717 8758
all 8759
spec 1504 142 2150
spec 8760 127 8761
spec 8750 17 8762
mp 8732 8763 2150
mp 7451 8724 8764
mp 8698 8699 8765
mp 8652 8690 8766
mp 446 8607 2150
mp 8478 8767 8768
mp 8644 8645 8769
mp 527 8636 8770
mp 398 8771 2150
intro 8772
intro 8773
gen 8774
mp 1529 8615 8775
intro 8776
mp 1532 8614 8777
intro 8778
intro 8779
intro 8780
gen 8781
gen 8782
gen 8783
gen 8784
mp 1541 8459 8785
intro 8786
+ 0 1484
= 1483 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
+ 17 7607
= 8796 1438
imp 8797 89
all 8798
imp 8799 89
spec 8793 0 2150
+ 5 7600
= 8802 8461
spec 8798 1 2150
= 8796 1
= 163 1
+ 0 163
= 1 8807
= 8807 1
+ 0 5313
spec 3 5313 2150
= 8807 2
refl 8461
law 8813
subst 8812 70 5313 6577 8814
subst 8809 8810 5313 8811 8815
subst 8808 8461 5313 8816 8814
subst 8806 5313 8461 8817 6577
subst 6576 70 5 2150 6579
subst 1594 70 8461 8818 8819
= 8796 25
refl 8802
law 8822
subst 8821 7600 0 7615 8823
subst 8805 2248 5 2254 8824
subst 8805 5 8461 8820 8825
mp 8803 8804 8826
intro 8827
mp 8800 8801 8828
intro 8829
mp 8795 2150 8830
intro 8831
gen 8832
mp 941 2150 8833
intro 8834
dne 8835
intro 8836
gen 8837
gen 8838
mp 1518 8787 8839
intro 8840
+ 127 6246
= 7443 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
+ 142 7333
= 7454 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
+ 542 5355
+ 394 7475
= 8858 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
* 549 378
+ 394 8867
= 8868 8850
imp 8869 89
all 8870
imp 8871 89
spec 8864 69 2150
* 542 69
+ 142 8874
* 542 70
+ 127 8876
= 8875 8877
spec 8870 70 2150
= 8868 1
* 6790 5
+ 142 8881
* 3700 17
+ 394 8883
= 8884 1
+ 394 6790
= 8886 1
= 7443 1
+ 127 6791
* 3700 5
+ 142 8890
= 8891 1
* 1 6017
+ 8893 127
* 549 163
+ 142 8895
= 1 8896
= 8896 1
+ 127 8893
= 143 8235
spec 15 127 2150
spec 8900 8893 8901
= 8896 143
= 8895 1
* 542 5313
* 549 1900
= 8906 1
* 1 6790
* 5 3700
= 8909 59
= 7333 4192
spec 66 542 2150
spec 8911 17 8912
refl 8908
law 8914
subst 8910 6790 6017 8913 8915
* 4172 17
* 860 1
* 5 7333
= 8918 8919
spec 85 542 4299
spec 8920 17 8921
* 6246 17
* 2335 127
= 8924 1322
spec 8911 1 8912
refl 8923
law 8927
subst 8925 6246 4172 8926 8928
= 1 8924
* 2335 1
* 549 59
= 8931 8932
* 5355 1
* 720 59
= 8934 8935
all 8936
spec 86 542 2150
spec 8937 1 8938
spec 8933 17 8939
subst 8930 8923 8905 8940 8928
subst 8907 8923 8917 8929 8941
subst 8907 8917 8908 8922 8942
subst 8907 8908 8893 8916 8943
= 8895 7333
refl 8876
law 8946
subst 8945 70 5313 6577 8947
subst 8904 8905 8893 8944 8948
refl 8877
law 8950
subst 8903 8876 8893 8949 8951
subst 8898 8899 8894 8902 8952
subst 8897 8877 8894 8953 8951
= 8891 143
= 8890 1
* 6017 1
* 5842 5
= 8958 1
* 17 4172
* 127 860
= 8961 1
* 5313 542
spec 7045 542 7046
* 70 542
* 163 549
= 8966 4192
refl 8965
law 8968
subst 8967 70 5313 6577 8969
= 1 8966
spec 5335 542 7056
subst 8971 8965 8960 8972 8969
subst 8962 8965 8963 8970 8973
subst 8962 8963 8893 8964 8974
* 17 6246
* 127 2335
= 8977 268
refl 8976
law 8979
subst 8978 6246 4172 8926 8980
* 5842 1
* 127 7333
= 8982 8983
spec 7054 542 7055
spec 8984 1 8985
subst 8959 8976 8960 8981 8986
subst 8959 8960 8893 8975 8987
= 8890 64
refl 6791
law 8990
subst 8989 6790 6017 8913 8991
subst 8956 8957 8893 8988 8992
refl 8889
law 8994
subst 8955 6791 8893 8993 8995
subst 8892 8899 8894 8902 8996
subst 8892 8894 8877 8954 8997
+ 142 64
= 7443 8999
= 1 3700
refl 6790
law 9002
subst 9001 6790 394 2150 9003
refl 1452
law 9005
subst 9000 394 6790 9004 9006
subst 8888 8889 8877 8998 9007
subst 8887 1452 8877 9008 2150
+ 394 5313
= 8884 9010
refl 8882
law 9012
subst 9011 6790 394 2150 9013
subst 8885 1450 8877 9009 9014
* 5 6017
+ 9016 142
= 1 8884
+ 142 9016
spec 4376 9016 4377
= 8884 2872
= 8883 1
* 6017 5
* 5842 17
= 9024 1
* 17 963
* 17 549
* 127 9027
= 9028 1
* 6459 542
= 7038 7061
spec 5336 17 5337
spec 9031 542 9032
* 69 542
* 378 549
= 9035 4192
refl 9034
law 9037
subst 9036 69 6459 6462 9038
= 1 9035
= 1673 7002
spec 7054 5 7055
spec 9041 542 9042
subst 9040 9034 9026 9043 9038
subst 9029 9034 9030 9039 9044
subst 9029 9030 9016 9033 9045
* 17 2323
* 127 5046
= 9048 268
spec 8911 5 8912
refl 9047
law 9051
subst 9049 2323 963 9050 9052
spec 8984 5 8985
subst 9025 9047 9026 9053 9054
subst 9025 9026 9016 9046 9055
= 8883 5313
refl 8881
law 9058
subst 9057 6790 6017 8913 9059
subst 9022 9023 9016 9056 9060
subst 9021 8881 9016 9061 9013
subst 8885 9019 9017 9020 9062
subst 9018 8882 9017 9063 9013
= 8868 2872
= 8867 1
* 542 6459
* 549 1719
= 9068 1
* 5 6790
* 17 3700
= 9071 70
refl 9070
law 9073
subst 9072 6790 6017 8913 9074
* 963 17
* 9027 1
* 17 7333
= 9077 9078
spec 5336 542 5337
spec 9079 17 9080
* 2323 17
* 5046 127
= 9083 1322
refl 9082
law 9085
subst 9084 2323 963 9050 9086
= 1 9083
* 5046 1
* 549 70
= 9089 9090
spec 8937 5 8938
spec 9091 17 9092
subst 9088 9082 9067 9093 9086
subst 9069 9082 9076 9087 9094
subst 9069 9076 9070 9081 9095
subst 9069 9070 9016 9075 9096
= 8867 7333
refl 8874
law 9099
subst 9098 69 6459 6462 9100
subst 9066 9067 9016 9097 9101
refl 8875
law 9103
subst 9065 8874 9016 9102 9104
subst 8880 9019 9017 9020 9105
subst 8880 9017 8882 9064 9106
subst 8880 8882 8877 9015 9107
mp 8878 8879 9108
intro 9109
mp 8872 8873 9110
intro 9111
mp 8866 2150 9112
intro 9113
gen 9114
mp 1455 2150 9115
intro 9116
dne 9117
mp 8857 2150 9118
intro 9119
gen 9120
mp 1458 2150 9121
intro 9122
dne 9123
mp 8849 2150 9124
intro 9125
gen 9126
mp 1508 2150 9127
intro 9128
dne 9129
intro 9130
intro 9131
gen 9132
gen 9133
gen 9134
gen 9135
mp 1515 8841 9136
intro 9137
spec 7449 1 2150
= 1485 1483
spec 7437 5 2150
+ 142 2276
= 1 9142
refl 1483
law 9144
subst 9143 1483 1485 2150 9145
mp 9140 9141 9146
intro 9147
mp 7439 9139 9148
intro 9149
mp 7451 2150 9150
intro 9151
gen 9152
mp 1488 2150 9153
intro 9154
dne 9155
mp 7442 2150 9156
intro 9157
gen 9158
mp 1491 2150 9159
intro 9160
dne 9161
intro 9162
gen 9163
gen 9164
gen 9165
mp 1505 9138 9166
intro 9167
= 8559 8842
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
= 8733 8850
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
+ 549 5355
= 9183 8859
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
* 825 5
+ 720 9191
+ 542 5360
= 9192 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
* 720 148
+ 549 9201
= 9202 8859
imp 9203 89
all 9204
imp 9205 89
spec 9198 150 2150
* 549 150
+ 542 9208
* 549 25
+ 142 9210
= 9209 9211
spec 9204 25 2150
= 9202 1
+ 542 3700
+ 9215 2335
* 720 142
+ 549 9217
* 720 17
+ 9218 9219
= 9220 1
+ 394 5046
+ 9222 2335
+ 542 3741
+ 9224 9219
= 9225 1
+ 7454 5046
+ 542 9219
+ 9228 3741
= 9229 1
+ 8850 5046
+ 394 5355
+ 9232 3741
= 9233 1
+ 9027 142
+ 4192 9235
* 720 150
+ 394 9237
= 1 9238
= 9238 1
+ 4192 9027
+ 142 9241
+ 1276 2790
+ 394 9243
= 9244 1
+ 142 9027
+ 4192 9246
+ 394 2790
+ 1276 9248
+ 1276 1
= 9249 9250
spec 4376 9027 4377
refl 9247
law 9253
subst 9251 9246 9235 9252 9254
+ 394 9250
+ 1276 2872
= 9256 9257
spec 4388 4192 4389
spec 9258 9027 9259
subst 9245 9247 9236 9255 9260
= 9238 2872
= 9237 1
* 549 42
+ 5 127
* 720 9265
= 9266 1
+ 7333 5046
+ 5355 3741
= 9269 1
+ 4192 5046
+ 1276 3741
= 9272 9250
* 1 720
= 7475 9274
spec 66 549 2150
spec 9275 17 9276
refl 9271
law 9278
subst 9273 5046 9027 9277 9279
+ 1 3741
= 9269 9281
spec 9275 1 9276
refl 9268
law 9284
subst 9282 7333 4192 9283 9285
subst 9270 9271 9241 9280 9286
* 720 8
+ 5355 7475
= 9288 9289
* 825 8
+ 9191 5360
= 9291 9292
all 9293
spec 74 549 2150
spec 9294 1 9295
spec 9290 17 9296
subst 9267 9268 9241 9287 9297
= 9237 7475
spec 4396 1 4397
refl 9210
law 9301
subst 9299 25 42 9300 9302
subst 9263 9264 9241 9298 9303
refl 9211
law 9305
subst 9262 9210 9241 9304 9306
subst 9240 9242 9236 9261 9307
subst 9239 9211 9236 9308 9306
+ 4192 142
+ 9310 9027
+ 1276 394
+ 9312 2790
= 9313 1
+ 9312 1
= 9315 9257
+ 5326 5
+ 9317 1
+ 5326 8
= 9318 9319
all 9320
spec 23 4192 2150
spec 9321 142 9322
spec 9316 9027 9323
subst 9314 9247 9236 9255 9324
+ 9310 5046
+ 9312 3741
= 9327 9315
refl 9326
law 9329
subst 9328 5046 9027 9277 9330
= 9233 9281
= 9232 1
+ 142 4192
spec 4376 4192 4377
= 9232 2872
refl 8850
law 9337
subst 9336 7333 4192 9283 9338
subst 9333 9334 9310 9335 9339
refl 9231
law 9341
subst 9332 8850 9310 9340 9342
subst 9234 9326 9311 9331 9343
subst 9234 9311 9236 9325 9344
subst 9234 9236 9211 9309 9345
= 9229 9281
refl 9227
law 9348
subst 9347 7454 8850 2150 9349
subst 9230 9231 9211 9346 9350
+ 9027 394
+ 860 9352
= 1 9229
+ 860 394
+ 9355 9027
+ 5042 542
+ 9357 2790
= 9358 1
+ 394 9027
+ 860 9360
+ 542 2790
+ 5042 9362
+ 5042 1
= 9363 9364
+ 1 542
= 2904 9366
spec 15 394 2150
spec 9367 9027 9368
refl 9361
law 9370
subst 9365 9360 9352 9369 9371
+ 9357 1
+ 5042 2904
= 9373 9374
+ 2821 5
+ 9376 1
+ 2821 8
= 9377 9378
all 9379
spec 23 860 2150
spec 9380 394 9381
spec 9375 9027 9382
subst 9359 9361 9353 9372 9383
+ 9355 5046
+ 9357 3741
= 9386 9373
refl 9385
law 9388
subst 9387 5046 9027 9277 9389
= 9228 1
+ 394 860
spec 9367 860 9368
= 9228 2904
spec 9275 5 9276
refl 7454
law 9396
subst 9394 2335 860 9395 9397
subst 9391 9392 9355 9393 9398
subst 9347 7454 9355 9399 9349
subst 9230 9385 9356 9390 9400
subst 9230 9356 9353 9384 9401
subst 9354 9227 9353 9402 9349
+ 9352 860
+ 2790 542
+ 9405 5042
= 9406 1
+ 9027 9355
+ 2790 9364
+ 2790 1
+ 5042 9410
= 9409 9411
+ 5322 8
+ 5322 1
+ 5 9414
= 9413 9415
all 9416
spec 34 9027 2150
spec 9417 860 9418
spec 9412 394 9419
+ 9027 9392
+ 542 5042
+ 2790 9422
= 9423 9410
refl 9421
law 9425
subst 9424 9392 9355 9393 9426
+ 9405 1
+ 2790 2904
= 9428 9429
+ 5322 5
+ 9431 1
= 9432 9413
all 9433
spec 23 9027 2150
spec 9434 394 9435
spec 9430 860 9436
subst 9407 9421 9408 9427 9437
subst 9407 9408 9353 9420 9438
+ 9352 2335
+ 9405 9219
= 9441 9428
refl 9440
law 9443
subst 9442 2335 860 9395 9444
+ 1 9219
= 9225 9446
= 9224 1
= 9224 2904
refl 9222
law 9450
subst 9449 5046 9027 9277 9451
subst 9448 9360 9352 9369 9452
refl 9223
law 9454
subst 9447 9222 9352 9453 9455
subst 9226 9440 9404 9445 9456
subst 9226 9404 9353 9439 9457
subst 9226 9353 9227 9403 9458
subst 9226 9227 9211 9351 9459
= 9220 9446
refl 9216
law 9462
subst 9461 9215 9222 2150 9463
subst 9221 9223 9211 9460 9464
+ 5842 542
+ 860 9466
= 1 9220
+ 9466 860
* 142 720
+ 9470 549
+ 9471 5042
= 9472 1
+ 860 542
+ 5842 9474
+ 9470 9364
+ 9470 1
+ 5042 9477
= 9476 9478
* 394 825
+ 9480 8
+ 9480 1
+ 5 9482
= 9481 9483
all 9484
spec 34 5842 2150
spec 9485 860 9486
spec 9479 542 9487
+ 542 860
+ 5842 9489
+ 549 5042
+ 9470 9491
= 9492 9477
+ 1 549
= 2947 9494
spec 15 542 2150
spec 9495 860 9496
refl 9490
law 9498
subst 9493 9489 9474 9497 9499
+ 9471 1
+ 9470 2947
= 9501 9502
+ 9480 5
+ 9504 1
= 9505 9481
all 9506
spec 23 5842 2150
spec 9507 542 9508
spec 9503 860 9509
subst 9473 9490 9475 9500 9510
subst 9473 9475 9467 9488 9511
+ 9466 2335
+ 9471 9219
= 9514 9501
refl 9513
law 9516
subst 9515 2335 860 9395 9517
= 9218 1
+ 542 5842
spec 9495 5842 9496
= 9218 2947
spec 9275 127 9276
refl 9215
law 9524
subst 9522 3700 5842 9523 9525
subst 9519 9520 9466 9521 9526
subst 9461 9215 9466 9527 9463
subst 9221 9513 9469 9518 9528
subst 9221 9469 9467 9512 9529
subst 9468 9216 9467 9530 9463
+ 860 5842
+ 542 9532
+ 5042 9470
+ 549 9534
= 9535 1
+ 860 9520
+ 549 9470
+ 5042 9538
= 9539 9364
refl 9537
law 9541
subst 9540 9520 9466 9521 9542
+ 549 9364
+ 5042 2947
= 9544 9545
+ 720 8
+ 720 1
+ 5 9548
= 9547 9549
all 9550
spec 34 542 2150
spec 9551 860 9552
spec 9546 5842 9553
subst 9536 9537 9467 9543 9554
= 9202 2947
= 9201 1
* 549 9265
* 720 4362
= 9559 1
+ 2335 3700
+ 9219 9217
= 9562 1
+ 860 3700
+ 5042 9217
= 9565 9364
refl 9564
law 9567
subst 9566 3700 5842 9523 9568
+ 1 9217
= 9562 9570
refl 9561
law 9572
subst 9571 2335 860 9395 9573
subst 9563 9564 9532 9569 9574
* 720 25
+ 9219 7475
= 9576 9577
spec 9294 5 9295
spec 9578 127 9579
subst 9560 9561 9532 9575 9580
= 9201 7475
spec 8900 5 8901
refl 9208
law 9584
subst 9582 150 9265 9583 9585
subst 9557 9558 9532 9581 9586
refl 9209
law 9588
subst 9556 9208 9532 9587 9589
subst 9214 9533 9467 9555 9590
subst 9214 9467 9216 9531 9591
subst 9214 9216 9211 9465 9592
mp 9212 9213 9593
intro 9594
mp 9206 9207 9595
intro 9596
mp 9200 2150 9597
intro 9598
gen 9599
mp 8853 2150 9600
intro 9601
dne 9602
mp 9190 2150 9603
intro 9604
gen 9605
mp 8856 2150 9606
intro 9607
dne 9608
mp 9182 2150 9609
intro 9610
gen 9611
mp 1455 2150 9612
intro 9613
dne 9614
mp 9175 2150 9615
intro 9616
gen 9617
mp 1458 2150 9618
intro 9619
dne 9620
intro 9621
intro 9622
gen 9623
gen 9624
gen 9625
gen 9626
mp 1481 9168 9627
intro 9628
+ 127 161
= 1484 9630
imp 9631 89
all 9632
imp 9633 89
= 1484 161
imp 9635 89
all 9636
imp 9637 89
= 1451 4447
imp 9639 89
all 9640
imp 9641 89
imp 4981 89
imp 9642 9643
imp 3533 9644
= 6246 18
imp 9646 89
all 9647
imp 9648 89
imp 9649 6254
imp 6259 9650
all 9651
spec 1435 127 2150
spec 9652 17 9653
spec 9645 163 9654
= 163 163
spec 9636 5 2150
refl 163
law 9658
mp 9656 9657 9659
intro 9660
mp 9638 9655 9661
= 268 1437
spec 9632 1 2150
= 1 9630
refl 1437
law 9666
subst 9665 1437 1438 2150 9667
+ 0 1482
= 1 9669
= 9669 1
+ 0 1322
spec 3 1322 2150
= 9669 2
refl 1438
law 9675
subst 9674 268 1322 4305 9676
subst 9671 9672 1322 9673 9677
subst 9670 1438 1322 9678 9676
subst 3612 1322 1438 9679 4305
subst 3612 1438 1437 9668 9680
mp 9663 9664 9681
intro 9682
mp 9634 9662 9683
mp 1509 2150 9684
intro 9685
gen 9686
mp 1441 2150 9687
intro 9688
dne 9689
mp 272 2150 9690
intro 9691
gen 9692
mp 1444 2150 9693
intro 9694
dne 9695
intro 9696
gen 9697
gen 9698
mp 1448 9629 9699
intro 9700
+ 5 17
= 268 9702
imp 9703 89
all 9704
imp 9705 89
= 1484 18
imp 9707 89
all 9708
imp 9709 89
imp 9710 1826
imp 6389 9711
= 1451 18
imp 9713 89
all 9714
imp 9715 89
imp 9716 3533
imp 6226 9717
all 9718
spec 1430 17 2150
spec 9719 1 9720
spec 9712 5 9721
mp 1044 9722 2150
spec 2242 1 2243
subst 1826 8 13 9724 2150
mp 9706 9723 9725
intro 9726
intro 9727
gen 9728
gen 9729
gen 9730
mp 1436 9701 9731
intro 9732
+ 127 17
= 1484 9734
imp 9735 89
all 9736
imp 4773 89
+ 142 127
+ 9739 1
= 9740 142
imp 9741 89
all 9742
imp 9743 89
spec 102 142 2150
subst 6259 0 17 8441 9745
intro 9746
= 128 0
imp 9748 89
all 9749
imp 9750 89
spec 1337 17 2150
+ 127 142
+ 9753 1
+ 0 142
= 9754 9755
imp 9756 89
all 9757
imp 9758 89
+ 0 5
= 4448 9760
imp 9761 89
all 9762
imp 9763 89
= 143 0
imp 9765 89
all 9766
imp 9767 89
imp 9764 9768
+ 505 1
= 9770 18
imp 9771 89
all 9772
imp 9773 89
= 2872 17
imp 9775 89
all 9776
imp 9777 89
imp 9774 9778
all 9779
spec 181 17 2150
spec 9780 0 9781
spec 9769 127 9782
= 9740 9755
imp 9784 89
all 9785
imp 9786 89
= 9754 9739
imp 9788 89
all 9789
imp 9790 89
+ 142 394
+ 9792 1
+ 394 142
= 9793 9794
imp 9795 89
all 9796
imp 9797 89
+ 9794 1
= 9799 5
imp 9800 89
all 9801
imp 9802 89
= 9793 5
imp 9804 89
all 9805
imp 9806 89
imp 9803 9807
imp 9798 9808
+ 0 127
+ 394 542
+ 9811 1
= 9812 17
imp 9813 89
all 9814
imp 9815 89
= 9812 5
imp 9817 89
all 9818
imp 9819 89
imp 123 9820
imp 9816 9821
all 9822
+ 17 127
spec 140 9824 2150
spec 9823 9734 9825
spec 9809 9810 9826
= 9824 9734
= 9753 1
imp 9829 9807
spec 125 9824 2150
spec 9830 9734 9831
= 1 9739
spec 8900 17 8901
refl 9734
law 9835
subst 9833 9734 9824 9834 9836
mp 9828 9832 9837
mp 9791 9827 9838
= 143 9755
imp 9840 89
all 9841
imp 9842 89
= 9799 394
imp 9844 89
all 9845
imp 9846 89
= 2872 5
imp 9848 89
all 9849
imp 9850 89
imp 9851 9803
imp 9847 9852
+ 542 394
+ 9854 1
= 9855 17
imp 9856 89
all 9857
imp 9858 89
= 9855 5
imp 9860 89
all 9861
imp 9862 89
imp 123 9863
imp 9859 9864
all 9865
spec 140 9734 2150
spec 9866 127 9867
spec 9853 9810 9868
mp 9744 9869 2150
= 127 9810
imp 3175 9851
spec 125 127 2150
spec 9872 9810 9873
= 1 9755
spec 3 127 2150
refl 9810
law 9877
subst 9875 9810 127 9876 9878
mp 9871 9874 9879
mp 9843 9870 9880
mp 9787 9839 9881
mp 9759 9783 9882
mp 9751 9752 9883
mp 1363 9747 9884
intro 9885
= 7878 142
imp 9887 89
all 9888
imp 9889 89
= 9740 1449
imp 9891 89
all 9892
imp 9893 89
= 9799 6790
imp 9895 89
all 9896
imp 9897 89
+ 6790 1
= 9899 5
imp 9900 89
all 9901
imp 9902 89
imp 9903 9803
imp 9898 9904
spec 9866 1484 9867
spec 9905 127 9906
= 9734 1484
= 9739 1
imp 9909 9803
spec 125 9734 2150
spec 9910 1484 9911
= 1 1449
refl 1484
law 9914
subst 9913 1484 9734 2150 9915
mp 9908 9912 9916
mp 9894 9907 9917
= 2277 142
imp 9919 89
all 9920
imp 9921 89
= 7878 2276
imp 9923 89
all 9924
imp 9925 89
= 9899 2286
imp 9927 89
all 9928
imp 9929 89
imp 2295 9903
imp 9930 9931
+ 3700 1
= 9933 17
imp 9934 89
all 9935
imp 9936 89
= 9933 5
imp 9938 89
all 9939
imp 9940 89
imp 123 9941
imp 9937 9942
all 9943
spec 140 1484 2150
spec 9944 1482 9945
spec 9932 127 9946
= 2872 394
imp 9948 89
all 9949
imp 9950 89
= 2904 542
imp 9952 89
all 9953
imp 9954 89
= 9899 2323
imp 9956 89
all 9957
imp 9958 89
imp 123 9959
imp 9955 9960
= 2947 549
imp 9962 89
all 9963
imp 9964 89
+ 5046 1
= 9966 2335
imp 9967 89
all 9968
imp 9969 89
imp 123 9970
imp 9965 9971
all 9972
= 9548 127
imp 9974 89
all 9975
imp 9976 89
+ 9219 1
= 9978 163
imp 9979 89
all 9980
imp 9981 89
imp 123 9982
imp 9977 9983
all 9984
all 9985
spec 172 142 2150
spec 9986 142 9987
spec 9973 1 9988
spec 9961 5 9989
spec 107 142 2150
mp 9951 9990 9991
imp 302 294
spec 221 5 2150
spec 9993 1 9994
mp 215 9995 2150
mp 219 9992 9996
mp 9926 9947 9997
= 1482 127
spec 2452 127 2453
mp 9999 10000 2150
mp 9922 9998 10001
mp 9890 9918 10002
mp 9744 9886 10003
mp 9738 2150 10004
intro 10005
= 6246 142
imp 10007 89
all 10008
imp 10009 89
spec 10008 1 2150
= 7435 9739
+ 1 2323
= 10013 8235
= 2323 142
imp 10014 10015
+ 1 5046
= 10017 13
= 5046 5
imp 10018 10019
all 10020
spec 46 1451 2150
spec 10021 127 10022
spec 10016 142 10023
= 8559 1
+ 2276 1451
+ 2286 2323
= 10027 1
* 394 25
* 542 150
= 10030 1
= 10030 6246
refl 10029
law 10033
subst 10032 25 5 2150 10034
subst 10031 1449 9739 2150 10035
= 1 10030
* 542 128
+ 2286 6246
= 10038 10039
* 549 8
+ 2335 7333
= 10041 10042
all 10043
spec 74 394 2150
spec 10044 17 10045
spec 10040 1 10046
subst 10037 10029 10026 10047 10034
subst 10028 10029 9739 10036 10048
= 8559 10013
= 1 2286
refl 2276
law 10052
subst 10051 2276 142 2150 10053
refl 7435
law 10055
subst 10050 142 2276 10054 10056
subst 10025 10026 9739 10049 10057
mp 10012 10024 10058
mp 4771 10011 10059
intro 10060
mp 10010 2150 10061
intro 10062
gen 10063
mp 122 2150 10064
intro 10065
dne 10066
mp 9738 2150 10067
intro 10068
mp 215 10006 10069
intro 10070
dne 10071
mp 9738 2150 10072
intro 10073
gen 10074
mp 9737 2150 10075
intro 10076
dne 10077
mp 6389 2150 10078
intro 10079
gen 10080
mp 271 2150 10081
intro 10082
dne 10083
intro 10084
intro 10085
gen 10086
gen 10087
gen 10088
mp 1431 9733 10089
intro 10090
mp 1406 2150 2150
intro 10092
intro 10093
mp 1408 2150 10094
intro 10095
dne 10096
mp 298 2150 2150
intro 10098
intro 10099
mp 1405 10097 10100
intro 10101
dne 10102
mp 298 2150 10103
mp 1408 2150 5689
intro 10105
dne 10106
mp 446 2150 10107
imp 527 446
imp 398 10109
all 10110
imp 10111 89
imp 6150 10112
imp 10113 89
imp 10114 89
imp 4865 10115
mp 10114 2150 2150
intro 10117
intro 10118
mp 10116 2150 10119
intro 10120
dne 10121
mp 10111 2150 2150
intro 10123
intro 10124
mp 10113 10122 10125
intro 10126
dne 10127
spec 10110 1 10128
mp 527 10129 2150
mp 446 10130 2150
intro 10131
intro 10132
gen 10133
mp 1412 10108 10134
intro 10135
mp 1415 10104 10136
intro 10137
intro 10138
gen 10139
gen 10140
gen 10141
mp 1422 10091 10142
intro 10143
imp 1377 89
all 10145
imp 10146 89
imp 7659 89
all 10148
imp 10149 89
spec 10148 1 2150
imp 1551 7659
imp 1592 7689
all 10153
imp 7782 7715
all 10155
all 10156
spec 1381 127 2150
spec 10157 17 10158
spec 10154 5 10159
spec 10152 1 10160
mp 1353 10161 2150
mp 1377 10151 10162
intro 10163
mp 10150 2150 10164
intro 10165
gen 10166
mp 1355 2150 10167
intro 10168
dne 10169
mp 10147 2150 10170
intro 10171
gen 10172
mp 1358 8347 10173
intro 10174
dne 10175
mp 1398 2150 10176
intro 10177
= 5 5
imp 206 10179
+ 59 17
= 10181 17
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 201 10186
imp 10187 89
imp 259 10188
imp 10189 89
imp 10180 10190
imp 10191 89
spec 1396 5 2150
intro 3133
mp 10180 2150 10194
mp 10189 10195 8410
intro 10196
mp 10192 10193 10197
intro 10198
mp 1398 2150 10199
intro 10200
mp 207 10178 10201
intro 10202
dne 10203
gen 10204
gen 10205
mp 1400 10144 10206
intro 10207
mp 1365 2150 8445
mp 453 2150 8438
spec 1368 5 2150
mp 1352 2150 7797
intro 10212
dne 10213
mp 1350 10211 10214
intro 10215
mp 1370 10210 10216
intro 10217
intro 10218
mp 1374 10209 10219
intro 10220
intro 10221
gen 10222
gen 10223
gen 10224
gen 10225
mp 1382 10208 10226
intro 10227
spec 367 1 2150
mp 259 10229 2150
imp 7567 89
all 10231
imp 10232 89
imp 7580 89
all 10234
imp 10235 89
subst 1205 5 208 2150 3133
= 7 183
imp 10238 89
all 10239
imp 10240 89
+ 8144 5
= 10242 142
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10241 10247
imp 10248 89
imp 10249 89
all 10250
spec 330 1 2150
spec 329 17 10252
+ 3665 1
= 10254 394
imp 10255 89
imp 7206 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
= 7 593
imp 10265 89
all 10266
imp 10267 89
+ 598 1
= 10269 542
imp 10270 89
imp 10268 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
spec 10277 1 2150
imp 616 10244
imp 10281 89
spec 10259 5 2150
mp 616 2150 2150
mp 10243 10284 2150
intro 10285
mp 10282 10283 10286
intro 10287
mp 10261 10280 10288
intro 10289
mp 10279 2150 10290
intro 10291
gen 10292
mp 10245 2150 10293
intro 10294
dne 10295
intro 10296
mp 10246 2150 2150
intro 10298
intro 10299
mp 10248 2150 10300
intro 10301
dne 10302
mp 10246 10297 10303
intro 10304
mp 10241 2150 2150
intro 10306
intro 10307
mp 10248 2150 10308
intro 10309
dne 10310
mp 10241 10305 10311
intro 10312
mp 10249 10313 2150
mp 10264 2150 10314
intro 10315
gen 10316
mp 10251 10253 10317
intro 10318
dne 10319
subst 10236 208 5 10237 10320
mp 10233 2150 10321
intro 10322
gen 10323
mp 211 10230 10324
intro 10325
dne 10326
intro 10327
gen 10328
gen 10329
mp 1362 10228 10330
intro 10331
mp 102 2150 6899
spec 92 1 2150
mp 92 2150 10334
intro 2150
intro 10336
gen 10337
mp 1341 10335 10338
intro 10339
mp 1344 10333 10340
intro 10341
gen 10342
mp 1348 10332 10343
intro 10344
spec 229 1 2150
spec 228 0 10346
mp 1336 10347 2150
mp 112 10348 8341
intro 10349
gen 10350
mp 1338 10345 10351
intro 10352
imp 5972 89
= 127 2455
imp 10355 89
imp 2391 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
* 593 17
s 10362
= 7 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 5
= 127 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
imp 10376 89
all 10377
= 394 348
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 337 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
all 10388
spec 365 5 2150
spec 10389 1 10390
spec 363 127 10391
= 142 4172
imp 10393 89
imp 3339 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
spec 10397 1 2150
= 142 771
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 769 10405
imp 10406 89
= 542 348
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 337 10412
imp 10413 89
= 542 1962
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 1961 10419
imp 10420 89
imp 10414 10421
imp 2035 10422
all 10423
all 10424
= 184 2040
imp 10426 89
all 10427
imp 10428 89
+ 2045 17
= 142 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10429 10435
imp 10436 89
imp 10437 89
imp 10425 10438
imp 10439 89
imp 10440 89
imp 10407 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
spec 2389 17 2150
= 748 2208
imp 10448 89
all 10449
imp 10450 89
* 1 2208
+ 10452 51
= 127 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10451 10458
imp 10459 89
* 786 142
s 10461
= 1278 10462
imp 10463 89
all 10464
imp 10465 89
* 1 10462
+ 10467 1276
= 394 10468
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 10466 10473
imp 10474 89
imp 849 10475
imp 1275 10476
all 10477
all 10478
imp 10479 10377
imp 10480 89
imp 10481 89
imp 10460 10482
imp 10483 89
spec 10444 5 2150
mp 10460 2150 2150
= 695 2463
imp 10487 89
all 10488
imp 10489 89
= 7 414
imp 10491 89
all 10492
imp 10493 89
* 1 414
+ 10495 5
= 542 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10494 10501
imp 10502 89
* 1100 394
s 10504
= 1957 10505
imp 10506 89
all 10507
imp 10508 89
* 1 10505
+ 10510 1955
= 542 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10509 10516
imp 10517 89
imp 10503 10518
imp 10490 10519
* 786 542
s 10521
= 1911 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 1909
= 549 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
imp 558 10535
imp 2515 10536
all 10537
spec 10538 5 2150
spec 10520 1 10539
= 2947 1864
imp 10541 89
all 10542
imp 10543 89
= 9548 5
imp 10545 89
all 10546
imp 10547 89
imp 10548 2189
imp 7917 10549
spec 2202 542 2204
spec 10550 891 10551
mp 1275 10552 2150
spec 117 542 2150
mp 10544 10553 10554
mp 1868 10540 10555
mp 849 10556 2150
intro 10557
intro 10558
gen 10559
gen 10560
mp 10479 2150 10561
mp 10376 10562 2150
intro 10563
mp 10481 10486 10564
intro 10565
mp 10484 10485 10566
intro 10567
mp 10446 10447 10568
intro 10569
mp 2391 2150 10570
* 1872 17
s 10572
= 965 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 963
= 127 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
= 592 10573
imp 10587 89
all 10588
imp 10589 89
+ 10578 142
= 127 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10590 10596
imp 10597 89
* 2474 127
s 10599
= 2506 10600
imp 10601 89
all 10602
imp 10603 89
* 1 10600
+ 10605 394
= 142 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10604 10611
imp 10612 89
= 7 10600
imp 10614 89
all 10615
imp 10616 89
+ 10605 5
= 142 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10617 10623
imp 10624 89
imp 10625 3175
imp 10613 10626
* 2522 142
s 10628
= 184 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 17
= 394 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
= 7 10629
imp 10643 89
all 10644
imp 10645 89
+ 10634 5
= 394 10647
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 10646 10652
imp 10653 89
imp 10654 119
imp 10642 10655
all 10656
= 184 414
imp 10658 89
all 10659
imp 10660 89
+ 10495 17
= 542 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 10661 10667
imp 10668 89
imp 10503 119
imp 10669 10670
all 10671
all 10672
= 549 492
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 490 10678
imp 10679 89
= 549 647
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 646 10685
imp 10686 89
imp 10687 119
imp 10680 10688
all 10689
all 10690
all 10691
spec 660 17 2150
spec 10692 5 10693
spec 10673 591 10694
spec 10657 127 10695
spec 10627 2455 10696
mp 10598 10697 2150
= 2506 593
imp 10699 89
all 10700
imp 10701 89
= 2585 891
imp 10703 89
all 10704
imp 10705 89
* 891 127
s 10707
= 7 10708
imp 10709 89
all 10710
imp 10711 89
* 1 10708
+ 10713 5
= 142 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10712 10719
imp 10720 89
= 862 10600
imp 10722 89
all 10723
imp 10724 89
+ 10605 860
= 142 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10725 10731
imp 10732 89
imp 10721 10733
imp 10706 10734
imp 1868 10476
all 10736
spec 10737 142 2150
spec 10735 1 10738
spec 107 591 2150
mp 10702 10739 10740
mp 10376 10741 2150
mp 10586 10698 10742
mp 10355 10571 10743
intro 10744
mp 10358 10400 10745
intro 10746
mp 10399 2150 10747
intro 10748
gen 10749
mp 10378 10392 10750
intro 10751
dne 10752
intro 10753
mp 1259 2150 2150
intro 10755
intro 10756
mp 1261 2150 10757
intro 10758
dne 10759
mp 1259 10754 10760
intro 10761
mp 898 2150 2150
intro 10763
intro 10764
mp 1261 2150 10765
intro 10766
dne 10767
mp 898 10762 10768
intro 10769
mp 1262 2150 2150
intro 10771
intro 10772
mp 1264 2150 10773
intro 10774
dne 10775
mp 1262 10770 10776
intro 10777
mp 778 2150 2150
intro 10779
intro 10780
mp 1264 2150 10781
intro 10782
dne 10783
mp 778 10778 10784
intro 10785
mp 1265 10786 2150
mp 10361 2150 10787
intro 10788
gen 10789
mp 1267 2150 10790
intro 10791
dne 10792
mp 10354 2150 10793
intro 10794
gen 10795
mp 1270 2150 10796
intro 10797
dne 10798
intro 10799
gen 10800
gen 10801
gen 10802
mp 1333 10353 10803
intro 10804
mp 758 2150 2150
intro 10806
intro 10807
mp 760 2150 10808
intro 10809
dne 10810
spec 757 5 10811
mp 942 10812 2150
mp 1120 10813 6170
intro 10814
mp 1239 2150 10815
mp 1240 10816 6629
intro 10817
intro 10818
intro 10819
gen 10820
gen 10821
mp 1247 10805 10822
intro 10823
imp 409 1237
all 10825
all 10826
= 7 6
imp 10828 89
all 10829
imp 10830 89
imp 10241 1237
spec 10826 208 2150
spec 10832 1 10833
spec 107 208 2150
mp 10831 10834 10835
gen 10836
intro 10837
all 10832
imp 10826 10839
all 10840
= 7 0
imp 10842 89
all 10843
imp 10844 89
imp 10845 1237
all 10846
ind 10826
spec 196 1 2150
imp 112 201
imp 782 10850
spec 7221 0 7222
spec 10851 1 10852
mp 10845 10853 2150
mp 112 10854 8341
mp 195 10849 10855
intro 10856
dne 10857
intro 10858
gen 10859
mp 10847 10848 10860
spec 1039 1 2150
imp 6157 752
imp 259 10863
spec 225 51 2150
spec 10864 1 10865
mp 259 10866 8346
refl 51
law 10868
subst 753 51 1 2150 10869
mp 753 2150 10870
intro 10871
mp 6157 10867 10872
mp 752 10862 10873
mp 1009 10874 2150
imp 4759 89
imp 453 1237
spec 10877 1 2150
mp 409 10878 2150
spec 6158 1 6159
mp 752 10880 2150
subst 755 1 51 2150 3018
mp 6156 10881 10882
intro 10883
mp 754 10879 10884
imp 527 89
imp 761 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
spec 10889 1 2150
imp 1044 942
imp 6150 10893
spec 1047 5 4868
spec 10894 17 10895
mp 298 10896 2150
mp 6150 10897 2150
mp 446 5695 10898
intro 10899
mp 4757 10892 10900
intro 10901
intro 10902
mp 1232 2150 10100
intro 10904
dne 10905
mp 298 10903 10906
intro 10907
mp 1232 2150 5697
intro 10909
dne 10910
mp 761 10908 10911
intro 10912
mp 1233 10913 2150
mp 10891 2150 10914
intro 10915
gen 10916
mp 1235 10885 10917
intro 10918
dne 10919
intro 10920
mp 409 2150 2150
intro 10922
intro 10923
mp 1030 2150 10924
intro 10925
dne 10926
mp 409 10921 10927
intro 10928
mp 752 2150 2150
intro 10930
intro 10931
mp 1030 2150 10932
intro 10933
dne 10934
mp 752 10929 10935
intro 10936
mp 1031 2150 2150
intro 10938
intro 10939
mp 1033 2150 10940
intro 10941
dne 10942
mp 1031 10937 10943
intro 10944
mp 1033 2150 10100
intro 10946
dne 10947
mp 298 10945 10948
intro 10949
mp 1034 10950 2150
mp 10876 2150 10951
intro 10952
gen 10953
mp 1036 10875 10954
intro 10955
dne 10956
mp 1236 2150 10957
intro 10958
imp 92 89
imp 761 10960
imp 10961 89
spec 1234 1 2150
mp 92 5695 10334
intro 10964
mp 10962 10963 10965
intro 10966
mp 1236 2150 10967
intro 10968
mp 1009 10959 10969
intro 10970
dne 10971
mp 1236 2150 10972
intro 10973
* 747 1
= 10975 5
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 1231 10980
imp 10981 89
spec 1234 747 2150
mp 1231 2150 2150
spec 102 747 2150
subst 10979 0 1 3019 10985
mp 10979 10984 10986
intro 10987
mp 10982 10983 10988
intro 10989
mp 1236 2150 10990
intro 10991
mp 207 10974 10992
intro 10993
dne 10994
intro 10995
intro 10996
imp 1546 1237
spec 10998 1 2150
imp 136 201
imp 842 11000
spec 7221 5 7222
spec 11001 17 11002
mp 409 11003 2150
= 695 6
imp 11005 89
all 11006
imp 11007 89
imp 11008 136
spec 282 5 2150
spec 11009 17 11010
mp 616 11011 2150
mp 405 11004 11012
mp 453 10999 11013
intro 11014
gen 11015
mp 10826 10997 11016
intro 11017
gen 11018
intro 11019
gen 11020
mp 10841 10861 11021
mp 10827 10838 11022
mp 1238 10824 11023
intro 11024
= 8 51
imp 11026 89
all 11027
imp 11028 89
imp 1224 89
imp 11029 11030
imp 752 11031
all 11032
s 747
+ 11034 1
* 747 747
= 11035 11036
imp 11037 89
all 11038
imp 11039 89
= 11035 1070
imp 11041 89
all 11042
imp 11043 89
imp 219 11030
imp 752 11045
all 11046
imp 11047 1231
imp 11044 11048
imp 1220 11049
spec 1215 747 2150
spec 11050 51 11051
+ 747 0
= 11053 747
spec 1218 0 2150
= 11053 1
+ 51 51
= 1 11057
= 11057 1
+ 51 0
s 11060
= 11061 208
add0 51
law 11063
refl 11061
law 11065
subst 11062 11060 51 11064 11066
addS 51 0
law 11068
subst 11059 11061 747 11067 11069
refl 11057
law 11071
subst 11058 11057 747 11070 11072
refl 747
law 11074
subst 1225 747 11057 11073 11075
+ 11057 0
add0 11057
law 11078
+ 1 0
= 11053 11080
refl 11053
law 11082
subst 11081 747 11057 11073 11083
subst 11056 11077 11057 11079 11084
subst 11056 11057 747 11076 11085
mp 11054 11055 11086
intro 11087
mp 1220 11052 11088
+ 11034 51
= 11090 11036
spec 11038 51 2150
= 11090 1
+ 51 11057
+ 51 11094
= 1 11036
= 11036 1
* 11057 11057
= 11098 1
+ 11057 11057
+ 11057 1
+ 51 246
= 11101 11102
+ 2238 1
+ 51 8
= 11104 11105
all 11106
spec 23 51 2150
spec 11107 51 11108
spec 11103 11057 11109
* 51 11057
+ 11111 11111
= 11112 1
+ 11057 11111
= 11114 11101
= 11111 1
+ 1056 1056
= 11117 1
+ 51 1056
= 11119 246
spec 56 51 2150
refl 11119
law 11122
subst 11120 1056 51 11121 11123
+ 1 1056
= 11117 11125
refl 11117
law 11127
subst 11126 1056 51 11121 11128
subst 11118 11119 11057 11124 11129
* 51 246
+ 1056 55
= 11131 11132
* 51 8
+ 764 55
= 11134 11135
all 11136
spec 74 51 2150
spec 11137 51 11138
spec 11133 51 11139
subst 11116 11117 11057 11130 11140
refl 11114
law 11142
subst 11115 11111 11057 11141 11143
+ 1 11111
= 11112 11145
refl 11112
law 11147
subst 11146 11111 11057 11141 11148
subst 11113 11114 11100 11144 11149
* 11057 1
+ 55 55
= 11151 11152
* 2238 1
+ 55 59
= 11154 11155
all 11156
spec 80 51 2150
spec 11157 51 11158
spec 11153 11057 11159
subst 11099 11112 11100 11150 11160
subst 11099 11100 11095 11110 11161
* 11057 747
= 11163 11151
refl 11163
law 11165
subst 11164 747 11057 11073 11166
* 1 747
= 11036 11168
refl 11036
law 11170
subst 11169 747 11057 11073 11171
subst 11097 11163 11098 11167 11172
subst 11097 11098 11095 11162 11173
subst 11096 11036 11095 11174 11171
+ 11094 51
= 11176 1
+ 11057 51
+ 51 11178
= 11179 246
spec 11103 51 11109
refl 11179
law 11182
subst 11180 11178 11094 11181 11183
+ 11094 1
+ 51 11101
= 11185 11186
spec 11107 11057 11108
spec 11187 51 11188
subst 11177 11179 11095 11184 11189
+ 1 51
= 11090 11191
= 11034 1
s 11057
= 1 11178
= 11178 1
s 11077
= 11197 208
refl 11197
law 11199
subst 11198 11077 11057 11079 11200
addS 11057 0
law 11202
subst 11196 11197 11194 11201 11203
refl 11178
law 11205
subst 11195 11178 11194 11204 11206
= 11034 208
refl 11034
law 11209
subst 11208 747 11057 11073 11210
subst 11193 11194 11178 11207 11211
subst 11193 11178 11094 11181 11212
refl 11090
law 11214
subst 11192 11034 11094 11213 11215
subst 11093 11176 11095 11190 11216
subst 11093 11095 11036 11175 11217
mp 11091 11092 11218
intro 11219
mp 11040 11089 11220
= 748 51
imp 11222 89
all 11223
imp 11224 89
spec 196 51 2150
imp 123 752
imp 1129 11227
all 11228
spec 140 747 2150
spec 11229 1 11230
spec 11228 51 11231
mp 752 11232 2150
mp 11029 11233 2150
mp 11225 11226 11234
intro 11235
intro 11236
intro 11237
gen 11238
mp 11033 11221 11239
mp 1231 11025 11240
intro 11241
= 1076 142
imp 11243 89
all 11244
imp 11245 89
= 592 1070
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11246 11251
imp 11252 89
imp 11253 123
all 11254
imp 11255 1201
imp 752 11256
all 11257
imp 11258 89
imp 1129 11259
imp 11260 89
imp 1211 11261
imp 11261 1211
imp 11263 89
imp 11262 11264
spec 1199 5 2150
mp 11263 2150 2150
intro 11267
intro 11268
mp 11265 11266 11269
intro 11270
dne 11271
imp 294 10886
imp 752 11273
spec 11274 1 2150
mp 752 11275 2150
imp 2189 89
imp 11277 294
spec 1066 5 2150
spec 11278 1 11279
imp 11253 89
all 11281
spec 1117 17 2150
= 592 142
imp 11284 89
all 11285
imp 11286 89
spec 196 127 2150
* 313 313
+ 11289 1
= 11290 142
imp 11291 89
all 11292
imp 11293 89
= 592 11289
imp 11295 89
all 11296
imp 11297 89
* 591 591
= 2506 11299
imp 11300 89
all 11301
imp 11302 89
+ 11299 1
= 11304 5
imp 11305 89
all 11306
imp 11307 89
imp 11308 8303
imp 11303 11309
= 2585 17
imp 11311 89
all 11312
imp 11313 89
= 2585 5
imp 11315 89
all 11316
imp 11317 89
imp 123 11318
imp 11314 11319
all 11320
* 183 183
spec 140 313 2150
spec 11321 11322 11323
spec 11310 127 11324
mp 11298 11325 2150
= 11290 369
imp 11327 89
all 11328
imp 11329 89
= 11304 1165
imp 11331 89
all 11332
imp 11333 89
= 1166 5
imp 11335 89
all 11336
imp 11337 89
imp 11338 11308
imp 11334 11339
* 593 593
+ 11341 1
= 11342 17
imp 11343 89
all 11344
imp 11345 89
= 11342 5
imp 11347 89
all 11348
imp 11349 89
imp 123 11350
imp 11346 11351
all 11352
* 1 1
spec 140 11322 2150
spec 11353 11354 11355
spec 11340 127 11356
= 11304 69
imp 11358 89
all 11359
imp 11360 89
imp 2199 11361
imp 2195 11362
= 2506 127
imp 11364 89
all 11365
imp 11366 89
+ 10362 1
= 11368 163
imp 11369 89
all 11370
imp 11371 89
imp 123 11372
imp 11367 11373
all 11374
= 2585 127
imp 11376 89
all 11377
imp 11378 89
* 891 17
+ 11380 1
= 11381 163
imp 11382 89
all 11383
imp 11384 89
imp 123 11385
imp 11379 11386
all 11387
all 11388
spec 172 183 2150
spec 11389 1 11390
spec 11375 183 11391
spec 11363 1 11392
imp 136 2199
imp 1138 11394
= 2506 17
imp 11396 89
all 11397
imp 11398 89
imp 123 8303
imp 11399 11400
all 11401
spec 140 183 2150
spec 11402 5 11403
spec 11395 1 11404
mp 7218 11405 2150
= 1076 394
imp 11407 89
all 11408
imp 11409 89
= 2506 1070
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11410 11415
imp 11416 89
imp 11417 136
spec 11418 1 2150
mp 11253 11419 2150
mp 123 11406 11420
mp 2189 11393 11421
mp 2189 11422 11421
mp 11330 11357 11423
mp 11246 2150 2150
intro 11425
intro 11426
mp 11252 2150 11427
intro 11428
dne 11429
mp 11246 11424 11430
mp 11294 11326 11431
mp 11287 11288 11432
mp 89 2150 11433
intro 11434
gen 11435
mp 11282 11283 11436
intro 11437
dne 11438
intro 11439
mp 1064 11280 11440
mp 219 11276 11441
mp 446 11442 2150
intro 11443
intro 11444
intro 11445
gen 11446
mp 11258 6161 11447
intro 11448
mp 11261 11272 11449
intro 11450
intro 11451
intro 11452
gen 11453
gen 11454
mp 1216 11242 11455
intro 11456
mp 760 2150 10932
intro 11458
dne 11459
mp 752 2150 11460
imp 1181 89
all 11462
spec 1117 5 2150
imp 2189 1009
imp 1784 11465
imp 1044 11466
spec 1133 5 2150
spec 11467 17 11468
mp 6150 11469 2150
mp 1129 11470 2150
imp 201 2189
imp 8128 11472
spec 2202 208 2204
spec 11473 17 11474
imp 136 11008
spec 190 5 2150
spec 11476 1 11477
imp 11253 136
spec 11479 1 2150
mp 1181 11480 2150
mp 123 11478 11481
mp 188 11475 11482
imp 11253 1546
spec 1163 17 2150
mp 1784 2150 2150
intro 11486
intro 11487
mp 1789 2150 11488
intro 11489
dne 11490
mp 1784 11485 11491
spec 11484 1 11492
mp 1181 11493 2150
mp 453 11483 11494
mp 842 11471 11495
mp 1790 11496 2150
mp 89 2150 11497
intro 11498
gen 11499
mp 11463 11464 11500
intro 11501
dne 11502
intro 11503
intro 11504
intro 11505
gen 11506
mp 1191 11461 11507
intro 11508
intro 11509
mp 1195 2150 11510
mp 752 10862 2150
mp 1009 11512 2150
imp 11417 123
all 11514
imp 11515 10886
imp 752 11516
spec 11517 1 2150
spec 1027 1 2150
spec 1026 17 11519
= 64 17
spec 444 5 2150
= 6459 1
subst 11523 59 17 2150 6385
mp 11521 11522 11524
intro 11525
mp 446 11520 11526
spec 2432 17 2437
mp 2430 11528 2439
mp 1784 11529 2150
mp 523 8424 11530
mp 7231 11531 8441
intro 11532
mp 1682 11527 11533
mp 206 11534 8343
intro 11535
mp 3007 8342 11536
mp 259 10866 11537
imp 2189 1595
spec 204 5 2150
spec 11539 17 11540
mp 842 11541 2150
subst 4080 51 1 10882 4100
subst 4079 59 5 11543 4103
subst 1594 59 17 2150 11544
mp 1632 11542 11545
intro 11546
mp 753 11547 10870
intro 11548
mp 6157 11538 11549
mp 752 11518 11550
= 1166 142
imp 11552 89
all 11553
imp 11554 89
* 127 127
+ 11556 1
= 11557 394
imp 11558 89
all 11559
imp 11560 89
imp 11561 11418
= 1166 542
imp 11563 89
all 11564
imp 11565 89
= 1076 542
imp 11567 89
all 11568
imp 11569 89
= 2585 1070
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11570 11575
imp 11576 89
imp 11577 123
imp 11566 11578
all 11579
spec 1185 127 2150
spec 11580 5 11581
spec 11562 1 11582
all 1549
imp 11584 89
= 1166 378
imp 11586 89
all 11587
imp 11588 89
= 11557 1578
imp 11590 89
all 11591
imp 11592 89
= 7761 5
imp 11594 89
all 11595
imp 11596 89
= 11557 5
imp 11598 89
all 11599
imp 11600 89
imp 11597 11601
imp 11593 11602
* 142 142
+ 11604 1
= 11605 17
imp 11606 89
all 11607
imp 11608 89
= 11605 5
imp 11610 89
all 11611
imp 11612 89
imp 123 11613
imp 11609 11614
all 11615
spec 140 369 2150
spec 11616 69 11617
spec 11603 127 11618
= 128 142
imp 11620 89
all 11621
imp 11622 89
= 11557 1482
imp 11624 89
all 11625
imp 11626 89
imp 136 11627
imp 11623 11628
= 143 394
imp 11630 89
all 11631
imp 11632 89
= 162 1449
imp 11634 89
all 11635
imp 11636 89
imp 123 11637
imp 11633 11638
all 11639
= 2277 163
imp 11641 89
all 11642
imp 11643 89
imp 123 11644
imp 3392 11645
all 11646
all 11647
spec 172 5 2150
spec 11648 17 11649
spec 11640 5 11650
spec 11629 5 11651
imp 132 89
imp 665 89
imp 11654 393
spec 221 17 2150
spec 11655 5 11656
mp 11653 11657 2150
mp 405 11652 11658
mp 2318 11659 2447
mp 11589 11619 11660
= 69 127
imp 7813 11597
spec 125 69 2150
spec 11663 127 11664
mp 11662 11665 2150
mp 11585 11661 11666
mp 11555 11583 11667
mp 11253 11668 2150
intro 11669
gen 11670
mp 11255 11551 11671
mp 446 11672 11526
mp 89 2150 11673
intro 11674
all 11479
spec 11517 5 2150
mp 1129 11677 2150
= 11557 142
imp 11679 89
all 11680
imp 11681 89
= 11605 394
imp 11683 89
all 11684
imp 11685 89
imp 11417 665
imp 11686 11687
spec 11580 17 11581
spec 11688 1 11689
= 11557 378
imp 11691 89
all 11692
imp 11693 89
= 11605 1578
imp 11695 89
all 11696
imp 11697 89
imp 11597 11613
imp 11698 11699
* 394 394
+ 11701 1
= 11702 17
imp 11703 89
all 11704
imp 11705 89
= 11702 5
imp 11707 89
all 11708
imp 11709 89
imp 123 11710
imp 11706 11711
all 11712
spec 140 1165 2150
spec 11713 69 11714
spec 11700 127 11715
= 143 142
imp 11717 89
all 11718
imp 11719 89
= 11605 1482
imp 11721 89
all 11722
imp 11723 89
imp 665 11724
imp 11720 11725
= 2277 1449
imp 11727 89
all 11728
imp 11729 89
imp 123 11730
imp 9951 11731
all 11732
= 2904 127
imp 11734 89
all 11735
imp 11736 89
= 9899 163
imp 11738 89
all 11739
imp 11740 89
imp 123 11741
imp 11737 11742
all 11743
all 11744
spec 172 17 2150
spec 11745 17 11746
spec 11733 17 11747
spec 11726 5 11748
spec 107 17 2150
mp 7097 11749 11750
mp 132 11751 2150
mp 11694 11716 11752
mp 11585 11753 11666
mp 11682 11690 11754
mp 11253 11755 2150
intro 11756
gen 11757
mp 11676 11678 11758
mp 6150 11759 2150
mp 89 2150 11760
intro 11761
mp 215 11675 11762
intro 11763
dne 11764
mp 89 2150 11765
intro 11766
gen 11767
mp 297 2150 11768
intro 11769
dne 11770
intro 11771
mp 409 11772 10927
intro 11773
mp 752 11774 10935
intro 11775
mp 1031 11776 10943
intro 11777
mp 298 11778 10948
intro 11779
mp 1034 11780 2150
mp 89 2150 11781
intro 11782
gen 11783
mp 1036 11513 11784
intro 11785
dne 11786
intro 11787
dne 11788
intro 11789
mp 1191 2150 2150
intro 11791
intro 11792
mp 1193 2150 11793
intro 11794
dne 11795
mp 1191 11790 11796
intro 11797
mp 1193 2150 10932
intro 11799
dne 11800
mp 752 11798 11801
intro 11802
mp 1194 11803 2150
intro 11804
mp 1196 11511 11805
intro 11806
gen 11807
mp 1200 11457 11808
intro 11809
spec 1066 1 2150
spec 1065 5 11811
= 695 127
imp 11813 89
all 11814
imp 11815 89
spec 196 17 2150
+ 1070 1
= 11818 127
imp 11819 89
all 11820
imp 11821 89
= 592 11322
imp 11823 89
all 11824
imp 11825 89
+ 11322 1
= 11827 5
imp 11828 89
all 11829
imp 11830 89
imp 11831 2199
imp 11826 11832
* 208 208
spec 11402 11834 11403
spec 11833 17 11835
mp 1178 2150 2150
intro 11837
intro 11838
mp 1180 2150 11839
intro 11840
dne 11841
mp 1178 11836 11842
= 11818 1165
imp 11844 89
all 11845
imp 11846 89
= 11827 11556
imp 11848 89
all 11849
imp 11850 89
imp 11601 11831
imp 11851 11852
= 11290 17
imp 11854 89
all 11855
imp 11856 89
= 11290 5
imp 11858 89
all 11859
imp 11860 89
imp 123 11861
imp 11857 11862
all 11863
spec 140 11834 2150
spec 11864 369 11865
spec 11853 17 11866
= 11827 163
imp 11868 89
all 11869
imp 11870 89
imp 201 11871
imp 842 11872
= 695 142
imp 11874 89
all 11875
imp 11876 89
* 313 17
+ 11878 1
= 11879 1482
imp 11880 89
all 11881
imp 11882 89
imp 123 11883
imp 11877 11884
all 11885
* 591 17
+ 11887 1
= 11888 163
imp 11889 89
all 11890
imp 11891 89
imp 123 11892
imp 1138 11893
all 11894
all 11895
spec 172 208 2150
spec 11896 5 11897
spec 11886 208 11898
spec 11873 5 11899
mp 409 11900 2150
mp 409 11901 2150
mp 11847 11867 11902
mp 1170 11903 2150
mp 11822 11843 11904
mp 11816 11817 11905
intro 11906
mp 1029 11812 11907
intro 11908
intro 11909
gen 11910
gen 11911
gen 11912
mp 1186 11810 11913
intro 11914
imp 1181 453
imp 1784 11916
spec 1160 5 2150
spec 11917 1 11918
mp 1129 11919 2150
mp 1095 11920 2150
intro 11921
gen 11922
intro 11923
gen 11924
mp 1164 11915 11925
intro 11926
imp 302 453
spec 589 5 2150
spec 11928 1 11929
= 184 17
imp 11931 89
all 11932
imp 11933 89
spec 196 5 2150
= 1166 17
imp 11936 89
all 11937
imp 11938 89
= 184 1165
imp 11940 89
all 11941
imp 11942 89
= 695 11556
imp 11944 89
all 11945
imp 11946 89
imp 11601 2189
imp 11947 11948
spec 2202 369 2204
spec 11949 5 11950
spec 1156 5 2150
mp 1129 11952 2150
mp 11943 11951 11953
= 1166 369
imp 11955 89
all 11956
imp 11957 89
= 11557 1165
imp 11959 89
all 11960
imp 11961 89
imp 11338 11601
imp 11962 11963
spec 11616 11354 11617
spec 11964 5 11965
= 11557 69
imp 11967 89
all 11968
imp 11969 89
imp 136 11970
imp 132 11971
spec 11648 1 11649
spec 170 5 11973
spec 11972 1 11974
mp 123 11975 2150
mp 123 11976 2150
mp 11958 11966 11977
mp 1088 2150 2150
intro 11979
intro 11980
mp 1094 2150 11981
intro 11982
dne 11983
mp 1088 11978 11984
mp 11939 11954 11985
mp 11934 11935 11986
intro 11987
mp 215 11930 11988
intro 11989
intro 11990
gen 11991
gen 11992
mp 1161 11927 11993
intro 11994
+ 765 1
= 11996 369
imp 11997 89
all 11998
imp 11999 89
= 7 765
imp 12001 89
all 12002
imp 12003 89
= 2209 5
imp 12005 89
all 12006
imp 12007 89
imp 12008 201
imp 2217 12009
s 55
spec 7221 12011 7222
spec 12010 11354 12012
= 208 12011
= 6 1
imp 12015 201
spec 125 208 2150
spec 12016 12011 12017
= 1 765
= 765 1
spec 15 1 2150
spec 14 51 12021
= 1 2241
= 2241 1
s 11080
= 2249 208
add0 1
law 12027
refl 12025
law 12029
subst 12026 11080 1 12028 12030
addS 1 0
law 12032
subst 12024 12025 208 12031 12033
refl 11191
law 12035
subst 12023 11191 208 12034 12036
= 765 208
spec 56 1 2150
refl 12011
law 12040
subst 12038 55 1 12039 12041
subst 12020 208 11191 12037 12042
subst 12020 11191 246 12022 12043
subst 12019 12011 246 12044 12041
subst 12015 11191 246 12022 12037
subst 12015 246 12011 12045 12046
mp 12014 12018 12047
mp 12004 12013 12048
= 2209 1165
imp 12050 89
all 12051
imp 12052 89
imp 11338 12008
imp 12053 12054
= 2224 17
imp 12056 89
all 12057
imp 12058 89
imp 123 2228
imp 12059 12060
all 12061
spec 140 12011 2150
spec 12062 11354 12063
spec 12055 11354 12064
= 2209 69
imp 12066 89
all 12067
imp 12068 89
imp 123 12069
imp 255 12070
imp 1129 12071
spec 2352 1 2353
spec 2351 1 12073
spec 12072 1 12074
mp 752 12075 2150
spec 2432 1 2437
mp 2430 12077 2439
mp 752 12078 2150
mp 259 12076 12079
spec 107 1 2150
mp 107 12080 12081
mp 12000 12065 12082
= 11354 11354
= 369 1
imp 12085 11338
spec 125 11354 2150
spec 12086 11354 12087
refl 11354
law 12089
mp 12084 12088 12090
mp 1080 12083 12091
mp 12000 12049 12092
intro 12093
gen 12094
mp 1157 11995 12095
intro 12096
= 1140 11887
imp 12098 89
all 12099
imp 12100 89
* 593 127
= 1995 12102
imp 12103 89
all 12104
imp 12105 89
+ 12102 1
= 12107 5
imp 12108 89
all 12109
imp 12110 89
= 1995 5
imp 12112 89
all 12113
imp 12114 89
imp 12111 12115
imp 12106 12116
= 4216 17
imp 12118 89
all 12119
imp 12120 89
= 4216 5
imp 12122 89
all 12123
imp 12124 89
imp 123 12125
imp 12121 12126
all 12127
s 163
spec 140 12129 2150
spec 12128 3665 12130
spec 12117 70 12131
+ 161 51
+ 12133 1
= 12134 11887
imp 12135 89
all 12136
imp 12137 89
= 1140 12133
imp 12139 89
all 12140
imp 12141 89
+ 1993 51
= 1995 12143
imp 12144 89
all 12145
imp 12146 89
+ 12143 1
= 12148 5
imp 12149 89
all 12150
imp 12151 89
imp 12152 12115
imp 12147 12153
+ 163 51
spec 12128 12155 12130
spec 12154 3665 12156
= 12129 12155
= 1139 1
imp 12159 12115
spec 125 12129 2150
spec 12160 12155 12161
+ 51 1900
= 1 12133
= 12133 1
+ 1900 51
+ 1714 1
+ 1 1714
= 12167 12168
spec 15 1900 2150
spec 12169 51 12170
= 12133 11191
refl 12155
law 12173
subst 12172 163 1900 5343 12174
subst 12165 12166 12163 12171 12175
subst 12164 12155 12163 12176 12174
s 1900
+ 1714 51
= 1 12179
= 12179 1
+ 1900 0
s 12182
+ 1714 0
s 12184
= 12185 208
add0 1900
law 12187
refl 12183
law 12189
subst 12186 12182 1900 12188 12190
addS 1900 0
law 12192
subst 12181 12183 12178 12191 12193
refl 12166
law 12195
subst 12180 12166 12178 12194 12196
= 1139 208
refl 12129
law 12199
subst 12198 163 1900 5343 12200
subst 12159 12178 12166 12197 12201
subst 12159 12166 12163 12171 12202
subst 12159 12163 12155 12177 12203
mp 12158 12162 12204
mp 12142 12157 12205
+ 161 17
+ 12207 1
= 12208 11887
imp 12209 89
all 12210
imp 12211 89
= 12134 12207
imp 12213 89
all 12214
imp 12215 89
+ 1993 127
= 12148 12217
imp 12218 89
all 12219
imp 12220 89
+ 12217 1
= 12222 5
imp 12223 89
all 12224
imp 12225 89
imp 12226 12152
imp 12221 12227
+ 4214 51
+ 12229 1
= 12230 17
imp 12231 89
all 12232
imp 12233 89
= 12230 5
imp 12235 89
all 12236
imp 12237 89
imp 123 12238
imp 12234 12239
all 12240
+ 163 5
spec 140 12155 2150
spec 12241 12242 12243
spec 12228 3665 12244
= 162 161
imp 12246 89
all 12247
imp 12248 89
+ 1993 1
= 12250 1993
imp 12251 89
all 12252
imp 12253 89
+ 1993 5
= 12148 12255
imp 12256 89
all 12257
imp 12258 89
imp 259 12259
imp 12254 12260
+ 4214 1
= 12262 4214
imp 12263 89
all 12264
imp 12265 89
+ 4214 17
+ 12267 1
+ 4214 5
= 12268 12269
imp 12270 89
all 12271
imp 12272 89
imp 123 12273
imp 12266 12274
all 12275
* 549 394
+ 12277 1
= 12278 127
imp 12279 89
all 12280
imp 12281 89
+ 12277 17
+ 12283 1
= 12284 150
imp 12285 89
all 12286
imp 12287 89
imp 123 12288
imp 12282 12289
all 12290
all 12291
spec 159 163 2150
spec 12292 163 12293
spec 12276 51 12294
spec 12261 5 12295
spec 107 163 2150
mp 12249 12296 12297
mp 255 12298 2150
mp 12216 12245 12299
= 12242 3665
= 12207 1
imp 12302 12226
spec 125 12242 2150
spec 12303 3665 12304
+ 5 1900
= 1 11887
= 11887 1
* 4369 5
* 4423 17
= 12310 1
+ 764 163
+ 2207 161
= 12313 1
+ 5 163
+ 17 161
= 12316 25
refl 12315
law 12318
subst 12317 163 1900 5343 12319
+ 1 161
= 12313 12321
refl 12312
law 12323
subst 12322 764 5 2265 12324
subst 12314 12315 12306 12320 12325
* 4423 1
+ 55 1484
= 12327 12328
spec 11157 127 11158
spec 12329 5 12330
subst 12311 12312 12306 12326 12331
= 11887 5313
= 591 1
spec 8900 51 8901
= 1 4435
= 4435 1
+ 142 0
s 12338
= 12339 208
refl 4402
law 12341
subst 12340 4132 127 7612 12342
addS 127 0
law 12344
subst 12337 4402 313 12343 12345
refl 4399
law 12347
subst 12336 4399 313 12346 12348
subst 12334 4399 4369 12335 12349
refl 3665
law 12351
subst 12333 313 4369 12350 12352
subst 12308 12309 12306 12332 12353
subst 12307 3665 12306 12354 12352
+ 1900 5
spec 12169 5 12170
= 12207 42
refl 12242
law 12359
subst 12358 163 1900 5343 12360
subst 12302 12356 12306 12357 12361
subst 12302 12306 3665 12355 12362
mp 12301 12305 12363
mp 12212 12300 12364
mp 12138 12206 12365
mp 12101 12132 12366
= 12107 1482
imp 12368 89
all 12369
imp 12370 89
imp 136 12371
imp 2510 12372
= 11381 1449
imp 12374 89
all 12375
imp 12376 89
imp 123 12377
imp 2589 12378
all 12379
* 1864 17
+ 12381 1
= 12382 163
imp 12383 89
all 12384
imp 12385 89
imp 123 12386
imp 2653 12387
all 12388
all 12389
spec 172 313 2150
spec 12390 17 12391
spec 12380 5 12392
spec 12373 1 12393
mp 1138 12394 2150
mp 123 12395 2150
mp 11892 12367 12396
intro 12397
intro 12398
intro 12399
gen 12400
gen 12401
gen 12402
gen 12403
mp 1151 12097 12404
intro 12405
= 17 51
imp 12407 89
imp 1595 1009
imp 12408 12409
imp 1044 12410
spec 1124 5 2150
spec 12411 1 12412
mp 942 12413 2150
mp 1129 6160 2150
mp 6155 12415 6168
intro 12416
mp 1120 12414 12417
spec 11539 1 11540
mp 201 12419 2150
mp 202 12418 12420
intro 12421
intro 12422
intro 12423
gen 12424
gen 12425
mp 1134 12406 12426
intro 12427
mp 1120 10813 2150
mp 119 2150 12429
intro 12430
intro 12431
intro 12432
intro 12433
gen 12434
gen 12435
mp 1125 12428 12436
intro 12437
= 1076 183
imp 12439 89
all 12440
imp 12441 89
+ 786 1
= 12443 1070
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12442 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 1117 12453
all 12454
= 1076 0
imp 12456 89
all 12457
imp 12458 89
= 246 1070
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 12459 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
ind 1117
spec 12467 0 2150
mp 1063 12471 2150
intro 12472
mp 12469 12470 12473
= 1076 591
imp 12475 89
all 12476
imp 12477 89
+ 902 1
= 12479 1070
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12478 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 1181 12489
spec 1113 5 2150
spec 12490 1 12491
mp 1095 12492 2150
mp 1111 2150 12493
intro 12494
gen 12495
mp 1116 2150 12496
intro 12497
dne 12498
intro 12499
gen 12500
mp 12455 12474 12501
mp 1118 12438 12502
intro 12503
= 11818 183
imp 12505 89
all 12506
imp 12507 89
s 6
* 12509 12509
= 12443 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 12508 12515
imp 12516 89
spec 1109 208 2150
* 786 786
= 7 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 11831 12524
imp 12525 89
= 8 11322
imp 12527 89
all 12528
imp 12529 89
= 1070 1
imp 12530 12531
imp 11831 12532
spec 229 11834 2150
spec 12533 6 12534
= 1101 5
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
= 8 313
imp 12541 89
all 12542
imp 12543 89
imp 12540 12544
spec 1066 6 2150
spec 12545 11834 12546
mp 12448 12547 2150
mp 12508 12535 12548
mp 1092 2150 2150
intro 12550
intro 12551
mp 1094 2150 12552
intro 12553
dne 12554
mp 1092 12549 12555
spec 1083 208 2150
subst 12526 11834 6 12556 12557
mp 12517 12518 12558
intro 12559
mp 1111 2150 12560
intro 12561
spec 1109 1 2150
= 25 183
imp 12564 89
all 12565
imp 12566 89
imp 136 11338
imp 1170 12568
= 11557 17
imp 12570 89
all 12571
imp 12572 89
imp 123 11601
imp 12573 12574
all 12575
spec 140 11354 2150
spec 12576 5 12577
spec 12569 6 12578
mp 1088 12579 11984
spec 117 5 2150
mp 12567 12580 12581
mp 12442 2150 12582
mp 12447 12583 2150
intro 12584
mp 12450 12563 12585
intro 12586
mp 1111 2150 12587
intro 12588
mp 12448 12562 12589
intro 12590
dne 12591
intro 12592
gen 12593
gen 12594
mp 1114 12504 12595
intro 12596
spec 107 11354 2150
mp 1080 2150 12598
spec 1074 1 2150
mp 1074 12599 12600
intro 12601
gen 12602
mp 1084 12597 12603
intro 12604
s 11354
+ 1 1
+ 12606 12607
= 12608 11834
spec 1072 12607 2150
+ 5 5
+ 1068 12611
= 12612 1
+ 1 11354
+ 1 12614
+ 51 12615
= 1 1070
* 246 246
* 2238 2238
= 12619 1
+ 246 12614
spec 11107 1 11108
spec 11106 12614 12622
* 1 246
+ 11131 12624
* 51 2238
* 5 2238
+ 12626 12627
= 12628 1
+ 246 12624
+ 2238 12627
= 12631 11104
= 12627 1
+ 52 11354
* 5 51
+ 12635 369
+ 1 369
= 12636 12637
spec 53 1 2150
refl 12634
law 12640
subst 12638 52 1 12639 12641
* 5 246
+ 12635 59
= 12643 12644
spec 74 1 2150
spec 73 51 12646
spec 12645 1 12647
subst 12633 12634 12614 12642 12648
refl 12630
law 12650
subst 12632 12624 12614 12649 12651
+ 1 12627
= 12628 12653
= 12626 1
+ 1056 764
= 12656 1
+ 51 55
+ 51 764
= 12659 246
refl 12658
law 12661
subst 12660 55 1 12039 12662
+ 1 764
= 12656 12664
refl 11132
law 12666
subst 12665 1056 51 11121 12667
subst 12657 12658 246 12663 12668
spec 11133 1 11139
subst 12655 11132 246 12669 12670
refl 12625
law 12672
subst 12654 11131 246 12671 12673
subst 12629 12630 12621 12652 12674
spec 11157 1 11158
spec 11156 246 12676
subst 12620 12625 12621 12675 12677
subst 12620 12621 12616 12623 12678
* 246 208
* 2238 6
= 12681 11154
refl 12680
law 12683
subst 12682 208 246 12046 12684
* 1 6
= 1070 12686
refl 11834
law 12688
subst 12687 208 246 12046 12689
subst 12531 12680 12618 12685 12690
subst 12531 12618 12616 12679 12691
subst 12617 11834 12616 12692 12689
+ 51 11354
+ 12694 12607
+ 51 369
+ 12696 12611
= 12697 1
+ 11354 12607
+ 51 12699
+ 369 12611
+ 51 12701
= 12702 246
= 12701 1
+ 11354 1
+ 1 12705
+ 369 5
+ 5 12707
= 12708 8
= 1076 12637
spec 15 11354 2150
spec 12710 1 12711
refl 12706
law 12713
subst 12709 12705 12614 12712 12714
+ 369 8
+ 5 1076
= 12716 12717
+ 1165 8
+ 5 1166
= 12719 12720
all 12721
spec 34 11354 2150
spec 12722 1 12723
spec 12718 1 12724
subst 12704 12706 12615 12715 12725
refl 12700
law 12727
subst 12703 12699 12615 12726 12728
+ 12696 1
+ 51 1076
= 12730 12731
spec 11107 11354 11108
spec 12732 12607 12733
subst 12698 12700 12616 12729 12734
+ 1 12611
= 12612 12736
= 1068 1
+ 11354 51
spec 12710 51 12711
+ 369 51
= 1 12741
= 12741 1
+ 11354 0
s 12744
+ 369 0
s 12746
= 12747 208
add0 11354
law 12749
refl 12745
law 12751
subst 12748 12744 11354 12750 12752
addS 11354 0
law 12754
subst 12743 12745 12606 12753 12755
refl 12739
law 12757
subst 12742 12739 12606 12756 12758
subst 12738 12739 12694 12740 12759
refl 12608
law 12761
subst 12737 12606 12694 12760 12762
subst 12613 12695 12616 12735 12763
subst 12613 12616 11834 12693 12764
mp 12609 12610 12765
intro 12766
gen 12767
mp 1075 12605 12768
intro 12769
imp 219 89
spec 589 1 2150
spec 588 5 12772
mp 12771 12773 2150
mp 201 2150 12774
intro 12775
dne 12776
intro 12777
gen 12778
gen 12779
mp 1067 12770 12780
intro 12781
+ 1050 0
= 12783 0
spec 1053 0 2150
= 12783 1
+ 0 0
add0 0
law 12788
= 12783 11080
mul0 0
law 12791
refl 12783
law 12793
subst 12790 1050 0 12792 12794
subst 12786 12787 0 12789 12795
mp 12784 12785 12796
intro 12797
mp 1055 2150 12798
= 11060 1056
spec 1058 0 2150
= 11060 1
= 1 1056
refl 1056
law 12804
subst 12803 1056 51 11121 12805
subst 12802 51 1056 12806 11064
mp 12800 12801 12807
intro 12808
mp 1060 12799 12809
intro 12810
mp 1063 12782 12811
intro 12812
= 4311 17
spec 4772 59 2150
* 394 69
= 12816 1
* 2276 5
= 12818 1
= 12818 64
refl 4310
law 12821
subst 12820 1482 127 2150 12822
subst 12819 268 17 2150 12823
= 1 12818
* 394 70
= 6784 12826
* 2323 1
* 542 59
= 12828 12829
all 12830
spec 86 142 2150
spec 12831 5 12832
spec 12827 1 12833
subst 12825 4310 4311 12834 12822
subst 12817 4310 17 12824 12835
mp 12814 12815 12836
intro 12837
mp 9738 2150 12838
intro 12839
gen 12840
mp 271 2150 12841
intro 12842
dne 12843
mp 6389 2150 12844
intro 12845
gen 12846
mp 271 2150 12847
intro 12848
dne 12849
intro 12850
intro 12851
gen 12852
gen 12853
gen 12854
mp 1049 12813 12855
intro 12856
spec 1021 1 2150
mp 752 12858 2150
mp 1009 12859 2150
imp 453 89
imp 752 12861
imp 12862 89
imp 12863 89
imp 446 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
spec 12867 1 2150
spec 1026 5 11519
mp 298 12871 2150
= 0 5
spec 3008 5 3009
spec 2432 5 2437
mp 2430 12875 2439
mp 1129 12876 2150
mp 255 12874 12877
mp 12873 12878 6893
intro 12879
mp 1024 12872 12880
mp 206 12881 8343
intro 12882
mp 3007 8342 12883
mp 259 10866 12884
mp 6157 12885 10872
mp 752 2150 12886
spec 225 1 2150
spec 224 5 12888
spec 945 1 2150
spec 944 5 12890
mp 298 12891 2150
mp 1024 12892 12880
mp 219 12889 12893
mp 1010 12894 2150
mp 409 12887 12895
intro 12896
mp 1031 10098 12897
intro 12898
mp 1034 12870 12899
intro 12900
intro 12901
mp 1010 2150 2150
intro 12903
intro 12904
mp 1012 2150 12905
intro 12906
dne 12907
mp 1010 12902 12908
intro 12909
mp 754 2150 2150
intro 12911
intro 12912
mp 1012 2150 12913
intro 12914
dne 12915
mp 754 12910 12916
intro 12917
mp 1013 2150 2150
intro 12919
intro 12920
mp 1015 2150 12921
intro 12922
dne 12923
mp 1013 12918 12924
intro 12925
mp 1015 2150 10100
intro 12927
dne 12928
mp 298 12926 12929
intro 12930
mp 1016 12931 2150
mp 12869 2150 12932
intro 12933
gen 12934
mp 1018 12860 12935
intro 12936
dne 12937
intro 12938
intro 12939
gen 12940
mp 1040 12857 12941
intro 12942
spec 951 1 2150
subst 298 5 0 2150 2150
mp 950 12944 12945
mp 206 2150 12946
intro 12947
intro 12948
intro 12949
gen 12950
gen 12951
mp 1028 12943 12952
intro 12953
imp 1205 89
imp 12955 89
imp 754 12956
imp 12957 89
imp 12958 89
imp 446 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
spec 12962 1 2150
mp 1010 12911 2150
intro 12966
mp 1013 10098 12967
intro 12968
mp 1016 12965 12969
intro 12970
mp 12964 2150 12971
intro 12972
dne 12973
intro 12974
intro 12975
gen 12976
mp 758 10930 12977
intro 12978
mp 761 2150 12979
intro 12980
dne 12981
intro 12982
intro 12983
gen 12984
mp 1022 12954 12985
intro 12986
= 592 2208
imp 12988 89
all 12989
imp 12990 89
+ 10452 142
= 127 12992
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 12991 12997
imp 12998 89
= 7 2208
imp 13000 89
all 13001
imp 13002 89
+ 10452 5
= 127 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13003 13009
imp 13010 89
imp 13011 1939
imp 12999 13012
= 184 2219
imp 13014 89
all 13015
imp 13016 89
* 1 2219
+ 13018 17
= 142 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 13017 13024
imp 13025 89
= 7 2219
imp 13027 89
all 13028
imp 13029 89
+ 13018 5
= 142 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13030 13036
imp 13037 89
imp 13038 119
imp 13026 13039
all 13040
= 542 492
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 490 13046
imp 13047 89
= 542 647
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 646 13053
imp 13054 89
imp 13055 119
imp 13048 13056
all 13057
all 13058
all 13059
spec 660 5 2150
spec 13060 1 13061
spec 658 0 13062
spec 13041 17 13063
spec 13013 51 13064
mp 993 13065 2150
mp 778 13066 2150
intro 13067
mp 993 2150 2150
intro 13069
intro 13070
mp 995 2150 13071
intro 13072
dne 13073
mp 993 13068 13074
intro 13075
mp 981 2150 2150
intro 13077
intro 13078
mp 995 2150 13079
intro 13080
dne 13081
mp 981 13076 13082
intro 13083
mp 996 2150 2150
intro 13085
intro 13086
mp 998 2150 13087
intro 13088
dne 13089
mp 996 13084 13090
intro 13091
mp 998 2150 10781
intro 13093
dne 13094
mp 778 13092 13095
intro 13096
mp 999 13097 2150
mp 12407 2150 13098
intro 13099
gen 13100
mp 1001 2150 13101
intro 13102
dne 13103
mp 1119 2150 13104
intro 13105
gen 13106
mp 1004 2150 13107
intro 13108
dne 13109
intro 13110
gen 13111
gen 13112
mp 1008 12987 13113
intro 13114
spec 955 1 2150
spec 954 51 13116
mp 960 13117 2150
mp 97 13118 6607
intro 13119
gen 13120
mp 962 13115 13121
intro 13122
imp 294 1594
imp 136 13124
spec 229 5 2150
spec 13125 1 13126
mp 942 2871 2150
mp 207 13128 2150
mp 123 13127 13129
mp 1024 12892 2150
mp 219 13130 13131
mp 119 2150 13132
intro 13133
subst 119 0 5 6893 2150
intro 13135
= 48 17
imp 13137 89
all 13138
imp 13139 89
spec 951 5 2150
subst 446 1 0 2150 2150
mp 13140 13141 13142
mp 1023 13136 13143
subst 755 1 5 13144 3018
mp 119 2150 13145
intro 13146
mp 207 13134 13147
intro 13148
dne 13149
mp 119 2150 13150
intro 13151
subst 1594 0 1 3019 2150
intro 13153
mp 206 13154 12946
mp 119 2150 13155
intro 13156
mp 1024 13152 13157
intro 13158
dne 13159
intro 13160
intro 13161
gen 13162
gen 13163
mp 956 13123 13164
intro 13165
spec 49 1 2150
= 1 7814
refl 48
law 13169
subst 13168 48 5 2150 13170
subst 1594 48 0 13167 13171
mp 1023 2150 13172
intro 13173
gen 13174
mp 949 2150 13175
intro 13176
dne 13177
intro 13178
gen 13179
mp 952 13166 13180
intro 13181
= 7560 17
imp 13183 89
all 13184
imp 13185 89
= 128 163
imp 13187 89
all 13188
imp 13189 89
= 143 161
imp 13191 89
all 13192
imp 13193 89
= 162 5
imp 13195 89
all 13196
imp 13197 89
imp 13198 665
imp 13194 13199
imp 123 9851
imp 9778 13201
all 13202
spec 140 17 2150
spec 13203 70 13204
spec 13200 5 13205
= 143 1482
imp 13207 89
all 13208
imp 13209 89
imp 259 13210
spec 289 17 2150
spec 13211 1 13212
mp 259 13213 8346
mp 13190 13206 13214
imp 8806 13198
spec 125 70 2150
spec 13216 5 13217
mp 939 13218 2150
mp 13186 13215 13219
intro 13220
= 163 268
subst 13222 1 0 2150 6579
subst 8806 7600 0 7615 13223
subst 1594 70 0 13224 8819
mp 1023 2150 13225
intro 13226
mp 207 13221 13227
mp 132 2150 13228
intro 13229
gen 13230
mp 941 2150 13231
intro 13232
dne 13233
intro 13234
intro 13235
gen 13236
gen 13237
mp 946 13182 13238
intro 13239
imp 1271 89
all 13241
imp 13242 89
imp 936 13243
all 13244
imp 1005 89
all 13246
imp 13247 89
ind 936
spec 13246 51 2150
spec 817 1 2150
mp 817 13250 13251
intro 13252
mp 13248 13249 13253
imp 1899 89
all 13255
imp 13256 89
spec 13255 5313 2150
s 2176
+ 13259 1
= 13260 1874
imp 13261 89
all 13262
imp 13263 89
+ 1879 2176
= 17 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13264 13270
imp 13271 89
imp 13272 89
imp 1871 13273
imp 13274 89
imp 13275 89
imp 778 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 1321 13284
= 5844 904
imp 13286 89
all 13287
imp 13288 89
+ 909 5842
= 17 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13289 13295
imp 13296 89
imp 13297 89
imp 3087 13298
imp 13299 89
imp 13300 89
imp 778 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
imp 1984 13309
all 13310
spec 932 17 2150
spec 13311 5 13312
spec 13285 1 13313
mp 890 13314 2150
mp 929 13258 13315
intro 13316
mp 13257 2150 13317
intro 13318
gen 13319
mp 935 2150 13320
intro 13321
dne 13322
intro 13323
gen 13324
mp 13245 13254 13325
gen 13326
mp 938 13240 13327
intro 13328
s 6742
+ 13330 1
= 13331 2476
imp 13332 89
all 13333
imp 13334 89
+ 2481 6742
= 17 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13335 13341
imp 13342 89
imp 13343 89
imp 2470 13344
imp 13345 89
imp 13346 89
imp 778 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
= 7 411
imp 13356 89
all 13357
imp 13358 89
* 1 411
+ 13360 5
= 542 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 13359 13366
imp 13367 89
imp 13368 355
imp 2467 13369
all 13370
all 13371
imp 13372 89
imp 13343 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 558 355
imp 2515 13381
all 13382
all 13383
imp 13384 89
imp 4830 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
= 825 722
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 719 13398
imp 13399 89
imp 13400 355
imp 713 13401
all 13402
all 13403
imp 13404 89
imp 709 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
all 13413
all 13414
spec 745 5 2150
spec 13415 1 13416
spec 743 313 13417
spec 13393 1714 13418
* 542 720
s 13420
+ 13421 1
= 13422 2524
imp 13423 89
all 13424
imp 13425 89
+ 2529 13420
= 17 13427
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13426 13432
imp 13433 89
imp 13434 89
imp 2518 13435
imp 13436 89
imp 13437 89
imp 778 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
* 549 825
s 13447
+ 13448 1
= 13449 2600
imp 13450 89
all 13451
imp 13452 89
+ 2605 13447
= 17 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13453 13459
imp 13460 89
imp 13461 89
imp 2597 13462
imp 13463 89
imp 13464 89
imp 778 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
= 127 771
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 769 13478
imp 13479 89
= 394 1916
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 1915 13485
imp 13486 89
imp 10385 13487
imp 2515 13488
all 13489
all 13490
= 127 13427
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
imp 13426 13496
imp 13497 89
imp 13498 89
imp 13491 13499
imp 13500 89
imp 13501 89
imp 13480 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
spec 13471 5 2150
spec 13505 1 2150
= 748 2219
imp 13510 89
all 13511
imp 13512 89
+ 13018 51
= 142 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 13513 13519
imp 13520 89
= 246 891
imp 13522 89
all 13523
imp 13524 89
= 246 1864
imp 13526 89
all 13527
imp 13528 89
= 7 2299
imp 13530 89
all 13531
imp 13532 89
* 1 2299
+ 13534 5
= 394 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 13533 13540
imp 13541 89
imp 13542 13011
imp 13529 13543
spec 13371 0 2150
spec 13544 51 13545
spec 250 394 2150
mp 13525 13546 13547
mp 13521 13548 2150
mp 778 2150 13549
= 5 549
imp 13551 89
* 786 394
s 13553
= 1957 13554
imp 13555 89
all 13556
imp 13557 89
* 1 13554
+ 13559 1955
= 542 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13558 13565
imp 13566 89
= 12443 2463
imp 13568 89
all 13569
imp 13570 89
= 1101 2511
imp 13572 89
all 13573
imp 13574 89
* 1100 542
s 13576
= 7 13577
imp 13578 89
all 13579
imp 13580 89
* 1 13577
+ 13582 5
= 549 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
* 1100 142
s 13591
= 7 13592
imp 13593 89
all 13594
imp 13595 89
* 1 13592
+ 13597 5
= 394 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13596 13603
imp 13604 89
imp 13590 13605
imp 13575 13606
imp 729 13368
imp 2594 13608
all 13609
spec 13610 6 2150
spec 13607 9274 13611
= 1101 6
imp 13613 89
all 13614
imp 13615 89
imp 2189 13616
spec 190 6 2150
spec 13617 549 13618
mp 2035 13619 2150
mp 13571 13612 13620
* 313 542
s 13622
= 7 13623
imp 13624 89
all 13625
imp 13626 89
* 1 13623
+ 13628 5
= 549 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13627 13634
imp 13635 89
= 1911 13577
imp 13637 89
all 13638
imp 13639 89
+ 13582 1909
= 549 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13640 13646
imp 13647 89
imp 13636 13648
imp 7943 13649
* 786 549
s 13651
= 2396 13652
imp 13653 89
all 13654
imp 13655 89
* 1 13652
+ 13657 2394
= 720 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13656 13663
imp 13664 89
imp 729 13665
imp 2912 13666
all 13667
spec 13668 5 2150
spec 13650 1 13669
mp 2035 13670 2150
all 13610
imp 2658 835
all 13673
all 13674
= 695 2511
imp 13676 89
all 13677
imp 13678 89
imp 654 13636
imp 13679 13680
imp 13675 13681
* 183 825
s 13683
= 7 13684
imp 13685 89
all 13686
imp 13687 89
* 1 13684
+ 13689 5
= 1908 13690
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 13688 13695
imp 13696 89
imp 13697 729
imp 5052 13698
all 13699
all 13700
imp 13368 729
imp 2594 13702
imp 13701 13703
all 13704
* 183 1908
s 13706
= 7 13707
imp 13708 89
all 13709
imp 13710 89
* 1 13707
+ 13712 5
= 2393 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13711 13718
imp 13719 89
imp 13720 834
imp 541 13721
all 13722
all 13723
imp 558 834
imp 842 13725
imp 13724 13726
all 13727
all 13728
* 183 2393
s 13730
= 7 13731
imp 13732 89
all 13733
imp 13734 89
* 1 13731
+ 13736 5
= 2659 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 13735 13742
imp 13743 89
= 1908 551
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 548 13749
imp 13750 89
imp 13744 13751
imp 541 13752
all 13753
all 13754
= 720 673
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 671 13760
imp 13761 89
imp 13762 13697
imp 842 13763
imp 13755 13764
all 13765
all 13766
all 13767
* 183 2659
s 13769
= 7 13770
imp 13771 89
all 13772
imp 13773 89
* 1 13770
+ 13775 5
= 2731 13776
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13774 13781
imp 13782 89
imp 13783 558
imp 541 13784
all 13785
all 13786
imp 849 13720
imp 842 13788
imp 13787 13789
all 13790
all 13791
all 13792
all 13793
= 3424 827
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 824 13799
imp 13800 89
imp 13801 558
imp 541 13802
all 13803
all 13804
= 2659 551
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 548 13810
imp 13811 89
imp 849 13812
imp 842 13813
imp 13805 13814
all 13815
all 13816
all 13817
all 13818
all 13819
spec 858 394 2150
spec 13820 142 13821
spec 13794 127 13822
spec 13768 17 13823
spec 13729 1864 13824
spec 13705 5 13825
spec 13682 1 13826
mp 13672 13827 2150
mp 2467 13828 2150
mp 355 13829 2150
mp 13368 13671 13830
mp 13567 13621 13831
intro 13832
= 25 720
imp 13834 89
all 13835
imp 13836 89
imp 1595 2189
imp 136 13838
spec 225 5 2150
spec 13839 549 13840
spec 11009 549 11010
mp 2467 13842 2150
mp 13837 13841 13843
mp 13552 13844 2150
mp 2035 13833 13845
mp 1969 2150 13846
intro 13847
* 17 1908
s 13849
+ 13850 1
* 12509 142
s 13852
= 13851 13853
imp 13854 89
all 13855
imp 13856 89
* 1 13853
+ 13858 13849
= 394 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13857 13864
imp 13865 89
subst 1205 5 549 2150 3133
* 2679 142
s 13868
= 1911 13869
imp 13870 89
all 13871
imp 13872 89
* 1 13869
+ 13874 1909
= 394 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13873 13880
imp 13881 89
* 2463 127
s 13883
= 7 13884
imp 13885 89
all 13886
imp 13887 89
* 1 13884
+ 13889 5
= 142 13890
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 13888 13895
imp 13896 89
= 2649 13884
imp 13898 89
all 13899
imp 13900 89
+ 13889 549
= 142 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13901 13907
imp 13908 89
* 2511 142
s 13910
= 5056 13911
imp 13912 89
all 13913
imp 13914 89
* 1 13911
+ 13916 720
= 394 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13915 13922
imp 13923 89
= 7 13911
imp 13925 89
all 13926
imp 13927 89
+ 13916 5
= 394 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13928 13934
imp 13935 89
imp 13936 5402
imp 13924 13937
* 2590 394
s 13939
= 184 13940
imp 13941 89
all 13942
imp 13943 89
* 1 13940
+ 13945 17
= 542 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13944 13951
imp 13952 89
= 7 13940
imp 13954 89
all 13955
imp 13956 89
+ 13945 5
= 542 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13957 13963
imp 13964 89
imp 13965 119
imp 13953 13966
all 13967
= 184 13623
imp 13969 89
all 13970
imp 13971 89
+ 13628 17
= 549 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 13972 13978
imp 13979 89
imp 13636 119
imp 13980 13981
all 13982
all 13983
= 720 492
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 490 13989
imp 13990 89
= 720 647
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 646 13996
imp 13997 89
imp 13998 119
imp 13991 13999
all 14000
all 14001
all 14002
spec 660 127 2150
spec 14003 17 14004
spec 13984 549 14005
spec 13968 542 14006
spec 13938 1 14007
* 2463 394
s 14009
= 2649 14010
imp 14011 89
all 14012
imp 14013 89
* 1 14010
+ 14015 549
= 542 14016
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 14014 14021
imp 14022 89
= 5056 2463
imp 14024 89
all 14025
imp 14026 89
+ 2511 1
= 14028 2511
imp 14029 89
all 14030
imp 14031 89
* 2511 542
s 14033
= 7 14034
imp 14035 89
all 14036
imp 14037 89
* 1 14034
+ 14039 5
= 549 14040
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 14038 14045
imp 14046 89
imp 14047 13936
imp 14032 14048
spec 13610 549 2150
spec 14049 542 14050
spec 107 1864 2150
mp 14027 14051 14052
mp 14023 14053 2150
mp 13909 14008 14054
= 184 455
imp 14056 89
all 14057
imp 14058 89
* 1 455
+ 14060 17
= 394 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14059 14066
imp 14067 89
subst 14068 5 549 2150 2150
mp 13897 14055 14069
subst 13882 542 1 14070 2150
subst 13866 549 5 13867 14071
mp 1969 2150 14072
intro 14073
mp 13552 13848 14074
intro 14075
dne 14076
intro 14077
intro 14078
gen 14079
gen 14080
mp 2470 2150 14081
mp 13343 14082 2150
intro 14083
mp 13346 13550 14084
intro 14085
mp 13349 13509 14086
intro 14087
mp 13507 13508 14088
intro 14089
intro 14090
mp 13372 2150 2150
intro 14092
intro 14093
mp 13374 2150 14094
intro 14095
dne 14096
mp 13372 14091 14097
intro 14098
mp 13343 2150 2150
intro 14100
intro 14101
mp 13374 2150 14102
intro 14103
dne 14104
mp 13343 14099 14105
intro 14106
mp 13375 14107 2150
mp 13473 2150 14108
intro 14109
gen 14110
mp 13377 2150 14111
intro 14112
dne 14113
mp 13446 2150 14114
intro 14115
gen 14116
mp 13380 13419 14117
intro 14118
dne 14119
intro 14120
mp 709 2150 2150
intro 14122
intro 14123
mp 880 2150 14124
intro 14125
dne 14126
mp 709 14121 14127
intro 14128
mp 878 2150 2150
intro 14130
intro 14131
mp 880 2150 14132
intro 14133
dne 14134
mp 878 14129 14135
intro 14136
mp 881 2150 2150
intro 14138
intro 14139
mp 883 2150 14140
intro 14141
dne 14142
mp 881 14137 14143
intro 14144
mp 883 2150 10781
intro 14146
dne 14147
mp 778 14145 14148
intro 14149
mp 884 14150 2150
mp 13355 2150 14151
intro 14152
gen 14153
mp 886 2150 14154
intro 14155
dne 14156
mp 5792 2150 14157
intro 14158
gen 14159
mp 889 2150 14160
intro 14161
dne 14162
intro 14163
gen 14164
gen 14165
gen 14166
mp 933 13329 14167
intro 14168
* 313 549
s 14170
= 7 14171
imp 14172 89
all 14173
imp 14174 89
* 1 14171
+ 14176 5
= 720 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14175 14182
imp 14183 89
imp 14184 89
all 14185
imp 834 89
all 14187
imp 14188 89
= 1908 348
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 337 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
all 14199
spec 365 542 2150
spec 14200 394 14201
spec 14189 5 14202
= 184 14171
imp 14204 89
all 14205
imp 14206 89
+ 14176 17
= 720 14208
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14207 14213
imp 14214 89
* 591 720
s 14216
= 7 14217
imp 14218 89
all 14219
imp 14220 89
* 1 14217
+ 14222 5
= 825 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14221 14228
imp 14229 89
* 591 542
s 14231
= 184 14232
imp 14233 89
all 14234
imp 14235 89
* 1 14232
+ 14237 17
= 549 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 14236 14243
imp 14244 89
= 7 14232
imp 14246 89
all 14247
imp 14248 89
+ 14237 5
= 549 14250
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 14249 14255
imp 14256 89
imp 14257 119
imp 14245 14258
* 593 549
s 14260
= 184 14261
imp 14262 89
all 14263
imp 14264 89
* 1 14261
+ 14266 17
= 720 14267
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14265 14272
imp 14273 89
= 7 14261
imp 14275 89
all 14276
imp 14277 89
+ 14266 5
= 720 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14278 14284
imp 14285 89
imp 14286 119
imp 14274 14287
all 14288
* 313 720
s 14290
= 184 14291
imp 14292 89
all 14293
imp 14294 89
* 1 14291
+ 14296 17
= 825 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 14295 14302
imp 14303 89
= 7 14291
imp 14305 89
all 14306
imp 14307 89
+ 14296 5
= 825 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14308 14314
imp 14315 89
imp 14316 119
imp 14304 14317
all 14318
all 14319
= 1908 492
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 490 14325
imp 14326 89
= 1908 647
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 646 14332
imp 14333 89
imp 14334 119
imp 14327 14335
all 14336
all 14337
all 14338
spec 660 394 2150
spec 14339 142 14340
spec 14320 17 14341
spec 14289 1 14342
spec 14259 5 14343
= 592 394
imp 14345 89
all 14346
imp 14347 89
imp 14230 14257
imp 14348 14349
imp 713 13698
all 14351
spec 14352 17 2150
spec 14350 1 14353
mp 11877 14354 2150
mp 14184 14355 2150
mp 10503 14344 14356
mp 10669 14357 2150
subst 14230 1 5 14358 2150
mp 14215 2150 14359
intro 14360
gen 14361
mp 14186 14203 14362
intro 14363
dne 14364
intro 14365
intro 14366
intro 14367
gen 14368
gen 14369
gen 14370
gen 14371
gen 14372
gen 14373
gen 14374
mp 859 14169 14375
intro 14376
= 51 771
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 769 14382
imp 14383 89
= 51 348
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 337 14389
imp 14390 89
s 2203
+ 14392 1
= 14393 788
imp 14394 89
all 14395
imp 14396 89
+ 793 2203
= 51 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14397 14403
imp 14404 89
imp 14391 14405
imp 782 14406
all 14407
all 14408
imp 14384 89
imp 14409 14410
imp 14411 89
imp 14412 89
imp 14384 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
spec 815 51 2150
s 1056
= 748 14420
imp 14421 89
all 14422
imp 14423 89
* 1 14420
+ 14425 51
= 51 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14424 14431
imp 14432 89
* 183 51
s 14434
= 7 14435
imp 14436 89
all 14437
imp 14438 89
* 1 14435
+ 14440 5
= 51 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 14439 14446
imp 14447 89
+ 12178 1
* 786 51
s 14450
= 14449 14451
imp 14452 89
all 14453
imp 14454 89
* 1 14451
+ 14456 1900
= 51 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14455 14462
imp 14463 89
imp 14448 14464
imp 782 14465
all 14466
all 14467
imp 14433 89
imp 14468 14469
imp 14470 89
imp 14471 89
imp 14433 14472
imp 14473 89
spec 14416 51 2150
= 11053 14420
spec 14422 0 2150
= 1 14420
= 14420 1
= 14420 208
refl 14420
law 14481
subst 14480 1056 51 11121 14482
subst 14479 747 11057 11073 14483
subst 14478 14420 11057 14484 14482
subst 11056 11057 14420 14485 11085
mp 14476 14477 14486
intro 14487
mp 14424 2150 14488
* 0 14420
+ 14490 51
= 51 14491
spec 14428 0 2150
= 1 14491
= 14491 1
+ 0 51
spec 3 51 2150
= 14491 11191
= 14490 1
* 0 11057
spec 49 11057 2150
= 14490 48
refl 14490
law 14503
subst 14502 14420 11057 14484 14504
subst 14499 14500 0 14501 14505
refl 14491
law 14507
subst 14498 14490 0 14506 14508
subst 14495 14496 51 14497 14509
subst 14494 14491 51 14510 14508
mp 14492 14493 14511
intro 14512
mp 14430 14489 14513
intro 14514
mp 14433 2150 14515
= 2 17
imp 14517 89
all 14518
imp 14519 89
= 695 0
imp 14521 89
all 14522
imp 14523 89
imp 112 2189
imp 14524 14525
spec 2202 0 2204
spec 14526 5 14527
mp 782 14528 2150
spec 112 5 2150
mp 14520 14529 14530
mp 11934 11935 14531
intro 14532
dne 14533
intro 14534
intro 14535
gen 14536
gen 14537
mp 14468 2150 14538
mp 14433 14539 14515
intro 14540
mp 14471 14516 14541
intro 14542
mp 14474 14475 14543
intro 14544
mp 14418 14419 14545
intro 14546
gen 14547
mp 818 14377 14548
intro 14549
intro 11460
gen 14551
mp 763 14550 14552
intro 14553
imp 393 298
imp 259 14555
all 14556
+ 394 17
+ 14558 1
= 14559 5
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14557 14564
imp 14565 89
imp 14566 89
imp 259 14567
imp 14568 89
imp 14569 89
all 14570
+ 542 127
+ 14572 1
= 14573 5
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 301 14578
imp 14579 89
imp 14580 89
imp 259 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
spec 311 128 2150
spec 14586 5 14587
imp 834 355
imp 1275 14589
all 14590
all 14591
imp 14592 89
imp 1845 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 729 680
imp 713 14602
all 14603
all 14604
imp 14605 89
all 14606
imp 3174 298
imp 259 14608
all 14609
imp 834 680
imp 1275 14611
all 14612
all 14613
imp 14614 89
all 14615
imp 14616 89
imp 8120 14617
imp 14610 14618
imp 259 14619
= 2947 5
imp 14621 89
all 14622
imp 14623 89
imp 13697 680
imp 541 14625
all 14626
all 14627
imp 14628 89
all 14629
imp 14630 89
imp 14624 14631
imp 301 14632
imp 259 14633
all 14634
= 2393 551
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 548 14640
imp 14641 89
imp 14642 680
imp 541 14643
all 14644
all 14645
imp 14646 89
all 14647
imp 14648 89
imp 10548 14649
imp 301 14650
imp 259 14651
all 14652
all 14653
spec 693 142 2150
spec 14654 127 14655
spec 14635 17 14656
spec 14620 1 14657
mp 259 14658 2150
mp 14557 14659 2150
= 2872 14558
imp 14661 89
all 14662
imp 14663 89
= 2904 14572
imp 14665 89
all 14666
imp 14667 89
imp 14577 8120
imp 14668 14669
= 2947 17
imp 14671 89
all 14672
imp 14673 89
imp 123 14624
imp 14674 14675
all 14676
spec 140 142 2150
spec 14677 4447 14678
spec 14670 1 14679
= 4447 4447
spec 14662 5 2150
refl 4447
law 14683
mp 14681 14682 14684
intro 14685
mp 14664 14680 14686
mp 14563 14687 2150
mp 9851 14660 14688
= 2506 2040
imp 14690 89
all 14691
imp 14692 89
+ 2045 394
= 17 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14693 14699
imp 14700 89
imp 13697 355
imp 2035 14702
all 14703
all 14704
imp 14705 89
imp 14701 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
s 12102
= 592 14715
imp 14716 89
all 14717
imp 14718 89
* 1 14715
+ 14720 142
= 5 14721
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 14719 14726
imp 14727 89
= 142 13361
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 13359 14733
imp 14734 89
= 127 13361
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
imp 13359 14740
imp 14741 89
imp 14735 14742
imp 1275 14743
all 14744
all 14745
imp 14746 89
imp 14728 14747
imp 14748 89
imp 14749 89
all 14750
imp 3174 446
imp 259 14752
all 14753
imp 3189 527
imp 259 14755
all 14756
* 891 142
s 14758
= 184 14759
imp 14760 89
all 14761
imp 14762 89
* 1 14759
+ 14764 17
= 5 14765
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 14763 14770
imp 14771 89
= 394 551
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 548 14777
imp 14778 89
imp 14779 565
imp 2035 14780
all 14781
all 14782
imp 14783 89
imp 14772 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 294 14789
imp 14757 14790
imp 523 14791
imp 294 398
imp 259 14793
all 14794
= 5 10662
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 10661 14800
imp 14801 89
= 542 722
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 719 14807
imp 14808 89
= 127 722
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 719 14814
imp 14815 89
imp 14809 14816
imp 541 14817
all 14818
all 14819
imp 14820 89
imp 14802 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 393 14826
imp 14795 14827
imp 389 14828
all 14829
spec 581 1 2150
spec 580 5 14831
spec 14830 127 14832
spec 14792 17 14833
mp 255 14834 2150
mp 14754 14835 2150
= 14573 17
imp 14837 89
all 14838
imp 14839 89
= 128 14572
imp 14841 89
all 14842
imp 14843 89
+ 549 142
= 143 14845
imp 14846 89
all 14847
imp 14848 89
+ 14845 1
= 14850 5
imp 14851 89
all 14852
imp 14853 89
imp 14854 665
imp 14849 14855
spec 13203 14558 13204
spec 14856 5 14857
+ 17 394
= 14859 14558
spec 14842 394 2150
spec 4396 394 4397
mp 14860 14861 14862
intro 14863
mp 14844 14858 14864
mp 14840 14865 2150
mp 132 14836 14866
= 2585 2366
imp 14868 89
all 14869
imp 14870 89
+ 2371 542
= 17 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14871 14877
imp 14878 89
imp 13720 355
imp 2361 14880
all 14881
all 14882
imp 14883 89
imp 14879 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
spec 14890 1 2150
imp 834 14742
imp 1275 14894
all 14895
all 14896
imp 14897 89
imp 14728 14898
imp 14899 89
spec 14709 17 2150
mp 14728 2150 2150
= 394 13629
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 13627 14907
imp 14908 89
= 142 13629
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 13627 14914
imp 14915 89
imp 14909 14916
imp 7917 14917
= 394 722
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 719 14923
imp 14924 89
imp 14809 14925
imp 2361 14926
all 14927
spec 14928 5 2150
spec 14918 1 14929
mp 1275 14930 2150
* 313 825
s 14932
= 7 14933
imp 14934 89
all 14935
imp 14936 89
* 1 14933
+ 14938 5
= 1908 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14937 14944
imp 14945 89
imp 14946 14909
imp 7917 14947
imp 13720 14809
imp 2361 14949
all 14950
spec 14951 5 2150
spec 14948 1 14952
mp 1275 14953 2150
mp 834 14954 2150
mp 14735 14931 14955
intro 14956
intro 14957
gen 14958
gen 14959
mp 14897 14902 14960
intro 14961
mp 14900 14901 14962
intro 14963
mp 14711 14893 14964
intro 14965
intro 14966
mp 14746 2150 2150
intro 14968
intro 14969
mp 14748 2150 14970
intro 14971
dne 14972
mp 14746 14967 14973
intro 14974
intro 14902
intro 14976
mp 14748 2150 14977
intro 14978
dne 14979
mp 14728 14975 14980
intro 14981
mp 14749 14982 2150
mp 14892 2150 14983
intro 14984
gen 14985
mp 14751 14867 14986
intro 14987
dne 14988
mp 14714 2150 14989
intro 14990
gen 14991
mp 14607 14689 14992
intro 14993
dne 14994
intro 14995
mp 14563 2150 2150
intro 14997
intro 14998
mp 14565 2150 14999
intro 15000
dne 15001
mp 14563 14996 15002
intro 15003
mp 14557 2150 2150
intro 15005
intro 15006
mp 14565 2150 15007
intro 15008
dne 15009
mp 14557 15004 15010
intro 15011
mp 14566 2150 2150
intro 15013
intro 15014
mp 14568 2150 15015
intro 15016
dne 15017
mp 14566 15012 15018
intro 15019
mp 259 2150 2150
intro 15021
intro 15022
mp 14568 2150 15023
intro 15024
dne 15025
mp 259 15020 15026
intro 15027
mp 14569 15028 2150
mp 14601 2150 15029
intro 15030
gen 15031
mp 14571 14588 15032
intro 15033
dne 15034
gen 15035
gen 15036
gen 15037
gen 15038
mp 746 14554 15039
intro 15040
imp 729 14742
imp 1637 15042
all 15043
all 15044
imp 15045 89
all 15046
imp 15047 89
imp 294 15048
all 15049
spec 15049 5 2150
mp 2318 15051 2447
intro 15052
= 184 591
imp 15054 89
all 15055
imp 15056 89
imp 15057 15042
all 15058
all 15059
imp 15060 89
all 15061
imp 15062 89
imp 453 15063
imp 15049 15064
all 15065
imp 782 681
all 15067
all 15068
imp 15069 89
all 15070
imp 15071 89
imp 14520 15072
ind 15049
= 0 348
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 337 15079
imp 15080 89
imp 13368 15081
imp 782 15082
all 15083
all 15084
spec 15070 0 2150
mp 15085 15086 14538
intro 15087
intro 15088
mp 15073 15074 15089
mp 294 2150 2150
= 184 593
imp 15092 89
all 15093
imp 15094 89
imp 834 565
imp 15095 15096
all 15097
all 15098
imp 15099 89
all 15100
imp 15101 89
imp 13636 89
all 15103
imp 729 89
all 15105
imp 15106 89
= 825 348
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 337 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
all 15117
spec 365 394 2150
spec 15118 142 15119
spec 15107 5 15120
imp 13697 14816
imp 895 15122
all 15123
all 15124
imp 15125 89
all 15126
imp 15127 89
* 591 394
s 15129
= 184 15130
imp 15131 89
all 15132
imp 15133 89
* 1 15130
+ 15135 17
= 5 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15134 15141
imp 15142 89
imp 14925 14816
imp 713 15144
all 15145
all 15146
imp 15147 89
imp 15143 15148
imp 15149 89
imp 15150 89
all 15151
imp 3174 1699
imp 259 15153
all 15154
* 593 542
s 15156
= 184 15157
imp 15158 89
all 15159
imp 15160 89
* 1 15157
+ 15162 17
= 5 15163
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 15161 15168
imp 15169 89
= 542 827
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 824 15175
imp 15176 89
= 127 827
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 824 15182
imp 15183 89
imp 15177 15184
imp 1275 15185
all 15186
all 15187
imp 15188 89
imp 15170 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 3174 15194
imp 15155 15195
imp 2115 15196
imp 294 6238
imp 259 15198
all 15199
= 5 14208
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 14207 15205
imp 15206 89
= 549 13690
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 13688 15212
imp 15213 89
= 127 13690
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 13688 15219
imp 15220 89
imp 15214 15221
imp 541 15222
all 15223
all 15224
imp 15225 89
imp 15207 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 3189 15231
imp 15200 15232
imp 2505 15233
all 15234
= 720 551
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 548 15240
imp 15241 89
imp 15242 565
imp 541 15243
all 15244
all 15245
imp 15246 89
imp 537 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 294 15252
imp 530 15253
imp 523 15254
all 15255
all 15256
spec 581 5 2150
spec 15257 127 15258
spec 15235 17 15259
spec 15197 1 15260
mp 389 15261 2150
imp 4908 1699
imp 259 15263
spec 15264 1 2150
mp 259 15265 2150
= 143 542
imp 15267 89
all 15268
imp 15269 89
imp 9851 123
imp 3300 15271
spec 140 1 2150
spec 139 127 15273
spec 15272 394 15274
mp 393 15275 2150
mp 15270 15276 2150
mp 3189 15266 15277
intro 15278
intro 15279
gen 15280
mp 401 15262 15281
= 2947 142
imp 15283 89
all 15284
imp 15285 89
imp 10548 123
imp 13837 15287
spec 139 542 15273
spec 15288 127 15289
* 591 549
s 15291
= 7 15292
imp 15293 89
all 15294
imp 15295 89
* 1 15292
+ 15297 5
= 720 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15296 15303
imp 15304 89
imp 15305 4916
imp 834 4964
all 15307
= 8 1908
imp 15309 89
all 15310
imp 15311 89
imp 14196 15312
all 15313
all 15314
spec 586 542 2150
spec 15315 394 15316
spec 15308 17 15317
spec 15306 1 15318
mp 13636 15319 2150
mp 4908 15290 15320
mp 15286 15321 2150
mp 393 15282 15322
imp 13720 15184
imp 1868 15324
all 15325
all 15326
imp 15327 89
all 15328
imp 15329 89
spec 15328 1 2150
= 5 394
imp 15332 89
= 695 549
imp 15334 89
all 15335
imp 15336 89
= 542 14309
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 14308 15342
imp 15343 89
= 142 14309
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 14308 15349
imp 15350 89
imp 15344 15351
imp 15337 15352
= 394 13690
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 13688 15358
imp 15359 89
imp 15214 15360
imp 2035 15361
all 15362
spec 15363 5 2150
spec 15353 1 15364
mp 713 15365 2150
* 313 1908
s 15367
= 7 15368
imp 15369 89
all 15370
imp 15371 89
* 1 15368
+ 15373 5
= 2393 15374
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 15372 15379
imp 15380 89
imp 15381 15344
imp 15337 15382
imp 13744 15214
imp 2035 15384
all 15385
spec 15386 5 2150
spec 15383 1 15387
mp 713 15388 2150
mp 13697 15389 2150
mp 14925 15366 15390
intro 15391
spec 13839 394 13840
spec 11009 394 11010
mp 895 15394 2150
mp 7198 15393 15395
mp 15333 15396 2150
mp 713 15392 15397
mp 14816 2150 15398
intro 15399
* 6 720
s 15401
= 184 15402
imp 15403 89
all 15404
imp 15405 89
* 1 15402
+ 15407 17
= 142 15408
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 15406 15413
imp 15414 89
subst 1205 5 394 2150 3133
* 891 825
s 15417
= 7 15418
imp 15419 89
all 15420
imp 15421 89
* 1 15418
+ 15423 5
= 1908 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15422 15429
imp 15430 89
* 1864 720
s 15432
= 7 15433
imp 15434 89
all 15435
imp 15436 89
* 1 15433
+ 15438 5
= 142 15439
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 15437 15444
imp 15445 89
= 592 15418
imp 15447 89
all 15448
imp 15449 89
+ 15423 142
= 1908 15451
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
imp 15450 15456
imp 15457 89
* 1864 1908
s 15459
= 2506 15460
imp 15461 89
all 15462
imp 15463 89
* 1 15460
+ 15465 394
= 2393 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 15464 15471
imp 15472 89
= 7 15460
imp 15474 89
all 15475
imp 15476 89
+ 15465 5
= 2393 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 15477 15483
imp 15484 89
imp 15485 3175
imp 15473 15486
* 2463 2393
s 15488
= 184 15489
imp 15490 89
all 15491
imp 15492 89
* 1 15489
+ 15494 17
= 2659 15495
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 15493 15500
imp 15501 89
= 7 15489
imp 15503 89
all 15504
imp 15505 89
+ 15494 5
= 2659 15507
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 15506 15512
imp 15513 89
imp 15514 119
imp 15502 15515
all 15516
* 313 2659
s 15518
= 184 15519
imp 15520 89
all 15521
imp 15522 89
* 1 15519
+ 15524 17
= 2731 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15523 15530
imp 15531 89
= 7 15519
imp 15533 89
all 15534
imp 15535 89
+ 15524 5
= 2731 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15536 15542
imp 15543 89
imp 15544 119
imp 15532 15545
all 15546
all 15547
= 3424 492
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
imp 490 15553
imp 15554 89
= 3424 647
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 646 15560
imp 15561 89
imp 15562 119
imp 15555 15563
all 15564
all 15565
all 15566
spec 660 825 2150
spec 15567 720 15568
spec 15548 394 15569
spec 15517 127 15570
spec 15487 1 15571
mp 15458 15572 2150
mp 15431 15573 2150
subst 15446 127 1 15574 2150
intro 15575
* 6 1908
s 15577
= 184 15578
imp 15579 89
all 15580
imp 15581 89
* 1 15578
+ 15583 17
= 2393 15584
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
imp 15582 15589
imp 15590 89
refl 394
law 15592
subst 6239 394 5 15416 15593
subst 15591 5 394 15594 2150
mp 15431 15576 15595
subst 15415 394 5 15416 15596
mp 14816 2150 15597
intro 15598
mp 15333 15400 15599
intro 15600
dne 15601
intro 15602
intro 15603
gen 15604
gen 15605
mp 15125 15331 15606
intro 15607
intro 15608
mp 15147 2150 2150
intro 15610
intro 15611
mp 15149 2150 15612
intro 15613
dne 15614
mp 15147 15609 15615
intro 15616
mp 15143 2150 2150
intro 15618
intro 15619
mp 15149 2150 15620
intro 15621
dne 15622
mp 15143 15617 15623
intro 15624
mp 15150 15625 2150
mp 15330 2150 15626
intro 15627
gen 15628
mp 15152 15323 15629
intro 15630
dne 15631
mp 15128 2150 15632
intro 15633
gen 15634
mp 15104 15121 15635
intro 15636
dne 15637
mp 15102 2150 15638
intro 15639
gen 15640
mp 15047 15091 15641
intro 15642
dne 15643
intro 15644
imp 201 123
imp 12567 15646
spec 139 208 15273
spec 15647 17 15648
spec 117 1 2150
mp 117 15649 15650
mp 453 15651 2150
mp 294 15645 15652
intro 15653
intro 15654
gen 15655
mp 15066 15090 15656
mp 15050 15053 15657
intro 15658
intro 15659
intro 15660
gen 15661
gen 15662
gen 15663
gen 15664
mp 694 15041 15665
intro 15666
+ 500 5
= 15668 394
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 646 15673
imp 15674 89
+ 500 17
= 15676 394
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
imp 490 15681
imp 15682 89
= 695 15130
imp 15684 89
all 15685
imp 15686 89
* 15130 1
+ 15688 127
= 15689 542
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15687 15694
imp 15695 89
= 7 15130
imp 15697 89
all 15698
imp 15699 89
+ 15688 5
= 15701 542
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 15700 15706
imp 15707 89
imp 15708 1594
imp 15696 15709
* 15157 1
+ 15711 17
= 15712 549
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
imp 15161 15717
imp 15718 89
= 7 15157
imp 15720 89
all 15721
imp 15722 89
+ 15711 5
= 15724 549
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 15723 15729
imp 15730 89
imp 15731 119
imp 15719 15732
all 15733
= 617 720
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 616 15739
imp 15740 89
= 319 720
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 317 15746
imp 15747 89
imp 15748 119
imp 15741 15749
all 15750
all 15751
spec 636 142 2150
spec 15752 332 15753
spec 15734 5 15754
spec 15710 1 15755
+ 15135 5
= 542 15757
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
imp 15700 15762
imp 15763 89
imp 15764 15708
* 544 1
+ 15766 5
= 15767 549
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 548 15772
imp 15773 89
imp 558 15774
all 15775
= 720 348
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 337 15781
imp 15782 89
= 339 720
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
imp 337 15788
imp 15789 89
imp 15783 15790
all 15791
all 15792
spec 641 142 2150
spec 15793 127 15794
spec 15776 17 15795
spec 15765 5 15796
mp 499 15797 2150
mp 15683 15756 15798
spec 15765 1 15796
mp 654 15800 2150
mp 15675 15799 15801
intro 15802
intro 15803
gen 15804
gen 15805
gen 15806
gen 15807
gen 15808
mp 661 15667 15809
intro 15810
mp 337 2150 2150
intro 15812
intro 15813
mp 354 2150 15814
intro 15815
dne 15816
mp 337 2150 15817
mp 352 2150 2150
intro 15819
intro 15820
mp 354 2150 15821
intro 15822
dne 15823
spec 15678 1 2150
* 458 5
+ 15826 17
= 15827 1
subst 4778 142 348 2150 8247
= 15827 42
= 500 491
spec 66 333 2150
spec 15831 1 15832
refl 339
law 15834
subst 15830 338 347 15833 15835
subst 15828 348 142 15829 15836
mp 340 15825 15837
intro 15838
mp 15680 2150 15839
intro 15840
gen 15841
mp 351 15824 15842
intro 15843
dne 15844
mp 343 15818 15845
intro 15846
intro 15847
gen 15848
gen 15849
gen 15850
gen 15851
mp 642 15811 15852
intro 15853
imp 603 89
all 15855
+ 598 17
= 599 15857
= 8235 4395
= 142 127
imp 15859 15860
spec 8240 17 8241
spec 15861 598 15862
+ 10362 142
= 15864 1
* 593 1
+ 15866 127
+ 10362 127
= 15867 15868
= 695 593
imp 15870 89
all 15871
imp 15872 89
= 592 891
imp 15874 89
all 15875
imp 15876 89
+ 1295 127
= 15878 542
+ 15866 142
= 15880 542
imp 15881 219
imp 15879 15882
imp 15877 15883
= 2506 1864
imp 15885 89
all 15886
imp 15887 89
+ 2039 142
= 15889 549
* 891 1
+ 15891 394
= 15892 549
imp 15893 219
imp 15890 15894
imp 15888 15895
all 15896
= 2585 2463
imp 15898 89
all 15899
imp 15900 89
+ 2365 394
= 15902 720
* 1864 1
+ 15904 17
= 15905 720
imp 15906 219
imp 15903 15907
imp 15901 15908
all 15909
all 15910
= 592 2511
imp 15912 89
all 15913
imp 15914 89
+ 2916 127
= 15916 825
* 2463 1
+ 15918 17
= 15919 825
imp 15920 219
imp 15917 15921
imp 15915 15922
all 15923
all 15924
all 15925
all 8170
spec 611 394 2150
spec 15927 142 15928
spec 15926 17 15929
spec 15911 127 15930
spec 15897 1 15931
spec 15884 5 15932
mp 15873 15933 2150
mp 603 15934 2150
mp 600 15935 2150
mp 123 13127 15936
= 2506 891
imp 15938 89
all 15939
imp 15940 89
= 15864 542
= 15867 542
imp 15943 294
imp 15942 15944
imp 15941 15945
= 2585 1864
imp 15947 89
all 15948
imp 15949 89
+ 2039 394
= 15951 549
+ 15891 142
= 15953 549
imp 15954 219
imp 15952 15955
imp 15950 15956
all 15957
= 2649 2463
imp 15959 89
all 15960
imp 15961 89
+ 2365 542
= 15963 720
imp 15964 15907
imp 15962 15965
all 15966
all 15967
spec 15926 127 15929
spec 15968 17 15969
spec 15958 5 15970
spec 15946 1 15971
mp 597 15972 2150
mp 600 15973 2150
mp 603 15974 2150
mp 219 15937 15975
subst 1205 5 1 15976 3133
subst 755 1 5 15977 3018
refl 15857
law 15979
subst 15869 5 1 15978 15980
= 1 15878
refl 602
law 15983
subst 15982 602 394 2150 15984
subst 4896 602 15857 15981 15985
subst 15865 394 15857 15986 2150
mp 15858 15863 15987
mp 6016 2150 15988
intro 15989
gen 15990
mp 15856 2150 15991
intro 15992
dne 15993
mp 37 2150 15994
intro 15995
gen 15996
mp 620 2150 15997
intro 15998
dne 15999
intro 16000
mp 628 2150 2150
intro 16002
intro 16003
mp 630 2150 16004
intro 16005
dne 16006
mp 628 16001 16007
intro 16008
mp 317 2150 2150
intro 16010
intro 16011
mp 630 2150 16012
intro 16013
dne 16014
mp 317 16009 16015
intro 16016
mp 631 16017 2150
intro 16018
mp 621 2150 2150
intro 16020
intro 16021
mp 623 2150 16022
intro 16023
dne 16024
mp 621 16019 16025
intro 16026
intro 10284
intro 16028
mp 623 2150 16029
intro 16030
dne 16031
mp 616 16027 16032
intro 16033
mp 624 16034 2150
intro 16035
intro 16036
gen 16037
gen 16038
gen 16039
gen 16040
mp 637 15854 16041
intro 16042
s 15864
+ 16044 1
= 16045 15864
imp 16046 89
all 16047
imp 16048 89
spec 196 599 2150
+ 15878 1
= 16051 15864
imp 16052 89
all 16053
imp 16054 89
= 16045 15878
imp 16056 89
all 16057
imp 16058 89
+ 10707 394
s 16060
+ 16061 1
+ 11380 142
= 16062 16063
imp 16064 89
all 16065
imp 16066 89
+ 16063 1
= 16068 5
imp 16069 89
all 16070
imp 16071 89
= 16062 5
imp 16073 89
all 16074
imp 16075 89
imp 16072 16076
imp 16067 16077
* 1864 142
+ 16079 542
s 16080
+ 16081 1
= 16082 17
imp 16083 89
all 16084
imp 16085 89
= 16082 5
imp 16087 89
all 16088
imp 16089 89
imp 123 16090
imp 16086 16091
all 16092
s 599
spec 140 16094 2150
spec 16093 602 16095
spec 16078 599 16096
+ 10362 593
+ 16098 1
= 16099 15878
imp 16100 89
all 16101
imp 16102 89
= 16045 16098
imp 16104 89
all 16105
imp 16106 89
+ 10707 891
= 16062 16108
imp 16109 89
all 16110
imp 16111 89
+ 16108 1
= 16113 5
imp 16114 89
all 16115
imp 16116 89
imp 16117 16076
imp 16112 16118
+ 598 591
spec 16093 16120 16095
spec 16119 602 16121
+ 10362 591
+ 16123 1
= 16124 16098
imp 16125 89
all 16126
imp 16127 89
= 16045 16123
imp 16129 89
all 16130
imp 16131 89
+ 10707 593
= 16062 16133
imp 16134 89
all 16135
imp 16136 89
+ 16133 1
= 16138 5
imp 16139 89
all 16140
imp 16141 89
imp 16142 16076
imp 16137 16143
+ 598 313
spec 16093 16145 16095
spec 16144 16120 16146
= 16094 16145
= 16044 1
imp 16149 16076
spec 125 16094 2150
spec 16150 16145 16151
= 1 16123
addS 598 127
law 16154
refl 16145
law 16156
subst 16153 16145 16094 16155 16157
mp 16148 16152 16158
mp 16132 16147 16159
= 11368 10362
imp 16161 89
all 16162
imp 16163 89
+ 10707 1
= 16165 10707
imp 16166 89
all 16167
imp 16168 89
+ 10707 5
= 16138 16170
imp 16171 89
all 16172
imp 16173 89
imp 8303 16174
imp 16169 16175
+ 16079 1
= 16177 16079
imp 16178 89
all 16179
imp 16180 89
+ 16079 17
+ 16182 1
+ 16079 5
= 16183 16184
imp 16185 89
all 16186
imp 16187 89
imp 123 16188
imp 16181 16189
all 16190
+ 14009 1
= 16192 127
imp 16193 89
all 16194
imp 16195 89
+ 14009 17
+ 16197 1
= 16198 150
imp 16199 89
all 16200
imp 16201 89
imp 123 16202
imp 16196 16203
all 16204
all 16205
spec 159 598 2150
spec 16206 598 16207
spec 16191 313 16208
spec 16176 591 16209
spec 107 598 2150
mp 16164 16210 16211
mp 597 16212 2150
mp 16128 16160 16213
mp 16107 16122 16214
+ 1295 1
= 16216 15878
imp 16217 89
all 16218
imp 16219 89
= 16099 1295
imp 16221 89
all 16222
imp 16223 89
= 16113 11380
imp 16225 89
all 16226
imp 16227 89
= 11381 5
imp 16229 89
all 16230
imp 16231 89
imp 16232 16117
imp 16228 16233
+ 16079 1864
+ 16235 1
= 16236 17
imp 16237 89
all 16238
imp 16239 89
= 16236 5
imp 16241 89
all 16242
imp 16243 89
imp 123 16244
imp 16240 16245
all 16246
spec 140 16120 2150
spec 16247 601 16248
spec 16234 602 16249
* 593 183
+ 16251 1
= 16252 1295
imp 16253 89
all 16254
imp 16255 89
= 16099 16251
imp 16257 89
all 16258
imp 16259 89
* 891 313
= 16113 16261
imp 16262 89
all 16263
imp 16264 89
+ 16261 1
= 16266 5
imp 16267 89
all 16268
imp 16269 89
imp 16270 16117
imp 16265 16271
* 591 6
spec 16247 16273 16248
spec 16272 601 16274
= 16120 16273
= 16098 1
imp 16277 16117
spec 125 16120 2150
spec 16278 16273 16279
= 1 16251
mulS 591 5
law 16282
refl 16273
law 16284
subst 16281 16273 16120 16283 16285
mp 16276 16280 16286
mp 16260 16275 16287
= 16266 2039
imp 16289 89
all 16290
imp 16291 89
imp 2189 16292
imp 10706 16293
= 2649 1864
imp 16295 89
all 16296
imp 16297 89
= 12382 2365
imp 16299 89
all 16300
imp 16301 89
imp 123 16302
imp 16298 16303
all 16304
= 5056 127
imp 16306 89
all 16307
imp 16308 89
* 2463 17
+ 16310 1
= 16311 163
imp 16312 89
all 16313
imp 16314 89
imp 123 16315
imp 16309 16316
all 16317
all 16318
spec 172 591 2150
spec 16319 591 16320
spec 16305 6 16321
spec 16294 1 16322
mp 10702 16323 10740
mp 201 16324 2150
mp 16256 16288 16325
mp 16224 16250 16326
= 602 602
spec 16218 17 2150
mp 16328 16329 15984
intro 16330
mp 16220 16327 16331
mp 16103 16215 16332
mp 16059 16097 16333
= 602 599
= 15878 1
imp 16336 16072
spec 125 602 2150
spec 16337 599 16338
= 1 15864
refl 599
law 16341
subst 16340 599 394 2150 16342
subst 16336 394 599 16343 2150
mp 16335 16339 16344
mp 16055 16334 16345
mp 16049 16050 16346
intro 16347
mp 201 16348 12774
intro 16349
dne 16350
intro 16351
intro 16352
intro 16353
gen 16354
gen 16355
gen 16356
gen 16357
gen 16358
gen 16359
mp 612 16043 16360
intro 16361
mp 219 12889 9996
imp 1594 136
spec 125 5 2150
spec 16364 1 16365
subst 755 1 5 2150 3018
mp 119 16366 16367
mp 123 2150 16368
intro 16369
mp 1010 16363 16370
intro 16371
gen 16372
gen 16373
mp 590 16362 16374
intro 16375
+ 5 347
= 16377 142
spec 3298 347 2150
* 5 458
+ 17 16380
= 16381 1
spec 2242 347 2243
subst 16382 348 142 15829 16383
mp 16378 16379 16384
intro 16385
mp 3300 2150 16386
intro 16387
gen 16388
mp 351 15824 16389
intro 16390
dne 16391
intro 16392
gen 16393
gen 16394
gen 16395
gen 16396
mp 587 16376 16397
intro 16398
s 8194
* 16400 1
* 15130 17
s 16402
= 16401 16403
imp 16404 89
all 16405
imp 16406 89
imp 1546 16407
all 16408
imp 16409 89
all 16410
imp 219 398
imp 259 16412
all 16413
* 6 542
s 16415
* 16416 1
* 13623 17
s 16418
= 16417 16419
imp 16420 89
all 16421
imp 16422 89
imp 453 16423
all 16424
imp 16425 89
all 16426
imp 16427 89
imp 16414 16428
imp 389 16429
spec 472 17 2150
spec 16430 5 16431
mp 523 16432 2150
mp 530 16433 2150
+ 15135 127
= 5 16435
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
imp 15687 16440
imp 16441 89
imp 729 14816
imp 713 16443
all 16444
all 16445
imp 16446 89
imp 16442 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
s 15826
* 457 394
+ 16454 17
* 16453 16455
+ 394 16456
= 16457 492
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 490 16462
imp 16463 89
* 15157 127
s 16465
* 15156 549
+ 16467 142
* 16466 16468
+ 549 16469
= 16470 551
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 548 16475
imp 16476 89
imp 558 16477
imp 541 16478
all 16479
all 16480
imp 16481 89
imp 16464 16482
imp 16483 89
s 338
* 332 142
+ 16486 5
* 16485 16487
+ 142 16488
spec 16450 16489 2150
= 25 457
imp 16491 89
all 16492
imp 16493 89
spec 11476 332 11477
= 143 457
imp 16496 89
all 16497
imp 16498 89
imp 9851 136
imp 8116 16500
= 143 17
imp 16502 89
all 16503
imp 16504 89
imp 123 665
imp 16505 16506
all 16507
spec 140 5 2150
spec 16508 127 16509
spec 16501 332 16510
mp 7113 16511 2150
+ 2298 1
= 16513 457
imp 16514 89
all 16515
imp 16516 89
= 143 2298
imp 16518 89
all 16519
imp 16520 89
* 51 394
= 2872 16522
imp 16523 89
all 16524
imp 16525 89
+ 16522 1
= 16527 5
imp 16528 89
all 16529
imp 16530 89
imp 16531 9851
imp 16526 16532
= 2904 17
imp 16534 89
all 16535
imp 16536 89
imp 123 8120
imp 16537 16538
all 16539
spec 140 127 2150
spec 16540 2218 16541
spec 16533 332 16542
= 127 2218
spec 9872 2218 9873
= 1 2298
spec 56 127 2150
refl 2218
law 16548
subst 16546 2218 127 16547 16549
mp 16544 16545 16550
mp 16521 16543 16551
= 16527 598
imp 16553 89
all 16554
imp 16555 89
imp 9851 16556
imp 8076 16557
= 246 593
imp 16559 89
all 16560
imp 16561 89
+ 2207 1
= 16563 1295
imp 16564 89
all 16565
imp 16566 89
imp 123 16567
imp 16562 16568
all 16569
= 16563 163
imp 16571 89
all 16572
imp 16573 89
imp 123 16574
imp 523 16575
all 16576
all 16577
spec 172 51 2150
spec 16578 183 16579
spec 16570 127 16580
spec 16558 127 16581
spec 250 17 2150
mp 8072 16582 16583
spec 107 127 2150
mp 11720 16584 16585
mp 16517 16552 16586
mp 16499 16512 16587
mp 16494 16495 16588
mp 490 2150 16589
* 1 16487
+ 16591 142
* 16592 333
+ 16593 5
= 16489 16594
spec 16459 16592 2150
s 500
* 16597 16455
+ 394 16598
* 1 16455
+ 16600 394
* 16601 458
+ 16602 17
= 16599 16603
s 15688
* 15129 542
+ 16606 5
* 16605 16607
+ 542 16608
* 1 16607
+ 16610 542
* 16611 15130
+ 16612 5
= 16609 16613
all 16614
s 15711
* 15156 17
+ 16617 5
* 16616 16618
+ 17 16619
* 1 16618
+ 16621 17
* 16622 15157
+ 16623 5
= 16620 16624
all 16625
all 16626
spec 485 332 2150
spec 16627 142 16628
spec 16615 5 16629
spec 16604 1 16630
mp 16595 16596 16631
intro 16632
mp 16461 16590 16633
intro 16634
mp 16464 2150 16635
= 15766 16469
imp 16637 89
all 16638
imp 16639 89
* 14171 1
= 16641 5
imp 16642 89
all 16643
imp 16644 89
+ 720 5
= 16646 14208
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 14207 16651
imp 16652 89
imp 16645 16653
imp 14215 16654
+ 16606 127
* 16403 16656
= 184 14217
imp 16658 89
all 16659
imp 16660 89
+ 14222 17
= 825 16662
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16661 16667
imp 16668 89
* 14217 1
= 16670 5
imp 16671 89
all 16672
imp 16673 89
+ 825 5
= 16675 16662
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16661 16680
imp 16681 89
imp 16674 16682
imp 16669 16683
all 16684
= 184 14933
imp 16686 89
all 16687
imp 16688 89
+ 14938 17
= 1908 16690
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
imp 16689 16695
imp 16696 89
* 14933 1
= 16698 5
imp 16699 89
all 16700
imp 16701 89
+ 1908 5
= 16703 16690
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 16689 16708
imp 16709 89
imp 16702 16710
imp 16697 16711
all 16712
all 16713
= 2393 492
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 490 16719
imp 16720 89
+ 2393 5
= 16722 492
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
imp 490 16727
imp 16728 89
imp 504 16729
imp 16721 16730
all 16731
all 16732
all 16733
spec 518 542 2150
spec 16734 394 16735
spec 16714 5 16736
spec 16685 1 16737
spec 16655 16657 16738
mp 558 16739 2150
= 15766 16466
imp 16741 89
all 16742
imp 16743 89
* 891 549
s 16745
* 16746 142
s 16747
= 16641 16748
imp 16749 89
all 16750
imp 16751 89
* 16748 5
= 16641 16753
imp 16754 89
all 16755
imp 16756 89
imp 16752 16757
= 16670 17
imp 16759 89
all 16760
imp 16761 89
= 16670 69
imp 16763 89
all 16764
imp 16765 89
imp 16762 16766
all 16767
spec 279 16400 2150
spec 16768 16403 16769
spec 16758 16656 16770
* 6 549
s 16772
* 16773 1
= 16774 16748
imp 16775 89
all 16776
imp 16777 89
imp 7666 16778
spec 16779 5 2150
mp 541 16780 2150
mp 16744 16771 16781
mp 16640 16740 16782
intro 16783
intro 16784
gen 16785
gen 16786
mp 16481 16636 16787
intro 16788
mp 16484 16490 16789
intro 16790
mp 16452 2150 16791
intro 16792
gen 16793
mp 16411 16434 16794
intro 16795
dne 16796
intro 16797
intro 16798
intro 16799
gen 16800
gen 16801
gen 16802
gen 16803
mp 582 16399 16804
intro 16805
mp 490 2150 2150
intro 16807
intro 16808
mp 498 2150 16809
intro 16810
dne 16811
mp 490 2150 16812
mp 496 2150 2150
intro 16814
intro 16815
mp 498 2150 16816
intro 16817
dne 16818
+ 542 17
= 16820 16435
imp 16821 89
all 16822
imp 16823 89
= 15688 17
imp 16825 89
all 16826
+ 549 127
+ 15162 142
= 16828 16829
imp 16830 89
all 16831
imp 16832 89
* 8 15130
+ 16834 127
= 16820 16835
spec 16831 8 2150
* 18 15157
+ 16838 142
= 4395 16839
* 5 15130
+ 16841 127
= 1 549
refl 542
law 16844
subst 16843 542 16842 2150 16845
* 17 15157
+ 16847 142
+ 16848 1
= 16849 16839
* 15157 5
= 1 16851
refl 15688
law 16853
subst 16852 15688 17 2150 16854
subst 1364 17 15688 16855 6026
+ 16848 16851
= 16857 1
* 1 6717
* 5 6717
+ 783 127
+ 16860 16861
+ 5 16862
+ 2455 16863
+ 16859 16864
+ 1 16865
= 1 16839
= 16839 1
+ 16860 783
+ 5 16869
+ 2455 16870
+ 16859 16871
+ 1 16872
+ 16873 127
* 5 6779
* 17 6779
+ 16876 6017
+ 17 16877
+ 963 16878
+ 16875 16879
+ 5 16880
+ 16881 142
= 16882 1
+ 16872 127
+ 1 16884
+ 16880 142
+ 5 16886
= 16887 8
= 16886 1
+ 16871 127
+ 16859 16890
+ 16879 142
+ 16875 16892
+ 16875 1
= 16893 16894
= 16892 1
+ 16870 127
+ 2455 16897
+ 16878 142
+ 963 16899
+ 963 1
= 16900 16901
= 16899 1
+ 16869 127
+ 5 16904
+ 16877 142
+ 17 16906
= 16907 25
+ 16877 1
+ 6017 1
+ 16876 16910
= 16909 16911
* 542 549
* 127 16913
+ 16914 5
+ 16915 1
+ 16914 8
= 16916 16917
all 16918
spec 23 16860 2150
spec 16919 783 16920
spec 16912 127 16921
refl 16905
law 16923
subst 16908 16904 16862 16922 16924
+ 16878 1
+ 17 16909
= 16926 16927
+ 127 8
= 174 16929
all 16930
spec 23 5 2150
spec 16931 16869 16932
spec 16928 127 16933
subst 16903 16905 16863 16925 16934
refl 16898
law 16936
subst 16902 16897 16863 16935 16937
+ 16879 1
+ 963 16926
= 16939 16940
+ 9027 5
+ 16942 1
+ 9027 8
= 16943 16944
all 16945
spec 23 2455 2150
spec 16946 16870 16947
spec 16941 127 16948
subst 16896 16898 16864 16938 16949
refl 16891
law 16951
subst 16895 16890 16864 16950 16952
+ 16880 1
+ 16875 16939
= 16954 16955
* 17 16913
+ 16957 5
+ 16958 1
+ 16957 8
= 16959 16960
all 16961
spec 23 16859 2150
spec 16962 16871 16963
spec 16956 127 16964
subst 16889 16891 16865 16953 16965
refl 16885
law 16967
subst 16888 16884 16865 16966 16968
+ 16881 1
+ 5 16954
= 16970 16971
spec 23 1 2150
spec 22 16872 16973
spec 16972 127 16974
subst 16883 16885 16866 16969 16975
= 16839 8235
= 16838 1
+ 6717 394
+ 51 16979
* 13 16980
+ 6779 542
+ 51 16982
* 9702 16983
= 16984 1
+ 16859 2455
+ 1 16986
+ 16987 16870
+ 16875 963
+ 5 16989
+ 16990 16878
= 16991 1
+ 16986 16870
+ 1 16993
+ 16989 16878
+ 5 16995
= 16996 8
+ 16989 1
+ 16875 16901
= 16998 16999
spec 16962 2455 16963
spec 17000 16870 17001
refl 16994
law 17003
subst 16997 16993 16872 17002 17004
+ 16990 1
+ 5 16998
= 17006 17007
spec 22 16986 16973
spec 17008 16870 17009
subst 16992 16994 16873 17005 17010
* 1 16980
* 5 16980
+ 17012 17013
* 5 16983
* 17 16983
+ 17015 17016
= 17017 1
+ 16987 17013
+ 16990 17016
= 17020 17006
= 17016 1
* 5 16979
+ 12635 17023
* 17 16982
+ 6490 17025
= 17026 1
+ 5 17023
+ 17 17025
= 17029 25
+ 6779 1
* 17 17031
+ 16876 70
= 17032 17033
* 127 8
+ 163 268
= 17035 17036
all 17037
spec 74 5 2150
spec 17038 6717 17039
spec 17034 394 17040
refl 17028
law 17042
subst 17030 17023 16869 17041 17043
+ 1 17025
= 17026 17045
refl 17024
law 17047
subst 17046 12635 5 4100 17048
subst 17027 17028 16870 17044 17049
* 17 246
+ 6490 70
= 17051 17052
spec 17038 51 17039
spec 17053 16979 17054
subst 17022 17024 16870 17050 17055
refl 17019
law 17057
subst 17021 17013 16870 17056 17058
+ 1 17016
= 17017 17060
= 17015 1
* 1 16979
+ 52 17063
* 5 16982
+ 12635 17065
= 17066 1
+ 1 17063
+ 5 17065
= 17069 8
* 5 17031
+ 16875 59
= 17071 17072
spec 73 6717 12646
spec 17073 394 17074
refl 17068
law 17076
subst 17070 17063 16986 17075 17077
+ 1 17065
= 17066 17079
refl 17064
law 17081
subst 17080 52 1 12639 17082
subst 17067 17068 16987 17078 17083
spec 12645 16979 12647
subst 17062 17064 16987 17084 17085
refl 17014
law 17087
subst 17061 17012 16987 17086 17088
subst 17018 17019 16988 17059 17089
* 9702 1
+ 59 70
= 17091 17092
spec 80 1 2150
spec 79 5 17094
spec 17093 16980 17095
subst 16985 17014 16988 17090 17096
subst 16985 16988 16873 17011 17097
* 13 15130
* 9702 15157
= 17100 17091
= 15157 1
+ 16979 51
+ 16982 51
= 17104 1
+ 51 394
+ 6717 17106
+ 6779 246
+ 51 17031
= 17108 17109
+ 16913 8
+ 16913 1
+ 5 17112
= 17111 17113
all 17114
spec 34 6717 2150
spec 17115 51 17116
spec 17110 394 17117
+ 6717 4437
+ 542 51
+ 6779 17120
= 17121 17031
spec 9367 51 9368
refl 17119
law 17124
subst 17122 4437 17106 17123 17125
+ 16982 1
+ 6779 2904
= 17127 17128
+ 16913 5
+ 17130 1
= 17131 17111
all 17132
spec 23 6717 2150
spec 17133 394 17134
spec 17129 51 17135
subst 17105 17119 17107 17126 17136
subst 17105 17107 16980 17118 17137
s 16979
= 1 17104
+ 16979 0
s 17141
+ 16982 0
s 17143
= 17144 208
add0 16979
law 17146
refl 17142
law 17148
subst 17145 17141 16979 17147 17149
addS 16979 0
law 17151
subst 17105 17142 17139 17150 17152
refl 17103
law 17154
subst 17140 17103 17139 17153 17155
= 15157 208
= 15156 1
* 4423 394
* 17106 542
= 17160 1
+ 394 6717
spec 9367 6717 9368
+ 16522 6717
* 51 542
+ 17165 6779
+ 1 6779
= 17166 17167
spec 56 394 2150
refl 17164
law 17170
subst 17168 16522 394 17169 17171
* 17106 1
+ 55 1451
= 17173 17174
spec 11157 142 11158
spec 17175 394 17176
subst 17161 17164 17162 17172 17177
subst 17161 17162 16979 17163 17178
= 15156 4172
= 593 1
= 1 4437
= 4437 1
= 4011 208
add0 142
law 17185
refl 12339
law 17187
subst 17184 12338 142 17186 17188
addS 142 0
law 17190
subst 17183 12339 591 17189 17191
refl 4435
law 17193
subst 17182 4435 591 17192 17194
subst 17181 4435 4423 4440 17195
refl 15129
law 17197
subst 17180 591 4423 17196 17198
subst 17158 17159 16979 17179 17199
refl 15130
law 17201
subst 17157 15129 16979 17200 17202
subst 17102 17139 17103 17156 17203
subst 17102 17103 16980 17138 17204
refl 17099
law 17206
subst 17101 15130 16980 17205 17207
= 16838 15162
refl 16834
law 17210
subst 17209 8 13 9724 17211
subst 16978 17099 16981 17208 17212
subst 16978 16981 16873 17098 17213
refl 16835
law 17215
subst 16977 16834 16873 17214 17216
subst 16868 16874 16866 16976 17217
subst 16867 16835 16866 17218 17216
+ 16863 16987
+ 6017 142
+ 16876 17221
+ 17 17222
+ 17223 16990
= 17224 1
+ 2455 16862
+ 16859 17226
+ 1 17227
+ 5 17228
+ 963 17222
+ 16875 17230
+ 5 17231
+ 17 17232
= 17233 1
+ 5 17227
+ 1 17235
+ 17 17231
+ 5 17237
= 17238 8
= 17237 1
+ 5 17226
+ 16859 17241
+ 17 17230
+ 16875 17243
= 17244 16894
+ 17 16901
+ 963 25
= 17246 17247
+ 5 128
= 16929 17249
all 17250
spec 34 5 2150
spec 17251 2455 17252
spec 17248 16862 17253
refl 17242
law 17255
subst 17245 17241 16864 17254 17256
+ 17 16894
+ 16875 25
= 17258 17259
spec 17251 16859 17252
spec 17260 17226 17261
subst 17240 17242 16865 17257 17262
refl 17236
law 17264
subst 17239 17235 16865 17263 17265
spec 17251 1 17252
spec 32 17227 17267
subst 17234 17236 16866 17266 17268
+ 16862 16987
+ 5 17270
+ 17222 16990
+ 17 17272
= 17273 25
= 17272 1
+ 2455 16861
+ 16859 17276
+ 1 17277
+ 16860 17278
+ 963 17221
+ 16875 17280
+ 5 17281
+ 16876 17282
= 17283 1
+ 16860 17277
+ 1 17285
+ 16876 17281
+ 5 17287
= 17288 8
= 17287 1
+ 16860 17276
+ 16859 17291
+ 16876 17280
+ 16875 17293
= 17294 16894
+ 16876 16901
+ 16876 1
+ 963 17297
= 17296 17298
+ 16914 1
+ 5 17300
= 16917 17301
all 17302
spec 34 16860 2150
spec 17303 2455 17304
spec 17299 16861 17305
refl 17292
law 17307
subst 17295 17291 17226 17306 17308
+ 16876 16894
+ 16875 17297
= 17310 17311
spec 17303 16859 17304
spec 17312 17276 17313
subst 17290 17292 17227 17309 17314
refl 17286
law 17316
subst 17289 17285 17227 17315 17317
+ 16876 8
+ 5 17297
= 17319 17320
spec 17303 1 17304
spec 17321 17277 17322
subst 17284 17286 17228 17318 17323
+ 16861 16987
+ 16860 17325
+ 17221 16990
+ 16876 17327
= 17328 17297
= 17327 1
+ 2455 127
+ 16859 17331
+ 1 17332
+ 783 17333
+ 963 142
+ 16875 17335
+ 5 17336
+ 6017 17337
= 17338 1
+ 783 17332
+ 1 17340
+ 6017 17336
+ 5 17342
= 17343 8
= 17342 1
+ 783 17331
+ 16859 17346
+ 6017 17335
+ 16875 17348
= 17349 16894
+ 6017 16901
+ 963 16910
= 17351 17352
+ 5842 8
+ 5842 1
+ 5 17355
= 17354 17356
all 17357
spec 34 783 2150
spec 17358 2455 17359
spec 17353 127 17360
refl 17347
law 17362
subst 17350 17346 17276 17361 17363
+ 6017 16894
+ 16875 16910
= 17365 17366
spec 17358 16859 17359
spec 17367 17331 17368
subst 17345 17347 17277 17364 17369
refl 17341
law 17371
subst 17344 17340 17277 17370 17372
+ 6017 8
+ 5 16910
= 17374 17375
spec 17358 1 17359
spec 17376 17332 17377
subst 17339 17341 17278 17373 17378
+ 127 16987
+ 783 17380
+ 142 16990
+ 6017 17382
= 17383 16910
= 17382 1
+ 127 16986
+ 1 17386
+ 142 16989
+ 5 17388
= 17389 8
= 17388 1
+ 127 2455
+ 16859 17392
+ 142 963
+ 16875 17394
= 17395 16894
spec 8900 2455 8901
refl 17393
law 17398
subst 17396 17392 17331 17397 17399
+ 142 16894
+ 16875 143
= 17401 17402
+ 394 8
+ 5 2872
= 17404 17405
all 17406
spec 34 127 2150
spec 17407 16859 17408
spec 17403 2455 17409
subst 17391 17393 17332 17400 17410
refl 17387
law 17412
subst 17390 17386 17332 17411 17413
spec 17407 1 17408
spec 4430 16986 17415
subst 17385 17387 17333 17414 17416
refl 17381
law 17418
subst 17384 17380 17333 17417 17419
+ 17221 1
+ 6017 143
= 17421 17422
+ 5842 5
+ 17424 1
= 17425 17354
all 17426
spec 23 783 2150
spec 17427 127 17428
spec 17423 16987 17429
subst 17330 17381 17334 17420 17430
subst 17330 17334 17278 17379 17431
refl 17326
law 17433
subst 17329 17325 17278 17432 17434
+ 17222 1
+ 16876 17421
= 17436 17437
spec 16919 16861 16920
spec 17438 16987 17439
subst 17275 17326 17279 17435 17440
subst 17275 17279 17228 17324 17441
refl 17271
law 17443
subst 17274 17270 17228 17442 17444
+ 17223 1
+ 17 17436
= 17446 17447
spec 16931 16862 16932
spec 17448 16987 17449
subst 17225 17271 17229 17445 17450
subst 17225 17229 16866 17269 17451
+ 16863 15688
+ 17223 16851
= 17454 17446
= 16851 1
* 16980 1
* 16983 5
= 17458 1
* 16979 1
+ 55 17460
* 16982 5
+ 764 17462
= 17463 1
+ 1 17460
+ 5 17462
= 17466 8
= 17462 1
+ 6955 1451
* 6779 5
+ 17470 2323
= 17471 1
+ 16859 1451
+ 16875 2323
= 17474 16894
= 6246 4172
spec 66 394 2150
spec 17476 1 17477
refl 17473
law 17479
subst 17475 1451 2455 17478 17480
= 17471 10013
= 17470 1
* 142 2455
* 394 963
= 17485 1
* 3076 394
* 783 1
* 5 1451
= 17488 17489
spec 85 142 4299
spec 17490 394 17491
* 1484 394
* 1449 542
= 17494 4172
spec 2456 1 2457
refl 17493
law 17497
subst 17495 1484 3076 17496 17498
= 1 17494
spec 12831 1 12832
spec 4315 394 17501
subst 17500 17493 17484 17502 17498
subst 17486 17493 17487 17499 17503
subst 17486 17487 16859 17492 17504
* 394 2323
= 17506 1451
refl 6956
law 17508
subst 17507 1451 2455 17478 17509
* 6779 1
* 394 6246
= 17511 17512
spec 12831 394 12832
spec 17513 1 17514
subst 17483 6956 17484 17510 17515
subst 17483 17484 16859 17505 17516
refl 17469
law 17518
subst 17482 6955 16859 17517 17519
subst 17472 17473 16986 17481 17520
* 16982 1
+ 17511 6246
= 17522 17523
* 17130 1
* 16913 1
+ 17526 59
= 17525 17527
all 17528
spec 80 6717 2150
spec 17529 394 17530
spec 17524 1 17531
subst 17468 17469 16986 17521 17532
refl 17465
law 17534
subst 17467 17460 16986 17533 17535
+ 1 17462
= 17463 17537
refl 17461
law 17539
subst 17538 55 1 12039 17540
subst 17464 17465 16987 17536 17541
* 16983 1
+ 55 17522
= 17543 17544
spec 11157 16979 11158
spec 17545 1 17546
subst 17459 17461 16987 17542 17547
= 16851 64
subst 17549 15130 16980 17205 16854
subst 17456 17457 16987 17548 17550
refl 17453
law 17552
subst 17455 15688 16987 17551 17553
+ 1 16851
= 16857 17555
= 16848 1
= 16848 8235
= 16847 1
= 16847 70
refl 16841
law 17561
subst 17560 15130 16980 17205 17562
subst 17559 17013 16870 17056 17563
refl 16842
law 17565
subst 17558 16841 16870 17564 17566
subst 17557 16897 16863 16935 17567
+ 16842 15688
refl 17569
law 17570
subst 17556 16842 16863 17568 17571
subst 16858 17453 17220 17554 17572
subst 16858 17220 16866 17452 17573
subst 16858 16866 16835 17219 17574
subst 16850 15688 17 16856 17575
subst 16840 16842 542 16846 17576
mp 16836 16837 17577
intro 17578
mp 16833 2150 17579
intro 17580
gen 17581
mp 16827 2150 17582
intro 17583
dne 17584
mp 16824 2150 17585
intro 17586
gen 17587
mp 495 16819 17588
intro 17589
dne 17590
mp 509 16813 17591
intro 17592
intro 17593
intro 17594
gen 17595
gen 17596
gen 17597
gen 17598
gen 17599
mp 519 16806 17600
intro 17601
* 696 1579
+ 127 17603
= 17604 1
* 1 1900
* 17 11556
* 1 17607
+ 17 1719
+ 5 17609
+ 17608 17610
+ 7008 17611
+ 17606 17612
+ 64 17613
* 5 1579
+ 17615 127
* 17616 591
+ 17617 17
= 1 17618
= 17618 1
+ 17608 17609
+ 7008 17621
+ 17606 17622
+ 64 17623
+ 17624 5
* 5 1714
* 127 11604
* 5 17627
+ 127 6431
+ 17628 17629
+ 6929 17630
+ 17626 17631
+ 6459 17632
+ 17633 17
= 17634 1
+ 17623 5
+ 64 17636
+ 17632 17
+ 6459 17638
+ 6459 1
= 17639 17640
= 17638 1
+ 17622 5
+ 17606 17643
+ 17631 17
+ 17626 17645
+ 17626 1
= 17646 17647
= 17645 1
+ 17621 5
+ 7008 17650
+ 17630 17
+ 6929 17652
+ 6929 1
= 17653 17654
= 17652 1
+ 17609 5
+ 17608 17657
+ 17629 17
+ 17628 17659
+ 17628 1
= 17660 17661
= 17659 1
+ 5 1719
+ 17 17664
+ 127 25
+ 17 128
= 17666 17667
spec 4431 5 4432
spec 17668 1719 17669
+ 1719 5
+ 17 17671
+ 6431 17
+ 127 17673
= 17674 128
+ 6431 1
+ 1 6431
= 17676 17677
spec 15 1719 2150
spec 17678 5 17679
refl 17672
law 17681
subst 17675 17671 17664 17680 17682
+ 17629 1
+ 127 17676
= 17684 17685
spec 4450 1719 4451
spec 17686 5 17687
subst 17663 17672 17665 17683 17688
subst 17663 17665 17610 17670 17689
refl 17658
law 17691
subst 17662 17657 17610 17690 17692
+ 17630 1
+ 17628 17684
= 17694 17695
* 142 11701
* 17 17697
+ 17698 5
+ 17699 1
+ 17698 8
= 17700 17701
all 17702
spec 23 17608 2150
spec 17703 17609 17704
spec 17696 5 17705
subst 17656 17658 17611 17693 17706
refl 17651
law 17708
subst 17655 17650 17611 17707 17709
+ 17631 1
+ 6929 17694
= 17711 17712
* 17 6717
+ 17714 5
+ 17715 1
+ 17714 8
= 17716 17717
all 17718
spec 23 7008 2150
spec 17719 17621 17720
spec 17713 5 17721
subst 17649 17651 17612 17710 17722
refl 17644
law 17724
subst 17648 17643 17612 17723 17725
+ 17632 1
+ 17626 17711
= 17727 17728
* 17 899
+ 17730 5
+ 17731 1
+ 17730 8
= 17732 17733
all 17734
spec 23 17606 2150
spec 17735 17622 17736
spec 17729 5 17737
subst 17642 17644 17613 17726 17738
refl 17637
law 17740
subst 17641 17636 17613 17739 17741
+ 17633 1
+ 6459 17727
= 17743 17744
+ 17671 1
+ 1719 8
= 17746 17747
all 17748
spec 23 64 2150
spec 17749 17623 17750
spec 17745 5 17751
subst 17635 17637 17614 17742 17752
= 17618 42
= 17617 1
+ 7008 17
+ 64 17756
* 17757 4369
+ 6929 127
+ 6459 17759
* 17760 4423
= 17761 1
+ 64 17606
+ 17763 17622
+ 6459 17626
+ 17765 1
+ 6459 17647
= 17766 17767
spec 17749 17606 17750
spec 17768 17622 17769
* 64 4369
* 17756 4369
+ 17771 17772
* 6459 4423
* 17759 4423
+ 17774 17775
= 17776 1
+ 17763 17772
+ 17765 17775
= 17779 17766
= 17775 1
+ 7008 17608
+ 17782 17609
+ 6929 17628
+ 17784 1
+ 6929 17661
= 17785 17786
spec 17719 17608 17720
spec 17787 17609 17788
* 7008 4369
* 17 4369
+ 17790 17791
* 6929 4423
* 127 4423
+ 17793 17794
= 17795 1
+ 17782 17791
+ 17784 17794
= 17798 17785
= 17794 1
+ 6490 1719
* 127 51
+ 17802 6431
= 17803 17677
refl 17801
law 17805
subst 17804 6490 17 6491 17806
* 127 246
+ 17802 268
= 17808 17809
* 142 8
+ 1482 1484
= 17811 17812
all 17813
spec 74 17 2150
spec 17814 51 17815
spec 17810 127 17816
subst 17800 17801 17609 17807 17817
refl 17797
law 17819
subst 17799 17791 17609 17818 17820
+ 1 17794
= 17795 17822
= 17793 1
* 7008 51
* 7008 127
+ 17825 17826
* 6929 51
* 6929 142
+ 17828 17829
= 17830 1
+ 7008 17826
+ 6929 17829
= 17833 17654
= 17829 1
* 1719 127
* 1 17836
* 6431 142
* 5 17838
= 17839 59
spec 7068 127 7069
refl 17837
law 17842
subst 17840 17836 17607 17841 17843
* 6929 1
* 5 7066
= 17845 17846
spec 85 1719 4299
spec 17847 127 17848
subst 17835 17837 17608 17844 17849
refl 17832
law 17851
subst 17834 17826 17608 17850 17852
+ 1 17829
= 17830 17854
spec 53 7008 2150
refl 17827
law 17857
subst 17855 17825 7008 17856 17858
subst 17831 17832 17782 17853 17859
* 6929 246
+ 17828 17845
= 17861 17862
* 17714 8
* 17714 5
* 17714 1
+ 17865 17866
= 17864 17867
all 17868
spec 74 7008 2150
spec 17869 51 17870
spec 17863 127 17871
subst 17824 17827 17782 17860 17872
refl 17792
law 17874
subst 17823 17790 17782 17873 17875
subst 17796 17797 17783 17821 17876
* 17759 1
+ 17845 268
= 17878 17879
* 17715 1
+ 17866 59
= 17881 17882
all 17883
spec 80 7008 2150
spec 17884 17 17885
spec 17880 4369 17886
subst 17781 17792 17783 17877 17887
subst 17781 17783 17622 17789 17888
refl 17778
law 17890
subst 17780 17772 17622 17889 17891
+ 1 17775
= 17776 17893
= 17774 1
* 64 51
* 64 127
+ 17896 17897
* 6459 51
* 6459 142
+ 17899 17900
= 17901 1
+ 64 17897
+ 6459 17900
= 17904 17640
* 6459 1
* 5 70
= 17906 17907
spec 85 5 4299
spec 17908 127 17909
refl 17903
law 17911
subst 17905 17897 17606 17910 17912
+ 1 17900
= 17901 17914
spec 53 64 2150
refl 17898
law 17917
subst 17915 17896 64 17916 17918
subst 17902 17903 17763 17913 17919
* 6459 246
+ 17899 17906
= 17921 17922
* 1719 8
* 1719 5
+ 17925 7038
= 17924 17926
all 17927
spec 74 64 2150
spec 17928 51 17929
spec 17923 127 17930
subst 17895 17898 17763 17920 17931
refl 17773
law 17933
subst 17894 17771 17763 17932 17934
subst 17777 17778 17764 17892 17935
* 17760 1
+ 17906 17878
= 17937 17938
* 17671 1
+ 7038 59
= 17940 17941
all 17942
spec 80 64 2150
spec 17943 17756 17944
spec 17939 4369 17945
subst 17762 17773 17764 17936 17946
subst 17762 17764 17624 17770 17947
* 17757 313
* 17760 591
= 17950 17937
refl 17949
law 17952
subst 17951 313 4369 12350 17953
* 1 591
= 17617 17955
= 17616 1
+ 64 7008
+ 17958 17
+ 6459 6929
+ 17960 1
+ 6459 17654
= 17961 17962
spec 17749 7008 17750
spec 17963 17 17964
= 17616 4395
= 17615 1
* 1 17664
* 5 25
+ 6459 59
= 17969 17970
spec 73 5 12646
spec 17971 1719 17972
= 17615 59
= 1579 1
= 1579 42
refl 475
law 17977
subst 17976 378 1719 7017 17978
subst 17975 17671 17664 17680 17979
refl 478
law 17981
subst 17974 475 17664 17980 17982
subst 17967 17968 17958 17973 17983
refl 479
law 17985
subst 17966 478 17958 17984 17986
subst 17957 17959 17757 17965 17987
refl 480
law 17989
subst 17956 479 17757 17988 17990
subst 17755 17949 17758 17954 17991
subst 17755 17758 17624 17948 17992
refl 481
law 17994
subst 17754 480 17624 17993 17995
subst 17620 17625 17614 17753 17996
subst 17619 481 17614 17997 17995
+ 17608 17664
+ 7008 17999
+ 17606 18000
+ 64 18001
+ 17 18002
+ 17 6431
+ 17628 18004
+ 6929 18005
+ 17626 18006
+ 6459 18007
+ 127 18008
= 18009 1
+ 17 18001
+ 64 18011
+ 127 18007
+ 6459 18013
= 18014 17640
= 18013 1
+ 17 18000
+ 17606 18017
+ 127 18006
+ 17626 18019
= 18020 17647
= 18019 1
+ 17 17999
+ 7008 18023
+ 127 18005
+ 6929 18025
= 18026 17654
= 18025 1
+ 17608 17665
+ 127 18004
+ 17628 18030
= 18031 17661
refl 18029
law 18033
subst 18032 17665 17610 17670 18034
+ 127 17661
+ 17628 128
= 18036 18037
spec 4431 17608 4432
spec 18038 17664 18039
subst 18028 18029 17611 18035 18040
refl 18024
law 18042
subst 18027 18023 17611 18041 18043
+ 127 17654
+ 6929 128
= 18045 18046
spec 4431 7008 4432
spec 18047 17999 18048
subst 18022 18024 17612 18044 18049
refl 18018
law 18051
subst 18021 18017 17612 18050 18052
+ 127 17647
+ 17626 128
= 18054 18055
spec 4431 17606 4432
spec 18056 18000 18057
subst 18016 18018 17613 18053 18058
refl 18012
law 18060
subst 18015 18011 17613 18059 18061
+ 127 17640
+ 6459 128
= 18063 18064
spec 4431 64 4432
spec 18065 18001 18066
subst 18010 18012 17614 18062 18067
= 17604 128
= 17603 1
+ 1 1322
+ 51 18071
* 18072 17664
+ 5 2203
+ 51 18074
* 18075 18004
= 18076 1
+ 17606 17782
+ 64 18078
+ 17664 18079
+ 17626 17784
+ 6459 18081
+ 18004 18082
= 18083 1
+ 17608 1719
+ 7008 18085
+ 17606 18086
+ 64 18087
+ 5 18088
+ 17628 6431
+ 6929 18090
+ 17626 18091
+ 6459 18092
+ 17 18093
= 18094 1
+ 5 18087
+ 64 18096
+ 17 18092
+ 6459 18098
= 18099 17640
= 18098 1
+ 5 18086
+ 17606 18102
+ 17 18091
+ 17626 18104
= 18105 17647
= 18104 1
+ 5 18085
+ 7008 18108
+ 17 18090
+ 6929 18110
= 18111 17654
+ 17 17661
+ 17628 25
= 18113 18114
spec 17251 17608 17252
spec 18115 1719 18116
refl 18109
law 18118
subst 18112 18108 17999 18117 18119
+ 17 17654
+ 6929 25
= 18121 18122
spec 17251 7008 17252
spec 18123 18085 18124
subst 18107 18109 18000 18120 18125
refl 18103
law 18127
subst 18106 18102 18000 18126 18128
+ 17 17647
+ 17626 25
= 18130 18131
spec 17251 17606 17252
spec 18132 18086 18133
subst 18101 18103 18001 18129 18134
refl 18097
law 18136
subst 18100 18096 18001 18135 18137
+ 17 17640
+ 6459 25
= 18139 18140
spec 17251 64 17252
spec 18141 18087 18142
subst 18095 18097 18002 18138 18143
+ 1719 18079
+ 5 18145
+ 6431 18082
+ 17 18147
= 18148 25
= 18147 1
+ 1719 18078
+ 64 18151
+ 6431 18081
+ 6459 18153
= 18154 17640
= 18153 1
+ 1719 17782
+ 17606 18157
+ 6431 17784
+ 17626 18159
= 18160 17647
= 18159 1
+ 1719 17608
+ 7008 18163
+ 6431 17628
+ 6929 18165
= 18166 17654
spec 17678 17608 17679
refl 18164
law 18169
subst 18167 18163 18085 18168 18170
+ 6431 17654
+ 6929 17676
= 18172 18173
+ 6717 8
+ 6717 1
+ 5 18176
= 18175 18177
all 18178
spec 34 1719 2150
spec 18179 7008 18180
spec 18174 17608 18181
subst 18162 18164 18086 18171 18182
refl 18158
law 18184
subst 18161 18157 18086 18183 18185
+ 6431 17647
+ 17626 17676
= 18187 18188
spec 18179 17606 18180
spec 18189 17782 18190
subst 18156 18158 18087 18186 18191
refl 18152
law 18193
subst 18155 18151 18087 18192 18194
+ 6431 17640
+ 6459 17676
= 18196 18197
spec 18179 64 18180
spec 18198 18078 18199
subst 18150 18152 18088 18195 18200
refl 18146
law 18202
subst 18149 18145 18088 18201 18203
+ 18004 1
+ 17 17676
= 18205 18206
spec 16931 1719 16932
spec 18207 18079 18208
subst 18084 18146 18089 18204 18209
subst 18084 18089 18002 18144 18210
* 51 17664
* 18071 17664
+ 18212 18213
* 51 18004
* 18074 18004
+ 18215 18216
= 18217 1
+ 17664 18213
+ 18004 18216
= 18220 18205
= 18216 1
+ 17606 17608
+ 17958 18223
+ 17626 17628
+ 17960 18225
= 18226 1
+ 7008 18223
+ 64 18228
+ 6929 18225
+ 6459 18230
= 18231 17640
+ 6929 17647
+ 17626 17654
= 18233 18234
+ 17714 1
+ 5 18236
= 17717 18237
all 18238
spec 34 7008 2150
spec 18239 17606 18240
spec 18235 17608 18241
refl 18229
law 18243
subst 18232 18228 18078 18242 18244
spec 17963 18223 17964
subst 18227 18229 18079 18245 18246
* 1322 17664
+ 17968 18248
* 5 18004
* 2203 18004
+ 18250 18251
= 18252 1
+ 17958 18248
+ 17960 18251
= 18255 17961
= 18251 1
* 1322 5
* 1322 1719
+ 18258 18259
* 2203 17
* 2203 6431
+ 18261 18262
= 18263 1
+ 17606 18259
+ 17626 18262
= 18266 17647
= 18262 1
* 127 1719
* 1 18269
* 142 6431
* 5 18271
= 18272 59
= 18271 1
* 378 127
* 1578 142
= 18276 3076
refl 18275
law 18278
subst 18277 378 1719 7017 18279
= 1 18276
* 142 268
= 6995 18282
spec 4316 17 4317
spec 18283 127 18284
subst 18281 18275 18269 18285 18279
subst 18274 18275 17836 18280 18286
subst 18274 17836 17607 17841 18287
refl 18270
law 18289
subst 18273 18269 17607 18288 18290
spec 4298 1719 4300
subst 18268 18270 17608 18291 18292
refl 18265
law 18294
subst 18267 18259 17608 18293 18295
+ 1 18262
= 18263 18297
= 18261 1
* 1 163
* 5 161
= 18301 59
refl 18300
law 18303
subst 18302 163 1900 5343 18304
spec 4298 5 4300
subst 18299 18300 17606 18305 18306
refl 18260
law 18308
subst 18298 18258 17606 18307 18309
subst 18264 18265 18223 18296 18310
* 2203 25
+ 18261 4296
= 18312 18313
* 1709 8
* 1709 5
* 1709 1
+ 18316 18317
= 18315 18318
all 18319
spec 74 1322 2150
spec 18320 5 18321
spec 18314 1719 18322
subst 18257 18260 18223 18311 18323
refl 18254
law 18325
subst 18256 18248 18223 18324 18326
+ 1 18251
= 18252 18328
refl 18249
law 18330
subst 18329 17968 17958 17973 18331
subst 18253 18254 18224 18327 18332
* 18074 1
+ 59 4296
= 18334 18335
spec 79 1322 17094
spec 18336 17664 18337
subst 18222 18249 18224 18333 18338
subst 18222 18224 18079 18247 18339
refl 18219
law 18341
subst 18221 18213 18079 18340 18342
+ 1 18216
= 18217 18344
= 18215 1
* 51 1719
+ 764 18347
* 51 6431
+ 2207 18349
= 18350 1
+ 5 18347
+ 17 18349
= 18353 25
spec 56 1719 2150
refl 18352
law 18356
subst 18354 18347 1719 18355 18357
+ 1 18349
= 18350 18359
refl 18348
law 18361
subst 18360 764 5 2265 18362
subst 18351 18352 17664 18358 18363
* 51 25
+ 2207 55
= 18365 18366
spec 11137 5 11138
spec 18367 1719 18368
subst 18346 18348 17664 18364 18369
refl 18214
law 18371
subst 18345 18212 17664 18370 18372
subst 18218 18219 18080 18343 18373
* 18075 1
+ 55 18334
= 18375 18376
spec 11157 18071 11158
spec 18377 17664 18378
subst 18077 18214 18080 18374 18379
subst 18077 18080 18002 18211 18380
* 18072 475
* 18075 1579
= 18383 18375
refl 18382
law 18385
subst 18384 475 17664 17980 18386
* 1 1579
= 17603 18388
= 696 1
+ 18071 51
+ 18074 51
= 18392 1
+ 51 1322
+ 1 18394
+ 5 246
= 18396 11105
spec 34 1 2150
spec 33 51 18398
spec 18397 1322 18399
+ 1322 51
+ 1 18401
+ 2203 51
+ 5 18403
= 18404 8
+ 2203 1
+ 1 2203
= 18406 18407
spec 15 1322 2150
spec 18408 51 18409
refl 18402
law 18411
subst 18405 18401 18394 18410 18412
+ 18074 1
+ 5 18406
= 18414 18415
spec 22 1322 16973
spec 18416 51 18417
subst 18393 18402 18395 18413 18418
subst 18393 18395 18072 18400 18419
s 18071
= 1 18392
+ 18071 0
s 18423
+ 18074 0
s 18425
= 18426 208
add0 18071
law 18428
refl 18424
law 18430
subst 18427 18423 18071 18429 18431
addS 18071 0
law 18433
subst 18393 18424 18421 18432 18434
refl 18391
law 18436
subst 18422 18391 18421 18435 18437
= 696 208
= 598 1
* 4369 1
* 4423 5
= 18442 1
+ 55 268
+ 764 1482
= 18445 1
+ 1 268
+ 5 1482
= 18448 8
refl 18447
law 18450
subst 18449 268 1322 4305 18451
+ 1 1482
= 18445 18453
refl 18444
law 18455
subst 18454 55 1 12039 18456
subst 18446 18447 18071 18452 18457
spec 12329 1 12330
subst 18443 18444 18071 18458 18459
= 598 64
refl 318
law 18462
subst 18461 313 4369 12350 18463
subst 18440 18441 18071 18460 18464
refl 474
law 18466
subst 18439 318 18071 18465 18467
subst 18390 18421 18391 18438 18468
subst 18390 18391 18072 18420 18469
refl 476
law 18471
subst 18389 474 18072 18470 18472
subst 18070 18382 18073 18387 18473
subst 18070 18073 18002 18381 18474
refl 477
law 18476
subst 18069 476 18002 18475 18477
subst 17605 18003 17614 18068 18478
subst 17605 17614 481 17998 18479
gen 18480
gen 18481
gen 18482
gen 18483
mp 486 17602 18484
intro 18485
imp 453 16407
all 18487
imp 18488 89
all 18489
imp 18490 89
imp 219 18491
all 18492
spec 18492 1 2150
mp 107 18494 12081
intro 18495
imp 317 16407
all 18497
imp 18498 89
all 18499
imp 18500 89
imp 409 18501
imp 18492 18502
all 18503
imp 10845 464
all 18505
imp 18506 89
all 18507
imp 18508 89
imp 112 18509
ind 18492
s 8129
* 18512 1
* 333 0
s 18514
= 18513 18515
imp 18516 89
all 18517
imp 18518 89
imp 10845 18519
all 18520
spec 18507 0 2150
mp 18521 18522 10860
intro 18523
intro 18524
mp 18510 18511 18525
spec 15647 5 15648
mp 117 18527 15650
mp 409 18528 2150
mp 219 2150 18529
* 15157 17
s 18531
= 16417 18532
imp 18533 89
all 18534
imp 18535 89
imp 7206 18536
all 18537
imp 18538 89
all 18539
imp 18540 89
* 414 5
= 18542 16605
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
* 544 5
= 18549 16616
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 1546 18556
imp 11720 18557
imp 15155 18558
imp 2115 18559
imp 3189 6238
imp 259 18561
all 18562
* 715 5
s 16641
= 18564 18565
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 409 18572
imp 3300 18573
imp 18563 18574
imp 2505 18575
all 18576
imp 393 6804
imp 259 18578
all 18579
* 820 5
* 14291 1
s 18582
= 18581 18583
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 409 18590
imp 405 18591
imp 18580 18592
imp 2584 18593
all 18594
all 18595
spec 430 127 2150
spec 18596 17 18597
spec 18577 17 18598
spec 18560 5 18599
mp 389 18600 2150
mp 401 18601 2150
mp 7097 18602 11750
mp 842 18603 2150
* 16746 17
s 18605
= 16774 18606
imp 18607 89
all 18608
imp 18609 89
imp 10268 18610
all 18611
imp 18612 89
all 18613
imp 18614 89
= 7 891
imp 18616 89
all 18617
imp 18618 89
* 15402 1
* 15433 17
s 18621
= 18620 18622
imp 18623 89
all 18624
imp 18625 89
imp 18619 18626
all 18627
imp 18628 89
all 18629
imp 18630 89
* 142 18606
+ 18632 17
* 16746 18633
s 18634
= 16774 18635
imp 18636 89
all 18637
imp 18638 89
imp 10268 18639
all 18640
* 17 16605
+ 18642 1
spec 18629 18643 2150
* 820 1
= 18645 5
imp 18646 89
all 18647
imp 18648 89
s 16851
* 16466 18650
* 127 18650
+ 18652 5
* 15157 18653
s 18654
= 1 18635
* 16746 1
s 18657
* 142 18658
+ 18659 1
* 16746 18660
s 18661
* 16748 18658
= 18662 18663
* 15433 1
s 18665
* 5 18666
+ 18667 1
* 15433 18668
s 18669
* 15433 5
s 18671
* 18672 18666
= 18670 18673
all 18674
spec 441 15157 2150
spec 18675 127 18676
spec 18664 5 18677
refl 18655
law 18679
subst 18656 18655 18651 18678 18680
imp 3259 89
* 16748 18606
= 16774 18683
imp 18684 89
all 18685
imp 18686 89
* 15433 394
s 18688
= 18645 18689
imp 18690 89
all 18691
imp 18692 89
* 18689 5
= 18645 18694
imp 18695 89
all 18696
imp 18697 89
imp 18693 18698
= 16698 17
imp 18700 89
all 18701
imp 18702 89
= 16698 69
imp 18704 89
all 18705
imp 18706 89
imp 18703 18707
all 18708
* 208 542
s 18710
spec 279 18711 2150
spec 18709 16466 18712
spec 18699 18650 18713
= 18620 18689
imp 18715 89
all 18716
imp 18717 89
imp 7666 18718
spec 18719 1 2150
spec 224 142 12888
spec 281 142 7207
mp 10268 18722 2150
mp 3174 18721 18723
mp 18682 18724 2150
mp 1587 18720 18725
mp 16778 18714 18726
mp 18687 2150 18727
intro 18728
* 15433 127
s 18730
* 18689 18731
= 18620 18732
imp 18733 89
all 18734
imp 18735 89
subst 755 1 142 2150 3018
* 891 720
s 18738
* 18739 1
= 18740 5
imp 18741 89
all 18742
imp 18743 89
* 18650 16466
= 1 18683
* 16748 1
* 1 16748
= 18747 18748
spec 66 16466 2150
spec 18749 18650 18750
refl 18651
law 18752
subst 18746 18651 18745 18751 18753
* 14261 1
= 18755 18606
imp 18756 89
all 18757
imp 18758 89
= 18740 18731
imp 18760 89
all 18761
imp 18762 89
* 18731 5
= 18740 18764
imp 18765 89
all 18766
imp 18767 89
imp 18763 18768
* 1864 825
s 18770
* 18771 1
= 18772 17
imp 18773 89
all 18774
imp 18775 89
= 18772 69
imp 18777 89
all 18778
imp 18779 89
imp 18776 18780
all 18781
spec 279 14232 2150
spec 18782 18650 18783
spec 18769 16466 18784
* 14232 17
= 18786 18650
spec 18757 17 2150
mp 18787 18788 2150
intro 18789
mp 18759 18785 18790
subst 18744 18745 18651 18754 18791
subst 18736 142 1 18737 18792
mp 18687 2150 18793
intro 18794
mp 18682 18729 18795
intro 18796
dne 18797
subst 18649 18651 18655 18681 18798
intro 18799
gen 18800
mp 18641 18644 18801
intro 18802
mp 18631 2150 18803
intro 18804
gen 18805
mp 18545 2150 18806
intro 18807
dne 18808
mp 18615 2150 18809
intro 18810
gen 18811
mp 18548 18604 18812
intro 18813
dne 18814
mp 18541 2150 18815
intro 18816
gen 18817
mp 18490 18530 18818
intro 18819
dne 18820
intro 18821
intro 18822
gen 18823
mp 18504 18526 18824
mp 18493 18496 18825
intro 18826
intro 18827
gen 18828
gen 18829
mp 473 18486 18830
intro 18831
* 17 12129
+ 18833 5
* 127 18834
s 18835
= 18836 1
* 5 1165
* 1 18838
+ 5313 6459
+ 18839 18840
+ 51 18841
s 378
* 18843 12129
= 1 18844
= 18844 1
+ 51 6459
+ 51 5313
* 18847 18848
+ 51 1719
* 18850 12163
= 18851 1
+ 18839 6459
+ 18848 18853
* 5 17607
+ 18855 1719
+ 12163 18856
= 18857 1
+ 5313 18853
+ 51 18859
+ 1900 18856
+ 51 18861
= 18862 246
+ 18855 1
+ 1900 18864
+ 1900 1
+ 18855 18866
= 18865 18867
+ 1714 8
+ 5 12167
= 18869 18870
all 18871
spec 34 5313 2150
spec 18872 18839 18873
spec 18868 6459 18874
refl 18860
law 18876
subst 18863 18859 18841 18875 18877
+ 12163 1
+ 51 18866
= 18879 18880
spec 11107 5313 11108
spec 18881 18853 18882
subst 18858 18860 18842 18878 18883
* 51 18848
* 6459 18848
+ 18885 18886
* 51 12163
* 1719 12163
+ 18888 18889
= 18890 1
+ 18848 18886
+ 12163 18889
= 18893 18879
= 18889 1
+ 6459 18839
+ 1719 1
+ 1 1719
= 18897 18898
spec 15 6459 2150
spec 18899 18839 18900
* 6459 5313
+ 17899 18902
* 1719 51
* 1719 1900
+ 18904 18905
= 18906 1
+ 6459 18902
+ 1719 18905
= 18909 18897
= 18905 1
* 1 1165
* 5 18912
* 5 11556
* 17 18914
= 18915 1
* 64 1165
spec 17908 1165 17909
* 59 1165
* 69 11556
* 1 11556
= 18920 18921
refl 18919
law 18923
subst 18922 59 64 6384 18924
= 1 18920
spec 5336 1 5337
spec 84 1165 18927
subst 18926 18919 18913 18928 18924
subst 18916 18919 18917 18925 18929
subst 18916 18917 18839 18918 18930
* 17 5313
* 5 18932
* 127 1900
* 17 18934
= 18935 70
= 18934 1
* 5313 17
spec 7045 17 7046
* 70 17
* 163 127
= 18941 1322
refl 18940
law 18943
subst 18942 70 5313 6577 18944
= 1 18941
spec 5335 17 7056
subst 18946 18940 18932 18947 18944
subst 18937 18940 18938 18945 18948
subst 18937 18938 18912 18939 18949
refl 18933
law 18951
subst 18936 18932 18912 18950 18952
spec 9031 5313 9032
subst 18911 18933 18913 18953 18954
subst 18911 18913 18839 18931 18955
refl 18908
law 18957
subst 18910 18902 18839 18956 18958
+ 1 18905
= 18906 18960
spec 53 6459 2150
refl 18903
law 18963
subst 18961 17899 6459 18962 18964
subst 18907 18908 18896 18959 18965
* 1719 246
+ 18904 7038
= 18967 18968
* 6431 8
+ 6931 7066
= 18970 18971
all 18972
spec 74 6459 2150
spec 18973 51 18974
spec 18969 5313 18975
subst 18895 18903 18896 18966 18976
subst 18895 18896 18853 18901 18977
refl 18892
law 18979
subst 18894 18886 18853 18978 18980
+ 1 18889
= 18890 18982
= 18888 1
* 51 5313
+ 1056 18985
* 51 1900
+ 1056 18987
= 18988 1
+ 51 18985
+ 51 18987
= 18991 246
spec 56 5313 2150
refl 18990
law 18994
subst 18992 18985 5313 18993 18995
+ 1 18987
= 18988 18997
refl 18986
law 18999
subst 18998 1056 51 11121 19000
subst 18989 18990 18848 18996 19001
spec 11133 5313 11139
subst 18984 18986 18848 19002 19003
refl 18887
law 19005
subst 18983 18885 18848 19004 19006
subst 18891 18892 18854 18981 19007
* 18850 1
+ 55 7038
= 19009 19010
spec 11157 6459 11158
spec 19011 18848 19012
subst 18852 18887 18854 19008 19013
subst 18852 18854 18842 18884 19014
* 18847 432
* 18850 12129
= 19017 19009
= 12129 1
+ 5313 51
+ 1 1900
= 18866 19021
spec 15 5313 2150
spec 19022 51 19023
s 5313
= 1 12166
= 12166 1
+ 5313 0
s 19028
= 12183 208
add0 5313
law 19031
refl 19029
law 19033
subst 19030 19028 5313 19032 19034
addS 5313 0
law 19036
subst 19027 19029 19025 19035 19037
refl 19020
law 19039
subst 19026 19020 19025 19038 19040
= 12129 208
refl 432
law 19043
subst 19042 70 5313 6577 19044
subst 19019 19025 19020 19041 19045
subst 19019 19020 18848 19024 19046
refl 19016
law 19048
subst 19018 432 18848 19047 19049
* 1 12129
= 18844 19051
= 18843 1
+ 6459 51
spec 18899 51 18900
s 6459
+ 1719 51
= 1 19057
= 19057 1
+ 6459 0
s 19060
+ 1719 0
s 19062
= 19063 208
add0 6459
law 19065
refl 19061
law 19067
subst 19064 19060 6459 19066 19068
addS 6459 0
law 19070
subst 19059 19061 19056 19069 19071
refl 19054
law 19073
subst 19058 19054 19056 19072 19074
= 18843 208
refl 437
law 19077
subst 19076 69 6459 6462 19078
subst 19053 19056 19054 19075 19079
subst 19053 19054 18847 19055 19080
refl 438
law 19082
subst 19052 437 18847 19081 19083
subst 18846 19016 18849 19050 19084
subst 18846 18849 18842 19015 19085
subst 18845 438 18842 19086 19083
+ 18841 51
+ 1900 1719
+ 18855 19089
+ 19090 51
= 19091 1
+ 51 18840
+ 18839 19093
+ 18855 246
+ 51 18864
= 19095 19096
* 17 17627
+ 19098 8
+ 19098 1
+ 5 19100
= 19099 19101
all 19102
spec 34 18839 2150
spec 19103 51 19104
spec 19097 18840 19105
+ 18840 51
+ 18839 19107
+ 19089 51
+ 18855 19109
= 19110 18864
= 19109 1
+ 5313 18847
+ 1900 246
= 19114 18880
spec 18872 51 18873
spec 19115 6459 19116
+ 5313 19054
+ 1900 19057
= 19119 18866
refl 19118
law 19121
subst 19120 19054 18847 19055 19122
+ 19089 1
+ 1900 18897
= 19124 19125
+ 1714 5
+ 19127 1
= 19128 18869
all 19129
spec 23 5313 2150
spec 19130 6459 19131
spec 19126 51 19132
subst 19112 19118 19113 19123 19133
subst 19112 19113 19093 19117 19134
refl 19108
law 19136
subst 19111 19107 19093 19135 19137
+ 19090 1
+ 18855 19124
= 19139 19140
+ 19098 5
+ 19142 1
= 19143 19099
all 19144
spec 23 18839 2150
spec 19145 18840 19146
spec 19141 51 19147
subst 19092 19108 19094 19138 19148
subst 19092 19094 18842 19106 19149
s 18841
= 1 19091
+ 18841 0
s 19153
+ 19090 0
s 19155
= 19156 208
add0 18841
law 19158
refl 19154
law 19160
subst 19157 19153 18841 19159 19161
addS 18841 0
law 19163
subst 19092 19154 19151 19162 19164
refl 19088
law 19166
subst 19152 19088 19151 19165 19167
= 18836 208
= 18835 1
* 1 6459
+ 19171 5
+ 1 19172
* 17 19173
* 5 1719
+ 19175 17
+ 5 19176
* 127 19177
= 19178 1
* 17 19172
+ 70 19180
* 127 19176
+ 163 19182
= 19183 1
+ 5313 19180
+ 1900 19182
= 19186 18866
= 19182 1
* 17 19171
+ 19189 69
* 127 19175
+ 19191 378
= 19192 1
+ 18839 69
+ 18855 378
= 19195 18864
refl 19194
law 19197
subst 19196 69 6459 6462 19198
+ 1 378
= 19192 19200
= 19191 1
* 17 6459
* 1 19203
* 5 18269
= 19205 59
= 18269 1
* 6459 17
spec 9031 17 9032
* 69 17
= 18275 1322
refl 19210
law 19212
subst 19211 69 6459 6462 19213
= 1 18275
spec 9041 17 9042
subst 19215 19210 19203 19216 19213
subst 19207 19210 19208 19214 19217
subst 19207 19208 18838 19209 19218
refl 19204
law 19220
subst 19206 19203 18838 19219 19221
* 5313 6459
spec 7045 6459 7046
* 70 6459
* 163 1719
= 19226 7008
refl 19225
law 19228
subst 19227 70 5313 6577 19229
= 1 19226
spec 5335 6459 7056
subst 19231 19225 19189 19232 19229
subst 19202 19225 19223 19230 19233
subst 19202 19223 19204 19224 19234
subst 19202 19204 18839 19222 19235
refl 19190
law 19237
subst 19201 19189 18839 19236 19238
subst 19193 19194 18853 19199 19239
+ 19175 1
* 127 19241
+ 19191 268
= 19242 19243
spec 17814 19171 17815
spec 19244 5 19245
subst 19188 19190 18853 19240 19246
refl 19185
law 19248
subst 19187 19180 18853 19247 19249
+ 1 19182
= 19183 19251
refl 19181
law 19253
subst 19252 70 5313 6577 19254
subst 19184 19185 18859 19250 19255
spec 17814 1 17815
spec 17037 19172 19257
subst 19179 19181 18859 19256 19258
subst 19179 18859 18841 18875 19259
= 18835 268
= 18834 1
+ 19172 1
+ 19176 5
= 19264 1
+ 19171 13
+ 19175 8
+ 5 19241
= 19267 19268
* 17 6431
+ 19270 8
+ 19270 1
+ 5 19272
= 19271 19273
all 19274
spec 34 19171 2150
spec 19275 1 19276
spec 19269 5 19277
+ 19171 8
+ 19175 18
= 19280 19241
refl 19279
law 19282
subst 19281 8 13 9724 19283
+ 19176 1
+ 19175 25
= 19285 19286
+ 19270 5
+ 19288 1
= 19289 19271
all 19290
spec 23 19171 2150
spec 19291 5 19292
spec 19287 1 19293
subst 19265 19279 19266 19284 19294
subst 19265 19266 19173 19278 19295
= 18834 13
= 18833 1
* 5 18848
* 17 12163
= 19300 1
+ 5 19171
spec 2242 19171 2243
* 5 5313
+ 12635 19304
* 17 1900
+ 6490 19306
= 19307 1
+ 5 19304
+ 17 19306
= 19310 25
= 19306 1
* 64 17
spec 17908 17 17909
* 59 17
* 69 127
= 19316 1322
refl 19315
law 19318
subst 19317 59 64 6384 19319
= 1 19316
spec 84 17 18927
subst 19321 19315 19304 19322 19319
subst 19312 19315 19313 19320 19323
subst 19312 19313 19171 19314 19324
refl 19309
law 19326
subst 19311 19304 19171 19325 19327
+ 1 19306
= 19307 19329
refl 19305
law 19331
subst 19330 12635 5 4100 19332
subst 19308 19309 19302 19328 19333
spec 17053 5313 17054
subst 19301 19305 19302 19334 19335
subst 19301 19302 19172 19303 19336
= 18833 70
refl 433
law 19339
subst 19338 432 18848 19047 19340
subst 19298 19299 19172 19337 19341
refl 434
law 19343
subst 19297 433 19172 19342 19344
subst 19262 19263 19173 19296 19345
refl 435
law 19347
subst 19261 434 19173 19346 19348
subst 19170 19174 18841 19260 19349
refl 436
law 19351
subst 19169 435 18841 19350 19352
subst 18837 19151 19088 19168 19353
subst 18837 19088 18842 19150 19354
subst 18837 18842 438 19087 19355
gen 19356
gen 19357
gen 19358
mp 442 18832 19359
intro 19360
* 13623 5
* 14232 1
s 19363
= 19362 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
= 58 394
imp 19372 89
all 19373
spec 15154 208 2150
spec 250 1 2150
mp 250 19375 19376
spec 7214 127 7223
+ 208 5
= 19379 17
spec 451 5 2150
+ 6 17
= 19382 1
+ 51 13
+ 183 5
= 1 19385
= 19385 1
+ 4367 5
= 19388 1
+ 51 18
= 19390 246
refl 11105
law 19392
subst 19391 8 13 9724 19393
+ 4367 1
+ 51 25
= 19395 19396
spec 11107 5 11108
spec 19397 1 19398
subst 19389 11105 19384 19394 19399
= 19385 13
refl 7
law 19402
subst 19401 6 2238 2272 19403
subst 19387 11104 19384 19400 19404
subst 19386 7 19384 19405 19403
+ 246 5
spec 11106 5 12622
= 19382 42
refl 19379
law 19410
subst 19409 208 246 12046 19411
subst 19383 19407 19384 19408 19412
subst 19383 19384 7 19406 19413
subst 19383 7 17 2150 19414
mp 19380 19381 19415
intro 19416
mp 453 19378 19417
mp 11623 19418 2150
mp 1546 19377 19419
* 15292 5
s 18755
= 19421 19422
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
* 13623 1
* 13622 13622
* 13622 19431
s 19432
= 19430 19433
imp 19434 89
all 19435
= 246 13622
imp 19437 89
all 19438
imp 19439 89
spec 376 410 2150
= 246 598
imp 19442 89
all 19443
imp 19444 89
imp 259 19445
imp 8076 19446
spec 266 183 2150
spec 19447 394 19448
mp 8072 19449 16583
mp 2505 19450 2150
mp 19440 19441 19451
* 593 720
s 19453
* 19454 5
s 18740
= 19455 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
* 591 15291
* 11887 19464
+ 19465 5
* 15292 19466
= 19467 19422
imp 19468 89
all 19469
imp 19470 89
* 313 13622
* 3665 19472
+ 19473 1
spec 19461 19474 2150
* 13623 19474
* 14232 19473
s 19477
= 19476 19478
spec 19469 19473 2150
= 19467 1
* 13623 19473
+ 19482 19430
* 15292 19465
+ 19484 19421
= 19485 1
+ 19482 19433
* 15291 15291
* 15291 19488
s 19489
+ 19484 19490
= 19491 1
* 543 19473
s 19493
+ 19482 19494
* 14170 19465
s 19496
+ 19484 19497
= 19498 1
+ 13623 543
* 19500 19473
s 19501
+ 15292 14170
* 19503 19465
s 19504
* 1 19465
s 19506
= 19505 19507
= 1 14261
= 14261 1
+ 313 183
* 19511 542
s 19512
+ 591 313
* 19514 549
s 19515
= 19516 1
+ 13622 543
s 19518
= 1 19503
+ 15292 1
+ 15291 1
s 19522
= 19521 19523
spec 11 13622 2150
spec 19524 543 19525
refl 19500
law 19527
subst 19520 19500 19519 19526 19528
= 19516 208
* 19514 1
+ 601 318
= 19531 19532
+ 593 5
* 19534 1
+ 15866 59
= 19535 19536
all 19537
spec 80 313 2150
spec 19538 183 19539
spec 19533 542 19540
refl 19513
law 19542
subst 19530 19512 19518 19541 19543
subst 19517 19519 19500 19529 19544
s 4192
= 14261 19546
+ 313 17
s 19548
= 1 19514
addS 313 17
law 19551
refl 19511
law 19553
subst 19550 19511 19549 19552 19554
= 593 208
+ 591 127
= 1 19557
refl 19548
law 19559
subst 19558 19548 142 2150 19560
refl 591
law 19562
subst 19556 142 19548 19561 19563
subst 17181 19549 19511 19555 19564
refl 14232
law 19566
subst 19547 591 19511 19565 19567
subst 19510 19513 19500 19545 19568
subst 19509 14232 19500 19569 19567
refl 19502
law 19571
subst 19508 19500 14232 19570 19572
+ 19482 19493
s 19574
+ 19484 19496
s 19576
= 19577 208
= 1 19504
* 19503 1
* 15292 1
* 14170 1
+ 19581 19582
= 19580 19583
+ 19454 5
* 19585 1
* 19454 1
+ 19587 59
= 19586 19588
all 19589
spec 80 13623 2150
spec 19590 543 19591
spec 19584 19473 19592
refl 19501
law 19594
subst 19579 19501 19574 19593 19595
refl 19575
law 19597
subst 19578 19574 19501 19596 19598
addS 19482 19493
law 19600
subst 19499 19575 19502 19599 19601
subst 19499 19502 19478 19573 19602
+ 19484 208
= 19491 19604
= 1 19496
= 19496 1
* 183 3665
* 542 19472
* 19608 19609
* 549 19464
* 1 19611
= 19612 19489
* 313 11887
= 1 19614
= 19614 1
* 313 8141
* 591 11878
= 19618 601
refl 19617
law 19620
subst 19619 8141 542 2150 19621
+ 19175 1900
+ 6459 19623
+ 5 19624
= 1 19618
= 19618 1
+ 5 6459
* 4369 19628
* 4423 17609
= 19630 1
+ 19628 19623
+ 17609 1
+ 17 18897
= 19633 19634
spec 16931 6459 16932
spec 19635 19623 19636
* 51 19628
* 127 19628
+ 19638 19639
* 51 17609
* 142 17609
+ 19641 19642
= 19643 1
+ 19628 19639
+ 17609 19642
= 19646 19633
= 19642 1
+ 1900 19175
spec 12169 19175 12170
* 127 6459
+ 163 19651
* 142 1719
+ 161 19653
= 19654 1
+ 1900 19651
+ 1714 19653
= 19657 12167
= 19653 1
* 5 378
* 17 1578
= 19661 70
refl 19660
law 19663
subst 19662 378 1719 7017 19664
* 1900 17
spec 5332 17 5338
* 163 17
* 161 127
= 19669 1322
refl 19668
law 19671
subst 19670 163 1900 5343 19672
= 1 19669
spec 5349 17 5350
subst 19674 19668 19651 19675 19672
subst 19659 19668 19666 19673 19676
subst 19659 19666 19660 19667 19677
subst 19659 19660 19175 19665 19678
refl 19656
law 19680
subst 19658 19651 19175 19679 19681
+ 1 19653
= 19654 19683
refl 19652
law 19685
subst 19684 163 1900 5343 19686
subst 19655 19656 19649 19682 19687
* 142 25
+ 161 1484
= 19689 19690
* 394 8
+ 1449 1451
= 19692 19693
all 19694
spec 74 127 2150
spec 19695 5 19696
spec 19691 6459 19697
subst 19648 19652 19649 19688 19698
subst 19648 19649 19623 19650 19699
refl 19645
law 19701
subst 19647 19639 19623 19700 19702
+ 1 19642
= 19643 19704
= 19641 1
* 51 6459
+ 764 19707
+ 2207 18347
= 19709 1
+ 5 19707
+ 17 18347
= 19712 25
spec 56 6459 2150
refl 19711
law 19715
subst 19713 19707 6459 19714 19716
+ 1 18347
= 19709 19718
refl 19708
law 19720
subst 19719 764 5 2265 19721
subst 19710 19711 19628 19717 19722
spec 18367 6459 18368
subst 19706 19708 19628 19723 19724
refl 19640
law 19726
subst 19705 19638 19628 19725 19727
subst 19644 19645 19632 19703 19728
spec 12329 19628 12330
subst 19631 19640 19632 19729 19730
subst 19631 19632 19625 19637 19731
* 4369 8141
* 4423 11878
= 19734 12327
= 11878 1
* 4367 5
* 4369 17
= 19738 1
+ 764 69
+ 2207 378
= 19741 1
+ 5 69
+ 17 378
= 19744 25
refl 19743
law 19746
subst 19745 69 6459 6462 19747
= 19741 19200
refl 19740
law 19750
subst 19749 764 5 2265 19751
subst 19742 19743 19628 19748 19752
= 18441 18444
spec 11157 17 11158
spec 19754 5 19755
subst 19739 19740 19628 19753 19756
= 11878 5313
refl 8141
law 19759
subst 19758 183 4367 4413 19760
subst 19736 19737 19628 19757 19761
refl 19733
law 19763
subst 19735 8141 19628 19762 19764
* 1 11878
= 19618 19766
subst 19767 313 4369 12350 19621
subst 19627 19733 19629 19765 19768
subst 19627 19629 19625 19732 19769
subst 19626 19617 19625 19770 19621
* 4367 12306
+ 17 1714
* 4369 19773
= 19774 1
+ 6459 19175
+ 12306 19776
+ 1719 19270
+ 19773 19778
= 19779 1
+ 1900 19776
+ 5 19781
+ 1714 19778
+ 17 19783
= 19784 25
= 19783 1
+ 6459 19649
+ 1714 19270
+ 1719 19788
= 19789 18897
refl 19787
law 19791
subst 19790 19649 19623 19650 19792
+ 1714 18897
+ 1719 12167
= 19794 19795
+ 899 8
+ 899 1
+ 5 19798
= 19797 19799
all 19800
spec 34 1900 2150
spec 19801 6459 19802
spec 19796 19175 19803
subst 19786 19787 19624 19793 19804
refl 19782
law 19806
subst 19785 19781 19624 19805 19807
+ 19773 1
+ 17 12167
= 19809 19810
spec 16931 1900 16932
spec 19811 19776 19812
subst 19780 19782 19625 19808 19813
* 51 12306
* 17 12306
+ 19815 19816
* 51 19773
* 127 19773
+ 19818 19819
= 19820 1
+ 12306 19816
+ 19773 19819
= 19823 19809
= 19819 1
+ 69 19306
* 127 1714
+ 378 19827
= 19828 1
+ 6459 19306
+ 1719 19827
= 19831 18897
= 19827 1
* 6459 127
spec 9031 127 9032
* 378 142
= 19836 3076
refl 19316
law 19838
subst 19837 69 6459 6462 19839
= 1 19836
spec 9041 127 9042
subst 19841 19316 19306 19842 19839
subst 19833 19316 19834 19840 19843
subst 19833 19834 19175 19835 19844
refl 19830
law 19846
subst 19832 19306 19175 19845 19847
+ 1 19827
= 19828 19849
refl 19826
law 19851
subst 19850 69 6459 6462 19852
subst 19829 19830 19776 19848 19853
* 127 25
+ 378 268
= 19855 19856
spec 17814 5 17815
spec 19857 1900 19858
subst 19825 19826 19776 19854 19859
refl 19822
law 19861
subst 19824 19816 19776 19860 19862
+ 1 19819
= 19820 19864
= 19818 1
+ 764 18987
* 51 1714
+ 2207 19868
= 19869 1
+ 5 18987
+ 17 19868
= 19872 25
spec 56 1900 2150
refl 19871
law 19875
subst 19873 18987 1900 19874 19876
+ 1 19868
= 19869 19878
refl 19867
law 19880
subst 19879 764 5 2265 19881
subst 19870 19871 12306 19877 19882
spec 18367 1900 18368
subst 19866 19867 12306 19883 19884
refl 19817
law 19886
subst 19865 19815 12306 19885 19887
subst 19821 19822 19777 19863 19888
spec 19754 12306 19755
subst 19775 19817 19777 19889 19890
subst 19775 19777 19625 19814 19891
* 4367 3665
* 4369 11887
= 19894 18441
refl 19893
law 19896
subst 19895 3665 12306 12354 19897
* 1 11887
= 19614 19899
refl 19608
law 19901
subst 19900 183 4367 4413 19902
subst 19616 19893 19772 19898 19903
subst 19616 19772 19625 19892 19904
subst 19616 19625 19617 19771 19905
subst 19616 19617 13622 19622 19906
subst 19615 19608 13622 19907 19902
* 15291 1
= 19909 19489
= 1 19611
= 19611 1
* 542 313
* 19913 13622
* 549 591
* 19915 15291
* 1 15291
= 19916 19917
spec 8911 313 8912
refl 19914
law 19920
subst 19918 19913 13622 19919 19921
= 1 19916
* 19915 1
* 549 601
= 19924 19925
spec 8937 313 8938
spec 19926 13622 19927
subst 19923 19914 19609 19928 19921
subst 19912 19914 19431 19922 19929
refl 19609
law 19931
subst 19911 19609 19431 19930 19932
refl 19432
law 19934
subst 19910 19431 19609 19933 19935
subst 19613 13622 19608 19908 19936
* 11887 1
* 14170 19938
* 19614 7333
= 19939 19940
* 14216 59
* 598 7475
= 19942 19943
all 19944
* 10362 59
* 1295 70
= 19946 19947
all 19948
all 19949
spec 384 183 2150
spec 19950 542 19951
spec 19945 3665 19952
spec 19941 19472 19953
subst 19607 19610 19432 19937 19954
refl 19493
law 19956
subst 19606 19493 19432 19955 19957
refl 19487
law 19959
subst 19605 19432 19493 19958 19960
subst 19492 19495 19478 19603 19961
+ 19484 1
= 19485 19963
refl 19483
law 19965
subst 19964 19430 19433 2150 19966
subst 19486 19487 19478 19962 19967
+ 19465 1
* 15292 19969
+ 19484 19581
= 19970 19971
* 19454 8
+ 19455 19587
= 19973 19974
all 19975
spec 74 13623 2150
spec 19976 19473 19977
spec 19972 1 19978
subst 19481 19483 19478 19968 19979
mp 19479 19480 19980
intro 19981
mp 19471 19475 19982
intro 19983
mp 19463 2150 19984
intro 19985
gen 19986
mp 19436 19452 19987
intro 19988
dne 19989
mp 19429 2150 19990
intro 19991
gen 19992
mp 19374 19420 19993
intro 19994
dne 19995
mp 19371 2150 19996
intro 19997
gen 19998
mp 408 2150 19999
intro 20000
dne 20001
intro 20002
intro 20003
intro 20004
intro 20005
gen 20006
gen 20007
gen 20008
gen 20009
mp 431 19361 20010
intro 20011
* 1578 69
= 20013 1
* 127 83
* 127 69
* 142 20016
= 20017 1
* 127 17907
* 161 163
= 1 20020
spec 5349 70 5350
refl 380
law 20023
subst 20021 380 20019 20022 20024
= 20017 1484
= 20016 1
* 17 163
= 1 20028
= 20028 1
= 20028 70
refl 17907
law 20032
subst 20031 70 5313 6577 20033
subst 20030 19304 19171 19325 20034
subst 20029 17907 19171 20035 20033
* 17 64
= 19651 1
* 1 69
= 19660 59
refl 20039
law 20041
subst 20040 69 6459 6462 20042
* 5313 5
spec 7045 5 7046
* 70 5
= 19668 5313
refl 20046
law 20048
subst 20047 70 5313 6577 20049
= 1 19668
spec 5335 5 7056
subst 20051 20046 20037 20052 20049
subst 20038 20046 20044 20050 20053
subst 20038 20044 20039 20045 20054
subst 20038 20039 19171 20043 20055
= 20016 268
refl 83
law 20058
subst 20057 59 64 6384 20059
subst 20027 20037 19171 20056 20060
subst 20027 19171 17907 20036 20061
refl 20015
law 20063
subst 20026 83 17907 20062 20064
subst 20018 20019 380 20025 20065
spec 18283 59 18284
subst 20014 20015 380 20066 20067
gen 20068
gen 20069
gen 20070
gen 20071
mp 385 20012 20072
intro 20073
* 17 1165
s 20075
= 8144 20076
imp 20077 89
all 20078
imp 20079 89
s 59
* 6 20081
= 20082 371
spec 20078 20081 2150
s 64
* 208 20085
* 1 11354
s 20087
= 20086 20088
* 6 5
s 20090
* 12509 20091
= 20092 1
+ 11354 20087
+ 11354 20094
+ 11354 20095
+ 1 20096
+ 1 20097
+ 1 20098
+ 51 20099
+ 51 20100
* 208 11834
s 20102
* 6 1070
s 20104
= 1 20105
= 20105 1
+ 20100 51
+ 369 370
+ 369 20109
+ 369 20110
+ 5 20111
+ 5 20112
+ 5 20113
+ 51 20114
+ 20115 51
= 20116 1
+ 20099 51
+ 51 20118
+ 20114 51
+ 51 20120
= 20121 246
= 20120 1
+ 51 20098
+ 1 20124
spec 18397 20098 18399
+ 20098 51
+ 1 20127
+ 20113 51
+ 5 20129
= 20130 8
= 20129 1
+ 51 20097
+ 1 20133
spec 18397 20097 18399
+ 20097 51
+ 1 20136
+ 20112 51
+ 5 20138
= 20139 8
= 20138 1
+ 51 20096
+ 1 20142
spec 18397 20096 18399
+ 20096 51
+ 1 20145
+ 20111 51
+ 5 20147
= 20148 8
= 20147 1
+ 51 20095
+ 11354 20151
+ 369 246
= 20153 12731
spec 12722 51 12723
spec 20154 20095 20155
+ 20095 51
+ 11354 20157
+ 20110 51
+ 369 20159
= 20160 1076
= 20159 1
+ 51 20094
+ 11354 20163
spec 20154 20094 20155
+ 20094 51
+ 11354 20166
+ 20109 51
+ 369 20168
= 20169 1076
= 20168 1
+ 51 20087
+ 11354 20172
spec 20154 20087 20155
+ 20087 51
+ 11354 20175
+ 370 51
+ 369 20177
= 20178 1076
+ 370 1
+ 1 370
= 20180 20181
spec 15 20087 2150
spec 20182 51 20183
refl 20176
law 20185
subst 20179 20175 20172 20184 20186
+ 20109 1
+ 369 20180
= 20188 20189
+ 1165 5
+ 20191 1
= 20192 12719
all 20193
spec 23 11354 2150
spec 20194 20087 20195
spec 20190 51 20196
subst 20171 20176 20173 20187 20197
subst 20171 20173 20163 20174 20198
refl 20167
law 20200
subst 20170 20166 20163 20199 20201
+ 20110 1
+ 369 20188
= 20203 20204
spec 20194 20094 20195
spec 20205 51 20206
subst 20162 20167 20164 20202 20207
subst 20162 20164 20151 20165 20208
refl 20158
law 20210
subst 20161 20157 20151 20209 20211
+ 20111 1
+ 369 20203
= 20213 20214
spec 20194 20095 20195
spec 20215 51 20216
subst 20150 20158 20152 20212 20217
subst 20150 20152 20142 20156 20218
refl 20146
law 20220
subst 20149 20145 20142 20219 20221
+ 20112 1
+ 5 20213
= 20223 20224
spec 22 20096 16973
spec 20225 51 20226
subst 20141 20146 20143 20222 20227
subst 20141 20143 20133 20144 20228
refl 20137
law 20230
subst 20140 20136 20133 20229 20231
+ 20113 1
+ 5 20223
= 20233 20234
spec 22 20097 16973
spec 20235 51 20236
subst 20132 20137 20134 20232 20237
subst 20132 20134 20124 20135 20238
refl 20128
law 20240
subst 20131 20127 20124 20239 20241
+ 20114 1
+ 5 20233
= 20243 20244
spec 22 20098 16973
spec 20245 51 20246
subst 20123 20128 20125 20242 20247
subst 20123 20125 20100 20126 20248
refl 20119
law 20250
subst 20122 20118 20100 20249 20251
+ 20115 1
+ 51 20243
= 20253 20254
spec 11107 20099 11108
spec 20255 51 20256
subst 20117 20119 20101 20252 20257
s 20100
= 1 20116
+ 20100 0
s 20261
+ 20115 0
s 20263
= 20264 208
add0 20100
law 20266
refl 20262
law 20268
subst 20265 20261 20100 20267 20269
addS 20100 0
law 20271
subst 20117 20262 20259 20270 20272
refl 20108
law 20274
subst 20260 20108 20259 20273 20275
= 20105 208
= 20104 1
* 246 12616
+ 5 369
+ 5 20280
+ 51 20281
* 2238 20282
= 20283 1
+ 1 20095
+ 12616 20285
+ 5 20110
+ 20282 20287
= 20288 1
+ 12615 20285
+ 51 20290
+ 20281 20287
+ 51 20292
= 20293 246
= 20292 1
+ 12614 20285
+ 1 20296
+ 20280 20287
+ 5 20298
= 20299 8
= 20298 1
+ 11354 20285
+ 1 20302
+ 369 20287
+ 5 20304
= 20305 8
spec 12718 20095 12724
refl 20303
law 20308
subst 20306 20302 20097 20307 20309
+ 20280 1
= 20311 12717
spec 22 11354 16973
spec 20312 20285 20313
subst 20301 20303 20098 20310 20314
refl 20297
law 20316
subst 20300 20296 20098 20315 20317
+ 20281 1
+ 5 20311
= 20319 20320
spec 22 12614 16973
spec 20321 20285 20322
subst 20295 20297 20099 20318 20323
refl 20291
law 20325
subst 20294 20290 20099 20324 20326
+ 20282 1
+ 51 20319
= 20328 20329
spec 11107 12615 11108
spec 20330 20285 20331
subst 20289 20291 20100 20327 20332
* 51 12616
* 1 12616
+ 20334 20335
* 51 20282
* 5 20282
+ 20337 20338
= 20339 1
+ 12616 20335
+ 20282 20338
= 20342 20328
= 20338 1
* 1 12615
+ 52 20345
* 5 20281
+ 12635 20347
= 20348 1
+ 1 20345
+ 5 20347
= 20351 8
= 20347 1
* 1 12614
+ 11354 20354
* 5 20280
+ 369 20356
= 20357 1076
* 5 8
+ 369 59
= 20359 20360
spec 73 1 12646
spec 20361 11354 20362
refl 20355
law 20364
subst 20358 20354 20094 20363 20365
spec 20361 12614 20362
subst 20353 20355 20095 20366 20367
refl 20350
law 20369
subst 20352 20345 20095 20368 20370
+ 1 20347
= 20348 20372
refl 20346
law 20374
subst 20373 52 1 12639 20375
subst 20349 20350 20285 20371 20376
spec 12645 12615 12647
subst 20344 20346 20285 20377 20378
refl 20341
law 20380
subst 20343 20335 20285 20379 20381
+ 1 20338
= 20339 20383
= 20337 1
* 51 12615
+ 1056 20386
* 51 20281
+ 1056 20388
= 20389 1
+ 51 20386
+ 51 20388
= 20392 246
= 20388 1
* 51 12614
+ 55 20395
* 51 20280
+ 764 20397
= 20398 1
+ 1 20395
+ 5 20397
= 20401 8
= 20397 1
* 51 11354
+ 55 20404
* 51 369
+ 764 20406
= 20407 1
+ 1 20404
+ 5 20406
= 20410 8
spec 56 11354 2150
refl 20409
law 20413
subst 20411 20404 11354 20412 20414
+ 1 20406
= 20407 20416
refl 20405
law 20418
subst 20417 55 1 12039 20419
subst 20408 20409 12614 20415 20420
spec 11137 1 11138
spec 11136 11354 20422
subst 20403 20405 12614 20421 20423
refl 20400
law 20425
subst 20402 20395 12614 20424 20426
+ 1 20397
= 20398 20428
refl 20396
law 20430
subst 20429 55 1 12039 20431
subst 20399 20400 12615 20427 20432
spec 11136 12614 20422
subst 20394 20396 12615 20433 20434
refl 20391
law 20436
subst 20393 20386 12615 20435 20437
+ 1 20388
= 20389 20439
refl 20387
law 20441
subst 20440 1056 51 11121 20442
subst 20390 20391 12616 20438 20443
spec 11133 12615 11139
subst 20385 20387 12616 20444 20445
refl 20336
law 20447
subst 20384 20334 12616 20446 20448
subst 20340 20341 20286 20382 20449
spec 11156 12616 12676
subst 20284 20336 20286 20450 20451
subst 20284 20286 20100 20333 20452
* 246 11834
* 2238 1070
= 20455 11154
refl 20454
law 20457
subst 20456 11834 12616 12692 20458
* 1 1070
= 20104 20460
refl 20102
law 20462
subst 20461 208 246 12046 20463
subst 20278 20454 20279 20459 20464
subst 20278 20279 20100 20453 20465
refl 20103
law 20467
subst 20277 20102 20100 20466 20468
subst 20107 20259 20108 20276 20469
subst 20107 20108 20101 20258 20470
subst 20106 20103 20101 20471 20468
+ 51 12614
* 11102 20473
+ 51 2238
+ 51 20280
* 20475 20476
= 20477 1
+ 1 20285
+ 51 20479
+ 20473 20480
+ 5 20287
+ 51 20482
+ 20476 20483
= 20484 1
+ 12614 20480
+ 51 20486
+ 20280 20483
+ 51 20488
= 20489 246
= 20488 1
+ 11354 20480
+ 1 20492
+ 369 20483
+ 5 20494
= 20495 8
= 20494 1
+ 11354 20479
+ 51 20498
+ 369 20482
+ 51 20500
= 20501 246
= 20500 1
spec 12718 20285 12724
subst 20503 20303 20098 20310 20504
refl 20499
law 20506
subst 20502 20498 20098 20505 20507
spec 20154 20479 20155
subst 20497 20499 20124 20508 20509
refl 20493
law 20511
subst 20496 20492 20124 20510 20512
spec 20312 20480 20313
subst 20491 20493 20125 20513 20514
subst 20491 20125 20100 20126 20515
refl 20487
law 20517
subst 20490 20486 20100 20516 20518
+ 20476 1
+ 51 20311
= 20520 20521
spec 11107 12614 11108
spec 20522 20480 20523
subst 20485 20487 20101 20519 20524
* 51 20473
* 246 20473
+ 20526 20527
* 51 20476
* 2238 20476
+ 20529 20530
= 20531 1
+ 20473 20527
+ 20476 20530
= 20534 20520
= 20530 1
+ 1 20094
+ 20473 20537
+ 5 20109
+ 20476 20539
= 20540 1
+ 12614 20537
+ 51 20542
+ 20280 20539
+ 51 20544
= 20545 246
= 20544 1
+ 11354 20537
+ 1 20548
+ 369 20539
+ 5 20550
= 20551 8
spec 12718 20094 12724
refl 20549
law 20554
subst 20552 20548 20285 20553 20555
spec 20312 20537 20313
subst 20547 20549 20479 20556 20557
refl 20543
law 20559
subst 20546 20542 20479 20558 20560
spec 20522 20537 20523
subst 20541 20543 20480 20561 20562
* 1 20473
+ 20526 20564
* 5 20476
+ 20529 20566
= 20567 1
+ 20473 20564
+ 20476 20566
= 20570 20520
= 20566 1
+ 52 20354
+ 12635 20356
= 20574 1
+ 1 20354
+ 5 20356
= 20577 8
refl 20576
law 20579
subst 20578 20354 20094 20363 20580
+ 1 20356
= 20574 20582
refl 20573
law 20584
subst 20583 52 1 12639 20585
subst 20575 20576 20537 20581 20586
spec 12645 12614 12647
subst 20572 20573 20537 20587 20588
refl 20569
law 20590
subst 20571 20564 20537 20589 20591
+ 1 20566
= 20567 20593
= 20529 1
+ 1056 20395
+ 1056 20397
= 20597 1
+ 51 20395
+ 51 20397
= 20600 246
refl 20599
law 20602
subst 20601 20395 12614 20424 20603
= 20597 20428
refl 20596
law 20606
subst 20605 1056 51 11121 20607
subst 20598 20599 20473 20604 20608
spec 11133 12614 11139
subst 20595 20596 20473 20609 20610
refl 20565
law 20612
subst 20594 20526 20473 20611 20613
subst 20568 20569 20538 20592 20614
spec 11156 20473 12676
subst 20536 20565 20538 20615 20616
subst 20536 20538 20480 20563 20617
refl 20533
law 20619
subst 20535 20527 20480 20618 20620
+ 1 20530
= 20531 20622
refl 20528
law 20624
subst 20623 20526 20473 20611 20625
subst 20532 20533 20481 20621 20626
* 20475 1
+ 55 11154
= 20628 20629
spec 11157 246 11158
spec 20630 20473 20631
subst 20478 20528 20481 20627 20632
subst 20478 20481 20101 20525 20633
* 208 1
s 20635
* 11102 20636
* 20475 20091
= 20638 20628
= 20091 1
+ 12614 51
+ 20280 51
= 20642 1
+ 1 12694
spec 18397 11354 18399
+ 1 12739
+ 5 12741
= 20647 8
refl 20646
law 20649
subst 20648 12739 12694 12740 20650
spec 20312 51 20313
subst 20643 20646 20644 20651 20652
subst 20643 20644 20473 20645 20653
s 12614
= 1 20642
+ 12614 0
s 20657
+ 20280 0
s 20659
= 20660 208
add0 12614
law 20662
refl 20658
law 20664
subst 20661 20657 12614 20663 20665
addS 12614 0
law 20667
subst 20643 20658 20655 20666 20668
refl 20641
law 20670
subst 20656 20641 20655 20669 20671
= 20091 208
= 20090 1
* 246 1
* 2238 5
= 20676 1
+ 55 11354
+ 764 369
= 20679 12637
refl 20678
law 20681
subst 20680 55 1 12039 20682
spec 11156 1 12676
subst 20677 20678 12614 20683 20684
= 20090 64
refl 20635
law 20687
subst 20686 208 246 12046 20688
subst 20674 20675 12614 20685 20689
refl 20636
law 20691
subst 20673 20635 12614 20690 20692
subst 20640 20655 20641 20672 20693
subst 20640 20641 20473 20654 20694
refl 20637
law 20696
subst 20639 20636 20473 20695 20697
* 1 20091
= 20092 20699
s 208
= 12509 1
+ 246 51
+ 2238 51
= 20704 1
+ 51 11191
+ 51 2241
= 20707 246
refl 20706
law 20709
subst 20708 11191 246 12022 20710
spec 11106 51 12622
subst 20705 20706 11102 20711 20712
s 246
= 1 20704
+ 246 0
s 20716
+ 2238 0
s 20718
= 20719 208
add0 246
law 20721
refl 20717
law 20723
subst 20720 20716 246 20722 20724
addS 246 0
law 20726
subst 20705 20717 20714 20725 20727
refl 20703
law 20729
subst 20715 20703 20714 20728 20730
= 12509 208
refl 20701
law 20733
subst 20732 208 246 12046 20734
subst 20702 20714 20703 20731 20735
subst 20702 20703 11102 20713 20736
* 20701 20636
refl 20738
law 20739
subst 20700 20701 11102 20737 20740
subst 20093 20637 20474 20698 20741
subst 20093 20474 20101 20634 20742
subst 20093 20101 20103 20472 20743
subst 20089 208 5 10237 20744
mp 20083 20084 20745
intro 20746
mp 20080 2150 20747
intro 20748
gen 20749
mp 211 10230 20750
intro 20751
dne 20752
intro 20753
gen 20754
mp 377 20074 20755
intro 20756
spec 213 1 2150
mp 207 20758 8408
intro 20759
gen 20760
mp 368 20757 20761
intro 20762
imp 346 89
all 20764
= 15668 17
imp 20766 89
all 20767
imp 20768 89
imp 20769 89
imp 646 20770
imp 20771 89
imp 20772 89
all 20773
imp 20774 89
* 208 5
spec 330 20776 2150
spec 20775 17 20777
imp 654 89
all 20779
imp 20780 89
spec 20779 1 2150
imp 15675 654
* 411 1
+ 20784 5
= 20785 542
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
imp 13359 20790
imp 20791 89
imp 20792 13368
all 20793
= 339 549
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
imp 337 20799
imp 20800 89
= 549 348
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
imp 337 20806
imp 20807 89
imp 20801 20808
all 20809
all 20810
spec 359 127 2150
spec 20811 17 20812
spec 20794 5 20813
spec 20783 1 20814
mp 346 20815 2150
mp 355 20782 20816
intro 20817
mp 20781 2150 20818
intro 20819
gen 20820
mp 20765 20778 20821
intro 20822
dne 20823
gen 20824
gen 20825
gen 20826
mp 366 20763 20827
intro 20828
mp 345 2150 15814
intro 20830
dne 20831
mp 337 2150 20832
mp 343 2150 2150
intro 20834
intro 20835
mp 345 2150 20836
intro 20837
dne 20838
spec 494 1 2150
= 1 15827
subst 20841 339 142 2150 15835
subst 4880 339 348 15836 20842
mp 349 20840 20843
intro 20844
mp 496 2150 20845
intro 20846
gen 20847
mp 342 20839 20848
intro 20849
dne 20850
mp 352 20833 20851
intro 20852
intro 20853
gen 20854
gen 20855
gen 20856
gen 20857
mp 360 20829 20858
intro 20859
= 319 183
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 317 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 329 20870
all 20871
= 10242 0
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
imp 10241 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
ind 329
+ 58 0
= 20884 0
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
imp 250 20889
imp 20890 89
spec 20880 0 2150
mp 250 2150 19376
* 208 0
+ 20894 0
= 20895 0
spec 20886 0 2150
* 6 0
+ 20898 0
= 20899 1
mul0 208
law 20901
add0 20894
law 20903
subst 20900 20894 0 20902 20904
mp 20896 20897 20905
intro 20906
mp 20888 20893 20907
intro 20908
mp 20891 20892 20909
intro 20910
mp 20882 20883 20911
+ 601 5
= 20913 313
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
imp 7206 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
mp 323 2150 2150
intro 20924
intro 20925
mp 325 2150 20926
intro 20927
dne 20928
+ 15866 5
= 20930 591
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
imp 10268 20935
imp 20936 89
imp 20937 89
all 20938
imp 20939 89
= 6 313
imp 20941 89
= 12443 591
imp 20943 89
all 20944
imp 20945 89
+ 601 183
= 20947 313
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
imp 20946 20952
imp 20953 89
spec 20938 6 2150
imp 2234 89
imp 20956 12539
imp 2189 20957
spec 225 6 2150
spec 20958 313 20959
mp 15057 20960 2150
mp 20942 20961 2150
mp 20946 2150 20962
+ 318 6
= 20964 183
spec 20949 1 2150
+ 598 183
= 20967 1
s 319
s 15857
= 20970 208
refl 20969
law 20972
subst 20971 319 17 2150 20973
addS 318 5
law 20975
subst 20968 20969 183 20974 20976
mp 20965 20966 20977
intro 20978
mp 20951 20963 20979
intro 20980
mp 20954 20955 20981
intro 20982
mp 20940 2150 20983
intro 20984
+ 601 0
= 20986 313
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
imp 8076 20991
imp 20992 89
spec 20938 0 2150
spec 250 127 2150
mp 8076 2150 20995
* 313 208
+ 20997 0
= 20998 183
spec 20988 208 2150
+ 16273 0
= 21001 1
+ 318 313
= 16120 1
+ 64 1
+ 64 183
= 21005 21006
= 1 591
= 1 183
refl 6
law 21010
subst 21009 6 313 2150 21011
refl 313
law 21013
subst 21008 313 6 21012 21014
+ 58 6
refl 21016
law 21017
subst 21007 6 313 21015 21018
subst 21004 20964 183 20977 21019
mulS 313 1
law 21021
add0 20997
law 21023
subst 21002 20997 21003 21022 21024
subst 21002 21003 183 21020 21025
mp 20999 21000 21026
intro 21027
mp 20990 20996 21028
intro 21029
mp 20993 20994 21030
intro 21031
mp 20940 2150 21032
intro 21033
mp 20942 20985 21034
intro 21035
dne 21036
mp 20940 2150 21037
intro 21038
gen 21039
mp 322 20929 21040
intro 21041
dne 21042
intro 21043
mp 325 2150 16012
intro 21045
dne 21046
mp 317 21044 21047
mp 20923 2150 21048
intro 21049
gen 21050
mp 328 2150 21051
intro 21052
dne 21053
intro 21054
gen 21055
mp 20872 20912 21056
gen 21057
mp 331 20860 21058
intro 21059
imp 12544 298
imp 259 21061
all 21062
imp 21063 302
imp 21064 89
imp 21065 89
imp 259 21066
imp 21067 89
imp 21068 89
all 21069
imp 21070 89
imp 310 21071
all 21072
imp 1336 298
imp 259 21074
all 21075
imp 21076 215
imp 21077 89
imp 21078 89
imp 259 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
ind 310
= 59 183
imp 21086 89
all 21087
imp 21088 89
imp 1336 21089
imp 259 21090
all 21091
imp 117 89
imp 21092 21093
imp 21094 89
imp 21095 89
imp 250 21096
imp 21097 89
spec 21082 208 2150
= 246 0
imp 21100 89
all 21101
imp 21102 89
spec 196 0 2150
spec 2435 1 2436
spec 2434 0 21105
mp 259 21106 2150
mp 1336 21107 2150
mp 21103 21104 21108
intro 21109
dne 21110
intro 21111
intro 21112
gen 21113
mp 21092 2150 21114
mp 117 21115 15650
intro 21116
mp 21095 20893 21117
intro 21118
mp 21098 21099 21119
intro 21120
mp 21084 21085 21121
imp 4694 298
imp 259 21123
all 21124
imp 21125 11654
imp 21126 89
imp 21127 89
imp 259 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
* 5 183
= 246 21134
imp 21135 89
all 21136
imp 21137 89
* 17 313
= 59 21139
imp 21140 89
all 21141
imp 21142 89
imp 12544 21143
imp 259 21144
all 21145
= 128 21134
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
imp 21146 21151
imp 21152 89
imp 21153 89
imp 21138 21154
imp 21155 89
spec 21131 12686 2150
spec 265 6 3135
mp 259 21158 2150
spec 250 5 2150
mp 8428 21159 21160
mp 21138 2150 21161
imp 21009 89
spec 6475 183 6477
imp 393 446
imp 259 21165
spec 21166 1 2150
mp 259 21167 2150
spec 281 17 7207
spec 224 183 12888
mp 12544 21170 2150
mp 21163 21171 2150
mp 317 21169 21172
mp 294 21168 21173
mp 298 21164 21174
mp 21143 2150 21175
intro 21176
= 64 21134
spec 21141 5 2150
= 5313 21139
subst 755 1 183 2150 3018
* 1 313
= 318 21182
spec 66 183 2150
spec 21183 5 21184
subst 21180 183 1 21181 21185
mp 21178 21179 21186
intro 21187
mp 21143 2150 21188
intro 21189
mp 21163 21177 21190
intro 21191
dne 21192
intro 21193
intro 21194
gen 21195
mp 21146 2150 21196
= 8 21134
imp 21198 89
all 21199
imp 21200 89
spec 13203 1 13204
spec 16507 12686 21202
mp 136 21203 2150
spec 289 1 2150
spec 288 6 21205
mp 8428 21206 21160
mp 21201 21204 21207
mp 21150 21197 21208
intro 21209
mp 21153 21162 21210
intro 21211
mp 21156 21157 21212
intro 21213
intro 21214
mp 136 2150 2150
intro 21216
intro 21217
mp 303 2150 21218
intro 21219
dne 21220
mp 136 21215 21221
intro 21222
mp 301 2150 2150
intro 21224
intro 21225
mp 303 2150 21226
intro 21227
dne 21228
mp 301 21223 21229
intro 21230
mp 304 2150 2150
intro 21232
intro 21233
mp 306 2150 21234
intro 21235
dne 21236
mp 304 21231 21237
intro 21238
mp 306 2150 15023
intro 21240
dne 21241
mp 259 21239 21242
intro 21243
mp 307 21244 2150
mp 21133 2150 21245
intro 21246
gen 21247
mp 309 2150 21248
intro 21249
dne 21250
intro 21251
gen 21252
mp 21073 21122 21253
gen 21254
mp 312 21060 21255
intro 21256
+ 6490 1
= 21258 69
imp 21259 89
all 21260
imp 21261 89
= 25 6490
imp 21263 89
all 21264
imp 21265 89
= 128 17802
imp 21267 89
all 21268
imp 21269 89
+ 17802 1
= 21271 5
imp 21272 89
all 21273
imp 21274 89
imp 21275 136
imp 21270 21276
spec 16508 12635 16509
spec 21277 59 21278
= 5 12635
spec 16364 12635 16365
= 1 6490
refl 12635
law 21283
subst 21282 12635 5 4100 21284
mp 21280 21281 21285
mp 21266 21279 21286
= 21271 163
imp 21288 89
all 21289
imp 21290 89
imp 259 21291
imp 7097 21292
= 162 1482
imp 21294 89
all 21295
imp 21296 89
imp 123 21297
imp 11720 21298
all 21299
spec 11648 5 11649
spec 21300 51 21301
spec 21293 1 21302
mp 2318 21303 2447
mp 259 21304 2150
mp 21262 21287 21305
intro 21306
gen 21307
gen 21308
mp 290 21257 21309
intro 21310
+ 2245 1
= 21312 2241
imp 21313 89
all 21314
imp 21315 89
= 4448 18
imp 21317 89
all 21318
imp 21319 89
imp 21320 16505
all 21321
spec 181 5 2150
spec 21322 1 21323
spec 179 51 21324
= 184 2241
imp 21326 89
all 21327
imp 21328 89
= 21312 183
imp 21330 89
all 21331
imp 21332 89
+ 4399 1
= 21334 313
imp 21335 89
all 21336
imp 21337 89
= 21334 5
imp 21339 89
all 21340
imp 21341 89
imp 2189 21342
imp 21338 21343
+ 4435 1
= 21345 17
imp 21346 89
all 21347
imp 21348 89
= 21345 5
imp 21350 89
all 21351
imp 21352 89
imp 123 21353
imp 21349 21354
all 21355
spec 140 2241 2150
spec 21356 6 21357
spec 21344 11191 21358
= 2241 6
imp 2247 21342
spec 125 2241 2150
spec 21361 6 21362
subst 21009 6 2238 2272 21011
subst 2247 2238 6 21364 2244
mp 21360 21363 21365
mp 21333 21359 21366
= 7 2241
imp 21368 89
all 21369
imp 21370 89
spec 11473 11191 11474
mp 188 21372 2150
= 208 11191
spec 12016 11191 12017
subst 12023 11191 246 12022 12036
subst 12015 246 11191 21376 12046
mp 21374 21375 21377
mp 21371 21373 21378
mp 21329 21367 21379
mp 21316 21325 21380
intro 21381
gen 21382
gen 21383
mp 283 21311 21384
intro 21385
= 1484 378
imp 21387 89
all 21388
imp 21389 89
* 127 64
= 21391 69
spec 21388 64 2150
* 142 6459
= 21394 1
* 268 5
* 1482 17
= 21397 5313
refl 21396
law 21399
subst 21398 268 17 2150 21400
= 1 21397
spec 4312 5 4318
subst 21402 21396 21391 21403 21400
subst 21395 21396 69 21401 21404
mp 21392 21393 21405
intro 21406
mp 21390 2150 21407
intro 21408
gen 21409
mp 271 2150 21410
intro 21411
dne 21412
intro 21413
gen 21414
gen 21415
gen 21416
mp 280 21386 21417
intro 21418
+ 1056 1
= 21420 69
imp 21421 89
all 21422
imp 21423 89
= 21420 5
imp 21425 89
all 21426
imp 21427 89
imp 21428 259
imp 1060 21429
spec 2435 1056 2436
spec 21430 59 21431
= 51 1056
imp 6156 259
spec 125 51 2150
spec 21434 1056 21435
mp 21433 21436 12806
mp 1060 21432 21437
= 21420 163
imp 21439 89
all 21440
imp 21441 89
imp 259 21442
imp 523 21443
= 16563 1482
imp 21445 89
all 21446
imp 21447 89
imp 123 21448
imp 389 21449
all 21450
spec 16578 5 16579
spec 21451 51 21452
spec 21444 1 21453
mp 255 21454 2150
mp 259 21455 2150
mp 21424 21438 21456
intro 21457
intro 21458
gen 21459
gen 21460
mp 267 21419 21461
intro 21462
gen 8434
mp 251 21463 21464
intro 21465
= 236 235
= 235 5025
imp 21468 7272
imp 11623 21469
= 5025 236
imp 21471 1593
imp 16505 21472
all 21473
spec 241 5 2150
spec 21474 17 21475
spec 21470 1 21476
mp 405 21477 11658
* 127 6
= 1 21479
refl 235
law 21481
subst 21480 235 236 2150 21482
mp 21467 21478 21483
subst 1205 5 17 21484 3133
mp 37 2150 21485
intro 21486
= 5025 235
imp 21488 6016
imp 147 21489
* 142 208
= 21491 236
imp 21492 7883
imp 9778 21493
all 21494
spec 241 17 2150
spec 21495 5 21496
spec 21490 1 21497
mp 132 21498 2150
mp 237 21499 2150
mp 37 2150 21500
intro 21501
mp 11653 21487 21502
intro 21503
dne 21504
intro 21505
gen 21506
gen 21507
gen 21508
mp 245 21466 21509
intro 21510
= 12686 0
= 142 143
= 1 12338
refl 4132
law 21515
subst 21514 4132 127 7612 21516
subst 21513 0 1 3019 21517
subst 3175 128 17 2150 21518
intro 21519
= 21005 0
= 17640 0
imp 21522 206
spec 233 64 2150
spec 21523 1 21524
+ 6459 5
= 21526 1
= 1 21134
mulS 1 5
law 21529
refl 12686
law 21531
subst 21528 12686 21005 21530 21532
subst 21527 12686 0 2150 21533
mp 21521 21525 21534
mp 206 21520 21535
intro 21536
+ 21479 12686
+ 21479 0
= 21538 21539
+ 1 21134
= 21541 11080
= 21134 0
imp 21542 21543
+ 1 21139
= 21545 13
= 21139 5
imp 21546 21547
all 21548
spec 46 12686 2150
spec 21549 0 21550
spec 21544 21479 21551
* 142 183
+ 21553 21134
= 21554 1
* 128 6
* 4447 183
= 21557 1
* 17 6
* 127 183
= 21560 1
+ 21553 0
= 1 21562
add0 21479
law 21564
refl 21539
law 21566
subst 21563 21539 21479 21565 21567
= 1 21553
refl 21479
law 21570
subst 21569 21479 21559 2150 21571
subst 21561 21479 21539 21568 21572
* 1 183
= 21557 21574
refl 21556
law 21576
subst 21575 128 17 2150 21577
subst 21558 21559 21539 21573 21578
+ 1900 127
+ 64 21580
+ 1 21581
= 1 21557
* 4395 2238
+ 5 142
* 21585 4367
= 21586 1
+ 1 64
+ 21588 21580
+ 19628 1
+ 5 17640
= 21590 21591
spec 22 64 16973
spec 21592 21580 21593
* 1 2238
* 127 2238
+ 21595 21596
* 5 4367
* 142 4367
+ 21598 21599
= 21600 1
+ 21588 21596
+ 19628 21599
= 21603 21590
= 21599 1
+ 127 1900
spec 8900 1900 8901
+ 17802 163
+ 6522 161
= 21609 1
+ 127 163
+ 142 161
= 21612 143
refl 21611
law 21614
subst 21613 163 1900 5343 21615
= 21609 12321
spec 53 127 2150
refl 21608
law 21619
subst 21617 17802 127 21618 21620
subst 21610 21611 21606 21616 21621
* 142 246
+ 6522 1484
= 21623 21624
spec 19695 51 19696
spec 21625 5 21626
subst 21605 21608 21606 21622 21627
subst 21605 21606 21580 21607 21628
refl 21602
law 21630
subst 21604 21596 21580 21629 21631
+ 1 21599
= 21600 21633
= 21598 1
+ 52 64
+ 12635 6459
+ 1 6459
= 21637 21638
refl 21636
law 21640
subst 21639 52 1 12639 21641
spec 12645 5 12647
subst 21635 21636 21588 21642 21643
refl 21597
law 21645
subst 21634 21595 21588 21644 21646
subst 21601 21602 21589 21632 21647
* 21585 1
+ 59 1484
= 21649 21650
spec 79 127 17094
spec 21651 2238 21652
subst 21587 21597 21589 21648 21653
subst 21587 21589 21582 21594 21654
* 4395 6
* 21585 183
= 21657 21649
refl 21656
law 21659
subst 21658 6 2238 2272 21660
spec 8900 1 8901
subst 21575 128 4395 21662 21577
subst 21558 21656 21584 21661 21663
subst 21558 21584 21582 21655 21664
subst 21583 21556 21582 21665 21577
+ 21580 21588
+ 1714 142
+ 21668 19628
= 21669 1
+ 64 127
+ 1 21671
+ 1900 21672
+ 6459 142
+ 5 21674
+ 1714 21675
= 21676 1
+ 1900 21671
+ 1 21678
+ 1714 21674
+ 5 21680
= 21681 8
+ 1714 17640
+ 6459 12167
= 21683 21684
spec 19801 64 19802
spec 21685 127 21686
refl 21679
law 21688
subst 21682 21678 21581 21687 21689
spec 19801 1 19802
spec 18871 21671 21691
subst 21677 21679 21582 21690 21692
+ 127 21588
+ 1900 21694
+ 142 19628
+ 1714 21696
= 21697 12167
= 21696 1
+ 127 64
+ 1 21700
+ 142 6459
+ 5 21702
= 21703 8
spec 8900 64 8901
refl 21701
law 21706
subst 21704 21700 21671 21705 21707
spec 4430 64 17415
subst 21699 21701 21672 21708 21709
refl 21695
law 21711
subst 21698 21694 21672 21710 21712
+ 21668 1
+ 1714 143
= 21714 21715
+ 899 5
+ 21717 1
= 21718 19797
all 21719
spec 23 1900 2150
spec 21720 127 21721
spec 21716 21588 21722
subst 21670 21695 21673 21713 21723
subst 21670 21673 21582 21693 21724
+ 21580 12686
+ 21668 21134
= 21727 21714
= 21134 1
= 21134 59
subst 21730 6 2238 2272 21532
subst 21729 21595 21588 21644 21731
refl 21726
law 21733
subst 21728 12686 21588 21732 21734
= 21554 21541
= 21553 1
= 21553 1484
subst 21738 6 2238 2272 21571
subst 21737 21596 21580 21629 21739
refl 21538
law 21741
subst 21736 21479 21580 21740 21742
subst 21555 21726 21667 21735 21743
subst 21555 21667 21582 21725 21744
subst 21555 21582 21556 21666 21745
subst 21555 21556 21539 21579 21746
mp 21540 21552 21747
mp 21512 21537 21748
mp 6016 2150 21749
intro 21750
gen 21751
mp 131 2150 21752
intro 21753
dne 21754
intro 21755
intro 21756
gen 21757
gen 21758
gen 21759
mp 242 21511 21760
intro 21761
+ 5 208
= 21763 0
= 208 0
imp 21764 21765
imp 232 21766
all 21767
= 11080 0
imp 21769 8388
ind 232
mp 21770 21771 8404
= 9 0
nz 8
law 21774
s 18
= 21776 1
+ 17 6
= 1 21778
addS 5 1
law 21780
refl 21763
law 21782
subst 21779 21763 9 21781 21783
subst 21777 21763 0 2150 21784
mp 21773 21775 21785
intro 21786
dne 21787
intro 21788
intro 21789
gen 21790
mp 21768 21772 21791
gen 21792
mp 234 21762 21793
intro 21794
spec 2202 1 2204
spec 7220 5 21796
spec 13839 1 13840
mp 123 21798 2150
mp 202 21799 2150
mp 201 21797 21800
mp 219 21801 2150
mp 11934 11935 21802
intro 21803
dne 21804
intro 21805
intro 21806
gen 21807
gen 21808
mp 230 21795 21809
intro 21810
mp 207 20758 2150
spec 1136 1 2150
+ 591 5
= 21814 1
= 1 148
refl 150
law 21817
subst 21816 150 17 2150 21818
subst 1364 17 150 21819 6026
= 21814 143
+ 51 4395
+ 127 208
+ 142 6
= 1 21824
= 21824 1
+ 142 2238
= 21827 1
+ 51 4447
= 21829 246
refl 4426
law 21831
subst 21830 128 4395 21662 21832
+ 142 246
+ 51 143
= 21834 21835
spec 17407 51 17408
spec 21836 1 21837
subst 21828 4426 21822 21833 21838
= 21824 143
refl 21823
law 21841
subst 21840 208 246 12046 21842
subst 21826 4425 21822 21839 21843
subst 21825 21823 21822 21844 21842
+ 4369 1
+ 4423 5
= 21847 1
+ 4423 1
= 21849 21835
spec 11107 127 11108
spec 21850 1 21851
subst 21848 4426 21822 21833 21852
= 21814 13
refl 695
law 21855
subst 21854 313 4369 12350 21856
subst 21815 21846 21822 21853 21857
subst 21815 21822 21823 21845 21858
subst 21821 208 5 10237 21859
subst 21815 150 17 21820 21860
mp 7215 21813 21861
intro 21862
mp 1138 2150 21863
intro 21864
gen 21865
mp 211 21812 21866
intro 21867
dne 21868
mp 7218 2150 21869
intro 21870
= 127 128
subst 21872 0 1 3019 4138
subst 1939 25 5 2150 21873
mp 37 2150 21874
intro 21875
dne 21876
mp 7218 2150 21877
intro 21878
mp 207 21871 21879
intro 21880
dne 21881
mp 7218 2150 21882
intro 21883
gen 21884
mp 122 2150 21885
intro 21886
dne 21887
intro 21888
intro 21889
gen 21890
gen 21891
mp 226 21811 21892
intro 21893
= 8 183
imp 21895 89
all 21896
imp 21897 89
imp 1064 21898
all 21899
imp 221 21900
all 21901
imp 112 89
imp 21903 1336
all 21904
ind 221
mp 112 2150 8341
intro 21907
dne 21908
intro 21909
gen 21910
mp 21905 21906 21911
spec 189 17 5435
spec 11655 1 2150
imp 665 8100
spec 190 17 2150
spec 21915 1 21916
mp 136 21917 2150
subst 2199 208 5 10237 21918
mp 7218 2150 21919
intro 21920
mp 302 21914 21921
mp 294 21913 21922
subst 4694 208 5 10237 21923
mp 7127 2150 21924
intro 21925
gen 21926
mp 211 21812 21927
intro 21928
dne 21929
mp 21898 2150 21930
intro 21931
spec 112 6 2150
subst 12544 0 1 3019 21933
mp 21898 2150 21934
intro 21935
mp 207 21932 21936
intro 21937
dne 21938
intro 21939
gen 21940
intro 21941
gen 21942
mp 21902 21912 21943
mp 222 21894 21944
intro 21945
imp 21765 89
= 6 208
imp 21948 89
all 21949
imp 21950 89
imp 21947 21951
imp 213 21952
all 21953
imp 8388 89
= 0 208
imp 21956 89
all 21957
imp 21958 89
imp 21955 21959
ind 213
mp 8388 2150 7244
intro 21962
dne 21963
intro 21964
mp 21960 21961 21965
= 208 208
spec 21949 1 2150
refl 208
law 21969
mp 21967 21968 21970
intro 21971
intro 21972
intro 21973
gen 21974
mp 21954 21966 21975
mp 214 21946 21976
intro 21977
mp 201 21797 2150
spec 125 1 2150
spec 124 5 21980
subst 1205 5 1 2150 3133
mp 755 21981 21982
mp 219 21979 21983
mp 11934 11935 21984
intro 21985
intro 21986
gen 21987
gen 21988
mp 205 21978 21989
intro 21990
nz 1
law 21992
= 21763 2248
+ 1 6
= 21995 11080
= 6 0
imp 21996 21997
+ 1 183
= 21999 13
= 183 5
imp 22000 22001
all 22002
spec 46 208 2150
spec 22003 0 22004
spec 21998 5 22005
= 21778 1
= 1 2250
refl 2248
law 22009
subst 22008 2248 5 2254 22010
subst 19387 5 2248 22011 2150
+ 17 2238
= 22013 1
+ 17 246
= 22015 19396
spec 17251 51 17252
spec 22016 1 22017
subst 22014 11105 19384 19394 22018
= 21778 25
subst 22020 208 246 12046 21783
subst 22007 18396 19384 22019 22021
subst 22007 19384 7 19406 22022
subst 22007 7 2248 22012 22023
mp 21994 22006 22024
mp 21765 21993 22025
mp 89 2150 22026
intro 22027
gen 22028
mp 194 2150 22029
intro 22030
dne 22031
intro 22032
gen 22033
mp 197 21991 22034
intro 22035
spec 8126 1 2150
+ 313 5
= 22038 208
= 1 150
refl 25
law 22041
subst 22040 25 5 2150 22042
subst 1205 5 25 22043 3133
= 22038 1
+ 51 42
s 25
s 150
= 1 22048
= 22048 1
+ 42 51
+ 9265 51
= 22052 1
+ 1 4367
spec 18397 17 18399
+ 1 2245
+ 5 4399
= 22057 8
refl 22056
law 22059
subst 22058 2245 4367 4398 22060
+ 9265 1
= 22062 17249
spec 22 17 16973
spec 22063 51 22064
subst 22053 22056 22054 22061 22065
subst 22053 22054 22046 22055 22066
s 42
= 1 22052
+ 42 0
s 22070
+ 9265 0
s 22072
= 22073 208
add0 42
law 22075
refl 22071
law 22077
subst 22074 22070 42 22076 22078
addS 42 0
law 22080
subst 22053 22071 22068 22079 22081
refl 22051
law 22083
subst 22069 22051 22068 22082 22084
= 22048 208
refl 22047
law 22087
subst 22086 25 42 9300 22088
subst 22050 22068 22051 22085 22089
subst 22050 22051 22046 22067 22090
subst 22049 22047 22046 22091 22088
+ 4369 5
= 22093 1
+ 51 150
= 22095 246
refl 19396
law 22097
subst 22096 25 42 9300 22098
= 21846 4426
spec 11107 17 11108
spec 22100 1 22101
subst 22094 19396 22046 22099 22102
= 22038 13
refl 184
law 22105
subst 22104 183 4367 4413 22106
subst 22045 19395 22046 22103 22107
subst 22045 22046 22047 22092 22108
subst 22039 25 5 22044 22109
mp 185 22037 22110
intro 22111
mp 8128 2150 22112
intro 22113
gen 22114
mp 122 2150 22115
intro 22116
dne 22117
intro 22118
gen 22119
gen 22120
mp 191 22036 22121
intro 22122
spec 145 1 2150
+ 128 5
= 22125 18
= 4448 128
= 4447 127
imp 22127 22128
= 14559 8
= 14558 5
imp 22130 22131
all 22132
spec 40 128 2150
spec 22133 17 22134
spec 22129 5 22135
+ 4447 17
= 22137 1
+ 1 9265
+ 148 5
= 1 22140
= 22140 1
+ 4362 5
= 22143 1
+ 5 4395
spec 32 127 17267
+ 17 4447
= 22147 25
refl 17249
law 22149
subst 22148 128 4395 21662 22150
+ 4362 1
+ 17 143
= 22152 22153
spec 16931 127 16932
spec 22154 1 22155
subst 22144 17249 22145 22151 22156
subst 22144 22145 22139 22146 22157
= 22140 13
refl 174
law 22160
subst 22159 150 9265 9583 22161
subst 22142 22062 22139 22158 22162
subst 22141 174 22139 22163 22161
+ 4395 5
+ 21585 17
= 22166 1
+ 1 150
+ 5 148
= 22169 8
refl 22168
law 22171
subst 22170 150 9265 9583 22172
+ 21585 1
= 22174 4429
spec 22 127 16973
spec 22175 5 22176
subst 22167 22168 22139 22173 22177
= 22137 42
refl 22125
law 22180
subst 22179 128 4395 21662 22181
subst 22138 22165 22139 22178 22182
subst 22138 22139 174 22164 22183
subst 22138 174 18 2150 22184
mp 22126 22136 22185
mp 129 22124 22186
intro 22187
mp 147 2150 22188
intro 22189
gen 22190
mp 177 2150 22191
intro 22192
dne 22193
intro 22194
gen 22195
gen 22196
gen 22197
mp 182 22123 22198
intro 22199
= 12250 161
imp 22201 89
all 22202
imp 22203 89
= 12262 1993
imp 22205 89
all 22206
imp 22207 89
+ 1900 1484
+ 1993 22209
= 22210 161
spec 22206 22209 2150
+ 1714 64
+ 4214 22213
= 22214 1322
= 1 16820
refl 505
law 22217
subst 22216 505 142 2150 22218
subst 4778 142 505 22219 8247
* 16820 5
+ 1714 22221
+ 4214 22222
* 16820 1
= 22223 22224
= 1 4447
refl 128
law 22227
subst 22226 128 17 2150 22228
subst 1364 17 128 22229 6026
= 22223 1
+ 1900 899
+ 2455 22232
+ 64 22233
* 505 128
* 16820 4447
= 1 22236
= 22236 1
+ 5 394
* 22239 4395
+ 17 542
* 22241 21585
= 22242 1
+ 64 1900
+ 2455 899
+ 22244 22245
+ 6459 1714
+ 963 5766
+ 22247 22248
= 22249 1
+ 1900 22245
+ 64 22251
+ 1714 22248
+ 6459 22253
= 22254 17640
+ 1714 16901
+ 963 12167
= 22256 22257
spec 19801 2455 19802
spec 22258 899 22259
refl 22252
law 22261
subst 22255 22251 22233 22260 22262
+ 22247 1
= 22264 21684
spec 17749 1900 17750
spec 22265 22245 22266
subst 22250 22252 22234 22263 22267
* 5 4395
* 394 4395
+ 22269 22270
* 17 21585
* 542 21585
+ 22272 22273
= 22274 1
+ 22244 22270
+ 22247 22273
= 22277 22264
= 22273 1
+ 1451 1993
+ 2323 4214
= 22281 1
+ 2455 1993
+ 963 4214
= 22284 16901
spec 17476 127 17477
refl 22283
law 22287
subst 22285 1993 899 22286 22288
+ 1 4214
= 22281 22290
refl 22280
law 22292
subst 22291 1451 2455 17478 22293
subst 22282 22283 22245 22289 22294
* 542 8
+ 2323 6246
= 22296 22297
spec 10044 1 10045
spec 22298 127 22299
subst 22279 22280 22245 22295 22300
refl 22276
law 22302
subst 22278 22270 22245 22301 22303
+ 1 22273
= 22274 22305
= 22272 1
+ 59 1900
+ 69 1714
= 22309 12168
refl 22308
law 22311
subst 22310 59 64 6384 22312
spec 17038 1 17039
spec 72 127 22314
subst 22307 22308 22244 22313 22315
refl 22271
law 22317
subst 22306 22269 22244 22316 22318
subst 22275 22276 22246 22304 22319
* 22241 1
+ 70 6246
= 22321 22322
* 150 1
+ 268 59
= 22324 22325
all 22326
spec 80 5 2150
spec 22327 394 22328
spec 22323 4395 22329
subst 22243 22271 22246 22320 22330
subst 22243 22246 22234 22268 22331
* 22239 128
* 22241 4447
= 22334 22321
refl 22333
law 22336
subst 22335 128 4395 21662 22337
* 1 4447
= 22236 22339
spec 9367 5 9368
refl 22235
law 22342
subst 22340 505 22239 22341 22343
subst 22238 22333 22240 22338 22344
subst 22238 22240 22234 22332 22345
subst 22237 22235 22234 22346 22343
+ 2455 1900
+ 64 22348
+ 899 22349
+ 963 1714
+ 6459 22351
+ 5766 22352
= 22353 1
+ 899 22348
+ 64 22355
+ 5766 22351
+ 6459 22357
= 22358 17640
= 22357 1
+ 899 1900
+ 2455 22361
+ 5766 1714
+ 963 22363
= 22364 16901
+ 5766 1
+ 1 5766
= 22366 22367
spec 15 899 2150
spec 22368 1900 22369
refl 22362
law 22371
subst 22365 22361 22232 22370 22372
+ 5766 16901
+ 963 22366
= 22374 22375
+ 6742 8
+ 6742 1
+ 5 22378
= 22377 22379
all 22380
spec 34 899 2150
spec 22381 2455 22382
spec 22376 1900 22383
subst 22360 22362 22233 22373 22384
refl 22356
law 22386
subst 22359 22355 22233 22385 22387
+ 5766 17640
+ 6459 22366
= 22389 22390
spec 22381 64 22382
spec 22391 22348 22392
subst 22354 22356 22234 22388 22393
* 505 1
+ 1900 22395
+ 899 22396
+ 5766 22222
= 22398 22366
= 22222 1
+ 64 2455
+ 1900 22401
+ 6459 963
+ 1714 22403
= 22404 1
+ 1900 2455
+ 64 22406
+ 1714 963
+ 6459 22408
= 22409 17640
spec 12169 2455 12170
refl 22407
law 22412
subst 22410 22406 22348 22411 22413
spec 21685 2455 21686
subst 22405 22407 22349 22414 22415
= 22222 12167
= 22221 1
* 22239 1
* 22241 5
= 22420 1
+ 59 1451
+ 69 2323
= 22423 1
+ 64 1451
+ 6459 2323
= 22426 17640
refl 22425
law 22428
subst 22427 1451 2455 17478 22429
= 22423 10013
refl 22422
law 22432
subst 22431 59 64 6384 22433
subst 22424 22425 22401 22430 22434
spec 22323 1 22329
subst 22421 22422 22401 22435 22436
= 22221 64
refl 22395
law 22439
subst 22438 505 22239 22341 22440
subst 22418 22419 22401 22437 22441
refl 22396
law 22443
subst 22417 22395 22401 22442 22444
subst 22400 22402 22349 22416 22445
refl 22397
law 22447
subst 22399 22396 22349 22446 22448
+ 1 22222
= 22223 22450
+ 1993 22396
refl 22452
law 22453
subst 22451 1993 899 22286 22454
subst 22231 22397 22350 22449 22455
subst 22231 22350 22234 22394 22456
subst 22231 22234 22235 22347 22457
subst 22225 128 17 22230 22458
subst 22215 505 142 22220 22459
mp 22211 22212 22460
intro 22461
mp 22208 2150 22462
intro 22463
gen 22464
mp 131 2150 22465
intro 22466
dne 22467
mp 22204 2150 22468
intro 22469
gen 22470
mp 146 2150 22471
intro 22472
dne 22473
intro 22474
intro 22475
gen 22476
gen 22477
gen 22478
gen 22479
mp 173 22200 22480
intro 22481
+ 4359 1
= 22483 148
imp 22484 89
all 22485
imp 22486 89
+ 1996 1
= 22488 4359
imp 22489 89
all 22490
imp 22491 89
+ 4359 8
= 22493 148
spec 22490 8 2150
+ 1996 18
= 22496 4395
+ 16820 1
= 22496 22498
= 22496 1
+ 5 4420
+ 1 22501
+ 505 128
+ 16820 4447
= 1 22504
= 22504 1
+ 22239 4395
+ 22241 21585
= 22508 1
+ 1 4420
+ 5 22510
spec 32 4420 17267
+ 394 4395
+ 5 22513
+ 542 21585
+ 17 22515
= 22516 25
= 22515 1
+ 1 4359
+ 5 1996
= 22520 8
spec 9367 127 9368
refl 22519
law 22523
subst 22521 4359 4420 22522 22524
+ 549 8
+ 5 2947
= 22526 22527
all 22528
spec 34 394 2150
spec 22529 1 22530
spec 4387 127 22531
subst 22518 22519 22510 22525 22532
refl 22514
law 22534
subst 22517 22513 22510 22533 22535
+ 22241 1
+ 17 2904
= 22537 22538
spec 16931 394 16932
spec 22539 4395 22540
subst 22509 22514 22511 22536 22541
subst 22509 22511 22502 22512 22542
+ 22239 128
+ 22241 4447
= 22545 22537
refl 22544
law 22547
subst 22546 128 4395 21662 22548
+ 1 4447
= 22504 22550
refl 22503
law 22552
subst 22551 505 22239 22341 22553
subst 22506 22544 22507 22549 22554
subst 22506 22507 22502 22543 22555
subst 22505 22503 22502 22556 22553
+ 4420 13
+ 142 542
+ 22559 9702
= 22560 1
+ 1 22239
+ 127 22562
+ 5 22241
+ 142 22564
= 22565 1
+ 127 22239
+ 1 22567
+ 142 22241
+ 5 22569
= 22570 8
+ 142 25
= 22572 22153
spec 17407 5 17408
spec 22573 394 22574
refl 22568
law 22576
subst 22571 22567 22501 22575 22577
spec 4430 22239 17415
subst 22566 22568 22502 22578 22579
+ 394 13
+ 127 22581
+ 542 9702
+ 142 22583
= 22584 143
= 22583 1
+ 1 505
+ 5 16820
= 22588 8
refl 22587
law 22590
subst 22589 505 22239 22341 22591
spec 4387 5 22531
subst 22586 22587 22562 22592 22593
refl 22582
law 22595
subst 22585 22581 22562 22594 22596
+ 22559 1
+ 142 2904
= 22598 22599
= 9770 17404
all 22601
spec 23 127 2150
spec 22602 394 22603
spec 22600 13 22604
subst 22561 22582 22563 22597 22605
subst 22561 22563 22502 22580 22606
+ 4420 8
+ 22559 18
= 22609 22598
refl 22608
law 22611
subst 22610 8 13 9724 22612
+ 1 18
= 22496 22614
refl 22493
law 22616
subst 22615 4359 4420 22522 22617
subst 22500 22608 22558 22613 22618
subst 22500 22558 22502 22607 22619
subst 22500 22502 22503 22557 22620
subst 22499 128 17 22230 22621
subst 22497 505 142 22220 22622
mp 22494 22495 22623
intro 22624
mp 22492 2150 22625
intro 22626
gen 22627
mp 131 2150 22628
intro 22629
dne 22630
mp 22487 2150 22631
intro 22632
gen 22633
mp 146 2150 22634
intro 22635
dne 22636
intro 22637
intro 22638
gen 22639
gen 22640
gen 22641
gen 22642
mp 160 22482 22643
intro 22644
= 4428 17
spec 3390 8 2150
+ 394 18
= 22648 1
= 22648 13
= 1 14558
subst 22651 4447 127 2150 14684
subst 3259 127 4447 22652 3295
+ 1 21585
+ 14558 5
= 1 22655
= 22655 1
+ 14859 5
= 22658 1
+ 5 8235
spec 32 142 17267
+ 17 505
= 22662 25
spec 4376 1 4377
refl 4429
law 22665
subst 22663 143 8235 22664 22666
+ 14859 1
+ 17 2872
= 22668 22669
spec 16931 142 16932
spec 22670 1 22671
subst 22659 4429 22660 22667 22672
subst 22659 22660 22654 22661 22673
= 22655 13
spec 4376 5 4377
refl 4448
law 22677
subst 22675 4447 21585 22676 22678
subst 22657 22174 22654 22674 22679
subst 22656 4448 22654 22680 22678
+ 142 13
+ 394 9702
= 22683 1
+ 5 14558
= 22685 8
refl 22550
law 22687
subst 22686 4447 21585 22676 22688
spec 4388 1 4389
spec 17406 5 22690
subst 22684 22550 22654 22689 22691
= 22648 2872
refl 4428
law 22694
subst 22693 8 13 9724 22695
subst 22649 22682 22654 22692 22696
subst 22649 22654 4448 22681 22697
subst 22650 4447 127 22653 22698
subst 22649 128 17 22230 22699
mp 22646 22647 22700
intro 22701
mp 3392 2150 22702
intro 22703
gen 22704
mp 131 2150 22705
intro 22706
dne 22707
mp 16505 2150 22708
intro 22709
gen 22710
mp 131 2150 22711
intro 22712
dne 22713
intro 22714
intro 22715
gen 22716
gen 22717
gen 22718
mp 141 22645 22719
intro 22720
= 2248 1
spec 121 0 2150
= 2250 1
subst 22724 5 1 2150 2254
mp 22722 22723 22725
intro 22726
intro 22727
gen 22728
gen 22729
mp 126 22721 22730
intro 22731
= 11191 208
spec 115 51 2150
= 1 6
subst 22735 208 246 12046 21970
subst 12024 246 208 22736 12022
mp 22733 22734 22737
intro 22738
gen 22739
mp 118 22732 22740
intro 22741
spec 110 1 2150
mp 3 22743 7811
intro 22744
gen 22745
mp 113 22742 22746
intro 22747
= 11080 1
spec 105 0 2150
mp 22749 22750 12028
intro 22751
gen 22752
mp 108 22748 22753
intro 22754
* 1 0
= 22756 0
spec 100 0 2150
mul0 1
law 22759
mp 22757 22758 22760
intro 22761
gen 22762
mp 103 22755 22763
intro 22764
spec 95 1 2150
mp 56 22766 12039
intro 22767
gen 22768
mp 98 22765 22769
intro 22770
spec 90 51 2150
mp 53 22772 12639
intro 22773
gen 22774
mp 93 22771 22775
intro 22776
* 69 208
* 17 236
= 22778 22779
imp 84 22780
all 22781
* 59 0
* 5 22756
= 22783 22784
ind 84
* 69 0
= 22787 1
= 7600 70
= 1 8390
refl 22756
law 22791
subst 22790 22756 0 22760 22792
refl 8390
law 22794
subst 22789 0 22756 22793 22795
= 1 7600
mul0 5
law 22798
subst 22797 8390 0 22799 22795
subst 3006 8390 22784 22796 22800
mul0 59
law 22802
subst 22788 0 22784 22801 22803
mp 22785 22786 22804
* 378 6
= 22806 1
+ 82 69
* 378 5
+ 22809 378
= 22810 1
+ 83 69
+ 20016 378
= 22813 1
+ 59 5
* 17 22815
+ 69 17
* 127 22817
= 22818 268
= 1 21559
mulS 5 1
law 22821
refl 236
law 22823
subst 22820 236 22815 22822 22824
refl 22816
law 22826
subst 22819 22815 236 22825 22827
= 1 22818
* 127 1349
+ 20016 268
= 22830 22831
spec 17814 59 17815
spec 22832 5 22833
subst 22829 22816 22812 22834 22827
subst 22814 22816 22779 22828 22835
= 22810 19200
refl 22808
law 22838
subst 22837 82 83 2150 22839
subst 22811 22812 22779 22836 22840
mulS 69 1
law 22842
subst 22807 22808 22779 22841 22843
intro 22844
gen 22845
mp 22782 22805 22846
gen 22847
gen 22848
mp 87 22777 22849
intro 22850
* 9734 5
= 22852 1
* 1 18
* 5 9734
= 22855 1
+ 5313 64
+ 1900 6459
= 22858 1
+ 70 64
+ 163 6459
= 22861 7560
spec 66 1 2150
spec 65 5 22863
refl 22860
law 22865
subst 22862 64 59 22864 22866
= 22858 21638
spec 65 17 22863
refl 22857
law 22870
subst 22868 5313 70 22869 22871
subst 22859 22860 77 22867 22872
* 5 128
+ 1900 59
= 22874 22875
spec 73 17 12646
spec 22876 5 22877
subst 22856 22857 77 22873 22878
* 9734 1
* 1 9734
= 22880 22881
spec 66 18 2150
spec 22882 1 22883
subst 22853 22854 77 22879 22884
gen 22885
gen 22886
gen 22887
mp 81 22851 22888
intro 22889
* 17 21763
+ 69 235
= 22891 22892
imp 72 22893
all 22894
* 5 11080
+ 59 8390
= 22896 22897
ind 72
* 17 2248
= 22900 1
= 69 1
+ 59 0
+ 69 0
= 22904 1349
refl 22903
law 22906
subst 22905 0 8390 22800 22907
= 1 22904
add0 59
law 22910
subst 22909 22903 59 22911 22907
subst 22902 22903 22897 22908 22912
= 22900 70
refl 22896
law 22915
subst 22914 11080 1 12028 22916
subst 22901 59 22897 22913 22917
mp 22898 22899 22918
* 127 21778
= 22920 1
* 17 9
* 127 21776
= 22923 1
+ 68 17
* 127 18
+ 22926 127
= 22927 1
+ 71 17
+ 378 163
+ 22930 127
= 22931 1
+ 70 17
+ 69 22933
+ 163 127
+ 378 22935
= 22936 1547
mulS 17 1
law 22938
subst 21480 235 22933 22939 21482
refl 22934
law 22941
subst 22937 22933 235 22940 22942
+ 22930 1
+ 378 7560
= 22944 22945
+ 7864 1
+ 1578 8
= 22947 22948
all 22949
spec 23 69 2150
spec 22950 70 22951
spec 22946 17 22952
subst 22932 22934 22892 22943 22953
= 22927 4395
refl 22925
law 22956
subst 22955 68 71 2150 22957
subst 22928 22929 22892 22954 22958
mulS 17 8
law 22960
subst 22924 22925 22892 22959 22961
= 22920 268
refl 22891
law 22964
subst 22963 21763 9 21781 22965
subst 22921 22922 22892 22962 22966
intro 22967
gen 22968
mp 22895 22919 22969
gen 22970
gen 22971
mp 75 22890 22972
intro 22973
= 236 20776
imp 65 22975
all 22976
= 22756 48
ind 65
= 8390 1
subst 13168 48 0 13167 13170
subst 22980 0 48 22981 22760
mp 22978 22979 22982
= 21559 1
= 22817 1
+ 64 5
* 6 17
= 1 22987
spec 62 1 2150
spec 61 5 22989
refl 20776
law 22991
subst 22988 20776 22986 22990 22992
= 22817 42
refl 22815
law 22995
subst 22994 59 64 2150 22996
subst 22985 22986 20776 22993 22997
subst 22984 22815 20776 22998 22822
intro 22999
gen 23000
mp 22977 22983 23001
gen 23002
mp 67 22974 23003
intro 23004
* 6 208
+ 236 208
= 23006 23007
imp 61 23008
all 23009
+ 22756 0
= 20894 23011
ind 61
= 20898 1
+ 8390 0
= 1 23015
add0 22756
law 23017
refl 23011
law 23019
subst 23016 23011 22756 23018 23020
subst 3006 22756 23011 23021 22793
subst 23014 0 23011 23022 20902
mp 23012 23013 23023
* 183 6
= 23025 1
+ 8141 183
= 23027 1
+ 60 6
+ 69 5
+ 23030 183
= 23031 1
+ 60 5
s 23033
+ 23030 17
s 23035
= 23036 1
+ 22815 1
s 23038
+ 22817 5
s 23040
= 23041 1
+ 22815 208
+ 22817 6
= 23044 21995
refl 23043
law 23046
subst 23045 22815 236 22825 23047
= 1 23044
addS 22815 1
law 23050
subst 23049 23043 23039 23051 23047
subst 23042 23043 23007 23048 23052
= 23036 208
+ 23030 1
+ 1349 5
= 23055 23056
+ 475 1
+ 1547 5
= 23058 23059
all 23060
spec 29 59 2150
spec 23061 1 23062
spec 23057 5 23063
refl 23034
law 23065
subst 23054 23033 23038 23064 23066
subst 23037 23039 23007 23053 23067
addS 60 5
law 23069
subst 23032 23034 23007 23068 23070
= 23027 21999
subst 23072 58 60 2150 21018
subst 23028 23029 23007 23071 23073
mulS 6 1
law 23075
subst 23026 21016 23007 23074 23076
intro 23077
gen 23078
mp 23010 23024 23079
gen 23080
mp 63 23005 23081
intro 23082
* 51 208
= 23084 208
imp 56 23085
all 23086
* 51 0
= 23088 0
ind 56
mul0 51
law 23091
mp 23089 23090 23092
* 51 6
= 23094 1
+ 55 51
+ 764 51
= 23097 1
+ 55 0
s 23099
+ 764 0
s 23101
= 23102 1
subst 12038 55 1 2150 12041
= 23102 208
add0 55
law 23106
refl 23100
law 23108
subst 23105 23099 55 23107 23109
subst 23103 12011 208 23104 23110
addS 55 0
law 23112
subst 23098 23100 208 23111 23113
mulS 51 1
law 23115
subst 23095 23096 208 23114 23116
intro 23117
gen 23118
mp 23087 23093 23119
mp 57 23083 23120
intro 23121
= 12635 1
+ 22756 1
+ 8390 5
= 23125 1
= 23125 13
refl 23124
law 23128
subst 23127 22756 0 22760 23129
subst 23126 2 1 7811 23130
mulS 1 0
law 23132
subst 23123 23124 1 23131 23133
gen 23134
mp 54 23122 23135
intro 23136
* 0 208
= 23138 0
imp 49 23139
all 23140
= 1050 0
ind 49
mp 23142 23143 12792
* 0 6
= 23145 1
+ 48 0
+ 7814 0
= 23148 1
add0 48
law 23150
subst 23149 48 0 2150 23151
mulS 0 1
law 23153
subst 23146 23147 0 23152 23154
intro 23155
gen 23156
mp 23141 23144 23157
mp 50 23137 23158
intro 23159
= 128 25
imp 23161 6016
= 143 8
imp 23163 7883
all 23164
spec 40 17 2150
spec 23165 5 23166
spec 23162 1 23167
= 150 1
= 9265 1
spec 14 5 12021
subst 23170 13 8 23171 2150
subst 23169 42 8 23172 9300
mp 36 23168 23173
intro 23174
gen 23175
gen 23176
gen 23177
mp 47 23160 23178
intro 23179
+ 17 208
= 23181 21763
imp 23182 37
imp 38 23183
all 23184
= 2248 11080
imp 23186 119
ind 38
subst 22724 11080 1 12028 2150
subst 1594 2248 1 23189 22011
intro 23190
mp 23187 23188 23191
= 22047 9
inj 25 8
law 23194
+ 127 6
= 23196 1
subst 23197 21763 9 21781 2150
= 1 23196
addS 17 1
law 23200
refl 23181
law 23202
subst 23199 23181 22047 23201 23203
subst 22050 23181 9 23198 23204
mp 23193 23195 23205
mp 36 2150 23206
intro 23207
intro 23208
gen 23209
mp 23185 23192 23210
gen 23211
gen 23212
mp 41 23180 23213
intro 23214
+ 127 18
= 23216 1
+ 9734 5
= 23218 1
+ 9702 1
+ 9824 1
= 23221 17667
spec 16931 17 16932
spec 23222 1 23223
= 23218 13
spec 4396 5 4397
refl 19
law 23227
subst 23225 18 9702 23226 23228
subst 23219 23220 31 23224 23229
= 1 23218
+ 9734 1
= 23232 17666
spec 4450 5 4451
spec 23233 1 23234
subst 23231 19 20 23235 23228
subst 23217 19 31 23230 23236
gen 23237
gen 23238
gen 23239
mp 35 23215 23240
intro 23241
+ 17 13
+ 150 17
= 1 23244
spec 4450 1 4451
spec 16930 5 23246
refl 26
law 23248
subst 23245 26 23243 23247 23249
= 23216 128
refl 20
law 23252
subst 23251 8 13 9724 23253
subst 23217 23243 26 23250 23254
subst 23219 20 26 23255 23235
gen 23256
gen 23257
gen 23258
mp 30 23242 23259
intro 23260
+ 18 208
+ 17 21763
= 23262 23263
imp 21 23264
all 23265
+ 8 0
+ 5 11080
= 23267 23268
ind 21
+ 18 0
= 23271 1
= 18 25
= 1 2248
refl 11080
law 23275
subst 23274 11080 1 12028 23276
refl 8
law 23278
subst 23273 1 11080 23277 23279
add0 8
law 23281
subst 23272 8 23268 23280 23282
mp 23269 23270 23283
+ 9734 6
= 23285 1
s 19
s 23218
= 23288 1
s 20
s 23216
= 23291 1
+ 17 9
+ 127 21776
= 23294 128
refl 23293
law 23296
subst 23295 9 21763 21784 23297
= 1 23294
addS 17 8
law 23300
subst 23299 23293 23290 23301 23297
subst 23292 23293 23263 23298 23302
= 23288 208
refl 23287
law 23305
subst 23304 19 20 2150 23306
subst 23289 23290 23263 23303 23307
addS 18 1
law 23309
subst 23286 23287 23263 23308 23310
intro 23311
gen 23312
mp 23266 23284 23313
gen 23314
gen 23315
mp 24 23261 23316
intro 23317
= 21763 19379
imp 14 23319
all 23320
= 11080 2
ind 14
= 1 9760
refl 2
law 23325
subst 23324 2 1 7811 23326
subst 22722 1 2 23327 12028
mp 23322 23323 23328
s 13
= 1 19382
spec 11 1 2150
spec 10 5 23332
subst 23331 19379 23330 23333 19411
= 21776 208
refl 9
law 23336
subst 23335 8 13 2150 23337
subst 21777 23330 19379 23334 23338
subst 22007 9 19379 23339 21781
intro 23340
gen 23341
mp 23321 23329 23342
gen 23343
mp 16 23318 23344
intro 23345
+ 6 208
s 21763
= 23347 23348
imp 10 23349
all 23350
+ 208 0
= 23352 12025
ind 10
+ 6 0
= 23355 1
subst 21948 1 11080 23277 21970
add0 208
law 23358
subst 23356 208 12025 23357 23359
mp 23353 23354 23360
+ 183 6
= 23362 1
s 7
s 19385
= 23365 1
s 9
s 21776
= 23368 208
refl 23367
law 23370
subst 23369 9 21763 21784 23371
= 23365 208
refl 23364
law 23374
subst 23373 7 9 2150 23375
subst 23366 23367 23348 23372 23376
addS 6 1
law 23378
subst 23363 23364 23348 23377 23379
intro 23380
gen 23381
mp 23351 23361 23382
gen 23383
mp 12 23346 23384
intro 23385
+ 0 208
= 23387 208
imp 3 23388
all 23389
= 12787 0
ind 3
mp 23391 23392 12789
+ 0 6
= 23394 1
s 2
s 9760
= 23397 208
refl 23396
law 23399
subst 23398 2 1 2150 23400
addS 0 1
law 23402
subst 23395 23396 208 23401 23403
intro 23404
gen 23405
mp 23390 23393 23406
mp 4 23386 23407"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False))) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 * n4) = n3)))) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4)))))) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 * n4) = n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))))))) :=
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
