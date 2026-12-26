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
* 0 1
v n7
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n6
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n4
* 20 1
= 21 9
imp 22 5
all 23
imp 24 5
v n3
* 26 1
v n5
= 27 28
imp 29 5
all 30
imp 31 5
v n2
* 33 1
= 34 9
imp 35 5
all 36
imp 37 5
= 2 28
imp 39 5
all 40
imp 41 5
= 26 14
imp 43 5
* 26 33
= 45 2
= 26 0
= 33 1
imp 48 5
imp 47 49
imp 50 5
imp 46 51
imp 44 52
imp 42 53
imp 38 54
imp 32 55
imp 25 56
imp 19 57
all 58
all 59
all 60
all 61
all 62
all 63
= 2 14
imp 65 5
all 66
imp 67 5
= 2 33
imp 69 5
all 70
imp 71 5
imp 72 16
imp 68 73
all 74
imp 75 16
all 76
imp 68 16
imp 72 78
all 79
imp 80 16
all 81
= 2 15
= 0 15
imp 16 5
imp 84 85
imp 86 5
imp 83 87
all 88
all 89
imp 90 5
imp 82 91
imp 92 5
imp 93 5
imp 77 94
imp 95 5
imp 96 5
imp 64 97
imp 98 5"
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
= 25 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
= 70 5
imp 253 89
all 254
imp 255 89
imp 202 118
imp 256 257
all 258
all 259
= 48 5
imp 261 89
all 262
imp 263 89
imp 264 201
all 265
= 59 17
imp 267 89
all 268
imp 269 89
imp 270 114
imp 256 271
all 272
all 273
imp 226 89
all 275
imp 276 89
imp 277 201
all 278
imp 270 270
imp 102 280
all 281
imp 282 89
imp 92 283
imp 284 89
imp 285 89
imp 102 286
imp 287 89
all 288
imp 245 207
all 290
= 241 6
imp 292 89
all 293
imp 294 89
all 295
s 122
= 7 297
imp 298 89
all 299
imp 300 89
* 297 1
+ 302 5
= 303 17
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
all 311
imp 312 89
all 313
all 314
= 7 122
imp 316 89
all 317
imp 318 89
+ 69 1
= 320 122
imp 321 89
imp 319 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 245 330
all 331
all 332
= 17 0
= 1 122
imp 334 335
= 241 122
imp 337 89
all 338
imp 339 89
* 122 1
+ 341 5
= 342 137
imp 343 89
all 344
imp 345 89
imp 346 89
imp 319 347
imp 348 89
imp 340 349
imp 350 89
imp 336 351
imp 352 89
imp 324 353
all 354
all 355
all 356
all 357
= 5 0
= 1 17
imp 359 360
= 241 17
imp 362 89
all 363
imp 364 89
= 7 17
imp 366 89
all 367
imp 368 89
+ 70 5
= 370 122
imp 371 89
all 372
imp 373 89
imp 374 89
imp 369 375
imp 376 89
imp 365 377
imp 378 89
imp 361 379
imp 380 89
imp 381 89
all 382
imp 383 89
all 384
all 385
imp 183 118
all 387
all 388
= 59 122
imp 390 89
all 391
imp 392 89
= 59 137
imp 394 89
all 395
imp 396 89
imp 393 270
imp 397 398
all 399
imp 400 89
imp 270 401
imp 402 89
imp 403 89
imp 393 404
imp 405 89
imp 397 270
imp 393 407
all 408
imp 409 89
imp 393 410
imp 411 89
imp 412 89
imp 270 413
imp 414 89
imp 406 415
all 416
all 417
all 418
= 341 17
imp 420 89
all 421
imp 422 89
= 341 18
imp 424 89
all 425
imp 426 89
= 341 5
imp 428 89
all 429
imp 430 89
imp 427 431
imp 423 432
all 433
all 434
all 435
imp 427 423
imp 431 437
all 438
all 439
all 440
+ 17 158
+ 0 341
= 442 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 256
all 451
all 452
v n5
* 454 5
+ 137 455
* 454 1
+ 122 457
= 456 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
+ 122 455
+ 17 457
= 466 467
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
= 456 467
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 474 481
imp 465 482
all 483
all 484
all 485
all 486
* 137 5
+ 122 488
* 137 1
+ 17 490
= 489 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
+ 17 488
+ 122 490
= 499 500
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 498 507
all 508
all 509
all 510
= 490 122
imp 512 89
all 513
imp 514 89
imp 498 474
imp 515 516
all 517
all 518
all 519
all 520
imp 256 450
all 522
all 523
= 59 454
imp 525 89
all 526
imp 527 89
imp 528 270
imp 397 529
all 530
imp 531 89
imp 397 532
imp 533 89
imp 534 89
imp 393 535
imp 536 89
imp 393 529
all 538
imp 539 89
imp 397 540
imp 541 89
imp 542 89
imp 270 543
imp 544 89
imp 537 545
imp 465 546
all 547
all 548
all 549
all 550
imp 334 359
= 7 137
imp 553 89
all 554
imp 555 89
* 122 17
+ 557 1
= 558 137
imp 559 89
imp 556 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 340 565
imp 566 89
imp 552 567
imp 568 89
imp 324 569
all 570
all 571
all 572
all 573
imp 359 201
imp 365 327
imp 576 89
imp 575 577
imp 578 89
imp 579 89
all 580
imp 581 89
all 582
all 583
imp 210 369
all 585
all 586
s 137
+ 588 1
s 454
= 589 590
imp 591 89
all 592
imp 593 89
* 588 5
+ 595 122
= 596 454
* 588 1
+ 598 17
= 599 454
imp 600 214
imp 597 601
imp 594 602
all 603
all 604
all 605
all 606
all 607
all 608
+ 297 1
= 610 454
imp 611 89
all 612
imp 613 89
* 137 122
+ 615 17
= 616 454
imp 617 89
imp 614 618
imp 619 89
= 7 454
imp 621 89
all 622
imp 623 89
+ 488 1
= 625 454
imp 626 89
imp 624 627
imp 628 89
= 122 5
= 17 1
imp 631 89
imp 630 632
imp 633 89
imp 629 634
imp 620 635
all 636
all 637
all 638
all 639
all 640
all 641
imp 353 324
imp 569 643
imp 340 644
all 645
all 646
all 647
all 648
imp 353 321
imp 569 650
all 651
all 652
all 653
all 654
+ 137 341
= 442 656
imp 657 89
all 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 381 663
all 664
all 665
all 666
= 122 0
= 5 17
imp 668 669
= 241 137
imp 671 89
all 672
imp 673 89
= 179 137
imp 675 89
all 676
imp 677 89
+ 490 17
= 679 122
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 674 686
imp 687 89
imp 670 688
imp 689 89
imp 528 407
all 691
imp 692 89
imp 393 693
imp 694 89
imp 695 89
imp 397 696
imp 697 89
imp 545 698
imp 690 699
all 700
all 701
all 702
all 703
= 25 122
imp 705 89
all 706
imp 707 89
imp 406 89
all 709
imp 710 89
imp 708 711
all 712
all 713
all 714
all 711
all 716
imp 256 431
imp 423 718
all 719
all 720
all 721
* 557 1
= 723 158
imp 724 89
all 725
imp 726 89
imp 256 727
all 728
all 729
all 730
imp 334 89
imp 727 256
imp 732 733
all 734
all 735
all 736
= 341 454
imp 738 89
all 739
imp 740 89
= 341 137
imp 742 89
all 743
imp 744 89
v n6
= 59 746
imp 747 89
all 748
imp 749 89
imp 528 397
imp 750 751
all 752
imp 753 89
imp 745 754
imp 755 89
imp 756 89
imp 741 757
imp 758 89
* 17 454
= 59 760
imp 761 89
all 762
imp 763 89
* 17 137
= 59 765
imp 766 89
all 767
imp 768 89
* 17 122
= 59 770
imp 771 89
all 772
imp 773 89
imp 769 774
imp 764 775
imp 759 776
all 777
all 778
all 779
all 780
all 781
imp 114 256
all 783
all 784
= 1 51
imp 270 786
imp 393 787
all 788
= 55 17
imp 790 89
all 791
imp 792 89
= 59 51
imp 794 89
all 795
imp 796 89
imp 270 797
imp 393 798
all 799
imp 800 89
imp 97 801
imp 802 89
imp 803 89
imp 793 804
imp 805 89
imp 789 806
all 807
all 808
= 341 69
imp 810 89
all 811
imp 812 89
imp 423 813
all 814
all 815
all 816
imp 393 786
imp 270 818
all 819
= 59 557
imp 821 89
all 822
imp 823 89
imp 824 393
imp 393 824
imp 826 89
imp 825 827
imp 828 89
imp 820 829
all 830
all 831
all 832
imp 397 787
all 834
imp 397 818
all 836
imp 835 837
imp 256 838
all 839
all 840
all 841
imp 789 835
imp 423 843
all 844
all 845
all 846
v n7
= 59 848
imp 849 89
all 850
imp 851 89
imp 750 786
imp 852 853
all 854
= 490 746
imp 856 89
all 857
imp 858 89
= 70 746
imp 860 89
all 861
imp 862 89
imp 668 89
= 557 59
imp 865 634
imp 864 866
imp 528 867
imp 863 868
imp 741 869
imp 859 870
imp 855 871
all 872
all 873
all 874
all 875
all 876
all 877
imp 102 787
all 879
imp 880 786
all 881
imp 102 786
imp 270 883
all 884
imp 885 786
all 886
imp 797 786
all 888
= 5 51
imp 786 89
imp 890 891
imp 892 89
imp 794 893
all 894
all 895
imp 896 89
imp 887 897
imp 898 89
imp 899 89
imp 882 900
imp 901 89
hyp
mp 878 903 903
mp 882 903 903
mp 887 903 903
mp 896 906 903
intro 907
mp 899 905 908
intro 909
mp 902 904 910
intro 911
intro 912
= 70 51
imp 914 89
all 915
imp 916 89
spec 888 5 903
= 59 59
= 70 69
imp 920 89
spec 921 1 903
refl 59
law 923
mp 919 922 924
intro 925
subst 431 59 51 903 926
mp 917 918 927
mp 890 903 928
spec 888 1 903
= 64 59
= 59 69
imp 932 89
spec 933 5 903
= 1 69
* 1 17
= 70 936
spec 66 5 903
spec 937 1 938
subst 935 59 64 939 924
mp 931 934 940
intro 941
subst 256 59 51 903 942
mp 797 930 943
mp 786 929 944
intro 945
intro 946
gen 947
gen 948
mp 896 913 949
intro 950
spec 273 1 903
spec 272 51 952
mp 797 953 903
spec 97 1 903
mp 97 954 955
intro 956
gen 957
mp 889 951 958
intro 959
spec 884 1 903
spec 92 1 903
mp 92 961 962
spec 102 1 903
mp 102 963 964
intro 965
gen 966
mp 887 960 967
intro 968
spec 879 1 903
mp 102 970 964
mp 92 971 962
intro 972
gen 973
mp 882 969 974
intro 975
= 70 137
imp 977 89
all 978
imp 979 89
= 490 17
imp 981 89
all 982
imp 983 89
= 457 5
imp 985 89
all 986
imp 987 89
= 137 1
imp 528 989
imp 988 990
spec 273 122 903
spec 991 5 992
= 490 69
imp 994 89
all 995
imp 996 89
imp 997 984
imp 984 997
imp 999 89
imp 998 1000
imp 528 787
all 1002
= 59 156
imp 1004 89
all 1005
imp 1006 89
imp 1007 397
imp 397 1007
imp 1009 89
imp 1008 1010
imp 1011 89
imp 820 1012
all 1013
spec 832 5 903
spec 1014 1 1015
spec 830 122 1016
imp 528 853
all 1018
imp 750 787
all 1020
imp 750 818
all 1022
imp 1021 1023
imp 256 1024
imp 852 787
all 1026
imp 852 818
all 1028
imp 1027 1029
imp 256 1030
all 1031
spec 841 122 903
spec 1032 1 1033
spec 1025 137 1034
mp 528 1035 903
= 457 848
imp 1037 89
all 1038
imp 1039 89
v n8
= 59 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 787
all 1046
imp 1047 1021
imp 1040 1048
* 746 1
= 1050 17
imp 1051 89
all 1052
imp 1053 89
imp 789 1027
imp 1054 1055
all 1056
spec 846 122 903
spec 1057 454 1058
spec 1049 137 1059
mp 859 1060 903
mp 855 1061 903
mp 1019 1036 1062
mp 1003 1017 1063
mp 998 903 903
intro 1065
intro 1066
mp 1001 1064 1067
intro 1068
dne 1069
= 557 557
= 490 615
imp 1072 89
spec 1073 17 903
refl 557
law 1075
mp 1071 1074 1076
intro 1077
subst 988 557 59 903 1078
mp 997 1070 1079
mp 984 993 1080
= 70 615
imp 1082 89
all 1083
imp 1084 89
imp 1085 980
imp 980 1085
imp 1087 89
imp 1086 1088
imp 397 786
imp 393 1090
all 1091
imp 528 786
imp 270 1093
all 1094
* 454 137
= 59 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 528
imp 528 1100
imp 1102 89
imp 1101 1103
imp 1104 89
imp 1095 1105
* 746 17
= 59 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 750
imp 750 1111
imp 1113 89
imp 1112 1114
imp 1115 89
imp 820 1116
all 1117
spec 832 122 903
spec 1118 17 1119
spec 1106 5 1120
imp 393 853
all 1122
= 490 5
imp 1124 89
all 1125
imp 1126 89
imp 397 1093
all 1128
imp 835 1129
imp 1127 1130
imp 528 818
all 1132
imp 1003 1133
imp 256 1134
all 1135
spec 841 5 903
spec 1136 17 1137
spec 1131 137 1138
mp 741 1139 903
= 341 848
imp 1141 89
all 1142
imp 1143 89
imp 1047 835
imp 1144 1145
imp 789 1003
imp 984 1147
all 1148
spec 846 5 903
spec 1149 454 1150
spec 1146 137 1151
mp 863 1152 903
mp 855 1153 903
mp 1123 1140 1154
mp 1092 1121 1155
mp 1086 903 903
intro 1157
intro 1158
mp 1089 1156 1159
intro 1160
dne 1161
= 1 615
subst 1163 557 59 903 1076
subst 431 59 557 1164 926
mp 1085 1162 1165
mp 980 1081 1166
mp 630 903 1167
= 137 203
imp 1169 89
all 1170
spec 208 122 903
mp 864 1172 903
* 122 203
= 1174 231
* 137 203
= 1176 230
= 137 17
imp 1177 1178
* 454 203
= 1180 231
= 454 5
imp 1181 1182
all 1183
spec 239 122 903
spec 1184 5 1185
spec 1179 1 1186
= 490 70
* 137 454
= 1189 1
* 5 137
= 1096 1
= 557 1
* 1 454
= 457 1194
spec 66 137 903
spec 1195 5 1196
= 557 936
= 1 454
= 457 122
imp 1200 89
all 1201
imp 1202 89
= 1050 5
imp 1204 89
all 1205
imp 1206 89
= 454 1
imp 750 1208
imp 1207 1209
spec 273 137 903
spec 1210 17 1211
= 457 557
imp 1213 89
all 1214
imp 1215 89
imp 1216 1203
imp 1203 1216
imp 1218 89
imp 1217 1219
imp 270 1090
all 1221
= 59 615
imp 1223 89
all 1224
imp 1225 89
imp 1226 397
imp 397 1226
imp 1228 89
imp 1227 1229
imp 1230 89
imp 1222 1231
* 454 17
= 59 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 528
imp 528 1237
imp 1239 89
imp 1238 1240
imp 1241 89
imp 820 1242
all 1243
spec 832 17 903
spec 1244 5 1245
spec 1232 137 1246
imp 852 786
imp 750 1248
all 1249
imp 852 1090
all 1251
imp 1027 1252
imp 431 1253
imp 1045 818
all 1255
imp 1047 1256
imp 256 1257
all 1258
spec 841 137 903
spec 1259 5 1260
spec 1254 454 1261
mp 863 1262 903
imp 1045 1248
all 1264
= 1050 1041
imp 1266 89
all 1267
imp 1268 89
v n9
= 59 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 787
all 1275
imp 1276 1027
imp 1269 1277
* 848 1
= 1279 17
imp 1280 89
all 1281
imp 1282 89
imp 789 1047
imp 1283 1284
all 1285
spec 846 137 903
spec 1286 746 1287
spec 1278 454 1288
mp 1040 1289 903
mp 1265 1290 903
mp 1250 1263 1291
mp 1023 1247 1292
mp 1217 903 903
intro 1294
intro 1295
mp 1220 1293 1296
intro 1297
dne 1298
= 615 615
= 457 1096
imp 1301 89
spec 1302 122 903
refl 615
law 1304
mp 1300 1303 1305
intro 1306
subst 1207 615 69 903 1307
mp 1216 1299 1308
mp 1203 1212 1309
= 341 1096
imp 1311 89
all 1312
imp 1313 89
imp 1314 741
imp 741 1314
imp 1316 89
imp 1315 1317
imp 270 853
all 1319
* 746 454
= 59 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 750
imp 750 1325
imp 1327 89
imp 1326 1328
imp 1329 89
imp 1320 1330
* 848 17
= 59 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 852
imp 852 1336
imp 1338 89
imp 1337 1339
imp 1340 89
imp 820 1341
all 1342
spec 832 137 903
spec 1343 122 1344
spec 1331 17 1345
imp 397 1248
all 1347
imp 1003 1019
imp 988 1349
all 1025
spec 841 17 903
spec 1351 122 1352
spec 1350 454 1353
mp 859 1354 903
= 490 1041
imp 1356 89
all 1357
imp 1358 89
imp 1276 1003
imp 1359 1360
= 457 17
imp 1362 89
all 1363
imp 1364 89
imp 789 1021
imp 1365 1366
all 1367
spec 846 17 903
spec 1368 746 1369
spec 1361 454 1370
mp 1144 1371 903
mp 1265 1372 903
mp 1348 1355 1373
mp 1129 1346 1374
mp 1315 903 903
intro 1376
intro 1377
mp 1318 1375 1378
intro 1379
dne 1380
= 1 1096
subst 1382 615 69 903 1305
= 69 69
= 341 557
imp 1385 89
spec 1386 5 903
refl 69
law 1388
mp 1384 1387 1389
intro 1390
subst 1127 69 615 1383 1391
mp 1314 1381 1392
mp 741 1310 1393
refl 137
law 1395
subst 1199 137 17 1394 1396
subst 1198 17 137 1397 1389
subst 1193 488 1191 1197 1398
subst 1192 69 1191 1399 903
* 122 137
spec 1195 122 1196
subst 1382 615 1401 1402 1305
subst 1190 615 1191 1400 1403
subst 1188 137 203 903 1404
mp 1175 1187 1405
mp 630 903 1406
intro 1407
gen 1408
mp 1171 1173 1409
intro 1410
dne 1411
mp 631 1168 1412
intro 1413
intro 1414
intro 1415
intro 1416
intro 1417
intro 1418
intro 1419
intro 1420
gen 1421
gen 1422
gen 1423
gen 1424
gen 1425
gen 1426
mp 878 976 1427
intro 1428
spec 836 1 903
= 70 454
imp 1431 89
all 1432
imp 1433 89
imp 988 256
imp 1434 1435
spec 721 1 903
spec 720 122 1437
spec 1436 17 1438
mp 397 1439 903
mp 515 1440 903
mp 393 1430 1441
mp 270 1442 903
intro 1443
intro 1444
gen 1445
intro 1446
intro 1447
gen 1448
gen 1449
gen 1450
mp 847 1429 1451
intro 1452
spec 1132 1 903
mp 397 1454 903
imp 1127 256
imp 980 1456
spec 720 17 1437
spec 1457 5 1458
mp 393 1459 903
mp 423 1460 903
mp 270 1455 1461
intro 1462
intro 1463
gen 1464
intro 1465
intro 1466
gen 1467
gen 1468
gen 1469
mp 842 1453 1470
intro 1471
* 17 51
spec 53 17 903
= 59 158
imp 1475 89
all 1476
imp 1477 89
imp 393 797
imp 270 1479
all 1480
imp 1481 89
imp 793 1482
imp 1483 89
imp 1484 89
imp 97 1485
imp 1486 89
= 55 122
imp 1488 89
all 1489
imp 1490 89
imp 397 797
imp 393 1492
all 1493
imp 1494 89
imp 1491 1495
imp 1496 89
imp 1497 89
imp 793 1498
imp 1499 89
* 137 51
= 59 1501
imp 1502 89
all 1503
imp 1504 89
imp 1226 1505
imp 1007 1506
imp 1500 1507
= 55 137
imp 1509 89
all 1510
imp 1511 89
imp 528 797
imp 397 1513
all 1514
imp 1515 89
imp 1512 1516
imp 1517 89
imp 1518 89
imp 1491 1519
imp 1520 89
= 59 1473
imp 1522 89
all 1523
imp 1524 89
imp 769 1525
imp 774 1526
imp 1521 1527
all 1528
imp 750 397
imp 528 1530
all 1531
imp 1532 89
imp 741 1533
imp 1534 89
imp 1535 89
imp 745 1536
imp 1537 89
imp 764 774
imp 769 1539
imp 1538 1540
all 1541
all 1542
spec 781 1 903
spec 780 5 1544
spec 1543 51 1545
spec 1529 17 1546
spec 1508 1 1547
spec 808 1 903
spec 807 5 1549
mp 820 1550 903
mp 1487 1548 1551
= 936 70
spec 1476 17 903
= 1 158
* 1 122
= 341 1556
spec 66 17 903
spec 1557 1 1558
refl 70
law 1560
subst 1555 70 936 1559 1561
mp 1553 1554 1562
intro 1563
mp 1478 1552 1564
mp 824 1565 903
subst 256 1473 17 1474 1566
intro 1567
mp 825 903 1568
= 70 488
imp 1570 89
all 1571
imp 1572 89
imp 980 1573
spec 816 1 903
spec 815 17 1575
spec 1574 5 1576
mp 393 1577 903
intro 1578
mp 826 1569 1579
intro 1580
intro 1581
gen 1582
gen 1583
gen 1584
mp 833 1472 1585
intro 1586
= 490 557
imp 1588 89
all 1589
imp 1590 89
* 122 64
= 1592 69
spec 1589 64 903
* 5 17
* 137 1595
= 1596 1
* 341 5
* 488 17
= 1599 936
refl 1598
law 1601
subst 1600 341 17 903 1602
= 1 1599
* 488 1
* 137 59
= 1605 1606
* 455 1
* 454 59
= 1608 1609
all 1610
spec 86 122 903
spec 1611 1 1612
spec 1607 5 1613
subst 1604 1598 1592 1614 1602
subst 1597 1598 69 1603 1615
mp 1593 1594 1616
intro 1617
mp 1591 903 1618
intro 1619
gen 1620
mp 422 903 1621
intro 1622
dne 1623
intro 1624
gen 1625
gen 1626
gen 1627
mp 817 1587 1628
intro 1629
spec 97 5 903
mp 793 903 1631
mp 97 903 955
spec 784 1 903
spec 783 51 1634
mp 393 1430 903
mp 270 1636 903
mp 786 1635 1637
intro 1638
intro 1639
gen 1640
mp 800 1633 1641
intro 1642
mp 803 1632 1643
intro 1644
intro 1645
gen 1646
gen 1647
mp 809 1630 1648
intro 1649
spec 92 5 903
subst 431 5 1 903 1651
intro 1652
gen 1653
gen 1654
mp 785 1650 1655
intro 1656
imp 359 89
* 122 746
= 59 1659
imp 1660 89
all 1661
imp 1662 89
* 122 454
= 59 1664
imp 1665 89
all 1666
imp 1667 89
* 137 848
= 59 1669
imp 1670 89
all 1671
imp 1672 89
* 137 746
= 59 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 270
imp 1673 1679
all 1680
imp 1681 89
imp 1668 1682
imp 1683 89
imp 1684 89
imp 1663 1685
imp 1686 89
imp 1687 89
all 1688
* 454 1041
= 59 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 398
all 1695
imp 1696 89
imp 270 1697
imp 1698 89
imp 1699 89
imp 1673 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
* 5 122
spec 716 1191 903
spec 1705 1706 1707
= 70 1401
imp 1709 89
all 1710
imp 1711 89
= 341 1664
imp 1713 89
all 1714
imp 1715 89
= 341 1659
imp 1717 89
all 1718
imp 1719 89
mp 1684 903 903
intro 1721
intro 1722
mp 1686 903 1723
intro 1724
dne 1725
mp 1681 903 903
intro 1727
intro 1728
mp 1683 1726 1729
intro 1730
dne 1731
spec 1680 17 1732
= 760 760
spec 1718 454 903
refl 760
law 1736
mp 1734 1735 1737
intro 1738
mp 1720 1733 1739
= 765 765
spec 1714 137 903
refl 765
law 1743
mp 1741 1742 1744
intro 1745
mp 1716 1740 1746
= 341 1189
imp 1748 89
all 1749
imp 1750 89
= 70 1189
imp 1752 89
all 1753
imp 1754 89
imp 431 1127
imp 515 1756
imp 256 988
imp 1365 1758
all 1759
spec 721 17 903
spec 1760 5 1761
spec 1757 1401 1762
= 341 1674
imp 1764 89
all 1765
imp 1766 89
= 341 1669
imp 1768 89
all 1769
imp 1770 89
* 454 848
= 59 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 393
imp 1694 1777
= 70 1674
imp 1779 89
all 1780
imp 1781 89
all 1778
imp 1783 89
imp 1782 1784
= 70 1669
imp 1786 89
all 1787
imp 1788 89
imp 1785 89
imp 1790 89
imp 1789 1791
mp 1790 903 903
intro 1793
intro 1794
mp 1792 903 1795
intro 1796
dne 1797
mp 1783 903 903
intro 1799
intro 1800
mp 1785 1798 1801
intro 1802
dne 1803
spec 1778 17 1804
mp 1771 1805 903
mp 1767 1806 903
mp 423 1763 1807
* 454 746
= 59 1809
imp 1810 89
all 1811
imp 1812 89
* 1233 1
= 1814 455
imp 1815 89
all 1816
imp 1817 89
imp 256 1818
* 1107 1
* 746 5
= 1820 1821
imp 1822 89
all 1823
imp 1824 89
imp 256 1825
all 1826
spec 730 122 903
spec 1827 1 1828
spec 1819 137 1829
imp 852 750
imp 1045 1831
= 457 746
imp 1833 89
all 1834
imp 1835 89
all 1832
imp 1837 89
imp 1836 1838
imp 1839 89
imp 1840 89
imp 1040 1841
mp 1840 903 903
intro 1843
intro 1844
mp 1842 903 1845
intro 1846
dne 1847
mp 1837 903 903
intro 1849
intro 1850
mp 1839 1848 1851
intro 1852
dne 1853
spec 1832 1 1854
= 1605 1669
imp 1856 89
all 1857
imp 1858 89
= 137 0
imp 1860 89
imp 1818 256
imp 1861 1862
= 454 0
imp 1864 89
imp 1825 256
imp 1865 1866
all 1867
spec 736 122 903
spec 1868 1 1869
spec 1863 746 1870
mp 864 1871 903
= 1 488
refl 341
law 1874
subst 1873 341 5 903 1875
mp 1789 903 903
intro 1877
intro 1878
mp 1792 903 1879
intro 1880
dne 1881
subst 1694 5 341 1876 1882
mp 1859 1872 1883
mp 852 1855 1884
= 1605 1674
imp 1886 89
all 1887
imp 1888 89
spec 1863 454 1870
mp 864 1890 903
mp 1782 903 903
intro 1892
intro 1893
mp 1785 1798 1894
intro 1895
dne 1896
subst 1776 5 341 1876 1897
mp 1889 1891 1898
mp 750 1885 1899
mp 528 1830 1900
subst 1813 341 5 903 1901
mp 1755 1808 1902
mp 1751 903 1903
intro 1904
gen 1905
mp 430 1747 1906
intro 1907
dne 1908
mp 1712 903 1909
intro 1910
gen 1911
mp 1689 1708 1912
intro 1913
dne 1914
mp 774 903 1915
intro 1916
= 1 770
= 1556 0
refl 5
law 1920
subst 360 5 0 903 1921
spec 49 17 903
subst 1919 0 5 1922 1923
refl 1595
law 1925
subst 1918 1595 0 1924 1926
subst 256 0 1595 1927 964
mp 774 903 1928
intro 1929
mp 1658 1917 1930
intro 1931
dne 1932
intro 1933
intro 1934
intro 1935
gen 1936
gen 1937
gen 1938
gen 1939
gen 1940
mp 782 1657 1941
intro 1942
spec 421 1 903
= 158 17
* 158 203
= 1946 230
* 156 203
= 1948 1174
= 156 122
imp 1949 1950
* 454 122
* 1952 203
= 1953 231
= 1952 5
imp 1954 1955
all 1956
spec 239 158 903
spec 1957 17 1958
spec 1951 1 1959
* 156 1
= 1961 341
* 156 454
= 1963 1
* 615 5
* 1096 17
= 1966 1
spec 1195 17 1196
subst 1967 156 765 1968 903
* 5 1401
= 1 1966
* 1401 5
* 1189 17
= 1973 1
* 122 1191
* 137 760
= 1976 1
* 1706 137
* 765 1
* 17 490
= 1979 1980
* 158 1
* 122 59
= 1982 1983
all 1984
spec 86 5 903
spec 1985 122 1986
spec 1981 137 1987
* 158 137
= 1963 1194
* 1 137
= 490 1991
spec 66 122 903
spec 1992 5 1993
refl 1989
law 1995
subst 1990 158 1706 1994 1996
= 1 1963
* 137 70
= 1961 1999
spec 1611 5 1612
spec 2000 137 2001
subst 1998 1989 1975 2002 1996
subst 1977 1989 1978 1997 2003
subst 1977 1978 1970 1988 2004
* 122 488
* 137 1233
= 2007 490
refl 2006
law 2009
subst 2008 488 1191 1197 2010
* 1189 1
* 137 457
= 2012 2013
spec 1611 137 1612
spec 2014 5 2015
subst 1974 2006 1975 2011 2016
subst 1974 1975 1970 2005 2017
= 1966 936
refl 1965
law 2020
subst 2019 615 1401 1402 2021
subst 1967 1972 1970 2018 2022
subst 1971 1965 1970 2023 2021
subst 1964 1978 1970 1988 1997
subst 1964 1970 1965 2024 2025
subst 1964 1965 765 1969 2026
subst 1962 137 203 903 2027
mp 1947 1960 2028
mp 1945 903 2029
intro 2030
gen 2031
mp 1171 1173 2032
intro 2033
dne 2034
mp 253 1944 2035
intro 2036
mp 423 903 2037
intro 2038
gen 2039
mp 726 903 2040
intro 2041
dne 2042
intro 2043
intro 2044
gen 2045
gen 2046
gen 2047
mp 737 1943 2048
intro 2049
* 615 1
= 2051 156
imp 2052 89
all 2053
imp 2054 89
spec 2053 1 903
= 1965 1
* 122 70
* 137 158
= 2059 490
refl 2058
law 2061
subst 2060 70 5 903 2062
* 1 770
= 1 2059
= 2059 1
* 122 936
* 137 1706
= 2068 1
* 1 557
* 5 615
= 2071 59
spec 1992 17 1993
refl 2070
law 2074
subst 2072 557 770 2073 2075
* 1556 17
* 1191 1
* 5 490
= 2078 2079
spec 86 1 903
spec 85 122 2081
spec 2080 17 2082
* 341 17
* 488 122
= 2085 1556
spec 1992 1 1993
refl 2084
law 2088
subst 2086 341 1556 2087 2089
= 1 2085
spec 1607 17 1613
subst 2091 2084 2067 2092 2089
subst 2069 2084 2077 2090 2093
subst 2069 2077 2070 2083 2094
subst 2069 2070 2064 2076 2095
subst 2060 70 936 1559 2062
subst 2066 2067 2064 2096 2097
subst 2065 2058 2064 2098 2062
* 770 1
= 1972 1
* 17 1556
= 1975 1
* 936 122
* 1706 1
* 5 341
= 2105 2106
spec 85 17 2081
spec 2107 122 2108
* 70 122
= 1989 1991
refl 2110
law 2112
subst 2111 70 936 1559 2113
= 1 1989
all 1607
spec 86 17 903
spec 2116 1 2117
spec 1984 122 2118
subst 2115 2110 2102 2119 2113
subst 2103 2110 2104 2114 2120
subst 2103 2104 2064 2109 2121
* 17 341
= 2006 341
refl 2123
law 2125
subst 2124 341 1556 2087 2126
* 1401 1
* 122 490
= 2128 2129
spec 2116 122 2117
spec 2130 1 2131
subst 2101 2123 2102 2127 2132
subst 2101 2102 2064 2122 2133
= 1965 64
refl 723
law 2136
subst 2135 557 770 2073 2137
subst 2057 2100 2064 2134 2138
subst 2057 2064 2058 2099 2139
subst 2057 2058 158 2063 2140
mp 724 2056 2141
intro 2142
mp 2055 903 2143
intro 2144
gen 2145
mp 255 903 2146
intro 2147
dne 2148
intro 2149
gen 2150
gen 2151
gen 2152
mp 731 2050 2153
intro 2154
= 1606 17
spec 1201 59 903
* 454 69
= 2158 1
* 1233 5
= 2160 1
= 2160 64
refl 1605
law 2163
subst 2162 488 122 903 2164
subst 2161 341 17 903 2165
= 1 2160
* 454 70
= 1814 2168
* 1821 1
* 746 59
= 2170 2171
all 2172
spec 86 137 903
spec 2173 5 2174
spec 2169 1 2175
subst 2167 1605 1606 2176 2164
subst 2159 1605 17 2166 2177
mp 2156 2157 2178
intro 2179
mp 1203 903 2180
intro 2181
gen 2182
mp 422 903 2183
intro 2184
dne 2185
mp 984 903 2186
intro 2187
gen 2188
mp 422 903 2189
intro 2190
dne 2191
intro 2192
intro 2193
gen 2194
gen 2195
gen 2196
mp 722 2155 2197
intro 2198
= 25 17
imp 2200 89
all 2201
imp 2202 89
= 123 122
imp 2204 89
all 2205
imp 2206 89
imp 528 398
all 2208
imp 2209 89
imp 270 2210
imp 2211 89
imp 2212 89
imp 397 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2207 2218
= 25 137
imp 2220 89
all 2221
imp 2222 89
imp 2223 711
all 2224
spec 714 5 903
spec 2225 5 2226
spec 2219 1 2227
spec 107 5 903
mp 2203 2228 2229
gen 2230
gen 2231
mp 717 2199 2232
intro 2233
= 25 297
imp 2235 89
all 2236
imp 2237 89
imp 2238 711
all 2239
all 2240
imp 714 2241
all 2242
= 25 0
imp 2244 89
all 2245
imp 2246 89
imp 2247 711
all 2248
all 2249
ind 714
imp 393 280
all 2252
imp 2253 89
imp 92 2254
imp 2255 89
imp 2256 89
imp 270 2257
imp 2258 89
spec 709 1 903
= 70 17
imp 2261 89
all 2262
imp 2263 89
imp 393 393
imp 270 2265
all 2266
imp 2267 89
imp 2264 2268
imp 2269 89
imp 2270 89
imp 256 2271
imp 2272 89
spec 278 5 903
mp 2247 2274 903
subst 360 5 0 2275 1921
spec 288 1 903
subst 2273 0 5 2276 2277
mp 2259 2260 2278
intro 2279
intro 2280
gen 2281
gen 2282
mp 2250 2251 2283
= 1 5
imp 334 2285
= 342 17
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 319 2291
imp 2292 89
imp 340 2293
imp 2294 89
imp 2286 2295
imp 2296 89
imp 2297 89
all 2298
spec 385 1 903
spec 384 5 2300
imp 698 89
all 2302
imp 2303 89
imp 545 89
all 2305
= 8 137
imp 2307 89
all 2308
imp 2309 89
= 25 454
imp 2311 89
all 2312
imp 2313 89
imp 2314 711
= 25 746
imp 2316 89
all 2317
imp 2318 89
imp 2319 711
all 2320
spec 2321 1 903
spec 2315 17 2322
= 7 588
imp 2324 89
all 2325
imp 2326 89
spec 388 1 903
spec 387 122 2328
= 123 588
imp 2330 89
all 2331
imp 2332 89
= 138 5
imp 2334 89
all 2335
imp 2336 89
imp 2337 196
imp 678 2338
= 610 17
imp 2340 89
all 2341
imp 2342 89
= 610 5
imp 2344 89
all 2345
imp 2346 89
imp 118 2347
imp 2343 2348
all 2349
spec 135 203 903
spec 2350 17 2351
spec 2339 297 2352
mp 2294 903 903
intro 2354
intro 2355
mp 2296 903 2356
intro 2357
dne 2358
= 0 17
imp 2360 89
= 2 122
imp 2362 89
all 2363
imp 2364 89
= 0 1
imp 2366 89
imp 2367 245
imp 112 2368
spec 220 0 903
spec 2369 17 2370
spec 112 17 903
mp 2365 2371 2372
refl 0
law 2374
subst 201 0 17 903 2375
mp 334 903 2376
intro 2377
mp 2361 2373 2378
mp 340 2359 2379
mp 319 903 903
intro 2381
intro 2382
mp 2292 2380 2383
intro 2384
dne 2385
mp 319 2353 2386
mp 2333 2387 903
mp 2327 2329 2388
mp 2310 2323 2389
imp 750 529
all 2391
imp 2392 89
imp 397 2393
imp 2394 89
imp 2395 89
imp 528 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
spec 2399 1 903
= 17 122
imp 1860 2403
= 241 454
imp 2405 89
all 2406
imp 2407 89
+ 457 122
= 2409 137
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 614 2414
imp 2415 89
imp 2408 2416
imp 2417 89
imp 2404 2418
imp 2419 89
imp 750 270
imp 397 2421
all 2422
imp 2423 89
imp 528 2424
imp 2425 89
imp 2426 89
imp 393 2427
imp 2428 89
imp 2429 2398
imp 2420 2430
= 5 137
imp 1864 2432
= 241 746
imp 2434 89
all 2435
imp 2436 89
= 179 746
imp 2438 89
all 2439
imp 2440 89
+ 1050 17
= 2442 454
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
imp 2437 2449
imp 2450 89
imp 2433 2451
imp 2452 89
imp 852 270
imp 393 2454
all 2455
imp 2456 89
imp 750 2457
imp 2458 89
imp 2459 89
imp 270 2460
imp 2461 89
imp 852 2421
all 2463
imp 2464 89
imp 528 2465
imp 2466 89
imp 2467 89
imp 750 2468
imp 2469 89
imp 2462 2470
imp 2453 2471
all 2472
= 746 0
imp 2474 669
= 241 848
imp 2476 89
all 2477
imp 2478 89
= 179 848
imp 2480 89
all 2481
imp 2482 89
+ 1279 17
= 2484 122
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 2479 2491
imp 2492 89
imp 2475 2493
imp 2494 89
imp 1045 270
imp 393 2496
all 2497
imp 2498 89
imp 852 2499
imp 2500 89
imp 2501 89
imp 270 2502
imp 2503 89
imp 1045 407
all 2505
imp 2506 89
imp 393 2507
imp 2508 89
imp 2509 89
imp 852 2510
imp 2511 89
imp 2504 2512
imp 2495 2513
all 2514
all 2515
spec 703 122 903
spec 2516 17 2517
spec 2473 5 2518
spec 2431 1 2519
mp 690 2520 903
mp 545 2521 903
mp 698 2402 2522
intro 2523
mp 2401 903 2524
intro 2525
gen 2526
mp 2306 2390 2527
intro 2528
dne 2529
mp 2304 903 2530
intro 2531
gen 2532
mp 2299 2301 2533
intro 2534
dne 2535
mp 711 903 2536
intro 2537
subst 2273 0 5 1922 2277
mp 2259 2260 2539
intro 2540
mp 711 903 2541
intro 2542
mp 1658 2538 2543
intro 2544
dne 2545
intro 2546
gen 2547
gen 2548
intro 2549
gen 2550
mp 2243 2284 2551
mp 715 2234 2552
intro 2553
imp 528 2421
all 2555
imp 2556 89
imp 528 2557
imp 2558 89
imp 2559 89
imp 397 2560
imp 2561 89
imp 2562 2398
imp 750 398
all 2564
imp 2565 89
imp 270 2566
imp 2567 89
imp 2568 89
imp 528 2569
imp 2570 89
imp 393 2421
all 2572
imp 2573 89
imp 528 2574
imp 2575 89
imp 2576 89
imp 270 2577
imp 2578 89
imp 2571 2579
all 2580
spec 418 17 903
spec 2581 122 2582
spec 2563 1 2583
+ 137 457
= 466 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
+ 137 1821
+ 454 1050
= 2593 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2429 2562
imp 2601 2602
* 848 5
+ 454 2604
+ 122 1279
= 2605 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 528 2454
all 2614
imp 2615 89
imp 750 2616
imp 2617 89
imp 2618 89
imp 397 2619
imp 2620 89
imp 2621 2462
imp 2613 2622
all 2623
* 1041 5
+ 137 2625
* 1041 1
+ 122 2627
= 2626 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 397 2496
all 2636
imp 2637 89
imp 852 2638
imp 2639 89
imp 2640 89
imp 393 2641
imp 2642 89
imp 2643 2504
imp 2635 2644
all 2645
all 2646
spec 550 122 903
spec 2647 5 2648
spec 2624 17 2649
spec 2603 1 2650
imp 1860 335
+ 457 5
= 2653 137
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 624 2658
imp 2659 89
imp 2408 2660
imp 2661 89
imp 2652 2662
imp 2663 89
+ 17 1821
= 2665 2594
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2664 2672
= 1 137
imp 359 2674
= 370 454
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 369 2680
imp 2681 89
imp 365 2682
imp 2683 89
imp 2675 2684
imp 2685 89
+ 746 341
= 442 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2686 2694
all 2695
spec 666 17 903
spec 2696 122 2697
spec 2673 5 2698
mp 690 2699 903
mp 2592 2651 2700
mp 545 2701 903
mp 537 2584 2702
intro 2703
intro 2704
gen 2705
gen 2706
gen 2707
gen 2708
mp 704 2554 2709
intro 2710
imp 334 201
+ 158 1
= 2713 137
imp 2714 89
imp 556 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 340 2720
imp 2721 89
imp 2712 2722
imp 2723 89
imp 2724 89
all 2725
= 320 454
imp 2727 89
imp 319 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 365 2733
imp 2734 89
imp 575 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
spec 583 17 903
spec 2740 5 2741
+ 454 490
= 489 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
spec 2748 1 903
+ 5 70
* 17 0
+ 122 2753
= 2752 2754
spec 658 0 903
= 442 1
+ 158 17
= 2758 1
* 122 0
+ 137 2760
= 1 2761
= 2761 1
+ 122 0
add0 122
law 2765
= 2761 138
mul0 17
law 2768
refl 2754
law 2770
subst 2767 2753 0 2769 2771
subst 2763 2764 122 2766 2772
subst 2762 2754 122 2773 2771
= 5 122
imp 334 2775
= 179 122
imp 2777 89
all 2778
imp 2779 89
+ 341 17
= 2781 137
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 340 2788
imp 2789 89
imp 2776 2790
imp 2791 89
imp 668 359
= 157 454
imp 2794 89
imp 624 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 674 2800
imp 2801 89
imp 2793 2802
imp 2803 89
imp 668 2674
+ 490 5
= 2806 454
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 556 2811
imp 2812 89
imp 674 2813
imp 2814 89
imp 2805 2815
imp 2816 89
imp 2817 2714
imp 2804 2818
imp 1860 359
= 7 746
imp 2821 89
all 2822
imp 2823 89
+ 1233 1
= 2825 746
imp 2826 89
imp 2824 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2408 2832
imp 2833 89
imp 2820 2834
imp 2835 89
imp 1860 1199
= 2653 746
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 624 2842
imp 2843 89
imp 2408 2844
imp 2845 89
imp 2837 2846
imp 2847 89
imp 2848 626
imp 2836 2849
all 2850
= 558 848
imp 2852 89
imp 556 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 340 2858
imp 2859 89
imp 552 2860
imp 2861 89
= 1 746
imp 334 2863
= 342 848
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 319 2869
imp 2870 89
imp 340 2871
imp 2872 89
imp 2864 2873
imp 2874 89
= 320 746
imp 2875 2876
imp 2862 2877
all 2878
all 2879
spec 654 122 903
spec 2880 17 2881
spec 2851 1 2882
spec 2819 5 2883
mp 2724 2884 903
mp 2792 2885 903
subst 2759 122 2754 2774 2886
+ 936 5
= 1 2758
= 2758 42
refl 370
law 2891
subst 2890 70 936 1559 2892
subst 2889 370 2888 2893 2892
+ 5 936
= 25 42
spec 15 5 903
spec 2896 936 2897
= 442 25
refl 2752
law 2900
subst 2899 70 936 1559 2901
subst 2757 2895 2888 2898 2902
subst 2757 2888 370 2894 2903
subst 2757 370 2754 2887 2904
mp 2755 2756 2905
intro 2906
mp 660 2751 2907
intro 2908
mp 2750 903 2909
intro 2910
gen 2911
mp 2726 2742 2912
intro 2913
dne 2914
intro 2915
gen 2916
gen 2917
gen 2918
mp 667 2711 2919
intro 2920
imp 668 334
+ 615 1
= 2923 454
imp 2924 89
imp 624 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 674 2930
imp 2931 89
imp 2922 2932
imp 2933 89
imp 2817 562
imp 2934 2935
imp 674 2936
imp 2848 629
imp 2836 2938
imp 2408 2939
all 2940
imp 2876 89
imp 319 2942
imp 2943 89
imp 2875 2944
imp 2862 2945
imp 340 2946
all 2947
all 2948
spec 648 122 903
spec 2949 17 2950
spec 2941 5 2951
spec 2937 1 2952
mp 340 2953 2379
mp 569 2954 903
mp 353 2955 903
mp 321 903 903
intro 2957
intro 2958
mp 323 2956 2959
intro 2960
dne 2961
mp 321 903 2962
intro 2963
+ 557 5
= 2965 1
mp 336 903 903
intro 2967
intro 2968
mp 352 903 2969
intro 2970
dne 2971
mp 334 2972 903
spec 3 1 903
= 2965 13
* 0 5
spec 49 5 903
subst 1198 17 0 903 1389
subst 1193 2976 0 2977 2978
refl 320
law 2980
subst 2975 69 0 2979 2981
subst 2966 2 1 2974 2982
subst 2966 1 122 2973 2983
mp 321 903 2984
intro 2985
mp 732 2964 2986
intro 2987
dne 2988
intro 2989
intro 2990
gen 2991
gen 2992
gen 2993
gen 2994
mp 655 2921 2995
intro 2996
mp 566 903 903
intro 2998
intro 2999
mp 568 903 3000
intro 3001
dne 3002
mp 340 3003 903
= 2965 137
imp 3005 89
imp 678 3006
imp 3007 89
= 679 454
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 678 3013
imp 3014 89
imp 614 3010
imp 3016 89
+ 1096 1
= 3018 746
imp 3019 89
imp 2824 3020
imp 3021 89
= 122 1
imp 669 89
imp 3023 3024
= 179 454
imp 3026 89
all 3027
imp 3028 89
+ 615 5
= 3030 454
imp 3031 89
imp 3029 3032
imp 3033 89
= 610 746
imp 3035 89
all 3036
imp 3037 89
+ 1096 17
= 3039 746
imp 3040 89
imp 3038 3041
imp 3042 89
+ 455 1
= 3044 746
imp 3045 89
imp 2824 3046
imp 3047 89
= 137 5
imp 3049 632
imp 3050 89
imp 3048 3051
imp 3043 3052
= 589 848
imp 3054 89
all 3055
imp 3056 89
+ 1321 122
= 3058 848
imp 3059 89
imp 3057 3060
imp 3061 89
= 7 848
imp 3063 89
all 3064
imp 3065 89
+ 1821 1
= 3067 848
imp 3068 89
imp 3066 3069
imp 3070 89
imp 3023 89
imp 1182 3072
imp 3073 89
imp 3071 3074
imp 3062 3075
all 3076
= 610 1041
imp 3078 89
all 3079
imp 3080 89
* 848 746
+ 3082 17
= 3083 1041
imp 3084 89
imp 3081 3085
imp 3086 89
= 7 1041
imp 3088 89
all 3089
imp 3090 89
+ 2604 1
= 3092 1041
imp 3093 89
imp 3091 3094
imp 3095 89
= 746 5
imp 3097 632
imp 3098 89
imp 3096 3099
imp 3087 3100
all 3101
all 3102
= 610 1270
imp 3104 89
all 3105
imp 3106 89
* 1041 122
+ 3108 17
= 3109 1270
imp 3110 89
imp 3107 3111
imp 3112 89
= 7 1270
imp 3114 89
all 3115
imp 3116 89
+ 2625 1
= 3118 1270
imp 3119 89
imp 3117 3120
imp 3121 89
imp 3122 634
imp 3113 3123
all 3124
all 3125
all 3126
v n10
= 616 3128
imp 3129 89
imp 614 3130
imp 3131 89
= 625 3128
imp 3133 89
imp 624 3134
imp 3135 89
imp 3136 634
imp 3132 3137
all 3138
all 3139
all 3140
all 3141
spec 641 454 903
spec 3142 137 3143
spec 3127 122 3144
spec 3103 5 3145
spec 3077 1 3146
spec 3053 17 3147
mp 3034 3148 903
mp 3017 3149 903
mp 669 903 903
intro 3151
intro 3152
mp 3025 3150 3153
intro 3154
dne 3155
subst 3022 5 17 3156 903
intro 3157
mp 614 903 903
mp 3009 3159 903
intro 3160
mp 3017 3158 3161
mp 620 903 3162
intro 3163
gen 3164
mp 3011 903 3165
intro 3166
dne 3167
intro 3168
mp 3012 903 903
intro 3170
intro 3171
mp 3014 903 3172
intro 3173
dne 3174
mp 3012 3169 3175
intro 3176
mp 678 903 903
intro 3178
intro 3179
mp 3014 903 3180
intro 3181
dne 3182
mp 678 3177 3183
intro 3184
imp 668 2432
imp 674 3015
imp 3187 89
imp 3186 3188
mp 3187 903 903
intro 3190
intro 3191
mp 3189 903 3192
intro 3193
dne 3194
mp 674 3195 903
mp 3015 3185 3196
intro 3197
mp 559 903 903
intro 3199
intro 3200
mp 561 903 3201
intro 3202
dne 3203
mp 559 3198 3204
intro 3205
mp 556 903 903
intro 3207
intro 3208
mp 561 903 3209
intro 3210
dne 3211
mp 556 3206 3212
intro 3213
mp 562 3214 903
mp 3008 903 3215
intro 3216
gen 3217
mp 564 3004 3218
intro 3219
dne 3220
intro 3221
intro 3222
intro 3223
gen 3224
gen 3225
gen 3226
gen 3227
mp 649 2997 3228
intro 3229
= 454 203
imp 3231 89
all 3232
spec 290 137 903
= 241 297
imp 3235 89
all 3236
imp 3237 89
= 241 588
imp 3239 89
all 3240
imp 3241 89
= 589 5
imp 3243 89
all 3244
imp 3245 89
imp 3246 245
imp 3242 3247
imp 118 245
imp 365 3249
all 3250
spec 135 51 903
spec 3251 178 3252
spec 3248 137 3253
imp 112 295
spec 185 0 903
spec 3255 17 3256
mp 2365 3257 2372
mp 3238 3254 3258
intro 3159
intro 3260
mp 619 903 3261
intro 3262
dne 3263
mp 614 3259 3264
mp 2408 3234 3265
imp 630 89
imp 1178 3267
imp 3268 89
= 589 6
imp 3270 89
all 3271
imp 3272 89
* 203 137
+ 3274 122
= 3275 746
imp 3276 89
imp 3273 3277
imp 3278 89
* 203 17
+ 3280 5
= 3281 746
imp 3282 89
imp 183 3283
imp 3284 89
= 123 454
imp 3286 89
all 3287
imp 3288 89
+ 454 1
= 3290 122
imp 3291 89
all 3292
imp 3293 89
+ 746 1
= 3295 5
imp 3296 89
all 3297
imp 3298 89
= 8 746
imp 3300 89
all 3301
imp 3302 89
imp 3303 1208
imp 3299 3304
spec 224 137 903
spec 3305 17 3306
= 610 178
imp 3308 89
all 3309
imp 3310 89
* 6 122
+ 3312 17
= 3313 848
+ 58 137
= 3315 848
imp 3316 2310
imp 3314 3317
imp 3311 3318
= 589 297
imp 3320 89
all 3321
imp 3322 89
* 178 5
+ 3324 122
= 3325 1041
* 178 1
+ 3327 454
= 3328 1041
imp 3329 214
imp 3326 3330
imp 3323 3331
all 3332
+ 590 1
= 3334 588
imp 3335 89
all 3336
imp 3337 89
* 297 5
+ 3339 137
= 3340 1270
+ 302 17
= 3342 1270
imp 3343 214
imp 3341 3344
imp 3338 3345
all 3346
all 3347
= 596 3128
= 599 3128
imp 3350 214
imp 3349 3351
imp 594 3352
all 3353
all 3354
all 3355
v n11
= 596 3357
= 599 3357
imp 3359 214
imp 3358 3360
imp 594 3361
all 3362
all 3363
all 3364
all 3365
spec 608 746 903
spec 3366 1 3367
spec 3356 5 3368
spec 3348 122 3369
spec 3333 17 3370
spec 3319 137 3371
mp 183 3372 903
mp 3282 3373 903
mp 3276 3374 903
mp 3294 3307 3375
= 3334 178
imp 3377 89
all 3378
imp 3379 89
* 6 454
+ 3381 137
= 3382 848
+ 58 17
= 3384 848
imp 3385 3303
imp 3383 3386
imp 3380 3387
s 746
+ 3389 1
= 3390 297
imp 3391 89
all 3392
imp 3393 89
+ 3324 454
= 3395 1041
+ 3327 122
= 3397 1041
imp 3398 214
imp 3396 3399
imp 3394 3400
all 3401
s 848
+ 3403 1
= 3404 588
imp 3405 89
all 3406
imp 3407 89
+ 3339 746
= 3409 1270
imp 3410 3344
imp 3408 3411
all 3412
all 3413
spec 3356 122 3368
spec 3414 5 3415
spec 3402 137 3416
spec 3388 17 3417
mp 3273 3418 903
mp 3276 3419 903
mp 3282 3420 903
mp 3289 3376 3421
mp 1178 903 3422
+ 3274 5
= 3275 3424
+ 1 137
= 3426 42
imp 3427 1178
+ 1 454
= 3429 13
imp 3430 1182
all 3431
spec 46 122 903
spec 3432 5 3433
spec 3428 3274 3434
= 3382 1
= 848 1
= 3313 3384
subst 1199 137 17 3422 1396
refl 3281
law 3440
subst 3438 17 137 3439 3441
= 1 3313
subst 3443 3281 746 903 3441
subst 3437 3281 3424 3442 3444
subst 3436 746 3424 3445 903
mp 3425 3435 3446
mp 630 3423 3447
intro 3448
intro 3449
mp 3282 903 903
intro 3451
intro 3452
mp 3284 903 3453
intro 3454
dne 3455
mp 3282 3450 3456
intro 3457
mp 183 903 903
intro 3459
intro 3460
mp 3284 903 3461
intro 3462
dne 3463
mp 183 3458 3464
intro 3465
+ 1556 17
= 3467 848
imp 3468 89
imp 2347 3469
imp 3470 89
subst 3471 454 203 903 903
mp 3285 3466 3472
intro 3473
mp 3276 903 903
intro 3475
intro 3476
mp 3278 903 3477
intro 3478
dne 3479
mp 3276 3474 3480
intro 3481
mp 3273 903 903
intro 3483
intro 3484
mp 3278 903 3485
intro 3486
dne 3487
mp 3273 3482 3488
intro 3489
= 3334 5
imp 3491 89
all 3492
imp 3493 89
+ 1194 137
= 3495 848
imp 3496 89
imp 3494 3497
imp 3498 89
subst 3499 454 203 903 903
mp 3279 3490 3500
mp 3269 903 3501
intro 3502
gen 3503
mp 3233 3266 3504
intro 3505
dne 3506
intro 3507
intro 3508
gen 3509
gen 3510
gen 3511
gen 3512
gen 3513
gen 3514
mp 642 3230 3515
intro 3516
* 590 17
+ 3518 137
s 3519
+ 3520 1
= 3521 3519
imp 3522 89
all 3523
imp 3524 89
spec 191 596 903
* 590 5
+ 3527 122
+ 3528 1
= 3529 3519
imp 3530 89
all 3531
imp 3532 89
= 3521 3528
imp 3534 89
all 3535
imp 3536 89
* 3389 122
+ 3538 454
s 3539
+ 3540 1
* 3389 17
+ 3542 137
= 3541 3543
imp 3544 89
all 3545
imp 3546 89
+ 3543 1
= 3548 5
imp 3549 89
all 3550
imp 3551 89
= 3541 5
imp 3553 89
all 3554
imp 3555 89
imp 3552 3556
imp 3547 3557
* 3403 137
+ 3559 746
s 3560
+ 3561 1
= 3562 17
imp 3563 89
all 3564
imp 3565 89
= 3562 5
imp 3567 89
all 3568
imp 3569 89
imp 118 3570
imp 3566 3571
all 3572
s 596
spec 135 3574 903
spec 3573 599 3575
spec 3558 596 3576
+ 3518 590
+ 3578 1
= 3579 3528
imp 3580 89
all 3581
imp 3582 89
= 3521 3578
imp 3584 89
all 3585
imp 3586 89
+ 3538 3389
= 3541 3588
imp 3589 89
all 3590
imp 3591 89
+ 3588 1
= 3593 5
imp 3594 89
all 3595
imp 3596 89
imp 3597 3556
imp 3592 3598
+ 595 588
spec 3573 3600 3575
spec 3599 599 3601
+ 3518 588
+ 3603 1
= 3604 3578
imp 3605 89
all 3606
imp 3607 89
= 3521 3603
imp 3609 89
all 3610
imp 3611 89
+ 3538 590
= 3541 3613
imp 3614 89
all 3615
imp 3616 89
+ 3613 1
= 3618 5
imp 3619 89
all 3620
imp 3621 89
imp 3622 3556
imp 3617 3623
+ 595 297
spec 3573 3625 3575
spec 3624 3600 3626
= 3574 3625
= 3520 1
imp 3629 3556
spec 120 3574 903
spec 3630 3625 3631
= 1 3603
addS 595 122
law 3634
refl 3625
law 3636
subst 3633 3625 3574 3635 3637
mp 3628 3632 3638
mp 3612 3627 3639
+ 3518 1
= 3641 3518
imp 3642 89
all 3643
imp 3644 89
+ 3538 1
= 3646 3538
imp 3647 89
all 3648
imp 3649 89
+ 3538 5
= 3618 3651
imp 3652 89
all 3653
imp 3654 89
imp 3494 3655
imp 3650 3656
+ 3559 1
= 3658 3559
imp 3659 89
all 3660
imp 3661 89
+ 3559 17
+ 3663 1
+ 3559 5
= 3664 3665
imp 3666 89
all 3667
imp 3668 89
imp 118 3669
imp 3662 3670
all 3671
s 1041
* 3673 454
+ 3674 1
= 3675 122
imp 3676 89
all 3677
imp 3678 89
+ 3674 17
+ 3680 1
= 3681 145
imp 3682 89
all 3683
imp 3684 89
imp 118 3685
imp 3679 3686
all 3687
all 3688
spec 154 595 903
spec 3689 595 3690
spec 3672 297 3691
spec 3657 588 3692
spec 107 595 903
mp 3645 3693 3694
mp 594 3695 903
mp 3608 3640 3696
mp 3587 3602 3697
+ 3527 1
= 3699 3528
imp 3700 89
all 3701
imp 3702 89
= 3579 3527
imp 3704 89
all 3705
imp 3706 89
= 3593 3542
imp 3708 89
all 3709
imp 3710 89
+ 3542 1
= 3712 5
imp 3713 89
all 3714
imp 3715 89
imp 3716 3597
imp 3711 3717
+ 3559 3403
+ 3719 1
= 3720 17
imp 3721 89
all 3722
imp 3723 89
= 3720 5
imp 3725 89
all 3726
imp 3727 89
imp 118 3728
imp 3724 3729
all 3730
spec 135 3600 903
spec 3731 598 3732
spec 3718 599 3733
* 590 178
+ 3735 1
= 3736 3527
imp 3737 89
all 3738
imp 3739 89
= 3579 3735
imp 3741 89
all 3742
imp 3743 89
* 3389 297
= 3593 3745
imp 3746 89
all 3747
imp 3748 89
+ 3745 1
= 3750 5
imp 3751 89
all 3752
imp 3753 89
imp 3754 3597
imp 3749 3755
* 588 6
spec 3731 3757 3732
spec 3756 598 3758
= 3600 3757
= 3578 1
imp 3761 3597
spec 120 3600 903
spec 3762 3757 3763
= 1 3735
mulS 588 5
law 3766
refl 3757
law 3768
subst 3765 3757 3600 3767 3769
mp 3760 3764 3770
mp 3744 3759 3771
= 3334 590
imp 3773 89
all 3774
imp 3775 89
= 3390 3389
imp 3777 89
all 3778
imp 3779 89
* 3389 5
= 3750 3781
imp 3782 89
all 3783
imp 3784 89
imp 2347 3785
imp 3780 3786
= 3404 3403
imp 3788 89
all 3789
imp 3790 89
* 3403 17
+ 3792 1
* 3403 5
= 3793 3794
imp 3795 89
all 3796
imp 3797 89
imp 118 3798
imp 3791 3799
all 3800
+ 3673 1
= 3802 122
imp 3803 89
all 3804
imp 3805 89
* 3673 17
+ 3807 1
= 3808 158
imp 3809 89
all 3810
imp 3811 89
imp 118 3812
imp 3806 3813
all 3814
all 3815
spec 167 588 903
spec 3816 588 3817
spec 3801 6 3818
spec 3787 1 3819
spec 107 588 903
mp 3776 3820 3821
mp 196 3822 903
mp 3740 3772 3823
mp 3707 3734 3824
= 599 599
spec 3701 17 903
refl 599
law 3828
mp 3826 3827 3829
intro 3830
mp 3703 3825 3831
mp 3583 3698 3832
mp 3537 3577 3833
= 599 596
= 3528 1
imp 3836 3552
spec 120 599 903
spec 3837 596 3838
= 1 3519
refl 596
law 3841
subst 3840 596 454 903 3842
subst 3836 454 596 3843 903
mp 3835 3839 3844
mp 3533 3834 3845
mp 3525 3526 3846
intro 3847
imp 214 89
spec 586 1 903
spec 585 5 3850
mp 3849 3851 903
mp 196 3848 3852
intro 3853
dne 3854
intro 3855
intro 3856
intro 3857
gen 3858
gen 3859
gen 3860
gen 3861
gen 3862
gen 3863
mp 609 3517 3864
intro 3865
imp 2285 89
spec 220 1 903
spec 219 5 3868
imp 131 89
= 8 122
imp 3871 89
all 3872
imp 3873 89
imp 3870 3874
spec 216 5 903
spec 3875 1 3876
mp 210 3877 903
mp 214 3869 3878
imp 631 131
spec 120 5 903
spec 3880 1 3881
refl 1
law 3883
subst 2285 1 5 903 3884
mp 114 3882 3885
mp 118 903 3886
intro 3887
mp 3867 3879 3888
intro 3889
gen 3890
gen 3891
mp 587 3866 3892
intro 3893
= 320 137
imp 3895 89
imp 319 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 245 3904
spec 332 5 903
spec 3905 1 3906
spec 2369 1 2370
spec 112 1 903
mp 112 3908 3909
subst 201 0 1 903 2375
mp 201 903 3911
intro 3912
mp 2367 3910 3913
mp 245 3907 3914
imp 2726 89
imp 668 201
imp 629 89
all 3918
imp 3919 89
imp 674 3920
imp 3921 89
imp 3917 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
spec 3925 5 903
imp 562 2934
imp 629 2836
all 3930
imp 2944 2862
all 3932
all 3933
spec 573 122 903
spec 3934 17 3935
spec 3931 5 3936
spec 3929 1 3937
mp 324 3938 903
mp 569 3928 3939
intro 3940
mp 3927 903 3941
intro 3942
gen 3943
mp 326 903 3944
intro 3945
dne 3946
mp 3916 903 3947
intro 3948
gen 3949
mp 329 3915 3950
intro 3951
dne 3952
mp 582 903 3953
intro 3954
= 0 0
imp 201 3956
* 5 0
+ 3958 1
= 3959 17
imp 3960 89
imp 369 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 245 3966
imp 3967 89
imp 3957 3968
imp 3969 89
spec 580 0 903
intro 2375
mp 3957 903 3972
imp 245 2367
spec 199 0 903
spec 3974 1 3975
mp 245 3976 903
subst 2285 1 0 903 3884
mp 2366 3977 3978
intro 3979
dne 3980
intro 3981
mp 3967 3973 3982
intro 3983
mp 3970 3971 3984
intro 3985
mp 582 903 3986
intro 3987
mp 202 3955 3988
intro 3989
dne 3990
gen 3991
gen 3992
mp 584 3894 3993
intro 3994
spec 3974 17 3975
= 241 178
imp 3997 89
all 3998
imp 3999 89
imp 196 245
imp 4000 4001
spec 3251 203 3252
spec 4002 17 4003
spec 3255 1 3256
mp 112 4005 3909
mp 295 4004 4006
mp 323 903 2383
intro 4008
dne 4009
mp 319 4007 4010
mp 340 3996 4011
refl 17
law 4013
subst 335 17 0 903 4014
mp 2360 4012 4015
intro 4016
dne 4017
intro 4018
mp 552 903 4019
spec 563 1 903
mp 324 4021 903
intro 4022
intro 4023
mp 566 4020 4024
intro 4025
intro 4026
gen 4027
gen 4028
gen 4029
gen 4030
mp 574 3995 4031
intro 4032
+ 122 69
+ 0 70
= 4034 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
spec 452 1 903
spec 451 5 4043
+ 137 69
= 4045 4035
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
+ 137 70
= 4034 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
+ 137 158
+ 454 341
= 4061 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
+ 454 158
+ 17 341
= 4070 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
= 4061 4071
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4078 4085
imp 4069 4086
+ 454 488
= 4088 500
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
= 4088 491
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 498 4102
imp 4095 4103
all 4104
spec 486 1 903
spec 485 5 4106
spec 4105 17 4107
spec 4087 0 4108
+ 122 70
= 4045 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
= 442 4062
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4078 4124
spec 510 1 903
spec 509 17 4126
spec 4125 5 4127
+ 454 1821
+ 17 1050
= 4129 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 4078
imp 1434 4138
= 341 746
imp 4140 89
all 4141
imp 4142 89
+ 122 2604
+ 17 1279
= 4144 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 498
imp 4143 4153
all 4154
spec 520 1 903
spec 519 122 4156
spec 4155 17 4157
spec 4139 5 4158
mp 534 903 903
intro 4160
intro 4161
mp 536 903 4162
intro 4163
dne 4164
mp 397 903 903
intro 4166
intro 4167
mp 533 4165 4168
intro 4169
dne 4170
mp 397 4159 4171
mp 465 4172 903
mp 4117 4128 4173
mp 4060 4109 4174
spec 523 1 903
spec 522 17 4176
mp 393 903 903
intro 4178
intro 4179
mp 536 903 4180
intro 4181
dne 4182
mp 393 4177 4183
mp 4052 4175 4184
mp 4042 4044 4185
mp 270 903 4186
mp 397 903 4171
imp 750 393
imp 528 4189
all 4190
imp 4191 89
imp 1434 4192
imp 4193 89
imp 4194 89
imp 980 4195
mp 4194 903 903
intro 4197
intro 4198
mp 4196 903 4199
intro 4200
dne 4201
mp 4191 903 903
intro 4203
intro 4204
mp 4193 4202 4205
intro 4206
dne 4207
spec 4190 1 4208
+ 454 69
= 4210 4035
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
spec 451 122 4043
= 4210 4053
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
+ 746 158
= 4226 4062
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
= 4226 4071
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4078 4240
imp 4233 4241
+ 848 488
= 4243 500
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
= 4243 491
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 498 4257
imp 4250 4258
all 4259
spec 485 122 4106
spec 4260 17 4261
spec 4242 0 4262
+ 454 70
= 4045 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
spec 4125 122 4127
= 2605 4145
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 4078
imp 863 4280
+ 122 2625
+ 17 2627
= 4282 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 498
imp 1144 4291
all 4292
spec 519 137 4156
spec 4293 17 4294
spec 4281 122 4295
mp 528 4296 903
+ 137 1050
= 4129 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
+ 746 2604
= 4306 4145
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
+ 17 2604
+ 746 1279
= 4314 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4313 4322
+ 17 2625
= 4324 2628
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4290 4331
all 4332
spec 510 137 903
spec 4333 122 4334
spec 4323 17 4335
mp 4305 4336 903
mp 2601 4297 4337
mp 4271 4272 4338
mp 4225 4263 4339
mp 393 4177 903
mp 4052 4340 4341
mp 4217 4218 4342
mp 397 4209 4343
mp 528 4344 903
intro 4345
intro 4346
gen 4347
mp 539 4188 4348
intro 4349
mp 542 4187 4350
intro 4351
intro 4352
intro 4353
gen 4354
gen 4355
gen 4356
gen 4357
mp 551 4033 4358
intro 4359
+ 0 490
= 489 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
+ 17 2760
= 4369 443
imp 4370 89
all 4371
imp 4372 89
spec 4366 0 903
+ 5 2753
= 4375 4035
spec 4371 1 903
= 4369 1
= 158 1
+ 0 158
= 1 4380
= 4380 1
+ 0 936
spec 3 936 903
= 4380 2
refl 4035
law 4386
subst 4385 70 936 1559 4387
subst 4382 4383 936 4384 4388
subst 4381 4035 936 4389 4387
subst 4379 936 4035 4390 1559
subst 1555 70 5 903 1561
subst 631 70 4035 4391 4392
+ 5 0
add0 5
law 4395
= 4369 25
refl 4375
law 4398
subst 4397 2753 0 2769 4399
subst 4378 4394 5 4396 4400
subst 4378 5 4035 4393 4401
mp 4376 4377 4402
intro 4403
mp 4373 4374 4404
intro 4405
mp 4368 903 4406
intro 4407
gen 4408
mp 255 903 4409
intro 4410
dne 4411
intro 4412
gen 4413
gen 4414
mp 524 4360 4415
intro 4416
+ 122 1050
= 2593 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
+ 137 1279
= 2605 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
+ 746 2625
+ 454 2627
= 4434 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
* 848 557
+ 454 4443
= 4444 4426
imp 4445 89
all 4446
imp 4447 89
spec 4440 69 903
* 746 69
+ 137 4450
* 746 70
+ 122 4452
= 4451 4453
spec 4446 70 903
= 4444 1
* 1107 5
+ 137 4457
* 848 122
* 4459 17
+ 454 4460
= 4461 1
+ 454 1107
= 4463 1
= 2593 1
+ 122 1820
* 4459 5
+ 137 4467
= 4468 1
* 17 746
* 1 4470
+ 4471 122
* 848 158
+ 137 4473
= 1 4474
= 4474 1
+ 122 4471
= 138 3426
spec 15 122 903
spec 4478 4471 4479
= 4474 138
= 4473 1
* 746 936
* 848 1706
= 4484 1
* 1 1107
* 5 4459
= 4487 59
* 1 848
= 1279 4489
spec 66 746 903
spec 4490 17 4491
refl 4486
law 4493
subst 4488 1107 4470 4492 4494
* 1 746
* 4496 17
* 5 848
* 4498 1
* 5 1279
= 4499 4500
spec 85 746 2081
spec 4501 17 4502
* 1050 17
* 2604 122
= 4505 1556
spec 4490 1 4491
refl 4504
law 4508
subst 4506 1050 4496 4507 4509
= 1 4505
* 2604 1
* 848 59
= 4512 4513
* 2625 1
* 1041 59
= 4515 4516
all 4517
spec 86 746 903
spec 4518 1 4519
spec 4514 17 4520
subst 4511 4504 4483 4521 4509
subst 4485 4504 4497 4510 4522
subst 4485 4497 4486 4503 4523
subst 4485 4486 4471 4495 4524
= 4473 1279
refl 4452
law 4527
subst 4526 70 936 1559 4528
subst 4482 4483 4471 4525 4529
refl 4453
law 4531
subst 4481 4452 4471 4530 4532
subst 4476 4477 4472 4480 4533
subst 4475 4453 4472 4534 4532
= 4468 138
= 4467 1
* 4470 1
* 122 848
* 4539 5
= 4540 1
* 17 4496
* 122 4498
= 4543 1
* 936 746
spec 2107 746 2108
* 70 746
* 158 848
= 4548 4489
refl 4547
law 4550
subst 4549 70 936 1559 4551
= 1 4548
spec 1984 746 2118
subst 4553 4547 4542 4554 4551
subst 4544 4547 4545 4552 4555
subst 4544 4545 4471 4546 4556
* 17 1050
* 122 2604
= 4559 341
refl 4558
law 4561
subst 4560 1050 4496 4507 4562
* 4539 1
* 122 1279
= 4564 4565
spec 2116 746 2117
spec 4566 1 4567
subst 4541 4558 4542 4563 4568
subst 4541 4542 4471 4557 4569
= 4467 64
refl 1820
law 4572
subst 4571 1107 4470 4492 4573
subst 4537 4538 4471 4570 4574
refl 4466
law 4576
subst 4536 1820 4471 4575 4577
subst 4469 4477 4472 4480 4578
subst 4469 4472 4453 4535 4579
+ 137 64
= 2593 4581
= 1 4459
refl 1107
law 4584
subst 4583 1107 454 903 4585
refl 458
law 4587
subst 4582 454 1107 4586 4588
subst 4465 4466 4453 4580 4589
subst 4464 458 4453 4590 903
+ 454 936
= 4461 4592
refl 4458
law 4594
subst 4593 1107 454 903 4595
subst 4462 456 4453 4591 4596
* 5 4470
+ 4598 137
= 1 4461
+ 137 4598
= 3290 3429
spec 15 137 903
spec 4602 4598 4603
= 4461 3290
= 4460 1
* 4470 5
* 4539 17
= 4608 1
* 5 746
* 17 4610
* 17 848
* 122 4612
= 4613 1
* 1595 746
= 2100 2123
spec 1985 17 1986
spec 4616 746 4617
* 69 746
* 557 848
= 4620 4489
spec 1557 5 1558
refl 4619
law 4623
subst 4621 69 1595 4622 4624
= 1 4620
= 723 2058
spec 2116 5 2117
spec 4627 746 4628
subst 4626 4619 4611 4629 4624
subst 4614 4619 4615 4625 4630
subst 4614 4615 4598 4618 4631
* 17 1821
* 122 1332
= 4634 341
spec 4490 5 4491
refl 4633
law 4637
subst 4635 1821 4610 4636 4638
spec 4566 5 4567
subst 4609 4633 4611 4639 4640
subst 4609 4611 4598 4632 4641
= 4460 936
refl 4457
law 4644
subst 4643 1107 4470 4492 4645
subst 4606 4607 4598 4642 4646
subst 4605 4457 4598 4647 4595
subst 4462 4601 4599 4604 4648
subst 4600 4458 4599 4649 4595
= 4444 3290
= 4443 1
* 746 1595
* 848 770
= 4654 1
* 5 1107
* 17 4459
= 4657 70
refl 4656
law 4659
subst 4658 1107 4470 4492 4660
* 4610 17
* 4612 1
* 17 1279
= 4663 4664
spec 1985 746 1986
spec 4665 17 4666
* 1821 17
* 1332 122
= 4669 1556
refl 4668
law 4671
subst 4670 1821 4610 4636 4672
= 1 4669
* 1332 1
* 848 70
= 4675 4676
spec 4518 5 4519
spec 4677 17 4678
subst 4674 4668 4653 4679 4672
subst 4655 4668 4662 4673 4680
subst 4655 4662 4656 4667 4681
subst 4655 4656 4598 4661 4682
= 4443 1279
refl 4450
law 4685
subst 4684 69 1595 4622 4686
subst 4652 4653 4598 4683 4687
refl 4451
law 4689
subst 4651 4450 4598 4688 4690
subst 4456 4601 4599 4604 4691
subst 4456 4599 4458 4650 4692
subst 4456 4458 4453 4597 4693
mp 4454 4455 4694
intro 4695
mp 4448 4449 4696
intro 4697
mp 4442 903 4698
intro 4699
gen 4700
mp 461 903 4701
intro 4702
dne 4703
mp 4433 903 4704
intro 4705
gen 4706
mp 464 903 4707
intro 4708
dne 4709
mp 4425 903 4710
intro 4711
gen 4712
mp 514 903 4713
intro 4714
dne 4715
intro 4716
intro 4717
gen 4718
gen 4719
gen 4720
gen 4721
mp 521 4417 4722
intro 4723
spec 2599 1 903
= 491 489
spec 2587 5 903
+ 137 1233
= 1 4728
refl 489
law 4730
subst 4729 489 491 903 4731
mp 4726 4727 4732
intro 4733
mp 2589 4725 4734
intro 4735
mp 2601 903 4736
intro 4737
gen 4738
mp 494 903 4739
intro 4740
dne 4741
mp 2592 903 4742
intro 4743
gen 4744
mp 497 903 4745
intro 4746
dne 4747
intro 4748
gen 4749
gen 4750
gen 4751
mp 511 4724 4752
intro 4753
= 4129 4418
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
= 4306 4426
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
+ 848 2625
= 4769 4435
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
* 1270 5
+ 1041 4777
* 1270 1
+ 746 4779
= 4778 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
* 1041 143
+ 848 4788
= 4789 4435
imp 4790 89
all 4791
imp 4792 89
spec 4785 145 903
* 848 145
+ 746 4795
* 848 25
+ 137 4797
= 4796 4798
spec 4791 25 903
= 4789 1
+ 746 4459
+ 4802 2604
* 1041 137
+ 848 4804
* 1041 17
+ 4805 4806
= 4807 1
+ 454 1332
+ 4809 2604
+ 746 3108
+ 4811 4806
= 4812 1
+ 2605 1332
+ 746 4806
+ 4815 3108
= 4816 1
+ 4426 1332
+ 454 2625
+ 4819 3108
= 4820 1
+ 4612 137
+ 4489 4822
* 1041 145
+ 454 4824
= 1 4825
= 4825 1
+ 4489 4612
+ 137 4828
* 5 1041
* 122 1041
+ 4830 4831
+ 454 4832
= 4833 1
+ 137 4612
+ 4489 4835
+ 454 4831
+ 4830 4837
+ 4830 1
= 4838 4839
spec 4602 4612 4603
refl 4836
law 4842
subst 4840 4835 4822 4841 4843
+ 454 4839
+ 4830 3290
= 4845 4846
+ 746 8
+ 5 3295
= 4848 4849
all 4850
spec 34 137 903
spec 4851 4489 4852
spec 4847 4612 4853
subst 4834 4836 4823 4844 4854
= 4825 3290
= 4824 1
* 848 42
+ 5 122
* 1041 4859
= 4860 1
+ 1279 1332
+ 2625 3108
= 4863 1
+ 4489 1332
+ 4830 3108
= 4866 4839
* 1 1041
= 2627 4868
spec 66 848 903
spec 4869 17 4870
refl 4865
law 4872
subst 4867 1332 4612 4871 4873
+ 1 3108
= 4863 4875
spec 4869 1 4870
refl 4862
law 4878
subst 4876 1279 4489 4877 4879
subst 4864 4865 4828 4874 4880
* 1041 8
+ 2625 2627
= 4882 4883
* 1270 8
+ 4777 4779
= 4885 4886
all 4887
spec 74 848 903
spec 4888 1 4889
spec 4884 17 4890
subst 4861 4862 4828 4881 4891
= 4824 2627
+ 1 122
= 123 4894
spec 15 17 903
spec 4895 1 4896
refl 4797
law 4898
subst 4893 25 42 4897 4899
subst 4857 4858 4828 4892 4900
refl 4798
law 4902
subst 4856 4797 4828 4901 4903
subst 4827 4829 4823 4855 4904
subst 4826 4798 4823 4905 4903
+ 4489 137
+ 4907 4612
+ 4830 454
+ 4909 4831
= 4910 1
+ 4909 1
= 4912 4846
* 17 1270
+ 4914 5
+ 4915 1
+ 4914 8
= 4916 4917
all 4918
spec 23 4489 903
spec 4919 137 4920
spec 4913 4612 4921
subst 4911 4836 4823 4844 4922
+ 4907 1332
+ 4909 3108
= 4925 4912
refl 4924
law 4927
subst 4926 1332 4612 4871 4928
= 4820 4875
= 4819 1
+ 137 4489
spec 4602 4489 4603
= 4819 3290
refl 4426
law 4935
subst 4934 1279 4489 4877 4936
subst 4931 4932 4907 4933 4937
refl 4818
law 4939
subst 4930 4426 4907 4938 4940
subst 4821 4924 4908 4929 4941
subst 4821 4908 4823 4923 4942
subst 4821 4823 4798 4906 4943
= 4816 4875
refl 4814
law 4946
subst 4945 2605 4426 903 4947
subst 4817 4818 4798 4944 4948
+ 4612 454
+ 4498 4950
= 1 4816
+ 4498 454
+ 4953 4612
* 17 1041
+ 4955 746
+ 4956 4831
= 4957 1
+ 454 4612
+ 4498 4959
+ 746 4831
+ 4955 4961
+ 4955 1
= 4962 4963
+ 1 746
= 3295 4965
spec 15 454 903
spec 4966 4612 4967
refl 4960
law 4969
subst 4964 4959 4950 4968 4970
+ 4956 1
+ 4955 3295
= 4972 4973
* 122 1270
+ 4975 5
+ 4976 1
+ 4975 8
= 4977 4978
all 4979
spec 23 4498 903
spec 4980 454 4981
spec 4974 4612 4982
subst 4958 4960 4951 4971 4983
+ 4953 1332
+ 4956 3108
= 4986 4972
refl 4985
law 4988
subst 4987 1332 4612 4871 4989
= 4815 1
+ 454 4498
spec 4966 4498 4967
= 4815 3295
spec 4869 5 4870
refl 2605
law 4996
subst 4994 2604 4498 4995 4997
subst 4991 4992 4953 4993 4998
subst 4945 2605 4953 4999 4947
subst 4817 4985 4954 4990 5000
subst 4817 4954 4951 4984 5001
subst 4952 4814 4951 5002 4947
+ 4950 4498
+ 4831 746
+ 5005 4955
= 5006 1
+ 4612 4953
+ 4831 4963
+ 4831 1
+ 4955 5010
= 5009 5011
* 137 1270
+ 5013 8
+ 5013 1
+ 5 5015
= 5014 5016
all 5017
spec 34 4612 903
spec 5018 4498 5019
spec 5012 454 5020
+ 4612 4992
+ 746 4955
+ 4831 5023
= 5024 5010
refl 5022
law 5026
subst 5025 4992 4953 4993 5027
+ 5005 1
+ 4831 3295
= 5029 5030
+ 5013 5
+ 5032 1
= 5033 5014
all 5034
spec 23 4612 903
spec 5035 454 5036
spec 5031 4498 5037
subst 5007 5022 5008 5028 5038
subst 5007 5008 4951 5021 5039
+ 4950 2604
+ 5005 4806
= 5042 5029
refl 5041
law 5044
subst 5043 2604 4498 4995 5045
+ 1 4806
= 4812 5047
= 4811 1
= 4811 3295
refl 4809
law 5051
subst 5050 1332 4612 4871 5052
subst 5049 4959 4950 4968 5053
refl 4810
law 5055
subst 5048 4809 4950 5054 5056
subst 4813 5041 5004 5046 5057
subst 4813 5004 4951 5040 5058
subst 4813 4951 4814 5003 5059
subst 4813 4814 4798 4949 5060
= 4807 5047
refl 4803
law 5063
subst 5062 4802 4809 903 5064
subst 4808 4810 4798 5061 5065
+ 4539 746
+ 4498 5067
= 1 4807
+ 5067 4498
* 137 1041
+ 5071 848
+ 5072 4955
= 5073 1
+ 4498 746
+ 4539 5075
+ 5071 4963
+ 5071 1
+ 4955 5078
= 5077 5079
* 454 1270
+ 5081 8
+ 5081 1
+ 5 5083
= 5082 5084
all 5085
spec 34 4539 903
spec 5086 4498 5087
spec 5080 746 5088
+ 746 4498
+ 4539 5090
+ 848 4955
+ 5071 5092
= 5093 5078
+ 848 1
+ 1 848
= 5095 5096
spec 15 746 903
spec 5097 4498 5098
refl 5091
law 5100
subst 5094 5090 5075 5099 5101
+ 5072 1
+ 5071 5095
= 5103 5104
+ 5081 5
+ 5106 1
= 5107 5082
all 5108
spec 23 4539 903
spec 5109 746 5110
spec 5105 4498 5111
subst 5074 5091 5076 5102 5112
subst 5074 5076 5068 5089 5113
+ 5067 2604
+ 5072 4806
= 5116 5103
refl 5115
law 5118
subst 5117 2604 4498 4995 5119
= 4805 1
+ 746 4539
spec 5097 4539 5098
= 4805 5095
spec 4869 122 4870
refl 4802
law 5126
subst 5124 4459 4539 5125 5127
subst 5121 5122 5067 5123 5128
subst 5062 4802 5067 5129 5064
subst 4808 5115 5070 5120 5130
subst 4808 5070 5068 5114 5131
subst 5069 4803 5068 5132 5064
+ 4498 4539
+ 746 5134
+ 4955 5071
+ 848 5136
= 5137 1
+ 4498 5122
+ 848 5071
+ 4955 5140
= 5141 4963
refl 5139
law 5143
subst 5142 5122 5067 5123 5144
+ 848 4963
+ 4955 5095
= 5146 5147
+ 1041 8
+ 1041 1
+ 5 5150
= 5149 5151
all 5152
spec 34 746 903
spec 5153 4498 5154
spec 5148 4539 5155
subst 5138 5139 5068 5145 5156
= 4789 5095
= 4788 1
* 848 4859
+ 17 137
* 1041 5161
= 5162 1
+ 2604 4459
+ 4806 4804
= 5165 1
+ 4498 4459
+ 4955 4804
= 5168 4963
refl 5167
law 5170
subst 5169 4459 4539 5125 5171
+ 1 4804
= 5165 5173
refl 5164
law 5175
subst 5174 2604 4498 4995 5176
subst 5166 5167 5134 5172 5177
* 1041 25
+ 4806 2627
= 5179 5180
spec 4888 5 4889
spec 5181 122 5182
subst 5163 5164 5134 5178 5183
= 4788 2627
spec 4478 5 4479
refl 4795
law 5187
subst 5185 145 4859 5186 5188
subst 5159 5160 5134 5184 5189
refl 4796
law 5191
subst 5158 4795 5134 5190 5192
subst 4801 5135 5068 5157 5193
subst 4801 5068 4803 5133 5194
subst 4801 4803 4798 5066 5195
mp 4799 4800 5196
intro 5197
mp 4793 4794 5198
intro 5199
mp 4787 903 5200
intro 5201
gen 5202
mp 4429 903 5203
intro 5204
dne 5205
mp 4776 903 5206
intro 5207
gen 5208
mp 4432 903 5209
intro 5210
dne 5211
mp 4768 903 5212
intro 5213
gen 5214
mp 461 903 5215
intro 5216
dne 5217
mp 4761 903 5218
intro 5219
gen 5220
mp 464 903 5221
intro 5222
dne 5223
intro 5224
intro 5225
gen 5226
gen 5227
gen 5228
gen 5229
mp 487 4754 5230
intro 5231
+ 122 156
= 490 5233
imp 5234 89
all 5235
imp 5236 89
= 490 156
imp 5238 89
all 5239
imp 5240 89
+ 137 5
= 457 5242
imp 5243 89
all 5244
imp 5245 89
= 457 137
imp 5247 89
all 5248
imp 5249 89
imp 5246 5250
imp 988 5251
= 1050 18
imp 5253 89
all 5254
imp 5255 89
imp 5256 1054
imp 1207 5257
all 5258
spec 440 122 903
spec 5259 17 5260
spec 5252 158 5261
= 158 158
spec 5239 5 903
refl 158
law 5265
mp 5263 5264 5266
intro 5267
mp 5241 5262 5268
= 341 442
spec 5235 1 903
= 488 1
= 1 5233
refl 442
law 5274
subst 5273 442 443 903 5275
+ 0 488
= 1 5277
= 5277 1
+ 0 1556
spec 3 1556 903
= 5277 2
refl 443
law 5283
subst 5282 341 1556 2087 5284
subst 5279 5280 1556 5281 5285
subst 5278 443 1556 5286 5284
subst 5272 1556 443 5287 2087
subst 5272 443 442 5276 5288
mp 5270 5271 5289
intro 5290
mp 5237 5269 5291
mp 515 903 5292
intro 5293
gen 5294
mp 446 903 5295
intro 5296
dne 5297
mp 423 903 5298
intro 5299
gen 5300
mp 449 903 5301
intro 5302
dne 5303
intro 5304
gen 5305
gen 5306
mp 453 5232 5307
intro 5308
+ 5 17
= 341 5310
imp 5311 89
all 5312
imp 5313 89
= 490 18
imp 5315 89
all 5316
imp 5317 89
imp 5318 1127
imp 984 5319
= 457 18
imp 5321 89
all 5322
imp 5323 89
imp 5324 988
imp 1365 5325
all 5326
spec 435 17 903
spec 5327 1 5328
spec 5320 5 5329
mp 431 5330 903
spec 2896 1 2897
subst 1127 8 13 5332 903
mp 5314 5331 5333
intro 5334
intro 5335
gen 5336
gen 5337
gen 5338
mp 441 5309 5339
intro 5340
+ 122 17
= 490 5342
imp 5343 89
all 5344
+ 137 122
+ 5346 1
= 5347 137
imp 5348 89
all 5349
imp 5350 89
spec 102 137 903
subst 1207 0 17 4015 5352
intro 5353
= 123 0
imp 5355 89
all 5356
imp 5357 89
spec 278 17 903
+ 122 137
+ 5360 1
+ 0 137
= 5361 5362
imp 5363 89
all 5364
imp 5365 89
+ 5242 1
+ 0 5
= 5367 5368
imp 5369 89
all 5370
imp 5371 89
= 138 0
imp 5373 89
all 5374
imp 5375 89
imp 5372 5376
+ 454 5
+ 5378 1
= 5379 18
imp 5380 89
all 5381
imp 5382 89
= 3290 17
imp 5384 89
all 5385
imp 5386 89
imp 5383 5387
all 5388
spec 176 17 903
spec 5389 0 5390
spec 5377 122 5391
= 5347 5362
imp 5393 89
all 5394
imp 5395 89
= 5361 5346
imp 5397 89
all 5398
imp 5399 89
+ 137 454
+ 5401 1
+ 454 137
= 5402 5403
imp 5404 89
all 5405
imp 5406 89
+ 5403 1
= 5408 5
imp 5409 89
all 5410
imp 5411 89
= 5402 5
imp 5413 89
all 5414
imp 5415 89
imp 5412 5416
imp 5407 5417
+ 0 122
+ 454 746
+ 5420 1
= 5421 17
imp 5422 89
all 5423
imp 5424 89
= 5421 5
imp 5426 89
all 5427
imp 5428 89
imp 118 5429
imp 5425 5430
all 5431
+ 17 122
spec 135 5433 903
spec 5432 5342 5434
spec 5418 5419 5435
= 5433 5342
= 5360 1
imp 5438 5416
spec 120 5433 903
spec 5439 5342 5440
= 1 5346
spec 4478 17 4479
refl 5342
law 5444
subst 5442 5342 5433 5443 5445
mp 5437 5441 5446
mp 5400 5436 5447
= 138 5362
imp 5449 89
all 5450
imp 5451 89
= 5408 454
imp 5453 89
all 5454
imp 5455 89
= 3290 5
imp 5457 89
all 5458
imp 5459 89
imp 5460 5412
imp 5456 5461
+ 746 454
+ 5463 1
= 5464 17
imp 5465 89
all 5466
imp 5467 89
= 5464 5
imp 5469 89
all 5470
imp 5471 89
imp 118 5472
imp 5468 5473
all 5474
spec 135 5342 903
spec 5475 122 5476
spec 5462 5419 5477
mp 5351 5478 903
= 122 5419
imp 989 5460
spec 120 122 903
spec 5481 5419 5482
= 1 5362
spec 3 122 903
refl 5419
law 5486
subst 5484 5419 122 5485 5487
mp 5480 5483 5488
mp 5452 5479 5489
mp 5396 5448 5490
mp 5366 5392 5491
mp 5358 5359 5492
mp 334 5354 5493
intro 5494
= 3044 137
imp 5496 89
all 5497
imp 5498 89
= 5347 455
imp 5500 89
all 5501
imp 5502 89
= 5408 1107
imp 5504 89
all 5505
imp 5506 89
+ 1107 1
= 5508 5
imp 5509 89
all 5510
imp 5511 89
imp 5512 5412
imp 5507 5513
spec 5475 490 5476
spec 5514 122 5515
= 5342 490
= 5346 1
imp 5518 5412
spec 120 5342 903
spec 5519 490 5520
= 1 455
refl 490
law 5523
subst 5522 490 5342 903 5524
mp 5517 5521 5525
mp 5503 5516 5526
= 2825 137
imp 5528 89
all 5529
imp 5530 89
= 3044 1233
imp 5532 89
all 5533
imp 5534 89
* 746 122
= 5508 5536
imp 5537 89
all 5538
imp 5539 89
+ 5536 1
= 5541 5
imp 5542 89
all 5543
imp 5544 89
imp 5545 5512
imp 5540 5546
+ 4459 1
= 5548 17
imp 5549 89
all 5550
imp 5551 89
= 5548 5
imp 5553 89
all 5554
imp 5555 89
imp 118 5556
imp 5552 5557
all 5558
spec 135 490 903
spec 5559 488 5560
spec 5547 122 5561
= 3290 454
imp 5563 89
all 5564
imp 5565 89
= 3295 746
imp 5567 89
all 5568
imp 5569 89
= 5508 1821
imp 5571 89
all 5572
imp 5573 89
imp 118 5574
imp 5570 5575
= 5095 848
imp 5577 89
all 5578
imp 5579 89
+ 1332 1
= 5581 2604
imp 5582 89
all 5583
imp 5584 89
imp 118 5585
imp 5580 5586
all 5587
= 5150 122
imp 5589 89
all 5590
imp 5591 89
+ 4806 1
= 5593 158
imp 5594 89
all 5595
imp 5596 89
imp 118 5597
imp 5592 5598
all 5599
all 5600
spec 167 137 903
spec 5601 137 5602
spec 5588 1 5603
spec 5576 5 5604
spec 107 137 903
mp 5566 5605 5606
mp 214 5607 3878
mp 5535 5562 5608
= 488 122
= 1233 1
imp 5611 5545
spec 120 488 903
spec 5612 122 5613
mp 5610 5614 903
mp 5531 5609 5615
mp 5499 5527 5616
mp 5351 5495 5617
mp 1203 903 5618
intro 5619
= 1050 137
imp 5621 89
all 5622
imp 5623 89
spec 5622 1 903
= 2585 5346
+ 1 1821
= 5627 3426
= 1821 137
imp 5628 5629
+ 1 1332
= 5631 13
= 1332 5
imp 5632 5633
all 5634
spec 46 457 903
spec 5635 122 5636
spec 5630 137 5637
= 4129 1
+ 1233 457
+ 5536 1821
= 5641 1
* 454 25
* 746 145
= 5644 1
= 5644 1050
refl 5643
law 5647
subst 5646 25 5 903 5648
subst 5645 455 5346 903 5649
= 1 5644
* 746 123
+ 5536 1050
= 5652 5653
* 848 8
+ 2604 1279
= 5655 5656
all 5657
spec 74 454 903
spec 5658 17 5659
spec 5654 1 5660
subst 5651 5643 5640 5661 5648
subst 5642 5643 5346 5650 5662
= 4129 5627
= 1 5536
refl 1233
law 5666
subst 5665 1233 137 903 5667
refl 2585
law 5669
subst 5664 137 1233 5668 5670
subst 5639 5640 5346 5663 5671
mp 5626 5638 5672
mp 1200 5625 5673
intro 5674
mp 5624 903 5675
intro 5676
gen 5677
mp 117 903 5678
intro 5679
dne 5680
mp 1203 903 5681
intro 5682
mp 210 5620 5683
intro 5684
dne 5685
mp 1203 903 5686
intro 5687
gen 5688
mp 5345 903 5689
intro 5690
dne 5691
mp 984 903 5692
intro 5693
gen 5694
mp 422 903 5695
intro 5696
dne 5697
intro 5698
intro 5699
gen 5700
gen 5701
gen 5702
mp 436 5341 5703
intro 5704
mp 403 903 903
intro 5706
intro 5707
mp 405 903 5708
intro 5709
dne 5710
mp 270 903 903
intro 5712
intro 5713
mp 402 5711 5714
intro 5715
dne 5716
mp 270 903 5717
mp 405 903 4180
intro 5719
dne 5720
mp 393 903 5721
imp 397 393
imp 528 5723
= 70 122
imp 5725 89
all 5726
imp 5727 89
all 5724
imp 5729 89
imp 5728 5730
imp 5731 89
imp 5732 89
imp 980 5733
mp 5732 903 903
intro 5735
intro 5736
mp 5734 903 5737
intro 5738
dne 5739
mp 5729 903 903
intro 5741
intro 5742
mp 5731 5740 5743
intro 5744
dne 5745
spec 5724 1 5746
mp 397 5747 903
mp 393 5748 903
intro 5749
intro 5750
gen 5751
mp 409 5722 5752
intro 5753
mp 412 5718 5754
intro 5755
intro 5756
gen 5757
gen 5758
gen 5759
mp 419 5705 5760
intro 5761
+ 17 51
+ 5763 1
+ 5 51
= 5764 5765
imp 5766 89
all 5767
imp 5768 89
= 5367 18
imp 5770 89
all 5771
imp 5772 89
= 138 17
imp 5774 89
all 5775
imp 5776 89
imp 5773 5777
all 5778
spec 176 5 903
spec 5779 1 5780
spec 174 51 5781
= 179 5765
imp 5783 89
all 5784
imp 5785 89
= 5764 178
imp 5787 89
all 5788
imp 5789 89
+ 122 51
+ 5791 1
= 5792 297
imp 5793 89
all 5794
imp 5795 89
= 5792 5
imp 5797 89
all 5798
imp 5799 89
imp 2347 5800
imp 5796 5801
+ 1 51
+ 137 51
+ 5804 1
= 5805 17
imp 5806 89
all 5807
imp 5808 89
= 5805 5
imp 5810 89
all 5811
imp 5812 89
imp 118 5813
imp 5809 5814
all 5815
spec 135 5765 903
spec 5816 6 5817
spec 5802 5803 5818
= 5765 6
= 5763 1
imp 5821 5800
spec 120 5765 903
spec 5822 6 5823
+ 51 5
= 1 178
= 178 1
spec 2896 51 2897
= 1 5763
s 4394
+ 17 0
s 5831
= 5832 203
refl 5830
law 5834
subst 5833 4394 5 4396 5835
addS 5 0
law 5837
subst 5821 5830 6 5836 5838
refl 5765
law 5840
subst 5829 5765 6 5839 5841
subst 5827 5765 5825 5828 5842
refl 6
law 5844
subst 5826 6 5825 5843 5845
subst 5821 5825 6 5846 5828
mp 5820 5824 5847
mp 5790 5819 5848
= 7 5765
imp 5850 89
all 5851
imp 5852 89
imp 196 2347
imp 3311 5854
= 589 17
imp 5856 89
all 5857
imp 5858 89
imp 118 3246
imp 5859 5860
all 5861
spec 135 6 903
spec 5862 203 5863
spec 5855 5803 5864
mp 183 5865 903
= 203 5803
= 6 1
imp 5868 196
spec 120 203 903
spec 5869 5803 5870
= 1 5765
spec 15 1 903
spec 14 51 5873
refl 5803
law 5875
subst 5872 5803 241 5874 5876
= 5765 1
+ 1 0
s 5879
= 5830 203
add0 1
law 5882
refl 5880
law 5884
subst 5881 5879 1 5883 5885
addS 1 0
law 5887
subst 5878 5880 203 5886 5888
subst 5872 5803 203 5889 5876
subst 5868 5803 241 5874 5890
subst 5868 241 5803 5877 5891
mp 5867 5871 5892
mp 5853 5866 5893
mp 5786 5849 5894
mp 5769 5782 5895
intro 5896
gen 5897
gen 5898
mp 389 5762 5899
intro 5900
imp 353 89
all 5902
imp 5903 89
imp 2817 89
all 5905
imp 5906 89
spec 5905 1 903
imp 562 2817
imp 629 2848
all 5910
imp 2944 2875
all 5912
all 5913
spec 357 122 903
spec 5914 17 5915
spec 5911 5 5916
spec 5909 1 5917
mp 324 5918 903
mp 353 5908 5919
intro 5920
mp 5907 903 5921
intro 5922
gen 5923
mp 326 903 5924
intro 5925
dne 5926
mp 5904 903 5927
intro 5928
gen 5929
mp 329 3915 5930
intro 5931
dne 5932
mp 384 903 5933
intro 5934
= 5 5
imp 201 5936
+ 59 17
= 5938 17
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 196 5943
imp 5944 89
imp 245 5945
imp 5946 89
imp 5937 5947
imp 5948 89
spec 382 5 903
intro 1921
mp 5937 903 5951
mp 5946 5952 3982
intro 5953
mp 5949 5950 5954
intro 5955
mp 384 903 5956
intro 5957
mp 202 5935 5958
intro 5959
dne 5960
gen 5961
gen 5962
mp 386 5901 5963
intro 5964
mp 336 903 4019
mp 319 903 4010
spec 344 5 903
mp 323 903 2959
intro 5969
dne 5970
mp 321 5968 5971
intro 5972
mp 346 5967 5973
intro 5974
intro 5975
mp 350 5966 5976
intro 5977
intro 5978
gen 5979
gen 5980
gen 5981
gen 5982
mp 358 5965 5983
intro 5984
spec 290 1 903
mp 245 5986 903
imp 2720 89
all 5988
imp 5989 89
imp 2733 89
all 5991
imp 5992 89
subst 360 5 203 903 1921
= 7 178
imp 5995 89
all 5996
imp 5997 89
+ 3327 5
= 5999 137
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 6005 89
imp 6006 89
all 6007
spec 314 1 903
spec 313 17 6009
+ 3339 1
= 6011 454
imp 6012 89
imp 2327 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
= 7 590
imp 6022 89
all 6023
imp 6024 89
+ 595 1
= 6026 746
imp 6027 89
imp 6025 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
spec 6034 1 903
= 179 297
imp 6038 89
all 6039
imp 6040 89
imp 6041 6001
imp 6042 89
spec 6016 5 903
mp 6041 903 903
mp 6000 6045 903
intro 6046
mp 6043 6044 6047
intro 6048
mp 6018 6037 6049
intro 6050
mp 6036 903 6051
intro 6052
gen 6053
mp 6002 903 6054
intro 6055
dne 6056
intro 6057
mp 6003 903 903
intro 6059
intro 6060
mp 6005 903 6061
intro 6062
dne 6063
mp 6003 6058 6064
intro 6065
mp 5998 903 903
intro 6067
intro 6068
mp 6005 903 6069
intro 6070
dne 6071
mp 5998 6066 6072
intro 6073
mp 6006 6074 903
mp 6021 903 6075
intro 6076
gen 6077
mp 6008 6010 6078
intro 6079
dne 6080
subst 5993 203 5 5994 6081
mp 5990 903 6082
intro 6083
gen 6084
mp 206 5987 6085
intro 6086
dne 6087
intro 6088
gen 6089
gen 6090
mp 333 5985 6091
intro 6092
= 303 178
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 301 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 313 6103
all 6104
= 5999 0
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 5998 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
ind 313
+ 58 0
= 6117 0
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 295 6122
imp 6123 89
spec 6113 0 903
spec 295 1 903
mp 295 903 6126
* 203 0
+ 6128 0
= 6129 0
spec 6119 0 903
* 6 0
+ 6132 0
= 6133 1
mul0 203
law 6135
add0 6128
law 6137
subst 6134 6128 0 6136 6138
mp 6130 6131 6139
intro 6140
mp 6121 6127 6141
intro 6142
mp 6124 6125 6143
intro 6144
mp 6115 6116 6145
+ 598 5
= 6147 297
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 2327 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
mp 307 903 903
intro 6158
intro 6159
mp 309 903 6160
intro 6161
dne 6162
* 590 1
+ 6164 5
= 6165 588
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6025 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
= 6 297
imp 6176 89
s 178
+ 6178 1
= 6179 588
imp 6180 89
all 6181
imp 6182 89
+ 598 178
= 6184 297
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
spec 6173 6 903
= 179 588
imp 6193 89
all 6194
imp 6195 89
imp 5827 89
s 297
+ 6198 1
= 6199 5
imp 6200 89
all 6201
imp 6202 89
imp 6197 6203
imp 2347 6204
spec 220 6 903
spec 6205 297 6206
mp 6196 6207 903
mp 6177 6208 903
mp 6183 903 6209
+ 302 6
= 6211 178
spec 6186 1 903
+ 595 178
= 6214 1
s 303
+ 595 17
s 6217
= 6218 203
refl 6216
law 6220
subst 6219 303 17 903 6221
addS 302 5
law 6223
subst 6215 6216 178 6222 6224
mp 6212 6213 6225
intro 6226
mp 6188 6210 6227
intro 6228
mp 6191 6192 6229
intro 6230
mp 6175 903 6231
intro 6232
+ 598 0
= 6234 297
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 3242 6239
imp 6240 89
spec 6173 0 903
spec 295 122 903
mp 3242 903 6243
* 297 203
+ 6245 0
= 6246 178
spec 6236 203 903
+ 3757 0
= 6249 1
+ 302 297
= 3600 1
+ 64 1
+ 64 178
= 6253 6254
= 1 588
subst 5826 6 297 903 5845
refl 297
law 6258
subst 6256 297 6 6257 6259
+ 58 6
refl 6261
law 6262
subst 6255 6 297 6260 6263
subst 6252 6211 178 6225 6264
mulS 297 1
law 6266
add0 6245
law 6268
subst 6250 6245 6251 6267 6269
subst 6250 6251 178 6265 6270
mp 6247 6248 6271
intro 6272
mp 6238 6244 6273
intro 6274
mp 6241 6242 6275
intro 6276
mp 6175 903 6277
intro 6278
mp 6177 6233 6279
intro 6280
dne 6281
mp 6175 903 6282
intro 6283
gen 6284
mp 306 6163 6285
intro 6286
dne 6287
intro 6288
mp 301 903 903
intro 6290
intro 6291
mp 309 903 6292
intro 6293
dne 6294
mp 301 6289 6295
mp 6157 903 6296
intro 6297
gen 6298
mp 312 903 6299
intro 6300
dne 6301
intro 6302
gen 6303
mp 6105 6146 6304
gen 6305
mp 315 6093 6306
intro 6307
gen 4006
mp 296 6308 6309
intro 6310
spec 208 1 903
mp 202 6312 3980
intro 6313
gen 6314
mp 291 6311 6315
intro 6316
mp 102 903 964
mp 92 903 962
intro 903
intro 6320
gen 6321
mp 282 6319 6322
intro 6323
mp 285 6318 6324
intro 6325
gen 6326
mp 289 6317 6327
intro 6328
spec 224 1 903
spec 223 0 6330
mp 277 6331 903
mp 112 6332 3909
intro 6333
gen 6334
mp 279 6329 6335
intro 6336
imp 3874 631
imp 131 6338
spec 224 5 903
spec 6339 1 6340
imp 202 131
imp 431 6342
spec 259 5 903
spec 6343 1 6344
mp 256 6345 903
mp 202 6346 903
mp 118 6341 6347
spec 259 1 903
spec 258 5 6349
mp 270 6350 903
mp 1658 6351 903
mp 214 6348 6352
mp 114 903 6353
intro 6354
subst 114 0 5 1922 903
intro 6356
= 48 17
imp 6358 89
all 6359
imp 6360 89
spec 265 5 903
subst 393 1 0 903 903
mp 6361 6362 6363
mp 359 6357 6364
subst 2285 1 5 6365 3884
mp 114 903 6366
intro 6367
mp 202 6355 6368
intro 6369
dne 6370
mp 114 903 6371
intro 6372
subst 631 0 1 3978 903
intro 6374
spec 265 1 903
subst 270 5 0 903 903
mp 264 6376 6377
mp 201 6375 6378
mp 114 903 6379
intro 6380
mp 1658 6373 6381
intro 6382
dne 6383
intro 6384
intro 6385
gen 6386
gen 6387
mp 274 6337 6388
intro 6389
spec 49 1 903
= 1 2976
refl 48
law 6393
subst 6392 48 5 903 6394
subst 631 48 0 6391 6395
mp 359 903 6396
intro 6397
gen 6398
mp 263 903 6399
intro 6400
dne 6401
intro 6402
gen 6403
mp 266 6390 6404
intro 6405
= 2713 17
imp 6407 89
all 6408
imp 6409 89
= 123 158
imp 6411 89
all 6412
imp 6413 89
= 138 156
imp 6415 89
all 6416
imp 6417 89
= 157 5
imp 6419 89
all 6420
imp 6421 89
imp 6422 2337
imp 6418 6423
imp 118 5460
imp 5387 6425
all 6426
spec 135 17 903
spec 6427 70 6428
spec 6424 5 6429
= 138 488
imp 6431 89
all 6432
imp 6433 89
imp 245 6434
spec 251 17 903
spec 6435 1 6436
mp 245 6437 3914
mp 6414 6430 6438
imp 4379 6422
spec 120 70 903
spec 6440 5 6441
mp 253 6442 903
mp 6410 6439 6443
intro 6444
= 158 341
subst 6446 1 0 903 1561
subst 4379 2753 0 2769 6447
subst 631 70 0 6448 4392
mp 359 903 6449
intro 6450
mp 202 6445 6451
mp 127 903 6452
intro 6453
gen 6454
mp 255 903 6455
intro 6456
dne 6457
intro 6458
intro 6459
gen 6460
gen 6461
mp 260 6406 6462
intro 6463
+ 1473 1
= 6465 69
imp 6466 89
all 6467
imp 6468 89
= 25 1473
imp 6470 89
all 6471
imp 6472 89
* 122 51
= 123 6474
imp 6475 89
all 6476
imp 6477 89
+ 6474 1
= 6479 5
imp 6480 89
all 6481
imp 6482 89
imp 6483 131
imp 6478 6484
imp 118 2337
imp 5777 6486
all 6487
* 5 51
spec 135 5 903
spec 6488 6489 6490
spec 6485 59 6491
= 5 6489
spec 3880 6489 3881
= 1 1473
spec 53 5 903
refl 6489
law 6497
subst 6495 6489 5 6496 6498
mp 6493 6494 6499
mp 6473 6492 6500
= 6479 158
imp 6502 89
all 6503
imp 6504 89
imp 245 6505
imp 2207 6506
= 138 137
imp 6508 89
all 6509
imp 6510 89
= 157 488
imp 6512 89
all 6513
imp 6514 89
imp 118 6515
imp 6511 6516
all 6517
= 2825 158
imp 6519 89
all 6520
imp 6521 89
imp 118 6522
imp 3294 6523
all 6524
all 6525
spec 167 5 903
spec 6526 5 6527
spec 6518 51 6528
spec 6507 1 6529
mp 2203 6530 2229
mp 245 6531 903
mp 6469 6501 6532
intro 6533
gen 6534
gen 6535
mp 252 6464 6536
intro 6537
imp 127 89
= 231 230
= 123 137
imp 6541 89
all 6542
imp 6543 89
= 230 1174
imp 6545 2403
imp 6544 6546
imp 1175 630
imp 5777 6548
all 6549
spec 236 5 903
spec 6550 17 6551
spec 6547 1 6552
imp 2337 89
imp 6554 2310
spec 216 17 903
spec 6555 5 6556
mp 6539 6557 903
mp 708 6553 6558
* 122 6
= 1 6560
refl 230
law 6562
subst 6561 230 231 903 6563
mp 6540 6559 6564
subst 360 5 17 6565 1921
mp 37 903 6566
intro 6567
= 1174 230
= 122 17
imp 6569 6570
imp 142 6571
= 1176 231
imp 6573 3049
imp 5387 6574
all 6575
spec 236 17 903
spec 6576 5 6577
spec 6572 1 6578
mp 127 6579 903
mp 232 6580 903
mp 37 903 6581
intro 6582
mp 6539 6568 6583
intro 6584
dne 6585
intro 6586
gen 6587
gen 6588
gen 6589
mp 240 6538 6590
intro 6591
* 1 6
= 6593 0
= 137 138
+ 137 0
= 1 6596
refl 2764
law 6598
subst 6597 2764 122 2766 6599
subst 6595 0 1 3978 6600
subst 989 123 17 903 6601
intro 6602
= 6253 0
+ 1595 1
= 6605 0
imp 6606 201
spec 228 64 903
spec 6607 1 6608
+ 1595 5
= 6610 1
* 5 178
= 1 6612
mulS 1 5
law 6614
refl 6593
law 6616
subst 6613 6593 6253 6615 6617
subst 6611 6593 0 903 6618
mp 6604 6609 6619
mp 201 6603 6620
intro 6621
+ 6560 6593
+ 6560 0
= 6623 6624
+ 1 6612
= 6626 5879
= 6612 0
imp 6627 6628
* 17 297
+ 1 6630
= 6631 13
= 6630 5
imp 6632 6633
all 6634
spec 46 6593 903
spec 6635 0 6636
spec 6629 6560 6637
* 137 178
+ 6639 6612
= 6640 1
* 123 6
* 5242 178
= 6643 1
* 17 6
* 122 178
= 6646 1
+ 6639 0
= 1 6648
add0 6560
law 6650
refl 6624
law 6652
subst 6649 6624 6560 6651 6653
= 1 6639
refl 6560
law 6656
subst 6655 6560 6645 903 6657
subst 6647 6560 6624 6654 6658
* 1 178
= 6643 6660
refl 6642
law 6662
subst 6661 123 17 903 6663
subst 6644 6645 6624 6659 6664
+ 1706 122
+ 64 6666
+ 1 6667
= 1 6643
* 4894 5825
+ 5 137
+ 51 17
* 6671 6672
= 6673 1
+ 1 64
+ 6675 6666
+ 5 1595
+ 6677 1
+ 5 6605
= 6678 6679
spec 23 1 903
spec 22 64 6681
spec 6680 6666 6682
* 1 5825
* 122 5825
+ 6684 6685
* 5 6672
* 137 6672
+ 6687 6688
= 6689 1
+ 6675 6685
+ 6677 6688
= 6692 6678
= 6688 1
+ 122 1706
spec 4478 1706 4479
+ 6474 158
+ 1501 156
= 6698 1
+ 122 158
+ 137 156
= 6701 138
refl 6700
law 6703
subst 6702 158 1706 1994 6704
+ 1 156
= 6698 6706
spec 53 122 903
refl 6697
law 6709
subst 6707 6474 122 6708 6710
subst 6699 6700 6695 6705 6711
* 137 241
+ 1501 490
= 6713 6714
* 454 8
+ 455 457
= 6716 6717
all 6718
spec 74 122 903
spec 6719 51 6720
spec 6715 5 6721
subst 6694 6697 6695 6712 6722
subst 6694 6695 6666 6696 6723
refl 6691
law 6725
subst 6693 6685 6666 6724 6726
+ 1 6688
= 6689 6728
= 6687 1
+ 52 64
+ 6489 1595
+ 1 1595
= 6732 6733
spec 53 1 903
refl 6731
law 6736
subst 6734 52 1 6735 6737
* 5 241
+ 6489 59
= 6739 6740
spec 74 1 903
spec 73 51 6742
spec 6741 5 6743
subst 6730 6731 6675 6738 6744
refl 6686
law 6746
subst 6729 6684 6675 6745 6747
subst 6690 6691 6676 6727 6748
* 6671 1
+ 59 490
= 6750 6751
spec 80 1 903
spec 79 122 6753
spec 6752 5825 6754
subst 6674 6686 6676 6749 6755
subst 6674 6676 6668 6683 6756
* 4894 6
* 6671 178
= 6759 6750
refl 6758
law 6761
subst 6760 6 5825 5843 6762
spec 4478 1 4479
subst 6661 123 4894 6764 6663
subst 6644 6758 6670 6763 6765
subst 6644 6670 6668 6757 6766
subst 6669 6642 6668 6767 6663
+ 6666 6675
+ 765 137
+ 6770 6677
= 6771 1
+ 64 122
+ 1 6773
+ 1706 6774
+ 1595 137
+ 5 6776
+ 765 6777
= 6778 1
+ 1706 6773
+ 1 6780
+ 765 6776
+ 5 6782
= 6783 8
+ 765 6605
+ 765 1
+ 1595 6786
= 6785 6787
+ 1664 8
+ 1664 1
+ 5 6790
= 6789 6791
all 6792
spec 34 1706 903
spec 6793 64 6794
spec 6788 122 6795
refl 6781
law 6797
subst 6784 6780 6667 6796 6798
+ 765 8
+ 5 6786
= 6800 6801
spec 6793 1 6794
spec 6802 6773 6803
subst 6779 6781 6668 6799 6804
+ 122 6675
+ 1706 6806
+ 137 6677
+ 765 6808
= 6809 6786
= 6808 1
+ 122 64
+ 1 6812
+ 137 1595
+ 5 6814
= 6815 8
spec 4478 64 4479
refl 6813
law 6818
subst 6816 6812 6773 6817 6819
+ 137 8
+ 5 138
= 6821 6822
+ 454 8
+ 5 3290
= 6824 6825
all 6826
spec 34 122 903
spec 6827 1 6828
spec 6823 64 6829
subst 6811 6813 6774 6820 6830
refl 6807
law 6832
subst 6810 6806 6774 6831 6833
+ 6770 1
+ 765 138
= 6835 6836
+ 1664 5
+ 6838 1
= 6839 6789
all 6840
spec 23 1706 903
spec 6841 122 6842
spec 6837 6675 6843
subst 6772 6807 6775 6834 6844
subst 6772 6775 6668 6805 6845
+ 6666 6593
+ 6770 6612
= 6848 6835
= 6612 1
= 6612 59
subst 6851 6 5825 5843 6617
subst 6850 6684 6675 6745 6852
refl 6847
law 6854
subst 6849 6593 6675 6853 6855
= 6640 6626
= 6639 1
= 6639 490
subst 6859 6 5825 5843 6657
subst 6858 6685 6666 6724 6860
refl 6623
law 6862
subst 6857 6560 6666 6861 6863
subst 6641 6847 6769 6856 6864
subst 6641 6769 6668 6846 6865
subst 6641 6668 6642 6768 6866
subst 6641 6642 6624 6665 6867
mp 6625 6638 6868
mp 6594 6622 6869
mp 6570 903 6870
intro 6871
gen 6872
mp 126 903 6873
intro 6874
dne 6875
intro 6876
intro 6877
gen 6878
gen 6879
gen 6880
mp 237 6592 6881
intro 6882
+ 5 203
= 6884 0
= 203 0
imp 6885 6886
imp 227 6887
all 6888
= 5879 0
imp 6890 3956
ind 227
mp 6891 6892 3972
= 9 0
nz 8
law 6895
s 18
= 6897 1
+ 17 6
= 1 6899
addS 5 1
law 6901
refl 6884
law 6903
subst 6900 6884 9 6902 6904
subst 6898 6884 0 903 6905
mp 6894 6896 6906
intro 6907
dne 6908
intro 6909
intro 6910
gen 6911
mp 6889 6893 6912
gen 6913
mp 229 6883 6914
intro 6915
= 179 17
imp 6917 89
all 6918
imp 6919 89
spec 191 5 903
spec 5862 1 5863
spec 2349 5 6922
imp 632 2347
imp 131 6924
spec 220 5 903
spec 6925 1 6926
mp 118 6927 903
mp 197 6928 903
mp 196 6923 6929
mp 214 6930 903
mp 6920 6921 6931
intro 6932
dne 6933
intro 6934
intro 6935
gen 6936
gen 6937
mp 225 6916 6938
intro 6939
mp 202 6312 903
= 589 122
imp 6942 89
all 6943
imp 6944 89
spec 6943 1 903
+ 588 5
= 6947 1
= 1 143
refl 145
law 6950
subst 6949 145 17 903 6951
subst 335 17 145 6952 4014
= 6947 138
+ 51 4894
+ 122 203
+ 137 6
= 1 6957
= 6957 1
+ 122 241
+ 137 5825
= 6961 1
+ 51 123
+ 51 5242
= 6964 241
refl 6963
law 6966
subst 6965 123 4894 6764 6967
+ 137 241
+ 51 138
= 6969 6970
spec 6827 51 6828
spec 6971 1 6972
subst 6962 6963 6955 6968 6973
= 6957 138
refl 6956
law 6976
subst 6975 203 241 5891 6977
subst 6959 6960 6955 6974 6978
subst 6958 6956 6955 6979 6977
+ 51 122
+ 6981 1
+ 51 137
+ 6983 5
= 6984 1
+ 6983 1
= 6986 6970
+ 5825 1
+ 51 8
= 6988 6989
all 6990
spec 23 51 903
spec 6991 122 6992
spec 6987 1 6993
subst 6985 6963 6955 6968 6994
= 6947 13
= 588 1
spec 4478 51 4479
= 1 5804
= 5804 1
s 2764
s 6596
= 7002 203
refl 7001
law 7004
subst 7003 2764 122 2766 7005
addS 122 0
law 7007
subst 7000 7001 297 7006 7008
refl 5791
law 7010
subst 6999 5791 297 7009 7011
subst 6997 5791 6981 6998 7012
refl 610
law 7014
subst 6996 297 6981 7013 7015
subst 6948 6982 6955 6995 7016
subst 6948 6955 6956 6980 7017
subst 6954 203 5 5994 7018
subst 6948 145 17 6953 7019
mp 2340 6946 7020
intro 7021
mp 6945 903 7022
intro 7023
gen 7024
mp 206 6941 7025
intro 7026
dne 7027
mp 2343 903 7028
intro 7029
= 122 123
= 1 2764
add0 17
law 7033
refl 5831
law 7035
subst 7032 5831 17 7034 7036
subst 7031 0 1 3978 7037
subst 3023 25 5 903 7038
mp 37 903 7039
intro 7040
dne 7041
mp 2343 903 7042
intro 7043
mp 202 7030 7044
intro 7045
dne 7046
mp 2343 903 7047
intro 7048
gen 7049
mp 117 903 7050
intro 7051
dne 7052
intro 7053
intro 7054
gen 7055
gen 7056
mp 221 6940 7057
intro 7058
imp 196 89
= 8 178
imp 7061 89
all 7062
imp 7063 89
imp 7060 7064
all 7065
imp 216 7066
all 7067
imp 112 89
imp 7069 277
all 7070
ind 216
mp 112 903 3909
intro 7073
dne 7074
intro 7075
gen 7076
mp 7071 7072 7077
= 8 588
imp 7079 89
all 7080
imp 7081 89
spec 185 1 903
spec 184 17 7083
spec 6555 1 903
imp 2337 3273
spec 185 17 903
spec 7086 1 7087
mp 131 7088 903
subst 3246 203 5 5994 7089
mp 2343 903 7090
intro 7091
mp 3870 7085 7092
mp 3874 7084 7093
subst 7082 203 5 5994 7094
mp 2238 903 7095
intro 7096
gen 7097
mp 206 6941 7098
intro 7099
dne 7100
mp 7064 903 7101
intro 7102
= 8 297
imp 7104 89
all 7105
imp 7106 89
spec 112 6 903
subst 7107 0 1 3978 7108
mp 7064 903 7109
intro 7110
mp 202 7103 7111
intro 7112
dne 7113
intro 7114
gen 7115
intro 7116
gen 7117
mp 7068 7078 7118
mp 217 7059 7119
intro 7120
imp 6886 89
= 6 203
imp 7123 89
all 7124
imp 7125 89
imp 7122 7126
imp 208 7127
all 7128
imp 3956 89
= 0 203
imp 7131 89
all 7132
imp 7133 89
imp 7130 7134
ind 208
mp 3956 903 2375
intro 7137
dne 7138
intro 7139
mp 7135 7136 7140
= 203 203
spec 7124 1 903
refl 203
law 7144
mp 7142 7143 7145
intro 7146
intro 7147
intro 7148
gen 7149
mp 7129 7141 7150
mp 209 7121 7151
intro 7152
mp 196 6923 903
spec 120 1 903
spec 119 5 7155
subst 360 5 1 903 1921
mp 2285 7156 7157
mp 214 7154 7158
mp 6920 6921 7159
intro 7160
intro 7161
gen 7162
gen 7163
mp 200 7153 7164
intro 7165
nz 1
law 7167
= 6884 4394
+ 1 6
= 7170 5879
= 6 0
imp 7171 7172
+ 1 178
= 7174 13
= 178 5
imp 7175 7176
all 7177
spec 46 203 903
spec 7178 0 7179
spec 7173 5 7180
= 6899 1
+ 178 5
= 7183 1
= 1 5831
refl 4394
law 7186
subst 7185 4394 5 4396 7187
subst 7184 5 4394 7188 903
+ 51 13
= 1 7183
+ 6672 5
= 7192 1
+ 51 18
= 7194 241
refl 6989
law 7196
subst 7195 8 13 5332 7197
+ 6672 1
+ 51 25
= 7199 7200
spec 6991 5 6992
spec 7201 1 7202
subst 7193 6989 7190 7198 7203
= 7183 13
refl 7
law 7206
subst 7205 6 5825 5843 7207
subst 7184 6988 7190 7204 7208
subst 7191 7 7190 7209 7207
+ 5 241
+ 17 5825
= 7212 1
+ 17 241
= 7214 7200
+ 122 8
+ 5 123
= 7216 7217
all 7218
spec 34 5 903
spec 7219 51 7220
spec 7215 1 7221
subst 7213 6989 7190 7198 7222
= 6899 25
subst 7224 203 241 5891 6904
subst 7182 7211 7190 7223 7225
subst 7182 7190 7 7210 7226
subst 7182 7 4394 7189 7227
mp 7169 7181 7228
mp 6886 7168 7229
mp 89 903 7230
intro 7231
gen 7232
mp 189 903 7233
intro 7234
dne 7235
intro 7236
gen 7237
mp 192 7166 7238
intro 7239
spec 3309 1 903
+ 297 5
= 7242 203
= 1 145
refl 25
law 7245
subst 7244 25 5 903 7246
subst 360 5 25 7247 1921
= 7242 1
+ 51 42
s 25
s 145
= 1 7252
= 7252 1
+ 42 51
+ 4859 51
= 7256 1
+ 1 6672
= 7211 6989
spec 34 1 903
spec 33 51 7260
spec 7259 17 7261
+ 1 5763
+ 5 5791
= 7264 8
spec 4895 51 4896
refl 7263
law 7267
subst 7265 5763 6672 7266 7268
+ 4859 1
= 7270 7217
spec 22 17 6681
spec 7271 51 7272
subst 7257 7263 7258 7269 7273
subst 7257 7258 7250 7262 7274
s 42
= 1 7256
+ 42 0
s 7278
+ 4859 0
s 7280
= 7281 203
add0 42
law 7283
refl 7279
law 7285
subst 7282 7278 42 7284 7286
addS 42 0
law 7288
subst 7257 7279 7276 7287 7289
refl 7255
law 7291
subst 7277 7255 7276 7290 7292
= 7252 203
refl 7251
law 7295
subst 7294 25 42 4897 7296
subst 7254 7276 7255 7293 7297
subst 7254 7255 7250 7275 7298
subst 7253 7251 7250 7299 7296
+ 6981 5
= 7301 1
+ 51 145
= 7303 241
refl 7200
law 7305
subst 7304 25 42 4897 7306
= 6982 6963
spec 6991 17 6992
spec 7308 1 7309
subst 7302 7200 7250 7307 7310
= 7242 13
= 297 1
= 1 5791
= 5791 1
= 7001 203
refl 5832
law 7317
subst 7316 5831 17 7034 7318
addS 17 0
law 7320
subst 7315 5832 178 7319 7321
refl 5763
law 7323
subst 7314 5763 178 7322 7324
subst 7313 5763 6672 7266 7325
refl 179
law 7327
subst 7312 178 6672 7326 7328
subst 7249 7199 7250 7311 7329
subst 7249 7250 7251 7300 7330
subst 7243 25 5 7248 7331
mp 180 7241 7332
intro 7333
mp 3311 903 7334
intro 7335
gen 7336
mp 117 903 7337
intro 7338
dne 7339
intro 7340
gen 7341
gen 7342
mp 186 7240 7343
intro 7344
spec 140 1 903
+ 123 5
= 7347 18
= 5367 123
= 5242 122
imp 7349 7350
+ 454 17
+ 7352 1
= 7353 8
= 7352 5
imp 7354 7355
all 7356
spec 40 123 903
spec 7357 17 7358
spec 7351 5 7359
+ 5242 17
= 7361 1
+ 1 4859
+ 143 5
= 1 7364
= 7364 1
+ 5161 5
= 7367 1
+ 5 4894
spec 7219 1 7220
spec 32 122 7370
+ 17 5242
= 7372 25
refl 7217
law 7374
subst 7373 123 4894 6764 7375
+ 5161 1
+ 17 138
= 7377 7378
= 169 7216
all 7380
spec 23 5 903
spec 7381 122 7382
spec 7379 1 7383
subst 7368 7217 7369 7376 7384
subst 7368 7369 7363 7371 7385
= 7364 13
refl 169
law 7388
subst 7387 145 4859 5186 7389
subst 7366 7270 7363 7386 7390
subst 7365 169 7363 7391 7389
+ 4894 5
+ 6671 17
= 7394 1
+ 1 145
+ 5 143
= 7397 8
refl 7396
law 7399
subst 7398 145 4859 5186 7400
+ 6671 1
= 7402 6822
spec 22 122 6681
spec 7403 5 7404
subst 7395 7396 7363 7401 7405
= 7361 42
refl 7347
law 7408
subst 7407 123 4894 6764 7409
subst 7362 7393 7363 7406 7410
subst 7362 7363 169 7392 7411
subst 7362 169 18 903 7412
mp 7348 7360 7413
mp 124 7346 7414
intro 7415
mp 142 903 7416
intro 7417
gen 7418
mp 172 903 7419
intro 7420
dne 7421
intro 7422
gen 7423
gen 7424
gen 7425
mp 177 7345 7426
intro 7427
+ 1952 1
= 7429 156
imp 7430 89
all 7431
imp 7432 89
* 746 137
+ 7434 1
= 7435 1952
imp 7436 89
all 7437
imp 7438 89
+ 1706 490
+ 1952 7440
= 7441 156
spec 7437 7440 903
+ 765 64
+ 7434 7444
= 7445 1556
+ 746 17
= 1 7447
refl 5378
law 7449
subst 7448 5378 137 903 7450
subst 1199 137 5378 7451 1396
* 7447 5
+ 765 7453
+ 7434 7454
* 7447 1
= 7455 7456
= 1 5242
refl 123
law 7459
subst 7458 123 17 903 7460
subst 335 17 123 7461 4014
= 7455 1
+ 1706 1664
+ 1194 7464
+ 64 7465
* 5378 123
* 7447 5242
= 1 7468
= 7468 1
+ 5 454
* 7471 4894
+ 17 746
* 7473 6671
= 7474 1
+ 64 1706
+ 1194 1664
+ 7476 7477
+ 1595 765
+ 4610 1674
+ 7479 7480
= 7481 1
+ 1706 7477
+ 64 7483
+ 765 7480
+ 1595 7485
= 7486 6605
+ 4610 1
+ 765 7488
+ 4610 6786
= 7489 7490
spec 6793 1194 6794
spec 7491 1664 7492
refl 7484
law 7494
subst 7487 7483 7465 7493 7495
+ 7479 1
= 7497 6787
+ 770 5
+ 7499 1
+ 770 8
= 7500 7501
all 7502
spec 23 64 903
spec 7503 1706 7504
spec 7498 7477 7505
subst 7482 7484 7466 7496 7506
* 5 4894
* 454 4894
+ 7508 7509
* 17 6671
* 746 6671
+ 7511 7512
= 7513 1
+ 7476 7509
+ 7479 7512
= 7516 7497
= 7512 1
+ 457 1952
+ 1821 7434
= 7520 1
+ 1194 1952
+ 4610 7434
= 7523 7488
= 1050 4496
spec 66 454 903
spec 7525 122 7526
refl 7522
law 7528
subst 7524 1952 1664 7527 7529
+ 1 7434
= 7520 7531
spec 7525 1 7526
refl 7519
law 7534
subst 7532 457 1194 7533 7535
subst 7521 7522 7477 7530 7536
* 746 8
+ 1821 1050
= 7538 7539
spec 5658 1 5659
spec 7540 122 7541
subst 7518 7519 7477 7537 7542
refl 7515
law 7544
subst 7517 7509 7477 7543 7545
+ 1 7512
= 7513 7547
= 7511 1
+ 59 1706
+ 69 765
+ 1 765
= 7551 7552
refl 7550
law 7554
subst 7553 59 64 939 7555
* 122 8
+ 158 341
= 7557 7558
all 7559
spec 74 5 903
spec 7560 1 7561
spec 72 122 7562
subst 7549 7550 7476 7556 7563
refl 7510
law 7565
subst 7548 7508 7476 7564 7566
subst 7514 7515 7478 7546 7567
* 7473 1
+ 70 1050
= 7569 7570
* 145 1
+ 341 59
= 7572 7573
all 7574
spec 80 5 903
spec 7575 454 7576
spec 7571 4894 7577
subst 7475 7510 7478 7568 7578
subst 7475 7478 7466 7507 7579
* 7471 123
* 7473 5242
= 7582 7569
refl 7581
law 7584
subst 7583 123 4894 6764 7585
* 1 5242
= 7468 7587
spec 4966 5 4967
refl 7467
law 7590
subst 7588 5378 7471 7589 7591
subst 7470 7581 7472 7586 7592
subst 7470 7472 7466 7580 7593
subst 7469 7467 7466 7594 7591
+ 1194 1706
+ 64 7596
+ 1664 7597
+ 4610 765
+ 1595 7599
+ 1674 7600
= 7601 1
+ 1664 7596
+ 64 7603
+ 1674 7599
+ 1595 7605
= 7606 6605
= 7605 1
+ 1664 1706
+ 1194 7609
+ 1674 765
+ 4610 7611
= 7612 7488
+ 1674 1
+ 1 1674
= 7614 7615
spec 15 1664 903
spec 7616 1706 7617
refl 7610
law 7619
subst 7613 7609 7464 7618 7620
+ 1674 7488
+ 4610 7614
= 7622 7623
+ 1772 8
+ 1772 1
+ 5 7626
= 7625 7627
all 7628
spec 34 1664 903
spec 7629 1194 7630
spec 7624 1706 7631
subst 7608 7610 7465 7621 7632
refl 7604
law 7634
subst 7607 7603 7465 7633 7635
+ 1674 6605
+ 1595 7614
= 7637 7638
spec 7629 64 7630
spec 7639 7596 7640
subst 7602 7604 7466 7636 7641
* 5378 1
+ 1706 7643
+ 1664 7644
+ 1674 7454
= 7646 7614
= 7454 1
+ 64 1194
+ 1706 7649
+ 1595 4610
+ 765 7651
= 7652 1
+ 1706 1194
+ 64 7654
+ 765 4610
+ 1595 7656
= 7657 6605
= 6786 7552
spec 15 1706 903
spec 7659 1194 7660
refl 7655
law 7662
subst 7658 7654 7596 7661 7663
spec 6788 1194 6795
subst 7653 7655 7597 7664 7665
= 7454 6786
= 7453 1
* 7471 1
* 7473 5
= 7670 1
+ 59 457
+ 69 1821
= 7673 1
+ 64 457
+ 1595 1821
= 7676 6605
refl 7675
law 7678
subst 7677 457 1194 7533 7679
= 7673 5627
refl 7672
law 7682
subst 7681 59 64 939 7683
subst 7674 7675 7649 7680 7684
spec 7571 1 7577
subst 7671 7672 7649 7685 7686
= 7453 64
refl 7643
law 7689
subst 7688 5378 7471 7589 7690
subst 7668 7669 7649 7687 7691
refl 7644
law 7693
subst 7667 7643 7649 7692 7694
subst 7648 7650 7597 7666 7695
refl 7645
law 7697
subst 7647 7644 7597 7696 7698
+ 1 7454
= 7455 7700
+ 1952 7644
refl 7702
law 7703
subst 7701 1952 1664 7527 7704
subst 7463 7645 7598 7699 7705
subst 7463 7598 7466 7642 7706
subst 7463 7466 7467 7595 7707
subst 7457 123 17 7462 7708
subst 7446 5378 137 7452 7709
mp 7442 7443 7710
intro 7711
mp 7439 903 7712
intro 7713
gen 7714
mp 126 903 7715
intro 7716
dne 7717
mp 7433 903 7718
intro 7719
gen 7720
mp 141 903 7721
intro 7722
dne 7723
intro 7724
intro 7725
gen 7726
gen 7727
gen 7728
gen 7729
mp 168 7428 7730
intro 7731
+ 454 122
+ 7733 1
= 7734 143
imp 7735 89
all 7736
imp 7737 89
+ 746 137
+ 7739 1
= 7740 7733
imp 7741 89
all 7742
imp 7743 89
+ 7733 8
= 7745 143
spec 7742 8 903
+ 7739 18
= 7748 4894
+ 7447 1
= 7748 7750
= 7748 1
+ 122 454
+ 5 7753
+ 1 7754
+ 5378 123
+ 7447 5242
= 1 7757
= 7757 1
+ 7471 4894
+ 7473 6671
= 7761 1
+ 1 7753
+ 5 7763
spec 32 7753 7370
+ 454 4894
+ 5 7766
+ 746 6671
+ 17 7768
= 7769 25
= 7768 1
+ 1 7733
+ 5 7739
= 7773 8
spec 4966 122 4967
refl 7772
law 7776
subst 7774 7733 7753 7775 7777
+ 848 8
+ 5 5095
= 7779 7780
all 7781
spec 34 454 903
spec 7782 1 7783
spec 4850 122 7784
subst 7771 7772 7763 7778 7785
refl 7767
law 7787
subst 7770 7766 7763 7786 7788
+ 7473 1
+ 17 3295
= 7790 7791
spec 7381 454 7382
spec 7792 4894 7793
subst 7762 7767 7764 7789 7794
subst 7762 7764 7755 7765 7795
+ 7471 123
+ 7473 5242
= 7798 7790
refl 7797
law 7800
subst 7799 123 4894 6764 7801
+ 1 5242
= 7757 7803
refl 7756
law 7805
subst 7804 5378 7471 7589 7806
subst 7759 7797 7760 7802 7807
subst 7759 7760 7755 7796 7808
subst 7758 7756 7755 7809 7806
+ 7753 13
+ 137 746
+ 7812 5310
= 7813 1
+ 1 7471
+ 122 7815
+ 5 7473
+ 137 7817
= 7818 1
+ 122 7471
+ 1 7820
+ 137 7473
+ 5 7822
= 7823 8
+ 137 25
= 7825 7378
spec 6827 5 6828
spec 7826 454 7827
refl 7821
law 7829
subst 7824 7820 7754 7828 7830
spec 6823 7471 6829
subst 7819 7821 7755 7831 7832
+ 454 13
+ 122 7834
+ 746 5310
+ 137 7836
= 7837 138
= 7836 1
+ 1 5378
+ 5 7447
= 7841 8
refl 7840
law 7843
subst 7842 5378 7471 7589 7844
spec 4850 5 7784
subst 7839 7840 7815 7845 7846
refl 7835
law 7848
subst 7838 7834 7815 7847 7849
+ 7812 1
+ 137 3295
= 7851 7852
= 5379 6824
all 7854
spec 23 122 903
spec 7855 454 7856
spec 7853 13 7857
subst 7814 7835 7816 7850 7858
subst 7814 7816 7755 7833 7859
+ 7753 8
+ 7812 18
= 7862 7851
refl 7861
law 7864
subst 7863 8 13 5332 7865
+ 1 18
= 7748 7867
refl 7745
law 7869
subst 7868 7733 7753 7775 7870
subst 7752 7861 7811 7866 7871
subst 7752 7811 7755 7860 7872
subst 7752 7755 7756 7810 7873
subst 7751 123 17 7462 7874
subst 7749 5378 137 7452 7875
mp 7746 7747 7876
intro 7877
mp 7744 903 7878
intro 7879
gen 7880
mp 126 903 7881
intro 7882
dne 7883
mp 7738 903 7884
intro 7885
gen 7886
mp 141 903 7887
intro 7888
dne 7889
intro 7890
intro 7891
gen 7892
gen 7893
gen 7894
gen 7895
mp 155 7732 7896
intro 7897
= 6821 17
spec 3292 8 903
+ 454 18
= 7901 1
= 7901 13
= 1 7352
refl 5242
law 7905
subst 7904 5242 122 903 7906
refl 122
law 7908
subst 2674 122 5242 7907 7909
+ 1 6671
+ 7352 5
= 1 7912
= 7912 1
+ 17 454
+ 7915 5
= 7916 1
+ 5 3426
spec 32 137 7370
+ 17 5378
= 7920 25
spec 4602 1 4603
refl 6822
law 7923
subst 7921 138 3426 7922 7924
+ 7915 1
+ 17 3290
= 7926 7927
spec 7381 137 7382
spec 7928 1 7929
subst 7917 6822 7918 7925 7930
subst 7917 7918 7911 7919 7931
= 7912 13
spec 4602 5 4603
refl 5367
law 7935
subst 7933 5242 6671 7934 7936
subst 7914 7402 7911 7932 7937
subst 7913 5367 7911 7938 7936
+ 137 13
+ 454 5310
= 7941 1
+ 5 7352
= 7943 8
refl 7803
law 7945
subst 7944 5242 6671 7934 7946
spec 4851 1 4852
spec 6826 5 7948
subst 7942 7803 7911 7947 7949
= 7901 3290
refl 6821
law 7952
subst 7951 8 13 5332 7953
subst 7902 7940 7911 7950 7954
subst 7902 7911 5367 7939 7955
subst 7903 5242 122 7910 7956
subst 7902 123 17 7462 7957
mp 7899 7900 7958
intro 7959
mp 3294 903 7960
intro 7961
gen 7962
mp 126 903 7963
intro 7964
dne 7965
mp 5777 903 7966
intro 7967
gen 7968
mp 126 903 7969
intro 7970
dne 7971
intro 7972
intro 7973
gen 7974
gen 7975
gen 7976
mp 136 7898 7977
intro 7978
= 4394 1
spec 116 0 903
= 5831 1
subst 7982 5 1 903 4396
mp 7980 7981 7983
intro 7984
intro 7985
gen 7986
gen 7987
mp 121 7979 7988
intro 7989
spec 110 1 903
mp 3 7991 2974
intro 7992
gen 7993
mp 113 7990 7994
intro 7995
= 5879 1
spec 105 0 903
mp 7997 7998 5883
intro 7999
gen 8000
mp 108 7996 8001
intro 8002
* 1 0
= 8004 0
spec 100 0 903
mul0 1
law 8007
mp 8005 8006 8008
intro 8009
gen 8010
mp 103 8003 8011
intro 8012
spec 95 1 903
spec 56 1 903
mp 56 8014 8015
intro 8016
gen 8017
mp 98 8013 8018
intro 8019
spec 90 51 903
mp 53 8021 6735
intro 8022
gen 8023
mp 93 8020 8024
intro 8025
* 69 203
* 17 231
= 8027 8028
imp 84 8029
all 8030
* 59 0
* 5 8004
= 8032 8033
ind 84
* 69 0
= 8036 1
= 2753 70
= 1 3958
refl 8004
law 8040
subst 8039 8004 0 8008 8041
refl 3958
law 8043
subst 8038 0 8004 8042 8044
= 1 2753
mul0 5
law 8047
subst 8046 3958 0 8048 8044
subst 2366 3958 8033 8045 8049
mul0 59
law 8051
subst 8037 0 8033 8050 8052
mp 8034 8035 8053
* 557 6
= 8055 1
+ 82 69
* 557 5
+ 8058 557
= 8059 1
+ 83 69
* 122 69
+ 8062 557
= 8063 1
+ 59 5
* 17 8065
+ 69 17
* 122 8067
= 8068 341
= 1 6645
mulS 5 1
law 8071
refl 231
law 8073
subst 8070 231 8065 8072 8074
refl 8066
law 8076
subst 8069 8065 231 8075 8077
= 1 8068
* 122 320
+ 8062 341
= 8080 8081
* 137 8
+ 488 490
= 8083 8084
all 8085
spec 74 17 903
spec 8086 59 8087
spec 8082 5 8088
subst 8079 8066 8061 8089 8077
subst 8064 8066 8028 8078 8090
+ 1 557
= 8059 8092
refl 8057
law 8094
subst 8093 82 83 903 8095
subst 8060 8061 8028 8091 8096
mulS 69 1
law 8098
subst 8056 8057 8028 8097 8099
intro 8100
gen 8101
mp 8031 8054 8102
gen 8103
gen 8104
mp 87 8026 8105
intro 8106
* 5342 5
= 8108 1
* 1 18
* 5 5342
= 8111 1
+ 936 64
+ 1706 1595
= 8114 1
+ 70 64
+ 158 1595
= 8117 2713
spec 66 1 903
spec 65 5 8119
refl 8116
law 8121
subst 8118 64 59 8120 8122
= 8114 6733
spec 65 17 8119
refl 8113
law 8126
subst 8124 936 70 8125 8127
subst 8115 8116 77 8123 8128
* 5 123
+ 1706 59
= 8130 8131
spec 73 17 6742
spec 8132 5 8133
subst 8112 8113 77 8129 8134
* 5342 1
* 1 5342
= 8136 8137
spec 66 18 903
spec 8138 1 8139
subst 8109 8110 77 8135 8140
gen 8141
gen 8142
gen 8143
mp 81 8107 8144
intro 8145
* 17 6884
+ 69 230
= 8147 8148
imp 72 8149
all 8150
* 5 5879
+ 59 3958
= 8152 8153
ind 72
* 17 4394
= 8156 1
= 69 1
+ 59 0
+ 69 0
= 8160 320
refl 8159
law 8162
subst 8161 0 3958 8049 8163
= 1 8160
add0 59
law 8166
subst 8165 8159 59 8167 8163
subst 8158 8159 8153 8164 8168
= 8156 70
refl 8152
law 8171
subst 8170 5879 1 5883 8172
subst 8157 59 8153 8169 8173
mp 8154 8155 8174
* 122 6899
= 8176 1
* 17 9
* 122 6897
= 8179 1
+ 68 17
* 122 18
+ 8182 122
= 8183 1
+ 71 17
+ 557 158
+ 8186 122
= 8187 1
+ 70 17
+ 69 8189
+ 158 122
+ 557 8191
= 8192 558
mulS 17 1
law 8194
subst 6561 230 8189 8195 6563
refl 8190
law 8197
subst 8193 8189 230 8196 8198
+ 8186 1
+ 557 2713
= 8200 8201
+ 3030 1
+ 615 8
= 8203 8204
all 8205
spec 23 69 903
spec 8206 70 8207
spec 8202 17 8208
subst 8188 8190 8148 8199 8209
= 8183 4894
refl 8181
law 8212
subst 8211 68 71 903 8213
subst 8184 8185 8148 8210 8214
mulS 17 8
law 8216
subst 8180 8181 8148 8215 8217
= 8176 341
refl 8147
law 8220
subst 8219 6884 9 6902 8221
subst 8177 8178 8148 8218 8222
intro 8223
gen 8224
mp 8151 8175 8225
gen 8226
gen 8227
mp 75 8146 8228
intro 8229
* 203 5
= 231 8231
imp 65 8232
all 8233
= 8004 48
ind 65
= 3958 1
subst 6392 48 0 6391 6394
subst 8237 0 48 8238 8008
mp 8235 8236 8239
= 6645 1
= 8067 1
+ 64 5
* 6 17
= 1 8244
spec 62 1 903
spec 61 5 8246
refl 8231
law 8248
subst 8245 8231 8243 8247 8249
= 8067 42
refl 8065
law 8252
subst 8251 59 64 903 8253
subst 8242 8243 8231 8250 8254
subst 8241 8065 8231 8255 8072
intro 8256
gen 8257
mp 8234 8240 8258
gen 8259
mp 67 8230 8260
intro 8261
* 6 203
+ 231 203
= 8263 8264
imp 61 8265
all 8266
+ 8004 0
= 6128 8268
ind 61
= 6132 1
+ 3958 0
= 1 8272
add0 8004
law 8274
refl 8268
law 8276
subst 8273 8268 8004 8275 8277
subst 2366 8004 8268 8278 8042
subst 8271 0 8268 8279 6136
mp 8269 8270 8280
* 178 6
= 8282 1
+ 3324 178
= 8284 1
+ 60 6
+ 69 5
+ 8287 178
= 8288 1
+ 60 5
s 8290
+ 8287 17
s 8292
= 8293 1
+ 8065 1
s 8295
+ 8067 5
s 8297
= 8298 1
+ 8065 203
+ 8067 6
= 8301 7170
refl 8300
law 8303
subst 8302 8065 231 8075 8304
= 1 8301
addS 8065 1
law 8307
subst 8306 8300 8296 8308 8304
subst 8299 8300 8264 8305 8309
= 8293 203
+ 8287 1
+ 320 5
= 8312 8313
+ 2965 1
+ 558 5
= 8315 8316
all 8317
spec 29 59 903
spec 8318 1 8319
spec 8314 5 8320
refl 8291
law 8322
subst 8311 8290 8295 8321 8323
subst 8294 8296 8264 8310 8324
addS 60 5
law 8326
subst 8289 8291 8264 8325 8327
= 8284 7174
subst 8329 58 60 903 6263
subst 8285 8286 8264 8328 8330
mulS 6 1
law 8332
subst 8283 6261 8264 8331 8333
intro 8334
gen 8335
mp 8267 8281 8336
gen 8337
mp 63 8262 8338
intro 8339
* 51 203
= 8341 203
imp 56 8342
all 8343
* 51 0
= 8345 0
ind 56
mul0 51
law 8348
mp 8346 8347 8349
* 51 6
= 8351 1
+ 55 51
* 51 5
+ 8354 51
= 8355 1
+ 55 0
s 8357
+ 8354 0
s 8359
= 8360 1
s 55
s 8354
= 8363 203
refl 8362
law 8365
subst 8364 55 1 903 8366
= 8360 203
add0 55
law 8369
refl 8358
law 8371
subst 8368 8357 55 8370 8372
subst 8361 8362 203 8367 8373
addS 55 0
law 8375
subst 8356 8358 203 8374 8376
mulS 51 1
law 8378
subst 8352 8353 203 8377 8379
intro 8380
gen 8381
mp 8344 8350 8382
mp 57 8340 8383
intro 8384
= 6489 1
+ 8004 1
+ 3958 5
= 8388 1
= 8388 13
refl 8387
law 8391
subst 8390 8004 0 8008 8392
subst 8389 2 1 2974 8393
mulS 1 0
law 8395
subst 8386 8387 1 8394 8396
gen 8397
mp 54 8385 8398
intro 8399
* 0 203
= 8401 0
imp 49 8402
all 8403
* 0 0
= 8405 0
ind 49
mul0 0
law 8408
mp 8406 8407 8409
* 0 6
= 8411 1
+ 48 0
+ 2976 0
= 8414 1
add0 48
law 8416
subst 8415 48 0 903 8417
mulS 0 1
law 8419
subst 8412 8413 0 8418 8420
intro 8421
gen 8422
mp 8404 8410 8423
mp 50 8400 8424
intro 8425
= 123 25
imp 8427 6570
= 138 8
imp 8429 3049
all 8430
spec 40 17 903
spec 8431 5 8432
spec 8428 1 8433
= 145 1
= 4859 1
spec 14 5 5873
subst 8436 13 8 8437 903
subst 8435 42 8 8438 4897
mp 36 8434 8439
intro 8440
gen 8441
gen 8442
gen 8443
mp 47 8426 8444
intro 8445
+ 17 203
= 8447 6884
imp 8448 37
imp 38 8449
all 8450
= 4394 5879
imp 8452 114
ind 38
subst 7982 5879 1 5883 903
subst 631 4394 1 8455 7188
intro 8456
mp 8453 8454 8457
= 7251 9
inj 25 8
law 8460
+ 122 6
= 8462 1
subst 8463 6884 9 6902 903
= 1 8462
addS 17 1
law 8466
refl 8447
law 8468
subst 8465 8447 7251 8467 8469
subst 7254 8447 9 8464 8470
mp 8459 8461 8471
mp 36 903 8472
intro 8473
intro 8474
gen 8475
mp 8451 8458 8476
gen 8477
gen 8478
mp 41 8446 8479
intro 8480
+ 122 18
= 8482 1
+ 5342 5
= 8484 1
+ 5310 1
+ 5433 1
+ 17 123
= 8487 8488
spec 7381 17 7382
spec 8489 1 8490
= 8484 13
spec 4895 5 4896
refl 19
law 8494
subst 8492 18 5310 8493 8495
subst 8485 8486 31 8491 8496
= 1 8484
+ 5342 1
+ 122 25
= 8499 8500
= 5367 6821
all 8502
spec 23 17 903
spec 8503 5 8504
spec 8501 1 8505
subst 8498 19 20 8506 8495
subst 8483 19 31 8497 8507
gen 8508
gen 8509
gen 8510
mp 35 8481 8511
intro 8512
+ 17 13
+ 145 17
= 1 8515
spec 8503 1 8504
spec 7380 5 8517
refl 26
law 8519
subst 8516 26 8514 8518 8520
= 8482 123
refl 20
law 8523
subst 8522 8 13 5332 8524
subst 8483 8514 26 8521 8525
subst 8485 20 26 8526 8506
gen 8527
gen 8528
gen 8529
mp 30 8513 8530
intro 8531
+ 18 203
+ 17 6884
= 8533 8534
imp 21 8535
all 8536
+ 8 0
+ 5 5879
= 8538 8539
ind 21
+ 18 0
= 8542 1
= 18 25
= 1 4394
refl 5879
law 8546
subst 8545 5879 1 5883 8547
refl 8
law 8549
subst 8544 1 5879 8548 8550
add0 8
law 8552
subst 8543 8 8539 8551 8553
mp 8540 8541 8554
+ 5342 6
= 8556 1
s 19
s 8484
= 8559 1
s 20
s 8482
= 8562 1
+ 17 9
+ 122 6897
= 8565 123
refl 8564
law 8567
subst 8566 9 6884 6905 8568
= 1 8565
addS 17 8
law 8571
subst 8570 8564 8561 8572 8568
subst 8563 8564 8534 8569 8573
= 8559 203
refl 8558
law 8576
subst 8575 19 20 903 8577
subst 8560 8561 8534 8574 8578
addS 18 1
law 8580
subst 8557 8558 8534 8579 8581
intro 8582
gen 8583
mp 8537 8555 8584
gen 8585
gen 8586
mp 24 8532 8587
intro 8588
+ 203 5
= 6884 8590
imp 14 8591
all 8592
= 5879 2
ind 14
= 1 5368
refl 2
law 8597
subst 8596 2 1 2974 8598
subst 7980 1 2 8599 5883
mp 8594 8595 8600
s 13
+ 6 17
= 1 8603
spec 11 1 903
spec 10 5 8605
refl 8590
law 8607
subst 8604 8590 8602 8606 8608
= 6897 203
refl 9
law 8611
subst 8610 8 13 903 8612
subst 6898 8602 8590 8609 8613
subst 7182 9 8590 8614 6902
intro 8615
gen 8616
mp 8593 8601 8617
gen 8618
mp 16 8589 8619
intro 8620
+ 6 203
s 6884
= 8622 8623
imp 10 8624
all 8625
+ 203 0
= 8627 5880
ind 10
+ 6 0
= 8630 1
subst 7123 1 5879 8548 7145
add0 203
law 8633
subst 8631 203 5880 8632 8634
mp 8628 8629 8635
+ 178 6
= 8637 1
s 7
s 7183
= 8640 1
s 9
s 6897
= 8643 203
refl 8642
law 8645
subst 8644 9 6884 6905 8646
= 8640 203
refl 8639
law 8649
subst 8648 7 9 903 8650
subst 8641 8642 8623 8647 8651
addS 6 1
law 8653
subst 8638 8639 8623 8652 8654
intro 8655
gen 8656
mp 8626 8636 8657
gen 8658
mp 12 8621 8659
intro 8660
+ 0 203
= 8662 203
imp 3 8663
all 8664
+ 0 0
= 8666 0
ind 3
add0 0
law 8669
mp 8667 8668 8670
+ 0 6
= 8672 1
s 2
s 5368
= 8675 203
refl 8674
law 8677
subst 8676 2 1 903 8678
addS 0 1
law 8680
subst 8673 8674 203 8679 8681
intro 8682
gen 8683
mp 8665 8671 8684
mp 4 8661 8685"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((n2 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n4 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n2 = 0) → False) → (((n2 * n3) = (n4 * n5)) → (((n2 = n4) → ((n3 = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → (n0 = (Nat.succ 0)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (n1 = (Nat.succ 0))))) → (n0 = (Nat.succ 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → (((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ 0)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n1)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, ((n2 * n6) = n0)) → ((∃ n6 : Nat, ((n3 * n6) = n1)) → ((∃ n6 : Nat, ((n4 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n2 = 0) → False) → (((n2 * n3) = (n4 * n5)) → ((n2 = n4) ∧ (n3 = n5))))))))))))))) ∧ ((∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0))))) → (n0 = (Nat.succ 0)))) ∧ ((∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = 0)) → (n1 = (Nat.succ 0))))) → (n0 = (Nat.succ 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → ((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ 0))))))))) :=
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
