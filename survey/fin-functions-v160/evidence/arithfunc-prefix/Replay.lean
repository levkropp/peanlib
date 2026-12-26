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
v n0
= 3 1
imp 2 4
s 1
+ 6 3
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
v n3
= 15 16
imp 17 10
all 18
imp 19 10
* 8 0
+ 21 3
= 22 16
imp 23 10
imp 20 24
imp 25 10
imp 26 10
all 27
imp 28 10
imp 13 29
imp 30 10
imp 5 31
imp 32 10
* 8 3
= 34 16
imp 35 10
all 36
imp 37 10
* 0 3
= 39 8
imp 38 40
imp 40 38
imp 42 10
imp 41 43
imp 44 10
imp 33 45
all 46
all 47
all 48
= 16 1
imp 50 10
* 16 3
v n4
= 52 53
imp 54 10
all 55
imp 56 10
= 8 1
imp 58 2
= 7 16
imp 60 10
all 61
imp 62 10
= 15 53
imp 64 10
all 65
imp 66 10
* 16 8
+ 68 3
= 69 53
imp 70 10
imp 67 71
imp 72 10
imp 73 10
all 74
imp 75 10
imp 63 76
imp 77 10
imp 59 78
imp 79 10
= 22 53
imp 81 10
imp 20 82
imp 83 10
imp 84 10
all 85
imp 86 10
imp 13 87
imp 88 10
imp 5 89
imp 90 10
= 34 53
imp 92 10
all 93
imp 94 10
+ 8 3
= 96 53
imp 97 10
all 98
imp 99 10
= 3 8
imp 101 10
imp 100 102
imp 103 10
imp 104 10
imp 95 105
imp 106 10
imp 107 10
imp 13 108
imp 109 10
imp 91 110
imp 80 111
imp 57 112
imp 51 113
all 114
all 115
all 116
all 117
= 53 1
imp 119 10
s 53
+ 121 3
= 122 16
imp 123 10
all 124
imp 125 10
* 53 3
v n5
= 127 128
imp 129 10
all 130
imp 131 10
= 52 128
imp 133 10
all 134
imp 135 10
imp 50 2
= 7 53
imp 138 10
all 139
imp 140 10
= 15 128
imp 142 10
all 143
imp 144 10
* 53 8
+ 146 3
= 147 128
imp 148 10
imp 145 149
imp 150 10
imp 151 10
all 152
imp 153 10
imp 141 154
imp 155 10
imp 137 156
imp 157 10
imp 58 4
* 16 0
+ 160 3
= 161 128
imp 162 10
imp 67 163
imp 164 10
imp 165 10
all 166
imp 167 10
imp 63 168
imp 169 10
imp 159 170
imp 171 10
= 15 8
imp 173 10
all 174
imp 175 10
imp 172 176
imp 158 177
imp 136 178
imp 132 179
imp 126 180
imp 120 181
all 182
all 183
all 184
all 185
all 186
imp 187 10
imp 118 188
imp 189 10
imp 190 10
imp 49 191
imp 192 10
+ 0 3
= 194 8
imp 195 10
all 196
imp 197 10
= 161 53
imp 199 10
all 200
imp 201 10
imp 198 202
imp 202 198
imp 204 10
imp 203 205
imp 206 10
imp 80 207
imp 63 208
all 209
all 210
all 211
all 212
imp 213 10
imp 193 214
imp 215 10"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
= 8 0
imp 196 171
all 197
all 198
* 17 173
* 5 173
= 200 201
imp 202 37
imp 106 203
all 204
all 205
all 206
all 203
all 208
all 209
+ 51 1
= 211 5
imp 212 83
all 213
imp 214 83
imp 215 177
all 216
= 7 17
imp 218 83
all 219
imp 220 83
imp 180 221
all 222
all 223
s 116
+ 225 1
v n5
s 227
= 226 228
imp 229 83
all 230
imp 231 83
* 225 5
+ 233 101
= 234 227
* 225 1
+ 236 17
= 237 227
imp 238 184
imp 235 239
imp 232 240
all 241
all 242
all 243
all 244
all 245
all 246
s 101
+ 248 1
= 249 227
imp 250 83
all 251
imp 252 83
* 116 101
+ 254 17
= 255 227
imp 256 83
imp 253 257
imp 258 83
= 7 227
imp 260 83
all 261
imp 262 83
* 116 5
+ 264 1
= 265 227
imp 266 83
imp 263 267
imp 268 83
= 101 5
= 17 1
imp 271 83
imp 270 272
imp 273 83
imp 269 274
imp 259 275
all 276
all 277
all 278
all 279
all 280
all 281
= 17 0
= 5 0
imp 283 284
= 211 101
imp 286 83
all 287
imp 288 83
= 7 116
imp 290 83
all 291
imp 292 83
* 101 17
+ 294 1
= 295 116
imp 296 83
imp 293 297
imp 298 83
imp 299 83
all 300
imp 301 83
imp 289 302
imp 303 83
imp 285 304
imp 305 83
imp 283 171
+ 137 1
= 308 116
imp 309 83
imp 293 310
imp 311 83
imp 312 83
all 313
imp 314 83
imp 289 315
imp 316 83
imp 307 317
imp 318 83
imp 319 93
imp 306 320
all 321
all 322
all 323
all 324
= 7 101
imp 326 83
all 327
imp 328 83
+ 69 1
= 330 101
imp 331 83
imp 329 332
imp 333 83
imp 334 306
all 335
all 336
all 337
all 338
* 101 1
= 340 17
imp 341 83
all 342
imp 343 83
= 308 17
imp 345 83
imp 293 346
imp 347 83
imp 348 83
all 349
imp 350 83
imp 289 351
imp 352 83
imp 307 353
imp 354 83
= 70 5
imp 355 356
imp 344 357
all 358
all 359
all 360
imp 284 171
= 211 17
imp 363 83
all 364
imp 365 83
imp 334 83
all 367
imp 368 83
imp 366 369
imp 370 83
imp 362 371
imp 372 83
= 70 101
imp 374 83
all 375
imp 376 83
= 59 17
imp 377 378
imp 378 377
imp 380 83
imp 379 381
imp 382 83
imp 373 383
all 384
all 385
all 386
= 25 69
imp 388 83
all 389
imp 390 83
imp 215 391
all 392
all 393
imp 356 83
all 395
imp 396 83
imp 172 97
imp 397 398
all 399
all 400
= 101 0
imp 402 83
= 340 116
imp 404 83
all 405
imp 406 83
= 330 116
imp 408 83
imp 329 409
imp 410 83
imp 411 83
all 412
imp 413 83
imp 366 414
imp 415 83
imp 362 416
imp 417 83
= 70 116
imp 419 83
all 420
imp 421 83
= 25 116
imp 423 83
all 424
imp 425 83
= 1 17
imp 427 83
imp 426 428
imp 429 83
imp 430 83
imp 422 431
imp 432 83
imp 433 83
imp 366 434
imp 435 83
imp 418 436
imp 306 437
imp 407 438
imp 403 439
all 440
all 441
all 442
all 443
= 226 101
imp 445 83
all 446
imp 447 83
s 135
+ 449 1
= 450 137
imp 451 83
all 452
imp 453 83
imp 97 454
imp 366 455
imp 448 456
all 457
all 458
all 459
all 460
imp 166 83
imp 462 184
all 463
all 464
= 116 0
imp 466 83
* 116 1
= 468 227
imp 469 83
all 470
imp 471 83
= 340 227
imp 473 83
all 474
imp 475 83
imp 402 284
= 211 116
imp 478 83
all 479
imp 480 83
= 136 227
imp 482 83
imp 263 483
imp 484 83
imp 485 83
all 486
imp 487 83
imp 481 488
imp 489 83
imp 477 490
imp 491 83
= 308 227
imp 493 83
imp 293 494
imp 495 83
imp 496 83
all 497
imp 498 83
imp 289 499
imp 500 83
imp 307 501
imp 502 83
imp 503 221
imp 492 504
imp 476 505
imp 472 506
imp 448 507
imp 467 508
all 509
all 510
all 511
all 512
all 513
imp 514 83
imp 444 515
imp 516 83
imp 517 83
imp 387 518
imp 519 83
= 211 6
imp 521 83
all 522
imp 523 83
all 524
= 7 248
imp 526 83
all 527
imp 528 83
* 248 1
+ 530 5
= 531 17
imp 532 83
all 533
imp 534 83
imp 535 83
imp 529 536
imp 537 83
imp 538 83
all 539
imp 540 83
all 541
all 542
imp 369 83
all 544
imp 545 83
imp 215 546
all 547
all 548
= 1 101
imp 283 550
+ 340 5
= 552 116
imp 553 83
all 554
imp 555 83
imp 556 83
imp 329 557
imp 558 83
imp 289 559
imp 560 83
imp 551 561
imp 562 83
imp 334 563
all 564
all 565
all 566
all 567
imp 284 427
+ 70 5
= 570 101
imp 571 83
all 572
imp 573 83
imp 574 83
imp 221 575
imp 576 83
imp 366 577
imp 578 83
imp 569 579
imp 580 83
imp 581 83
all 582
imp 583 83
all 584
all 585
imp 563 334
imp 306 587
imp 289 588
all 589
all 590
all 591
all 592
imp 563 331
imp 306 594
all 595
all 596
all 597
all 598
all 332
imp 600 83
imp 373 601
all 602
all 603
all 604
s 122
+ 606 1
= 607 124
imp 608 83
all 609
imp 610 83
imp 97 611
imp 448 612
all 613
all 614
all 615
all 616
* 17 6
= 249 618
imp 619 83
all 620
imp 621 83
imp 373 622
imp 366 623
all 624
all 625
all 626
all 310
imp 628 83
imp 184 629
imp 629 184
imp 631 83
imp 630 632
imp 633 83
imp 306 634
imp 289 635
all 636
all 637
all 638
all 639
hyp
mp 520 641 641
mp 640 642 641
intro 643
intro 644
all 297
imp 646 83
= 308 294
imp 648 83
all 649
imp 650 83
= 136 254
imp 652 83
all 653
imp 654 83
+ 254 1
= 656 5
imp 657 83
all 658
imp 659 83
= 136 5
imp 661 83
all 662
imp 663 83
imp 660 664
imp 655 665
* 227 101
+ 667 1
= 668 17
imp 669 83
all 670
imp 671 83
= 668 5
imp 673 83
all 674
imp 675 83
imp 97 676
imp 672 677
all 678
spec 114 70 641
spec 679 69 680
spec 666 101 681
= 102 101
imp 683 83
all 684
imp 685 83
= 117 116
imp 687 83
all 688
imp 689 83
= 136 264
imp 691 83
all 692
imp 693 83
imp 97 694
imp 690 695
+ 227 1
= 697 227
imp 698 83
all 699
imp 700 83
* 227 17
+ 702 1
* 227 5
= 703 704
imp 705 83
all 706
imp 707 83
imp 97 708
imp 701 709
all 710
v n6
+ 712 1
= 713 101
imp 714 83
all 715
imp 716 83
* 712 17
+ 718 1
= 719 137
imp 720 83
all 721
imp 722 83
imp 97 723
imp 717 724
all 725
all 726
spec 146 17 641
spec 727 17 728
spec 711 1 729
spec 696 5 730
spec 86 17 641
mp 686 731 732
mp 184 733 641
mp 651 682 734
imp 402 171
imp 269 83
all 737
imp 738 83
imp 481 739
imp 740 83
imp 736 741
imp 742 83
all 267
imp 744 83
imp 743 745
= 330 712
imp 747 83
imp 329 748
imp 749 83
imp 750 83
all 751
imp 752 83
imp 366 753
imp 754 83
imp 362 755
imp 756 83
all 748
imp 758 83
imp 757 759
all 760
spec 604 101 641
spec 761 17 762
spec 746 5 763
mp 306 764 641
mp 647 735 765
intro 766
mp 630 641 767
= 226 116
imp 769 83
all 770
imp 771 83
spec 161 101 641
= 226 137
imp 774 83
all 775
imp 776 83
+ 228 1
= 778 135
imp 779 83
all 780
imp 781 83
= 778 5
imp 783 83
all 784
imp 785 83
imp 664 786
imp 782 787
s 712
+ 789 1
= 790 17
imp 791 83
all 792
imp 793 83
= 790 5
imp 795 83
all 796
imp 797 83
imp 97 798
imp 794 799
all 800
spec 114 248 641
spec 801 70 802
spec 788 101 803
* 101 148
+ 805 1
= 806 137
imp 807 83
all 808
imp 809 83
= 226 805
imp 811 83
all 812
imp 813 83
* 116 248
= 778 815
imp 816 83
all 817
imp 818 83
+ 815 1
= 820 5
imp 821 83
all 822
imp 823 83
imp 824 786
imp 819 825
spec 801 618 802
spec 826 70 827
* 116 6
= 778 829
imp 830 83
all 831
imp 832 83
imp 743 833
imp 481 834
= 790 618
imp 836 83
all 837
imp 838 83
imp 757 839
imp 366 840
all 841
spec 626 101 641
spec 842 17 843
spec 835 5 844
mp 289 845 641
mp 306 846 641
mp 814 828 847
= 249 5
imp 849 83
all 850
imp 851 83
= 820 264
imp 853 83
all 854
imp 855 83
imp 852 856
imp 690 857
spec 711 6 729
spec 858 1 859
mp 686 860 732
imp 184 83
spec 223 1 641
spec 222 5 863
mp 862 864 641
mp 166 861 865
mp 810 848 866
mp 777 804 867
mp 629 868 641
mp 772 773 869
intro 870
dne 871
intro 872
mp 631 768 873
intro 874
intro 875
intro 876
gen 877
gen 878
gen 879
gen 880
mp 640 645 881
intro 882
mp 370 641 641
intro 884
intro 885
mp 372 641 886
intro 887
dne 888
mp 366 889 641
+ 5 294
s 891
+ 892 1
= 893 805
imp 894 83
all 895
imp 896 83
= 226 892
imp 898 83
all 899
imp 900 83
+ 17 254
s 902
= 778 903
imp 904 83
all 905
imp 906 83
+ 903 1
= 908 5
imp 909 83
all 910
imp 911 83
imp 912 786
imp 907 913
+ 1 69
s 915
spec 801 916 802
spec 914 618 917
= 248 916
= 225 1
imp 920 786
spec 99 248 641
spec 921 916 922
= 225 173
= 116 1
+ 294 5
= 926 1
* 5 17
+ 1 928
= 1 891
= 891 8
* 1 101
= 340 932
spec 66 17 641
spec 933 5 934
refl 915
law 936
subst 931 69 928 935 937
subst 930 915 929 938 937
+ 928 1
* 17 101
+ 941 1
+ 1 941
= 942 943
spec 15 928 641
spec 944 1 945
= 926 13
refl 330
law 948
subst 947 69 928 935 949
subst 927 940 929 946 950
subst 927 929 915 939 951
= 1 926
subst 953 330 101 641 949
subst 925 330 915 952 954
refl 248
law 956
subst 924 101 915 955 957
mp 919 923 958
mp 901 918 959
+ 101 294
+ 961 1
= 962 805
imp 963 83
all 964
imp 965 83
= 893 961
imp 967 83
all 968
imp 969 83
+ 116 254
= 908 971
imp 972 83
all 973
imp 974 83
+ 971 1
= 976 5
imp 977 83
all 978
imp 979 83
imp 980 912
imp 975 981
* 227 116
+ 101 983
s 984
+ 985 1
= 986 17
imp 987 83
all 988
imp 989 83
= 986 5
imp 991 83
all 992
imp 993 83
imp 97 994
imp 990 995
all 996
+ 17 69
spec 114 916 641
spec 997 998 999
spec 982 618 1000
= 295 294
imp 1002 83
all 1003
imp 1004 83
= 149 116
imp 1006 83
all 1007
imp 1008 83
+ 116 5
= 908 1010
imp 1011 83
all 1012
imp 1013 83
imp 660 1014
imp 1009 1015
+ 101 17
s 1017
+ 1018 1
+ 227 5
= 1019 1020
imp 1021 83
all 1022
imp 1023 83
imp 97 1024
imp 253 1025
all 1026
spec 616 1 641
spec 615 17 1028
spec 1027 69 1029
spec 1016 69 1030
mp 329 1031 641
spec 86 69 641
mp 1005 1032 1033
mp 970 1001 1034
= 998 618
= 961 1
imp 1037 980
spec 99 998 641
spec 1038 618 1039
+ 928 17
= 1 805
= 805 1
+ 51 5
* 17 1044
+ 51 17
* 101 1046
= 1047 1
+ 17 928
+ 1 101
= 102 1050
spec 15 17 641
spec 1051 928 1052
* 17 51
+ 1054 69
* 101 51
+ 1056 294
= 1057 1
= 961 102
refl 998
law 1060
subst 1059 69 928 935 1061
+ 1 294
= 1057 1063
spec 53 17 641
refl 1055
law 1066
subst 1064 1054 17 1065 1067
subst 1058 998 1049 1062 1068
* 101 211
+ 1056 340
= 1070 1071
* 116 8
+ 264 468
= 1073 1074
all 1075
spec 74 17 641
spec 1076 51 1077
spec 1072 5 1078
subst 1048 1055 1049 1069 1079
subst 1048 1049 1041 1053 1080
= 805 340
= 148 1
+ 5 51
= 25 42
spec 15 5 641
spec 1085 51 1086
+ 17 51
= 1 1088
= 1088 1
+ 5 0
s 1091
+ 17 0
s 1093
= 1094 173
add0 5
law 1096
refl 1092
law 1098
subst 1095 1091 5 1097 1099
addS 5 0
law 1101
subst 1090 1092 6 1100 1102
refl 1084
law 1104
subst 1089 1084 6 1103 1105
subst 1083 1084 1044 1087 1106
refl 618
law 1108
subst 1082 6 1044 1107 1109
subst 1043 1045 1041 1081 1110
subst 1042 618 1041 1111 1109
subst 1037 1049 1041 1053 1062
subst 1037 1041 618 1112 1113
mp 1036 1040 1114
mp 966 1035 1115
mp 897 960 1116
intro 1117
mp 331 641 641
intro 1119
intro 1120
mp 333 641 1121
intro 1122
dne 1123
mp 331 1118 1124
intro 1125
mp 329 641 641
intro 1127
intro 1128
mp 333 641 1129
intro 1130
dne 1131
mp 329 1126 1132
intro 1133
mp 334 1134 641
mp 814 641 1135
intro 1136
gen 1137
mp 368 890 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
gen 1145
mp 627 883 1146
intro 1147
+ 225 17
+ 1149 1
= 1150 124
imp 1151 83
all 1152
imp 1153 83
= 607 1149
imp 1155 83
all 1156
imp 1157 83
+ 227 101
s 1159
+ 1160 1
+ 228 101
= 1161 1162
imp 1163 83
all 1164
imp 1165 83
+ 1162 1
= 1167 5
imp 1168 83
all 1169
imp 1170 83
= 1161 5
imp 1172 83
all 1173
imp 1174 83
imp 1171 1175
imp 1166 1176
+ 712 116
s 1178
+ 1179 1
= 1180 17
imp 1181 83
all 1182
imp 1183 83
= 1180 5
imp 1185 83
all 1186
imp 1187 83
imp 97 1188
imp 1184 1189
all 1190
+ 248 5
s 124
spec 114 1193 641
spec 1191 1192 1194
spec 1177 25 1195
= 1193 1192
= 606 1
imp 1198 1175
spec 99 1193 641
spec 1199 1192 1200
= 1 1149
s 117
= 226 1203
spec 11 101 641
spec 1204 5 1205
refl 1192
law 1207
subst 1202 1192 1193 1206 1208
mp 1197 1201 1209
mp 1158 1196 1210
= 778 116
imp 1212 83
all 1213
imp 1214 83
= 1167 1010
imp 1216 83
all 1217
imp 1218 83
imp 110 1219
imp 1215 1220
= 790 227
imp 1222 83
all 1223
imp 1224 83
+ 789 17
+ 1226 1
= 1227 1020
imp 1228 83
all 1229
imp 1230 83
imp 97 1231
imp 1225 1232
all 1233
v n7
s 1235
+ 1236 1
= 1237 101
imp 1238 83
all 1239
imp 1240 83
+ 1236 17
+ 1242 1
= 1243 124
imp 1244 83
all 1245
imp 1246 83
imp 97 1247
imp 1241 1248
all 1249
all 1250
spec 133 248 641
spec 1251 17 1252
spec 1234 5 1253
spec 1221 1 1254
mp 448 1255 641
mp 97 1256 641
mp 1154 1211 1257
intro 1258
intro 1259
gen 1260
gen 1261
gen 1262
gen 1263
mp 617 1148 1264
intro 1265
imp 563 83
all 1267
= 1 116
imp 284 1269
= 570 227
imp 1271 83
all 1272
imp 1273 83
imp 1274 83
imp 221 1275
imp 1276 83
imp 366 1277
imp 1278 83
imp 1270 1279
imp 1280 83
imp 1281 83
all 1282
imp 1283 83
spec 585 17 641
spec 1284 5 1285
spec 297 1 641
imp 402 283
= 656 227
imp 1289 83
imp 263 1290
imp 1291 83
imp 1292 83
all 1293
imp 1294 83
imp 481 1295
imp 1296 83
imp 1288 1297
imp 1298 83
imp 402 1269
+ 468 5
= 1301 227
imp 1302 83
all 1303
imp 1304 83
imp 1305 83
imp 293 1306
imp 1307 83
imp 481 1308
imp 1309 83
imp 1300 1310
imp 1311 83
imp 1312 296
imp 1299 1313
imp 466 284
= 211 227
imp 1316 83
all 1317
imp 1318 83
= 7 712
imp 1320 83
all 1321
imp 1322 83
= 703 712
imp 1324 83
imp 1323 1325
imp 1326 83
imp 1327 83
all 1328
imp 1329 83
imp 1319 1330
imp 1331 83
imp 1315 1332
imp 1333 83
= 1 227
imp 466 1335
* 227 1
+ 1337 5
= 1338 712
imp 1339 83
all 1340
imp 1341 83
imp 1342 83
imp 263 1343
imp 1344 83
imp 1319 1345
imp 1346 83
imp 1336 1347
imp 1348 83
imp 1349 266
imp 1334 1350
all 1351
= 295 1235
imp 1353 83
imp 293 1354
imp 1355 83
imp 1356 83
all 1357
imp 1358 83
imp 289 1359
imp 1360 83
imp 285 1361
imp 1362 83
= 1 712
imp 283 1364
= 552 1235
imp 1366 83
all 1367
imp 1368 83
imp 1369 83
imp 329 1370
imp 1371 83
imp 289 1372
imp 1373 83
imp 1365 1374
imp 1375 83
imp 1376 747
imp 1363 1377
all 1378
all 1379
spec 598 101 641
spec 1380 17 1381
spec 1352 5 1382
spec 1314 1 1383
mp 306 1384 641
mp 563 1385 641
mp 331 1287 1386
intro 1387
mp 647 641 1388
intro 1389
gen 1390
mp 1268 1286 1391
intro 1392
dne 1393
intro 1394
gen 1395
gen 1396
gen 1397
mp 605 1266 1398
intro 1399
imp 283 83
imp 1312 299
imp 1299 1402
imp 481 1403
imp 1349 269
imp 1334 1405
imp 1319 1406
all 1407
imp 1376 750
imp 1363 1409
imp 289 1410
all 1411
all 1412
spec 592 101 641
spec 1413 17 1414
spec 1408 5 1415
spec 1404 1 1416
= 0 17
imp 1418 83
= 2 101
imp 1420 83
all 1421
imp 1422 83
= 0 1
imp 1424 83
imp 1425 215
imp 91 1426
spec 190 0 641
spec 1427 17 1428
spec 91 17 641
mp 1423 1429 1430
refl 0
law 1432
subst 171 0 17 641 1433
mp 283 641 1434
intro 1435
mp 1419 1431 1436
mp 289 1417 1437
mp 306 1438 641
mp 563 1439 641
mp 333 1440 1121
intro 1441
dne 1442
mp 331 641 1443
intro 1444
mp 551 641 641
intro 1446
intro 1447
mp 562 641 1448
intro 1449
dne 1450
mp 283 1451 641
spec 3 1 641
= 294 1
* 0 5
spec 49 5 641
* 1 17
= 294 1457
refl 69
law 1459
subst 1458 17 0 641 1460
subst 1454 1455 0 1456 1461
subst 947 69 0 1462 949
subst 927 2 1 1453 1463
subst 927 1 101 1452 1464
mp 331 641 1465
intro 1466
mp 1401 1445 1467
intro 1468
dne 1469
intro 1470
intro 1471
gen 1472
gen 1473
gen 1474
gen 1475
mp 599 1400 1476
intro 1477
mp 303 641 641
intro 1479
intro 1480
mp 305 641 1481
intro 1482
dne 1483
mp 289 1484 641
= 926 116
imp 1486 83
imp 1009 1487
imp 1488 83
+ 468 17
= 1490 227
imp 1491 83
all 1492
imp 1493 83
imp 1494 83
imp 1009 1495
imp 1496 83
imp 253 1492
imp 1498 83
+ 983 1
= 1500 712
imp 1501 83
imp 1323 1502
imp 1503 83
= 101 1
= 5 17
imp 1506 83
imp 1505 1507
= 149 227
imp 1509 83
all 1510
imp 1511 83
+ 254 5
= 1513 227
imp 1514 83
imp 1512 1515
imp 1516 83
= 249 712
imp 1518 83
all 1519
imp 1520 83
+ 983 17
= 1522 712
imp 1523 83
imp 1521 1524
imp 1525 83
+ 704 1
= 1527 712
imp 1528 83
imp 1323 1529
imp 1530 83
= 116 5
imp 1532 272
imp 1533 83
imp 1531 1534
imp 1526 1535
= 226 1235
imp 1537 83
all 1538
imp 1539 83
* 712 227
+ 1541 101
= 1542 1235
imp 1543 83
imp 1540 1544
imp 1545 83
= 7 1235
imp 1547 83
all 1548
imp 1549 83
* 712 5
+ 1551 1
= 1552 1235
imp 1553 83
imp 1550 1554
imp 1555 83
= 227 5
imp 1505 83
imp 1557 1558
imp 1559 83
imp 1556 1560
imp 1546 1561
all 1562
v n8
= 249 1564
imp 1565 83
all 1566
imp 1567 83
* 1235 712
+ 1569 17
= 1570 1564
imp 1571 83
imp 1568 1572
imp 1573 83
= 7 1564
imp 1575 83
all 1576
imp 1577 83
* 1235 5
+ 1579 1
= 1580 1564
imp 1581 83
imp 1578 1582
imp 1583 83
= 712 5
imp 1585 272
imp 1586 83
imp 1584 1587
imp 1574 1588
all 1589
all 1590
v n9
= 249 1592
imp 1593 83
all 1594
imp 1595 83
* 1564 101
+ 1597 17
= 1598 1592
imp 1599 83
imp 1596 1600
imp 1601 83
= 7 1592
imp 1603 83
all 1604
imp 1605 83
* 1564 5
+ 1607 1
= 1608 1592
imp 1609 83
imp 1606 1610
imp 1611 83
imp 1612 274
imp 1602 1613
all 1614
all 1615
all 1616
v n10
= 255 1618
imp 1619 83
imp 253 1620
imp 1621 83
= 265 1618
imp 1623 83
imp 263 1624
imp 1625 83
imp 1626 274
imp 1622 1627
all 1628
all 1629
all 1630
all 1631
spec 281 227 641
spec 1632 116 1633
spec 1617 101 1634
spec 1591 5 1635
spec 1563 1 1636
spec 1536 17 1637
mp 1517 1638 641
mp 1499 1639 641
mp 1506 641 641
intro 1641
intro 1642
mp 1508 1640 1643
intro 1644
dne 1645
subst 1504 5 17 1646 641
intro 1647
mp 253 641 641
mp 1491 1649 641
intro 1650
mp 1499 1648 1651
mp 259 641 1652
intro 1653
gen 1654
mp 1493 641 1655
intro 1656
dne 1657
intro 1658
mp 1494 641 641
intro 1660
intro 1661
mp 1496 641 1662
intro 1663
dne 1664
mp 1494 1659 1665
intro 1666
mp 1009 641 641
intro 1668
intro 1669
mp 1496 641 1670
intro 1671
dne 1672
mp 1009 1667 1673
intro 1674
= 5 116
imp 402 1676
imp 481 1497
imp 1678 83
imp 1677 1679
mp 1678 641 641
intro 1681
intro 1682
mp 1680 641 1683
intro 1684
dne 1685
mp 481 1686 641
mp 1497 1675 1687
intro 1688
mp 296 641 641
intro 1690
intro 1691
mp 298 641 1692
intro 1693
dne 1694
mp 296 1689 1695
intro 1696
mp 293 641 641
intro 1698
intro 1699
mp 298 641 1700
intro 1701
dne 1702
mp 293 1697 1703
intro 1704
mp 299 1705 641
mp 1489 641 1706
intro 1707
gen 1708
mp 301 1485 1709
intro 1710
dne 1711
intro 1712
intro 1713
intro 1714
gen 1715
gen 1716
gen 1717
gen 1718
mp 593 1478 1719
intro 1720
= 227 173
imp 1722 83
all 1723
spec 216 116 641
= 211 248
imp 1726 83
all 1727
imp 1728 83
= 211 225
imp 1730 83
all 1731
imp 1732 83
= 226 5
imp 1734 83
all 1735
imp 1736 83
imp 1737 215
imp 1733 1738
imp 97 215
imp 366 1740
all 1741
spec 114 51 641
spec 1742 148 1743
spec 1739 116 1744
imp 91 524
spec 155 0 641
spec 1746 17 1747
mp 1423 1748 1430
mp 1729 1745 1749
intro 1649
intro 1751
mp 258 641 1752
intro 1753
dne 1754
mp 253 1750 1755
mp 1319 1725 1756
= 116 17
imp 270 83
imp 1758 1759
imp 1760 83
= 226 6
imp 1762 83
all 1763
imp 1764 83
* 173 116
+ 1766 101
= 1767 712
imp 1768 83
imp 1765 1769
imp 1770 83
* 173 17
+ 1772 5
= 1773 712
imp 1774 83
imp 153 1775
imp 1776 83
= 102 227
imp 1778 83
all 1779
imp 1780 83
= 697 101
imp 1782 83
all 1783
imp 1784 83
= 713 5
imp 1786 83
all 1787
imp 1788 83
= 8 712
imp 1790 83
all 1791
imp 1792 83
= 227 1
imp 1793 1794
imp 1789 1795
spec 194 116 641
spec 1796 17 1797
= 249 148
imp 1799 83
all 1800
imp 1801 83
* 6 101
+ 1803 17
= 1804 1235
+ 58 116
= 1806 1235
= 8 116
imp 1808 83
all 1809
imp 1810 83
imp 1807 1811
imp 1805 1812
imp 1802 1813
= 226 248
imp 1815 83
all 1816
imp 1817 83
* 148 5
+ 1819 101
= 1820 1564
* 148 1
+ 1822 227
= 1823 1564
imp 1824 184
imp 1821 1825
imp 1818 1826
all 1827
= 778 225
imp 1829 83
all 1830
imp 1831 83
* 248 5
+ 1833 116
= 1834 1592
+ 530 17
= 1836 1592
imp 1837 184
imp 1835 1838
imp 1832 1839
all 1840
all 1841
= 234 1618
= 237 1618
imp 1844 184
imp 1843 1845
imp 232 1846
all 1847
all 1848
all 1849
v n11
= 234 1851
= 237 1851
imp 1853 184
imp 1852 1854
imp 232 1855
all 1856
all 1857
all 1858
all 1859
spec 246 712 641
spec 1860 1 1861
spec 1850 5 1862
spec 1842 101 1863
spec 1828 17 1864
spec 1814 116 1865
mp 153 1866 641
mp 1774 1867 641
mp 1768 1868 641
mp 1785 1798 1869
= 778 148
imp 1871 83
all 1872
imp 1873 83
* 6 227
+ 1875 116
= 1876 1235
+ 58 17
= 1878 1235
imp 1879 1793
imp 1877 1880
imp 1874 1881
= 790 248
imp 1883 83
all 1884
imp 1885 83
+ 1819 227
= 1887 1564
+ 1822 101
= 1889 1564
imp 1890 184
imp 1888 1891
imp 1886 1892
all 1893
= 1237 225
imp 1895 83
all 1896
imp 1897 83
+ 1833 712
= 1899 1592
imp 1900 1838
imp 1898 1901
all 1902
all 1903
spec 1850 101 1862
spec 1904 5 1905
spec 1894 116 1906
spec 1882 17 1907
mp 1765 1908 641
mp 1768 1909 641
mp 1774 1910 641
mp 1781 1870 1911
mp 1758 641 1912
+ 1766 5
= 1767 1914
+ 1 116
= 1916 42
imp 1917 1758
+ 1 227
= 1919 13
imp 1920 1557
all 1921
spec 46 101 641
spec 1922 5 1923
spec 1918 1766 1924
= 1876 1
= 1235 1
= 1804 1878
refl 116
law 1929
subst 1335 116 17 1912 1930
refl 1773
law 1932
subst 1928 17 116 1931 1933
= 1 1804
subst 1935 1773 712 641 1933
subst 1927 1773 1914 1934 1936
subst 1926 712 1914 1937 641
mp 1915 1925 1938
mp 270 1913 1939
intro 1940
intro 1941
mp 1774 641 641
intro 1943
intro 1944
mp 1776 641 1945
intro 1946
dne 1947
mp 1774 1942 1948
intro 1949
mp 153 641 641
intro 1951
intro 1952
mp 1776 641 1953
intro 1954
dne 1955
mp 153 1950 1956
intro 1957
+ 932 17
= 1959 1235
imp 1960 83
imp 852 1961
imp 1962 83
subst 1963 227 173 641 641
mp 1777 1958 1964
intro 1965
mp 1768 641 641
intro 1967
intro 1968
mp 1770 641 1969
intro 1970
dne 1971
mp 1768 1966 1972
intro 1973
mp 1765 641 641
intro 1975
intro 1976
mp 1770 641 1977
intro 1978
dne 1979
mp 1765 1974 1980
intro 1981
* 1 227
+ 1983 116
= 1984 1235
imp 1985 83
imp 786 1986
imp 1987 83
subst 1988 227 173 641 641
mp 1771 1982 1989
mp 1761 641 1990
intro 1991
gen 1992
mp 1724 1757 1993
intro 1994
dne 1995
intro 1996
intro 1997
gen 1998
gen 1999
gen 2000
gen 2001
gen 2002
gen 2003
mp 282 1721 2004
intro 2005
* 228 17
+ 2007 116
s 2008
+ 2009 1
= 2010 2008
imp 2011 83
all 2012
imp 2013 83
spec 161 234 641
* 228 5
+ 2016 101
+ 2017 1
= 2018 2008
imp 2019 83
all 2020
imp 2021 83
= 2010 2017
imp 2023 83
all 2024
imp 2025 83
* 789 101
+ 2027 227
s 2028
+ 2029 1
* 789 17
+ 2031 116
= 2030 2032
imp 2033 83
all 2034
imp 2035 83
+ 2032 1
= 2037 5
imp 2038 83
all 2039
imp 2040 83
= 2030 5
imp 2042 83
all 2043
imp 2044 83
imp 2041 2045
imp 2036 2046
* 1236 116
+ 2048 712
s 2049
+ 2050 1
= 2051 17
imp 2052 83
all 2053
imp 2054 83
= 2051 5
imp 2056 83
all 2057
imp 2058 83
imp 97 2059
imp 2055 2060
all 2061
s 234
spec 114 2063 641
spec 2062 237 2064
spec 2047 234 2065
+ 2007 228
+ 2067 1
= 2068 2017
imp 2069 83
all 2070
imp 2071 83
= 2010 2067
imp 2073 83
all 2074
imp 2075 83
+ 2027 789
= 2030 2077
imp 2078 83
all 2079
imp 2080 83
+ 2077 1
= 2082 5
imp 2083 83
all 2084
imp 2085 83
imp 2086 2045
imp 2081 2087
+ 233 225
spec 2062 2089 2064
spec 2088 237 2090
+ 2007 225
+ 2092 1
= 2093 2067
imp 2094 83
all 2095
imp 2096 83
= 2010 2092
imp 2098 83
all 2099
imp 2100 83
+ 2027 228
= 2030 2102
imp 2103 83
all 2104
imp 2105 83
+ 2102 1
= 2107 5
imp 2108 83
all 2109
imp 2110 83
imp 2111 2045
imp 2106 2112
+ 233 248
spec 2062 2114 2064
spec 2113 2089 2115
= 2063 2114
= 2009 1
imp 2118 2045
spec 99 2063 641
spec 2119 2114 2120
= 1 2092
addS 233 101
law 2123
refl 2114
law 2125
subst 2122 2114 2063 2124 2126
mp 2117 2121 2127
mp 2101 2116 2128
+ 2007 1
= 2130 2007
imp 2131 83
all 2132
imp 2133 83
+ 2027 1
= 2135 2027
imp 2136 83
all 2137
imp 2138 83
+ 2027 5
= 2107 2140
imp 2141 83
all 2142
imp 2143 83
imp 786 2144
imp 2139 2145
+ 2048 1
= 2147 2048
imp 2148 83
all 2149
imp 2150 83
+ 2048 17
+ 2152 1
+ 2048 5
= 2153 2154
imp 2155 83
all 2156
imp 2157 83
imp 97 2158
imp 2151 2159
all 2160
s 1564
* 2162 227
+ 2163 1
= 2164 101
imp 2165 83
all 2166
imp 2167 83
+ 2163 17
+ 2169 1
= 2170 124
imp 2171 83
all 2172
imp 2173 83
imp 97 2174
imp 2168 2175
all 2176
all 2177
spec 133 233 641
spec 2178 233 2179
spec 2161 248 2180
spec 2146 225 2181
spec 86 233 641
mp 2134 2182 2183
mp 232 2184 641
mp 2097 2129 2185
mp 2076 2091 2186
+ 2016 1
= 2188 2017
imp 2189 83
all 2190
imp 2191 83
= 2068 2016
imp 2193 83
all 2194
imp 2195 83
= 2082 2031
imp 2197 83
all 2198
imp 2199 83
+ 2031 1
= 2201 5
imp 2202 83
all 2203
imp 2204 83
imp 2205 2086
imp 2200 2206
+ 2048 1236
+ 2208 1
= 2209 17
imp 2210 83
all 2211
imp 2212 83
= 2209 5
imp 2214 83
all 2215
imp 2216 83
imp 97 2217
imp 2213 2218
all 2219
spec 114 2089 641
spec 2220 236 2221
spec 2207 237 2222
* 228 148
+ 2224 1
= 2225 2016
imp 2226 83
all 2227
imp 2228 83
= 2068 2224
imp 2230 83
all 2231
imp 2232 83
* 789 248
= 2082 2234
imp 2235 83
all 2236
imp 2237 83
+ 2234 1
= 2239 5
imp 2240 83
all 2241
imp 2242 83
imp 2243 2086
imp 2238 2244
* 225 6
spec 2220 2246 2221
spec 2245 236 2247
= 2089 2246
= 2067 1
imp 2250 2086
spec 99 2089 641
spec 2251 2246 2252
= 1 2224
mulS 225 5
law 2255
refl 2246
law 2257
subst 2254 2246 2089 2256 2258
mp 2249 2253 2259
mp 2233 2248 2260
= 778 228
imp 2262 83
all 2263
imp 2264 83
= 790 789
imp 2266 83
all 2267
imp 2268 83
* 789 5
= 2239 2270
imp 2271 83
all 2272
imp 2273 83
imp 852 2274
imp 2269 2275
= 1237 1236
imp 2277 83
all 2278
imp 2279 83
* 1236 17
+ 2281 1
* 1236 5
= 2282 2283
imp 2284 83
all 2285
imp 2286 83
imp 97 2287
imp 2280 2288
all 2289
+ 2162 1
= 2291 101
imp 2292 83
all 2293
imp 2294 83
* 2162 17
+ 2296 1
= 2297 137
imp 2298 83
all 2299
imp 2300 83
imp 97 2301
imp 2295 2302
all 2303
all 2304
spec 146 225 641
spec 2305 225 2306
spec 2290 6 2307
spec 2276 1 2308
spec 86 225 641
mp 2265 2309 2310
mp 166 2311 641
mp 2229 2261 2312
mp 2196 2223 2313
= 237 237
spec 2190 17 641
refl 237
law 2317
mp 2315 2316 2318
intro 2319
mp 2192 2314 2320
mp 2072 2187 2321
mp 2026 2066 2322
= 237 234
= 2017 1
imp 2325 2041
spec 99 237 641
spec 2326 234 2327
= 1 2008
refl 234
law 2330
subst 2329 234 227 641 2331
subst 2325 227 234 2332 641
mp 2324 2328 2333
mp 2022 2323 2334
mp 2014 2015 2335
intro 2336
mp 166 2337 865
intro 2338
dne 2339
intro 2340
intro 2341
intro 2342
gen 2343
gen 2344
gen 2345
gen 2346
gen 2347
gen 2348
mp 247 2006 2349
intro 2350
= 1 5
imp 2352 83
spec 190 1 641
spec 189 5 2354
imp 110 83
= 8 101
imp 2357 83
all 2358
imp 2359 83
imp 2356 2360
spec 186 5 641
spec 2361 1 2362
mp 180 2363 641
mp 184 2355 2364
imp 271 110
spec 99 5 641
spec 2366 1 2367
refl 1
law 2369
subst 2352 1 5 641 2370
mp 93 2368 2371
mp 97 641 2372
intro 2373
mp 2353 2365 2374
intro 2375
gen 2376
gen 2377
mp 224 2351 2378
intro 2379
imp 414 83
all 2381
imp 2382 83
imp 215 2383
spec 548 5 641
spec 2384 1 2385
spec 1427 1 1428
spec 91 1 641
mp 91 2387 2388
subst 171 0 1 641 1433
mp 171 641 2390
intro 2391
mp 1425 2389 2392
mp 215 2386 2393
imp 1268 83
imp 1312 83
all 2396
imp 2397 83
spec 2396 1 641
imp 299 1312
imp 269 1349
all 2401
imp 750 1376
all 2403
all 2404
spec 567 101 641
spec 2405 17 2406
spec 2402 5 2407
spec 2400 1 2408
mp 334 2409 641
mp 563 2399 2410
intro 2411
mp 2398 641 2412
intro 2413
gen 2414
mp 368 641 2415
intro 2416
dne 2417
mp 2395 641 2418
intro 2419
gen 2420
mp 545 2394 2421
intro 2422
dne 2423
mp 584 641 2424
intro 2425
= 5 5
imp 171 2427
+ 59 17
= 2429 17
imp 2430 83
all 2431
imp 2432 83
imp 2433 83
imp 166 2434
imp 2435 83
imp 215 2436
imp 2437 83
imp 2428 2438
imp 2439 83
spec 582 5 641
refl 5
law 2442
intro 2443
mp 2428 641 2444
imp 215 1425
spec 169 0 641
spec 2446 1 2447
mp 215 2448 641
subst 2352 1 0 641 2370
mp 1424 2449 2450
intro 2451
dne 2452
intro 2453
mp 2437 2445 2454
intro 2455
mp 2440 2441 2456
intro 2457
mp 584 641 2458
intro 2459
mp 172 2426 2460
intro 2461
dne 2462
gen 2463
gen 2464
mp 586 2380 2465
intro 2466
spec 2446 17 2447
= 211 148
imp 2469 83
all 2470
imp 2471 83
imp 166 215
imp 2472 2473
spec 1742 173 1743
spec 2474 17 2475
spec 1746 1 1747
mp 91 2477 2388
mp 524 2476 2478
mp 329 2479 1132
mp 289 2468 2480
refl 17
law 2482
subst 550 17 0 641 2483
mp 1418 2481 2484
intro 2485
dne 2486
intro 2487
mp 551 641 2488
mp 329 641 1132
spec 554 5 641
mp 331 2491 1124
intro 2492
mp 556 2490 2493
intro 2494
intro 2495
mp 560 2489 2496
intro 2497
intro 2498
gen 2499
gen 2500
gen 2501
gen 2502
mp 568 2467 2503
intro 2504
spec 216 1 641
mp 215 2506 641
imp 315 83
all 2508
imp 2509 83
= 330 227
imp 2511 83
imp 329 2512
imp 2513 83
imp 2514 83
all 2515
imp 2516 83
imp 2517 83
all 2518
imp 2519 83
subst 427 5 173 641 2443
= 7 148
imp 2522 83
all 2523
imp 2524 83
+ 1822 5
= 2526 116
imp 2527 83
all 2528
imp 2529 83
imp 2530 83
imp 2525 2531
imp 2532 83
imp 2533 83
all 2534
spec 542 1 641
spec 541 17 2536
= 7 225
imp 2538 83
all 2539
imp 2540 83
+ 1833 1
= 2542 227
imp 2543 83
imp 2541 2544
imp 2545 83
imp 2546 83
all 2547
imp 2548 83
imp 2549 83
all 2550
imp 2551 83
= 7 228
imp 2553 83
all 2554
imp 2555 83
+ 233 1
= 2557 712
imp 2558 83
imp 2556 2559
imp 2560 83
imp 2561 83
all 2562
imp 2563 83
imp 2564 83
all 2565
imp 2566 83
spec 2565 1 641
= 149 248
imp 2569 83
all 2570
imp 2571 83
imp 2572 2528
imp 2573 83
spec 2547 5 641
mp 2572 641 641
mp 2527 2576 641
intro 2577
mp 2574 2575 2578
intro 2579
mp 2549 2568 2580
intro 2581
mp 2567 641 2582
intro 2583
gen 2584
mp 2529 641 2585
intro 2586
dne 2587
intro 2588
mp 2530 641 641
intro 2590
intro 2591
mp 2532 641 2592
intro 2593
dne 2594
mp 2530 2589 2595
intro 2596
mp 2525 641 641
intro 2598
intro 2599
mp 2532 641 2600
intro 2601
dne 2602
mp 2525 2597 2603
intro 2604
mp 2533 2605 641
mp 2552 641 2606
intro 2607
gen 2608
mp 2535 2537 2609
intro 2610
dne 2611
subst 2520 173 5 2521 2612
mp 2510 641 2613
intro 2614
gen 2615
mp 176 2507 2616
intro 2617
dne 2618
intro 2619
gen 2620
gen 2621
mp 549 2505 2622
intro 2623
= 531 148
imp 2625 83
all 2626
imp 2627 83
imp 2628 83
imp 529 2629
imp 2630 83
imp 2631 83
all 2632
imp 2633 83
imp 541 2634
all 2635
= 2526 0
imp 2637 83
all 2638
imp 2639 83
imp 2640 83
imp 2525 2641
imp 2642 83
imp 2643 83
all 2644
imp 2645 83
ind 541
+ 58 0
= 2648 0
imp 2649 83
all 2650
imp 2651 83
imp 2652 83
imp 524 2653
imp 2654 83
spec 2644 0 641
spec 524 1 641
mp 524 641 2657
* 173 0
+ 2659 0
= 2660 0
spec 2650 0 641
* 6 0
+ 2663 0
= 2664 1
mul0 173
law 2666
add0 2659
law 2668
subst 2665 2659 0 2667 2669
mp 2661 2662 2670
intro 2671
mp 2652 2658 2672
intro 2673
mp 2655 2656 2674
intro 2675
mp 2646 2647 2676
+ 236 5
= 2678 248
imp 2679 83
all 2680
imp 2681 83
imp 2682 83
imp 2541 2683
imp 2684 83
imp 2685 83
all 2686
imp 2687 83
mp 535 641 641
intro 2689
intro 2690
mp 537 641 2691
intro 2692
dne 2693
* 228 1
+ 2695 5
= 2696 225
imp 2697 83
all 2698
imp 2699 83
imp 2700 83
imp 2556 2701
imp 2702 83
imp 2703 83
all 2704
imp 2705 83
= 6 248
imp 2707 83
s 148
+ 2709 1
= 2710 225
imp 2711 83
all 2712
imp 2713 83
+ 236 148
= 2715 248
imp 2716 83
all 2717
imp 2718 83
imp 2719 83
imp 2714 2720
imp 2721 83
spec 2704 6 641
= 149 225
imp 2724 83
all 2725
imp 2726 83
imp 1083 83
s 248
+ 2729 1
= 2730 5
imp 2731 83
all 2732
imp 2733 83
imp 2728 2734
imp 852 2735
spec 190 6 641
spec 2736 248 2737
mp 2727 2738 641
mp 2708 2739 641
mp 2714 641 2740
+ 530 6
= 2742 148
spec 2717 1 641
+ 233 148
= 2745 1
s 531
+ 233 17
s 2748
= 2749 173
refl 2747
law 2751
subst 2750 531 17 641 2752
addS 530 5
law 2754
subst 2746 2747 148 2753 2755
mp 2743 2744 2756
intro 2757
mp 2719 2741 2758
intro 2759
mp 2722 2723 2760
intro 2761
mp 2706 641 2762
intro 2763
+ 236 0
= 2765 248
imp 2766 83
all 2767
imp 2768 83
imp 2769 83
imp 1733 2770
imp 2771 83
spec 2704 0 641
spec 524 101 641
mp 1733 641 2774
* 248 173
+ 2776 0
= 2777 148
spec 2767 173 641
+ 2246 0
= 2780 1
+ 530 248
= 2089 1
+ 64 1
+ 64 148
= 2784 2785
= 1 225
= 1 148
refl 6
law 2789
subst 2788 6 248 641 2790
subst 2787 248 6 2791 957
+ 58 6
refl 2793
law 2794
subst 2786 6 248 2792 2795
subst 2783 2742 148 2756 2796
mulS 248 1
law 2798
add0 2776
law 2800
subst 2781 2776 2782 2799 2801
subst 2781 2782 148 2797 2802
mp 2778 2779 2803
intro 2804
mp 2769 2775 2805
intro 2806
mp 2772 2773 2807
intro 2808
mp 2706 641 2809
intro 2810
mp 2708 2764 2811
intro 2812
dne 2813
mp 2706 641 2814
intro 2815
gen 2816
mp 534 2694 2817
intro 2818
dne 2819
intro 2820
mp 529 641 641
intro 2822
intro 2823
mp 537 641 2824
intro 2825
dne 2826
mp 529 2821 2827
mp 2688 641 2828
intro 2829
gen 2830
mp 540 641 2831
intro 2832
dne 2833
intro 2834
gen 2835
mp 2636 2677 2836
gen 2837
mp 543 2624 2838
intro 2839
gen 2478
mp 525 2840 2841
intro 2842
spec 178 1 641
mp 172 2844 2452
intro 2845
gen 2846
mp 217 2843 2847
intro 2848
mp 387 641 641
mp 444 641 641
mp 514 2851 641
intro 2852
mp 517 2850 2853
intro 2854
mp 520 2849 2855
intro 2856
= 778 227
imp 2858 83
all 2859
imp 2860 83
spec 161 116 641
= 1337 712
imp 2863 83
all 2864
imp 2865 83
imp 466 171
imp 1531 83
all 2868
imp 2869 83
imp 1319 2870
imp 2871 83
imp 2867 2872
imp 2873 83
imp 2874 469
imp 2866 2875
* 712 1
= 2877 17
imp 2878 83
all 2879
imp 2880 83
= 227 0
imp 2882 171
= 211 712
imp 2884 83
all 2885
imp 2886 83
= 1552 17
imp 2888 83
imp 1550 2889
imp 2890 83
imp 2891 83
all 2892
imp 2893 83
imp 2887 2894
imp 2895 83
imp 2883 2896
imp 2897 83
= 1337 5
imp 2898 2899
imp 2881 2900
all 2901
spec 360 101 641
spec 2902 116 2903
spec 2876 5 2904
mp 472 2905 641
mp 492 2906 641
s 667
+ 2908 1
= 2909 5
imp 2910 83
all 2911
imp 2912 83
= 468 712
imp 2914 83
all 2915
imp 2916 83
= 265 712
imp 2918 83
imp 263 2919
imp 2920 83
imp 2921 83
all 2922
imp 2923 83
imp 481 2924
imp 2925 83
imp 736 2926
imp 2927 83
imp 2928 473
imp 2917 2929
= 1337 17
imp 2931 83
all 2932
imp 2933 83
= 1527 17
imp 2935 83
imp 1323 2936
imp 2937 83
imp 2938 83
all 2939
imp 2940 83
imp 1319 2941
imp 2942 83
imp 2867 2943
imp 2944 83
= 468 5
imp 2945 2946
imp 2934 2947
all 2948
spec 360 17 641
spec 2949 116 2950
spec 2930 1 2951
mp 476 2952 641
mp 503 2953 641
= 2909 264
imp 2955 83
all 2956
imp 2957 83
imp 110 2958
imp 289 2959
imp 1215 2960
s 718
+ 2962 1
= 2963 704
imp 2964 83
all 2965
imp 2966 83
imp 97 2967
imp 366 2968
imp 1225 2969
all 2970
* 1235 17
s 2972
+ 2973 1
= 2974 137
imp 2975 83
all 2976
imp 2977 83
imp 97 2978
imp 366 2979
imp 1241 2980
all 2981
all 2982
spec 460 101 641
spec 2983 17 2984
spec 2971 5 2985
spec 2961 1 2986
mp 448 2987 641
= 0 5
imp 2989 83
= 2 17
imp 2991 83
all 2992
imp 2993 83
spec 1427 5 1428
spec 91 5 641
mp 2994 2995 2996
= 135 1
* 101 0
mul0 101
law 3000
= 135 468
refl 137
law 3003
subst 3002 5 0 641 3004
subst 2998 2999 0 3001 3005
= 1 135
subst 3007 137 116 2907 3004
subst 1794 137 0 3006 3008
mp 466 641 3009
intro 3010
subst 171 0 5 641 1433
mp 284 3011 3012
intro 3013
mp 2990 2997 3014
mp 366 2988 3015
imp 221 83
spec 464 1 641
spec 463 5 3018
mp 3017 3019 641
mp 97 3016 3020
subst 2913 70 116 2954 3021
subst 1323 137 116 2907 3022
mp 2861 2862 3023
intro 3024
dne 3025
intro 3026
intro 3027
intro 3028
intro 3029
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
gen 3036
mp 514 2857 3037
intro 3038
mp 166 641 865
intro 3040
dne 3041
intro 3042
gen 3043
gen 3044
mp 465 3039 3045
intro 3046
* 225 17
+ 3048 1
= 3049 137
imp 3050 83
all 3051
imp 3052 83
= 450 3048
imp 3054 83
all 3055
imp 3056 83
* 228 101
= 2909 3058
imp 3059 83
all 3060
imp 3061 83
+ 3058 1
= 3063 5
imp 3064 83
all 3065
imp 3066 83
imp 3067 2913
imp 3062 3068
* 712 116
s 3070
+ 3071 1
= 3072 17
imp 3073 83
all 3074
imp 3075 83
= 3072 5
imp 3077 83
all 3078
imp 3079 83
imp 97 3080
imp 3076 3081
all 3082
s 137
spec 114 3084 641
spec 3083 1833 3085
spec 3069 70 3086
+ 135 51
+ 3088 1
= 3089 3048
imp 3090 83
all 3091
imp 3092 83
= 450 3088
imp 3094 83
all 3095
imp 3096 83
+ 667 51
= 2909 3098
imp 3099 83
all 3100
imp 3101 83
+ 3098 1
= 3103 5
imp 3104 83
all 3105
imp 3106 83
imp 3107 2913
imp 3102 3108
+ 137 51
spec 3083 3110 3085
spec 3109 1833 3111
= 3084 3110
= 449 1
imp 3114 2913
spec 99 3084 641
spec 3115 3110 3116
* 5 101
+ 51 3118
= 1 3088
= 3088 1
+ 3118 51
* 17 116
+ 3123 1
+ 1 3123
= 3124 3125
spec 15 3118 641
spec 3126 51 3127
+ 1 51
= 3088 3129
* 1 116
= 468 3131
spec 66 101 641
spec 3132 5 3133
refl 3110
law 3135
subst 3130 137 3118 3134 3136
subst 3121 3122 3119 3128 3137
subst 3120 3110 3119 3138 3136
s 3118
+ 3123 51
= 1 3141
= 3141 1
+ 3118 0
s 3144
+ 3123 0
s 3146
= 3147 173
add0 3118
law 3149
refl 3145
law 3151
subst 3148 3144 3118 3150 3152
addS 3118 0
law 3154
subst 3143 3145 3140 3153 3155
refl 3122
law 3157
subst 3142 3122 3140 3156 3158
= 449 173
refl 3084
law 3161
subst 3160 137 3118 3134 3162
subst 3114 3140 3122 3159 3163
subst 3114 3122 3119 3128 3164
subst 3114 3119 3110 3139 3165
mp 3113 3117 3166
mp 3097 3112 3167
+ 135 17
+ 3169 1
= 3170 3048
imp 3171 83
all 3172
imp 3173 83
= 3089 3169
imp 3175 83
all 3176
imp 3177 83
+ 667 101
= 3103 3179
imp 3180 83
all 3181
imp 3182 83
+ 3179 1
= 3184 5
imp 3185 83
all 3186
imp 3187 83
imp 3188 3107
imp 3183 3189
+ 3070 51
+ 3191 1
= 3192 17
imp 3193 83
all 3194
imp 3195 83
= 3192 5
imp 3197 83
all 3198
imp 3199 83
imp 97 3200
imp 3196 3201
all 3202
+ 137 5
spec 114 3110 641
spec 3203 3204 3205
spec 3190 1833 3206
= 136 135
imp 3208 83
all 3209
imp 3210 83
= 668 667
imp 3212 83
all 3213
imp 3214 83
+ 667 5
= 3103 3216
imp 3217 83
all 3218
imp 3219 83
imp 215 3220
imp 3215 3221
+ 3070 1
= 3223 3070
imp 3224 83
all 3225
imp 3226 83
+ 3070 17
+ 3228 1
+ 3070 5
= 3229 3230
imp 3231 83
all 3232
imp 3233 83
imp 97 3234
imp 3227 3235
all 3236
* 1235 227
+ 3238 1
= 3239 101
imp 3240 83
all 3241
imp 3242 83
+ 3238 17
+ 3244 1
= 3245 124
imp 3246 83
all 3247
imp 3248 83
imp 97 3249
imp 3243 3250
all 3251
all 3252
spec 133 137 641
spec 3253 137 3254
spec 3237 51 3255
spec 3222 5 3256
spec 86 137 641
mp 3211 3257 3258
mp 366 3259 641
mp 3178 3207 3260
= 3204 1833
= 3169 1
imp 3263 3188
spec 99 3204 641
spec 3264 1833 3265
+ 5 3118
= 1 3048
= 3048 1
+ 51 101
* 3270 5
+ 51 116
* 3272 17
= 3273 1
* 51 5
+ 3275 137
* 51 17
+ 3277 135
= 3278 1
+ 5 137
+ 17 135
= 3281 25
refl 3280
law 3283
subst 3282 137 3118 3134 3284
+ 1 135
= 3278 3286
spec 56 5 641
refl 3276
law 3289
subst 3287 3275 5 3288 3290
subst 3279 3280 3267 3285 3291
* 3272 1
+ 55 468
= 3293 3294
* 1044 1
+ 55 59
= 3296 3297
all 3298
spec 80 51 641
spec 3299 101 3300
spec 3295 5 3301
subst 3274 3276 3267 3292 3302
= 3048 1457
+ 101 51
= 117 1916
spec 15 101 641
spec 3306 51 3307
+ 116 51
= 1 3309
= 3309 1
+ 101 0
s 3312
+ 116 0
s 3314
= 3315 173
add0 101
law 3317
refl 3313
law 3319
subst 3316 3312 101 3318 3320
addS 101 0
law 3322
subst 3311 3313 248 3321 3323
refl 3305
law 3325
subst 3310 3305 248 3324 3326
subst 920 3305 3270 3308 3327
refl 1833
law 3329
subst 3304 248 3270 3328 3330
subst 3269 3271 3267 3303 3331
subst 3268 1833 3267 3332 3330
+ 3118 5
spec 3126 5 3127
= 3169 42
refl 3204
law 3337
subst 3336 137 3118 3134 3338
subst 3263 3334 3267 3335 3339
subst 3263 3267 1833 3333 3340
mp 3262 3266 3341
mp 3174 3261 3342
mp 3093 3168 3343
mp 3057 3087 3344
= 3063 264
imp 3346 83
all 3347
imp 3348 83
imp 110 3349
imp 1215 3350
= 2201 704
imp 3352 83
all 3353
imp 3354 83
imp 97 3355
imp 1225 3356
all 3357
= 2282 137
imp 3359 83
all 3360
imp 3361 83
imp 97 3362
imp 1241 3363
all 3364
all 3365
spec 146 248 641
spec 3366 17 3367
spec 3358 5 3368
spec 3351 1 3369
mp 448 3370 641
mp 97 3371 641
mp 3053 3345 3372
intro 3373
intro 3374
intro 3375
gen 3376
gen 3377
gen 3378
gen 3379
mp 461 3047 3380
intro 3381
* 17 0
mul0 17
law 3384
= 294 340
subst 3386 5 0 641 1460
subst 1454 3383 0 3385 3387
= 1 294
imp 743 404
imp 472 3390
spec 2949 101 2950
spec 3391 5 3392
mp 407 3393 641
mp 306 3394 641
subst 3389 69 101 3395 1460
subst 925 69 0 3388 3396
mp 402 641 3397
intro 3398
mp 284 3399 3012
intro 3400
mp 2990 2997 3401
mp 366 641 3402
= 928 101
spec 420 17 641
= 941 1
subst 3389 69 928 935 1460
subst 3406 69 101 3395 3407
mp 3404 3405 3408
intro 3409
mp 422 641 3410
= 340 5
imp 3412 83
all 3413
imp 3414 83
imp 172 110
imp 3415 3416
spec 400 5 641
spec 3417 101 3418
mp 422 3419 3410
mp 403 3420 641
mp 426 641 3421
= 17 173
imp 3423 83
all 3424
imp 284 83
spec 178 5 641
mp 3426 3427 3399
= 5 101
* 101 173
= 201 3430
* 116 173
= 200 3432
= 17 116
imp 3433 3434
= 3430 201
imp 3436 270
all 3437
spec 209 5 641
spec 3438 101 3439
spec 3435 1 3440
= 70 468
= 1 254
spec 2876 17 2904
mp 472 3444 641
mp 1299 3445 641
refl 294
law 3447
subst 3443 294 116 3446 3448
= 295 227
imp 3450 83
imp 293 3451
imp 3452 83
imp 3453 83
all 3454
imp 3455 83
imp 289 3456
imp 3457 83
imp 285 3458
imp 3459 83
spec 2930 5 2951
= 941 116
spec 474 101 641
* 101 116
= 3464 1
spec 3132 17 3133
subst 3443 294 941 3466 3448
subst 3465 294 116 3446 3467
mp 3462 3463 3468
intro 3469
mp 476 3461 3470
mp 3460 3471 641
subst 1454 116 294 3449 3472
subst 3406 69 294 3473 3407
subst 3442 17 173 641 3474
mp 3431 3441 3475
mp 3429 641 3476
intro 3477
gen 3478
mp 3425 3428 3479
intro 3480
dne 3481
mp 427 3422 3482
intro 3483
mp 430 3411 3484
intro 3485
mp 433 3403 3486
intro 3487
intro 3488
intro 3489
intro 3490
intro 3491
gen 3492
gen 3493
gen 3494
gen 3495
mp 444 3382 3496
intro 3497
all 346
imp 3499 83
= 102 137
imp 3501 83
all 3502
imp 3503 83
= 117 135
imp 3505 83
all 3506
imp 3507 83
= 117 5
imp 3509 83
all 3510
imp 3511 83
imp 664 3512
imp 3508 3513
= 697 17
imp 3515 83
all 3516
imp 3517 83
= 697 5
imp 3519 83
all 3520
imp 3521 83
imp 97 3522
imp 3518 3523
all 3524
spec 114 17 641
spec 3525 70 3526
spec 3514 5 3527
= 117 264
imp 3529 83
all 3530
imp 3531 83
imp 215 3532
spec 393 17 641
spec 3533 1 3534
mp 215 3535 2393
mp 3504 3528 3536
= 137 1
imp 3538 664
spec 99 70 641
spec 3539 5 3540
mp 356 3541 641
mp 3500 3537 3542
intro 3543
= 137 340
refl 70
law 3546
subst 3545 1 0 641 3547
subst 3538 3383 0 3385 3548
= 1 137
subst 3550 70 5 641 3547
subst 271 70 0 3549 3551
mp 284 641 3552
intro 3553
mp 172 3544 3554
mp 106 641 3555
intro 3556
gen 3557
mp 396 641 3558
intro 3559
dne 3560
intro 3561
intro 3562
gen 3563
gen 3564
mp 401 3498 3565
intro 3566
+ 1054 1
= 3568 69
imp 3569 83
all 3570
imp 3571 83
= 25 1054
imp 3573 83
all 3574
imp 3575 83
= 102 1056
imp 3577 83
all 3578
imp 3579 83
+ 1056 1
= 3581 5
imp 3582 83
all 3583
imp 3584 83
imp 3585 110
imp 3580 3586
= 117 17
imp 3588 83
all 3589
imp 3590 83
imp 97 3512
imp 3591 3592
all 3593
* 5 51
spec 114 5 641
spec 3594 3595 3596
spec 3587 59 3597
= 5 3595
spec 2366 3595 2367
= 1 1054
spec 53 5 641
refl 3595
law 3603
subst 3601 3595 5 3602 3604
mp 3599 3600 3605
mp 3576 3598 3606
= 25 17
imp 3608 83
all 3609
imp 3610 83
= 3581 137
imp 3612 83
all 3613
imp 3614 83
imp 215 3615
imp 686 3616
all 696
= 703 137
imp 3619 83
all 3620
imp 3621 83
imp 97 3622
imp 1785 3623
all 3624
all 3625
spec 146 5 641
spec 3626 5 3627
spec 3618 51 3628
spec 3617 1 3629
spec 86 5 641
mp 3611 3630 3631
mp 215 3632 641
mp 3572 3607 3633
intro 3634
gen 3635
gen 3636
mp 394 3567 3637
intro 3638
imp 319 374
imp 407 3640
= 468 17
imp 3642 83
all 3643
imp 3644 83
= 265 17
imp 3646 83
imp 263 3647
imp 3648 83
imp 3649 83
all 3650
imp 3651 83
imp 481 3652
imp 3653 83
imp 736 3654
imp 3655 83
imp 3656 3412
imp 3645 3657
all 3658
spec 360 5 641
spec 3659 17 3660
spec 3641 1 3661
mp 377 3662 641
mp 373 3663 641
intro 3664
mp 379 641 3665
spec 375 1 641
mp 378 3667 641
intro 3668
intro 3669
mp 380 3666 3670
intro 3671
intro 3672
gen 3673
gen 3674
gen 3675
mp 387 3639 3676
intro 3677
= 137 17
= 265 101
imp 3680 83
imp 263 3681
imp 3682 83
imp 3683 83
all 3684
imp 3685 83
imp 481 3686
imp 3687 83
imp 736 3688
imp 3689 83
= 136 101
imp 3691 83
imp 263 3692
imp 3693 83
imp 3694 83
all 3695
imp 3696 83
imp 481 3697
imp 3698 83
imp 477 3699
imp 3700 83
imp 466 283
= 668 116
imp 3703 83
imp 1323 3704
imp 3705 83
imp 3706 83
all 3707
imp 3708 83
imp 1319 3709
imp 3710 83
imp 3702 3711
imp 3712 83
= 1527 116
imp 3714 83
imp 1323 3715
imp 3716 83
imp 3717 83
all 3718
imp 3719 83
imp 1319 3720
imp 3721 83
imp 2867 3722
imp 3723 83
imp 3724 271
imp 3713 3725
imp 2882 284
= 719 227
imp 3728 83
imp 1550 3729
imp 3730 83
imp 3731 83
all 3732
imp 3733 83
imp 2887 3734
imp 3735 83
imp 3727 3736
imp 3737 83
= 1552 227
imp 3739 83
imp 1550 3740
imp 3741 83
imp 3742 83
all 3743
imp 3744 83
imp 2887 3745
imp 3746 83
imp 2883 3747
imp 3748 83
imp 3749 93
imp 3738 3750
all 3751
= 295 712
imp 3753 83
imp 293 3754
imp 3755 83
imp 3756 83
all 3757
imp 3758 83
imp 289 3759
imp 3760 83
imp 285 3761
imp 3762 83
= 308 712
imp 3764 83
imp 293 3765
imp 3766 83
imp 3767 83
all 3768
imp 3769 83
imp 289 3770
imp 3771 83
imp 307 3772
imp 3773 83
imp 3774 93
imp 3763 3775
all 3776
all 3777
spec 324 17 641
spec 3778 101 3779
spec 3752 5 3780
spec 3726 1 3781
mp 3701 3782 641
+ 340 0
= 3784 17
imp 3785 83
imp 481 3786
imp 3787 83
= 703 116
imp 3789 83
imp 1323 3790
imp 3791 83
imp 3792 83
all 3793
imp 3794 83
imp 1319 3795
imp 3796 83
imp 1315 3797
imp 3798 83
imp 3683 3799
imp 3717 3738
all 3801
imp 2514 3763
all 3803
all 3804
spec 338 17 641
spec 3805 101 3806
spec 3802 1 3807
spec 3800 0 3808
= 0 101
imp 3810 83
= 2 116
imp 3812 83
all 3813
imp 3814 83
spec 1427 101 1428
spec 91 101 641
mp 3815 3816 3817
subst 171 0 101 641 1433
mp 402 641 3819
intro 3820
mp 3811 3818 3821
mp 481 641 3822
+ 264 0
= 3824 1
= 1 264
spec 3132 1 3133
refl 340
law 3828
subst 3826 340 932 3827 3829
+ 932 0
add0 932
law 3832
+ 1 0
= 3824 3834
refl 3784
law 3836
subst 3835 340 932 3827 3837
subst 3825 3831 932 3833 3838
subst 3825 932 340 3830 3839
subst 3825 340 17 641 3840
mp 3785 3823 3841
intro 3842
mp 3788 3809 3843
mp 3690 3783 3844
subst 3002 5 1 3845 3004
subst 2998 340 17 641 3846
mp 3679 641 3847
intro 3848
* 0 17
= 3850 1
= 1455 1
= 1455 64
refl 101
law 3854
subst 1269 101 0 641 3855
refl 48
law 3857
subst 3853 0 101 3856 3858
subst 3852 340 17 641 3859
= 1 1455
spec 49 1 641
subst 3861 48 0 3862 3858
subst 3851 0 48 3863 1456
subst 3851 48 17 3860 3864
= 135 1457
subst 3866 101 0 641 3004
subst 2998 1455 17 3865 3867
mp 3679 641 3868
intro 3869
mp 403 3849 3870
intro 3871
dne 3872
mp 3679 641 3873
intro 3874
gen 3875
mp 343 641 3876
intro 3877
dne 3878
intro 3879
intro 3880
gen 3881
gen 3882
gen 3883
mp 361 3678 3884
intro 3885
mp 285 641 2488
spec 300 1 641
mp 334 3888 641
intro 3889
intro 3890
mp 303 3887 3891
intro 3892
intro 3893
gen 3894
gen 3895
gen 3896
gen 3897
mp 339 3886 3898
intro 3899
mp 289 1484 1437
mp 489 641 641
intro 3902
intro 3903
mp 491 641 3904
intro 3905
dne 3906
mp 481 3907 3822
= 101 17
imp 3909 167
= 668 712
imp 3911 83
imp 1323 3912
imp 3913 83
= 116 101
imp 3915 272
imp 3916 83
imp 3914 3917
imp 1526 3918
spec 1563 17 1636
spec 3919 1 3920
mp 1517 3921 641
mp 485 3922 641
mp 3909 641 641
intro 3924
intro 3925
mp 3910 3923 3926
intro 3927
dne 3928
intro 3929
mp 482 641 641
intro 3931
intro 3932
mp 484 641 3933
intro 3934
dne 3935
mp 482 3930 3936
intro 3937
mp 263 641 641
intro 3939
intro 3940
mp 484 641 3941
intro 3942
dne 3943
mp 263 3938 3944
intro 3945
mp 485 3946 641
mp 3909 641 3947
intro 3948
gen 3949
mp 487 3908 3950
intro 3951
dne 3952
intro 3953
mp 296 3954 1695
intro 3955
mp 293 3956 1703
intro 3957
mp 299 3958 641
mp 37 641 3959
intro 3960
gen 3961
mp 301 3901 3962
intro 3963
dne 3964
mp 93 641 3965
intro 3966
mp 307 641 641
intro 3968
intro 3969
mp 318 641 3970
intro 3971
dne 3972
mp 283 3973 641
subst 2352 1 0 3974 2370
mp 285 641 641
intro 3976
intro 3977
mp 305 641 3978
intro 3979
dne 3980
mp 283 3981 641
subst 271 0 1 3975 3982
mp 93 641 3983
intro 3984
mp 1401 3967 3985
intro 3986
dne 3987
intro 3988
intro 3989
gen 3990
gen 3991
gen 3992
gen 3993
mp 325 3900 3994
intro 3995
mp 282 3996 2004
intro 3997
mp 247 3998 2349
intro 3999
mp 224 4000 2378
intro 4001
mp 217 4002 2847
intro 4003
imp 106 83
= 201 200
= 25 101
imp 4007 83
all 4008
imp 4009 83
= 102 116
imp 4011 83
all 4012
imp 4013 83
= 200 3430
= 17 101
imp 4015 4016
imp 4014 4017
imp 3591 3437
all 4019
spec 206 5 641
spec 4020 17 4021
spec 4018 1 4022
imp 3512 83
imp 4024 1811
spec 186 17 641
spec 4025 5 4026
mp 4005 4027 641
mp 4010 4023 4028
* 101 6
= 1 4030
refl 200
law 4032
subst 4031 200 201 641 4033
mp 4006 4029 4034
subst 427 5 17 4035 2443
mp 37 641 4036
intro 4037
= 3430 200
imp 4039 3909
imp 121 4040
= 3432 201
imp 4042 1532
imp 3518 4043
all 4044
spec 206 17 641
spec 4045 5 4046
spec 4041 1 4047
mp 106 4048 641
mp 202 4049 641
mp 37 641 4050
intro 4051
mp 4005 4038 4052
intro 4053
dne 4054
intro 4055
gen 4056
gen 4057
gen 4058
mp 210 4004 4059
intro 4060
* 1 6
= 4062 0
= 116 117
= 1 3314
refl 3312
law 4066
subst 4065 3312 101 3318 4067
subst 4064 0 1 2450 4068
subst 925 102 17 641 4069
intro 4070
= 2784 0
= 940 0
imp 4073 171
spec 198 64 641
spec 4074 1 4075
+ 928 5
= 4077 1
* 5 148
= 1 4079
mulS 1 5
law 4081
refl 4062
law 4083
subst 4080 4062 2784 4082 4084
subst 4078 4062 0 641 4085
mp 4072 4076 4086
mp 171 4071 4087
intro 4088
+ 4030 4062
+ 4030 0
= 4090 4091
+ 1 4079
= 4093 3834
= 4079 0
imp 4094 4095
* 17 248
+ 1 4097
= 4098 13
= 4097 5
imp 4099 4100
all 4101
spec 46 4062 641
spec 4102 0 4103
spec 4096 4030 4104
* 116 148
+ 4106 4079
= 4107 1
* 102 6
* 1010 148
= 4110 1
+ 4106 0
= 1 4112
add0 4030
law 4114
refl 4091
law 4116
subst 4113 4091 4030 4115 4117
= 1 4106
refl 4030
law 4120
subst 4119 4030 618 641 4121
subst 1043 4030 4091 4118 4122
* 1 148
= 4110 4124
refl 4109
law 4126
subst 4125 102 17 641 4127
subst 4111 618 4091 4123 4128
+ 3118 101
+ 64 4130
+ 1 4131
= 1 4110
* 1050 1044
+ 5 116
* 4135 1046
= 4136 1
+ 1 64
+ 4138 4130
+ 5 928
+ 4140 1
+ 5 940
= 4141 4142
spec 23 1 641
spec 22 64 4144
spec 4143 4130 4145
* 1 1044
* 101 1044
+ 4147 4148
* 5 1046
* 116 1046
+ 4150 4151
= 4152 1
+ 4138 4148
+ 4140 4151
= 4155 4141
= 4151 1
+ 101 3118
spec 3306 3118 3307
+ 1056 137
* 116 51
+ 4161 135
= 4162 1
+ 101 137
+ 116 135
= 4165 117
refl 4164
law 4167
subst 4166 137 3118 3134 4168
= 4162 3286
spec 53 101 641
refl 4160
law 4172
subst 4170 1056 101 4171 4173
subst 4163 4164 4158 4169 4174
* 116 211
+ 4161 468
= 4176 4177
* 227 8
+ 704 1337
= 4179 4180
all 4181
spec 74 101 641
spec 4182 51 4183
spec 4178 5 4184
subst 4157 4160 4158 4175 4185
subst 4157 4158 4130 4159 4186
refl 4154
law 4188
subst 4156 4148 4130 4187 4189
+ 1 4151
= 4152 4191
= 4150 1
+ 52 64
+ 3595 928
= 4195 929
spec 53 1 641
refl 4194
law 4198
subst 4196 52 1 4197 4199
* 5 211
+ 3595 59
= 4201 4202
spec 74 1 641
spec 73 51 4204
spec 4203 5 4205
subst 4193 4194 4138 4200 4206
refl 4149
law 4208
subst 4192 4147 4138 4207 4209
subst 4153 4154 4139 4190 4210
* 4135 1
+ 59 468
= 4212 4213
spec 80 1 641
spec 79 101 4215
spec 4214 1044 4216
subst 4137 4149 4139 4211 4217
subst 4137 4139 4132 4146 4218
* 1050 6
* 4135 148
= 4221 4212
refl 4220
law 4223
subst 4222 6 1044 1107 4224
spec 3306 1 3307
subst 4125 102 1050 4226 4127
subst 4111 4220 4134 4225 4227
subst 4111 4134 4132 4219 4228
subst 4133 4109 4132 4229 4127
+ 4130 4138
+ 3123 116
+ 4232 4140
= 4233 1
+ 64 101
+ 1 4235
+ 3118 4236
+ 928 116
+ 5 4238
+ 3123 4239
= 4240 1
+ 3118 4235
+ 1 4242
+ 3123 4238
+ 5 4244
= 4245 8
+ 3123 940
+ 928 3124
= 4247 4248
* 101 227
+ 4250 8
+ 4250 1
+ 5 4252
= 4251 4253
all 4254
spec 34 3118 641
spec 4255 64 4256
spec 4249 101 4257
refl 4243
law 4259
subst 4246 4242 4131 4258 4260
+ 3123 8
+ 5 3124
= 4262 4263
spec 4255 1 4256
spec 4264 4235 4265
subst 4241 4243 4132 4261 4266
+ 101 4138
+ 3118 4268
+ 116 4140
+ 3123 4270
= 4271 3124
= 4270 1
+ 101 64
+ 1 4274
+ 116 928
+ 5 4276
= 4277 8
spec 3306 64 3307
refl 4275
law 4280
subst 4278 4274 4235 4279 4281
+ 116 8
+ 5 117
= 4283 4284
+ 227 8
+ 5 697
= 4286 4287
all 4288
spec 34 101 641
spec 4289 1 4290
spec 4285 64 4291
subst 4273 4275 4236 4282 4292
refl 4269
law 4294
subst 4272 4268 4236 4293 4295
+ 4232 1
+ 3123 117
= 4297 4298
+ 4250 5
+ 4300 1
= 4301 4251
all 4302
spec 23 3118 641
spec 4303 101 4304
spec 4299 4138 4305
subst 4234 4269 4237 4296 4306
subst 4234 4237 4132 4267 4307
+ 4130 4062
+ 4232 4079
= 4310 4297
= 4079 1
= 4079 59
subst 4313 6 1044 1107 4084
subst 4312 4147 4138 4207 4314
refl 4309
law 4316
subst 4311 4062 4138 4315 4317
= 4107 4093
= 4106 1
= 4106 468
subst 4321 6 1044 1107 4121
subst 4320 4148 4130 4187 4322
refl 4090
law 4324
subst 4319 4030 4130 4323 4325
subst 4108 4309 4231 4318 4326
subst 4108 4231 4132 4308 4327
subst 4108 4132 4109 4230 4328
subst 4108 4109 4091 4129 4329
mp 4092 4105 4330
mp 4063 4089 4331
mp 3909 641 4332
intro 4333
gen 4334
mp 105 641 4335
intro 4336
dne 4337
intro 4338
intro 4339
gen 4340
gen 4341
gen 4342
mp 207 4061 4343
intro 4344
+ 5 173
= 4346 0
= 173 0
imp 4347 4348
imp 197 4349
all 4350
= 3834 0
= 0 0
imp 4352 4353
ind 197
intro 1433
mp 4354 4355 4356
= 9 0
nz 8
law 4359
s 18
= 4361 1
+ 17 6
= 1 4363
addS 5 1
law 4365
refl 4346
law 4367
subst 4364 4346 9 4366 4368
subst 4362 4346 0 641 4369
mp 4358 4360 4370
intro 4371
dne 4372
intro 4373
intro 4374
gen 4375
mp 4351 4357 4376
gen 4377
mp 199 4345 4378
intro 4379
= 149 17
imp 4381 83
all 4382
imp 4383 83
spec 161 5 641
= 249 17
imp 4386 83
all 4387
imp 4388 83
imp 97 852
imp 4389 4390
= 226 17
imp 4392 83
all 4393
imp 4394 83
imp 97 1737
imp 4395 4396
all 4397
spec 114 6 641
spec 4398 1 4399
spec 4391 5 4400
imp 272 852
imp 110 4402
spec 190 5 641
spec 4403 1 4404
mp 97 4405 641
mp 167 4406 641
mp 166 4401 4407
mp 184 4408 641
mp 4384 4385 4409
intro 4410
dne 4411
intro 4412
intro 4413
gen 4414
gen 4415
mp 195 4380 4416
intro 4417
mp 172 2844 641
spec 446 1 641
+ 225 5
= 4421 1
= 1 122
refl 124
law 4424
subst 4423 124 17 641 4425
subst 550 17 124 4426 2483
= 4421 117
+ 51 1050
+ 101 173
+ 116 6
= 1 4431
= 4431 1
+ 101 211
+ 116 1044
= 4435 1
+ 51 102
+ 51 1010
= 4438 211
refl 4437
law 4440
subst 4439 102 1050 4226 4441
+ 116 211
+ 51 117
= 4443 4444
spec 4289 51 4290
spec 4445 1 4446
subst 4436 4437 4429 4442 4447
= 4431 117
= 6 1
spec 15 1 641
spec 14 51 4451
= 1 1084
= 1084 1
s 3834
= 1092 173
add0 1
law 4457
refl 4455
law 4459
subst 4456 3834 1 4458 4460
addS 1 0
law 4462
subst 4454 4455 173 4461 4463
refl 3129
law 4465
subst 4453 3129 173 4464 4466
subst 4450 3129 211 4452 4467
refl 4430
law 4469
subst 4449 173 211 4468 4470
subst 4433 4434 4429 4448 4471
subst 4432 4430 4429 4472 4470
+ 3270 1
+ 3272 5
= 4475 1
+ 3272 1
= 4477 4444
+ 1044 1
+ 51 8
= 4479 4480
all 4481
spec 23 51 641
spec 4482 101 4483
spec 4478 1 4484
subst 4476 4437 4429 4442 4485
= 4421 13
refl 249
law 4488
subst 4487 248 3270 3328 4489
subst 4422 4474 4429 4486 4490
subst 4422 4429 4430 4473 4491
subst 4428 173 5 2521 4492
subst 4422 124 17 4427 4493
mp 4386 4420 4494
intro 4495
mp 448 641 4496
intro 4497
gen 4498
mp 176 4419 4499
intro 4500
dne 4501
mp 4389 641 4502
intro 4503
= 101 102
= 1 3312
add0 17
law 4507
refl 1093
law 4509
subst 4506 1093 17 4508 4510
subst 4505 0 1 2450 4511
subst 1505 25 5 641 4512
mp 37 641 4513
intro 4514
dne 4515
mp 4389 641 4516
intro 4517
mp 172 4504 4518
intro 4519
dne 4520
mp 4389 641 4521
intro 4522
gen 4523
mp 96 641 4524
intro 4525
dne 4526
intro 4527
intro 4528
gen 4529
gen 4530
mp 191 4418 4531
intro 4532
= 8 148
imp 4534 83
all 4535
imp 4536 83
imp 462 4537
all 4538
imp 186 4539
all 4540
imp 91 83
imp 196 83
all 4543
imp 4544 83
imp 4542 4545
all 4546
ind 186
mp 91 641 2388
intro 4549
dne 4550
intro 4551
gen 4552
mp 4547 4548 4553
= 25 248
imp 4555 83
all 4556
imp 4557 83
= 8 225
imp 4559 83
all 4560
imp 4561 83
spec 155 1 641
spec 154 17 4563
spec 4025 1 641
imp 3512 1765
spec 155 17 641
spec 4566 1 4567
mp 110 4568 641
subst 1737 173 5 2521 4569
mp 4389 641 4570
intro 4571
mp 2356 4565 4572
mp 2360 4564 4573
subst 4562 173 5 2521 4574
mp 4558 641 4575
intro 4576
gen 4577
mp 176 4419 4578
intro 4579
dne 4580
mp 4537 641 4581
intro 4582
= 8 248
imp 4584 83
all 4585
imp 4586 83
spec 91 6 641
subst 4587 0 1 2450 4588
mp 4537 641 4589
intro 4590
mp 172 4583 4591
intro 4592
dne 4593
intro 4594
gen 4595
intro 4596
gen 4597
mp 4541 4554 4598
mp 187 4533 4599
intro 4600
imp 4348 83
= 6 173
imp 4603 83
all 4604
imp 4605 83
imp 4602 4606
imp 178 4607
all 4608
imp 4353 83
= 0 173
imp 4611 83
all 4612
imp 4613 83
imp 4610 4614
ind 178
mp 4353 641 1433
intro 4617
dne 4618
intro 4619
mp 4615 4616 4620
= 173 173
spec 4604 1 641
refl 173
law 4624
mp 4622 4623 4625
intro 4626
intro 4627
intro 4628
gen 4629
mp 4609 4621 4630
mp 179 4601 4631
intro 4632
mp 166 4401 641
spec 99 1 641
spec 98 5 4635
subst 427 5 1 641 2443
mp 2352 4636 4637
mp 184 4634 4638
mp 4384 4385 4639
intro 4640
intro 4641
gen 4642
gen 4643
mp 170 4633 4644
intro 4645
nz 1
law 4647
= 4346 1091
+ 1 6
= 4650 3834
= 6 0
imp 4651 4652
+ 1 148
= 4654 13
= 148 5
imp 4655 4656
all 4657
spec 46 173 641
spec 4658 0 4659
spec 4653 5 4660
= 4363 1
+ 148 5
= 4663 1
= 1 1093
refl 1091
law 4666
subst 4665 1091 5 1097 4667
subst 4664 5 1091 4668 641
+ 51 13
= 1 4663
+ 1046 5
= 4672 1
+ 51 18
= 4674 211
spec 1085 1 1086
refl 4480
law 4677
subst 4675 8 13 4676 4678
+ 1046 1
+ 51 25
= 4680 4681
spec 4482 5 4483
spec 4682 1 4683
subst 4673 4480 4670 4679 4684
= 4663 13
refl 7
law 4687
subst 4686 6 1044 1107 4688
subst 4664 4479 4670 4685 4689
subst 4671 7 4670 4690 4688
+ 5 211
+ 17 1044
= 4693 1
+ 17 211
= 4695 4681
+ 101 8
+ 5 102
= 4697 4698
all 4699
spec 34 5 641
spec 4700 51 4701
spec 4696 1 4702
subst 4694 4480 4670 4679 4703
= 4363 25
subst 4705 173 211 4468 4368
subst 4662 4692 4670 4704 4706
subst 4662 4670 7 4691 4707
subst 4662 7 1091 4669 4708
mp 4649 4661 4709
mp 4348 4648 4710
mp 83 641 4711
intro 4712
gen 4713
mp 159 641 4714
intro 4715
dne 4716
intro 4717
gen 4718
mp 162 4646 4719
intro 4720
spec 1800 1 641
= 1192 173
= 1 124
refl 25
law 4725
subst 4724 25 5 641 4726
subst 427 5 25 4727 2443
= 1192 1
+ 51 42
s 25
= 1 1193
= 1193 1
+ 42 51
+ 5 101
+ 4735 51
= 4736 1
+ 1 1046
= 4692 4480
spec 34 1 641
spec 33 51 4740
spec 4739 17 4741
+ 1 1088
+ 5 3305
= 4744 8
spec 1051 51 1052
refl 4743
law 4747
subst 4745 1088 1046 4746 4748
+ 4735 1
= 4750 4698
spec 22 17 4144
spec 4751 51 4752
subst 4737 4743 4738 4749 4753
subst 4737 4738 4730 4742 4754
s 42
= 1 4736
+ 42 0
s 4758
+ 4735 0
s 4760
= 4761 173
add0 42
law 4763
refl 4759
law 4765
subst 4762 4758 42 4764 4766
addS 42 0
law 4768
subst 4737 4759 4756 4767 4769
refl 4734
law 4771
subst 4757 4734 4756 4770 4772
= 1193 173
spec 1051 1 1052
refl 4731
law 4776
subst 4774 25 42 4775 4777
subst 4733 4756 4734 4773 4778
subst 4733 4734 4730 4755 4779
subst 4732 4731 4730 4780 4777
+ 3270 5
= 4782 1
+ 51 124
= 4784 211
refl 4681
law 4786
subst 4785 25 42 4775 4787
= 4474 4437
spec 4482 17 4483
spec 4789 1 4790
subst 4783 4681 4730 4788 4791
= 1192 13
= 248 1
= 1 3305
= 3305 1
= 3313 173
refl 1094
law 4798
subst 4797 1093 17 4508 4799
addS 17 0
law 4801
subst 4796 1094 148 4800 4802
refl 1088
law 4804
subst 4795 1088 148 4803 4805
subst 4794 1088 1046 4746 4806
refl 149
law 4808
subst 4793 148 1046 4807 4809
subst 4729 4680 4730 4792 4810
subst 4729 4730 4731 4781 4811
subst 4723 25 5 4728 4812
mp 150 4722 4813
intro 4814
mp 1802 641 4815
intro 4816
gen 4817
mp 96 641 4818
intro 4819
dne 4820
intro 4821
gen 4822
gen 4823
mp 156 4721 4824
intro 4825
= 668 135
imp 4827 83
all 4828
imp 4829 83
= 3223 667
imp 4831 83
all 4832
imp 4833 83
+ 3118 468
+ 667 4835
= 4836 135
spec 4832 4835 641
+ 3123 64
+ 3070 4839
= 4840 932
+ 712 17
= 1 4842
refl 1020
law 4844
subst 4843 1020 116 641 4845
subst 1335 116 1020 4846 1930
* 4842 5
+ 3123 4848
+ 3070 4849
* 4842 1
= 4850 4851
= 1 1010
refl 102
law 4854
subst 4853 102 17 641 4855
subst 550 17 102 4856 2483
= 4850 1
+ 3118 4250
+ 1983 4859
+ 64 4860
* 1020 102
* 4842 1010
= 1 4863
= 4863 1
+ 5 227
* 4866 1050
+ 17 712
* 4868 4135
= 4869 1
+ 64 3118
+ 1983 4250
+ 4871 4872
+ 928 3123
* 5 712
* 116 712
+ 4875 4876
+ 4874 4877
= 4878 1
+ 3118 4872
+ 64 4880
+ 3123 4877
+ 928 4882
= 4883 940
+ 4875 1
+ 3123 4885
+ 4875 3124
= 4886 4887
spec 4255 1983 4256
spec 4888 4250 4889
refl 4881
law 4891
subst 4884 4880 4860 4890 4892
+ 4874 1
= 4894 4248
+ 941 5
+ 4896 1
+ 941 8
= 4897 4898
all 4899
spec 23 64 641
spec 4900 3118 4901
spec 4895 4872 4902
subst 4879 4881 4861 4893 4903
* 5 1050
* 227 1050
+ 4905 4906
* 17 4135
* 712 4135
+ 4908 4909
= 4910 1
+ 4871 4906
+ 4874 4909
= 4913 4894
= 4909 1
+ 1337 667
+ 1551 3070
= 4917 1
+ 1983 667
+ 4875 3070
= 4920 4885
* 1 712
= 2877 4922
spec 66 227 641
spec 4923 101 4924
refl 4919
law 4926
subst 4921 667 4250 4925 4927
+ 1 3070
= 4917 4929
spec 4923 1 4924
refl 4916
law 4932
subst 4930 1337 1983 4931 4933
subst 4918 4919 4872 4928 4934
* 712 8
+ 1551 2877
= 4936 4937
* 1235 8
* 1235 1
+ 1579 4940
= 4939 4941
all 4942
spec 74 227 641
spec 4943 1 4944
spec 4938 101 4945
subst 4915 4916 4872 4935 4946
refl 4912
law 4948
subst 4914 4906 4872 4947 4949
+ 1 4909
= 4910 4951
= 4908 1
+ 59 3118
+ 69 3123
= 4955 3125
= 70 1457
spec 66 5 641
spec 4957 1 4958
refl 4954
law 4960
subst 4956 59 64 4959 4961
* 101 8
+ 137 340
= 4963 4964
all 4965
spec 74 5 641
spec 4966 1 4967
spec 72 101 4968
subst 4953 4954 4871 4962 4969
refl 4907
law 4971
subst 4952 4905 4871 4970 4972
subst 4911 4912 4873 4950 4973
* 4868 1
+ 70 2877
= 4975 4976
* 124 1
+ 340 59
= 4978 4979
all 4980
spec 80 5 641
spec 4981 227 4982
spec 4977 1050 4983
subst 4870 4907 4873 4974 4984
subst 4870 4873 4861 4904 4985
* 4866 102
* 4868 1010
= 4988 4975
refl 4987
law 4990
subst 4989 102 1050 4226 4991
* 1 1010
= 4863 4993
+ 1 712
= 713 4995
spec 15 227 641
spec 4996 5 4997
refl 4862
law 4999
subst 4994 1020 4866 4998 5000
subst 4865 4987 4867 4992 5001
subst 4865 4867 4861 4986 5002
subst 4864 4862 4861 5003 5000
+ 1983 3118
+ 64 5005
+ 4250 5006
+ 4875 3123
+ 928 5008
+ 4876 5009
= 5010 1
+ 4250 5005
+ 64 5012
+ 4876 5008
+ 928 5014
= 5015 940
= 5014 1
+ 4250 3118
+ 1983 5018
+ 4876 3123
+ 4875 5020
= 5021 4885
+ 4876 1
+ 1 4876
= 5023 5024
spec 15 4250 641
spec 5025 3118 5026
refl 5019
law 5028
subst 5022 5018 4859 5027 5029
+ 4876 4885
+ 4875 5023
= 5031 5032
* 227 1235
+ 5034 8
+ 5034 1
+ 5 5036
= 5035 5037
all 5038
spec 34 4250 641
spec 5039 1983 5040
spec 5033 3118 5041
subst 5017 5019 4860 5030 5042
refl 5013
law 5044
subst 5016 5012 4860 5043 5045
+ 4876 940
+ 928 5023
= 5047 5048
spec 5039 64 5040
spec 5049 5005 5050
subst 5011 5013 4861 5046 5051
* 1020 1
+ 3118 5053
+ 4250 5054
+ 4876 4849
= 5056 5023
= 4849 1
+ 64 1983
+ 3118 5059
+ 928 4875
+ 3123 5061
= 5062 1
+ 3118 1983
+ 64 5064
+ 3123 4875
+ 928 5066
= 5067 940
spec 3126 1983 3127
refl 5065
law 5070
subst 5068 5064 5005 5069 5071
spec 4249 1983 4257
subst 5063 5065 5006 5072 5073
= 4849 3124
= 4848 1
* 4866 1
* 4868 5
= 5078 1
+ 59 1337
+ 69 1551
= 5081 1
+ 64 1337
+ 928 1551
= 5084 940
refl 5083
law 5086
subst 5085 1337 1983 4931 5087
+ 1 1551
= 5081 5089
refl 5080
law 5091
subst 5090 59 64 4959 5092
subst 5082 5083 5059 5088 5093
spec 4977 1 4983
subst 5079 5080 5059 5094 5095
= 4848 64
refl 5053
law 5098
subst 5097 1020 4866 4998 5099
subst 5076 5077 5059 5096 5100
refl 5054
law 5102
subst 5075 5053 5059 5101 5103
subst 5058 5060 5006 5074 5104
refl 5055
law 5106
subst 5057 5054 5006 5105 5107
+ 1 4849
= 4850 5109
+ 667 5054
refl 5111
law 5112
subst 5110 667 4250 4925 5113
subst 4858 5055 5007 5108 5114
subst 4858 5007 4861 5052 5115
subst 4858 4861 4862 5004 5116
subst 4852 102 17 4857 5117
subst 4841 1020 116 4847 5118
mp 4837 4838 5119
intro 5120
mp 4834 641 5121
intro 5122
gen 5123
mp 105 641 5124
intro 5125
dne 5126
mp 4830 641 5127
intro 5128
gen 5129
mp 120 641 5130
intro 5131
dne 5132
intro 5133
intro 5134
gen 5135
gen 5136
gen 5137
gen 5138
mp 147 4826 5139
intro 5140
+ 1159 1
= 5142 122
imp 5143 83
all 5144
imp 5145 83
+ 1178 1
= 5147 1159
imp 5148 83
all 5149
imp 5150 83
+ 1159 8
= 5152 122
spec 5149 8 641
+ 1178 18
= 5155 1050
+ 4842 1
= 5155 5157
= 5155 1
+ 101 227
+ 5 5160
+ 1 5161
+ 1020 102
+ 4842 1010
= 1 5164
= 5164 1
+ 4866 1050
+ 4868 4135
= 5168 1
+ 1 5160
+ 5 5170
spec 4700 1 4701
spec 32 5160 5172
+ 227 1050
+ 5 5174
+ 712 4135
+ 17 5176
= 5177 25
= 5176 1
+ 1 1159
+ 5 1178
= 5181 8
spec 4996 101 4997
refl 5180
law 5184
subst 5182 1159 5160 5183 5185
+ 712 8
+ 5 713
= 5187 5188
+ 1235 8
+ 1235 1
+ 5 5191
= 5190 5192
all 5193
spec 34 227 641
spec 5194 1 5195
spec 5189 101 5196
subst 5179 5180 5170 5186 5197
refl 5175
law 5199
subst 5178 5174 5170 5198 5200
+ 4868 1
+ 17 713
= 5202 5203
+ 124 1
= 5205 4697
all 5206
spec 23 5 641
spec 5207 227 5208
spec 5204 1050 5209
subst 5169 5175 5171 5201 5210
subst 5169 5171 5162 5173 5211
+ 4866 102
+ 4868 1010
= 5214 5202
refl 5213
law 5216
subst 5215 102 1050 4226 5217
+ 1 1010
= 5164 5219
refl 5163
law 5221
subst 5220 1020 4866 4998 5222
subst 5166 5213 5167 5218 5223
subst 5166 5167 5162 5212 5224
subst 5165 5163 5162 5225 5222
+ 5160 13
+ 116 712
+ 5 17
+ 5228 5229
= 5230 1
+ 1 4866
+ 101 5232
+ 5 4868
+ 116 5234
= 5235 1
+ 101 4866
+ 1 5237
+ 116 4868
+ 5 5239
= 5240 8
+ 116 25
+ 17 117
= 5242 5243
spec 4289 5 4290
spec 5244 227 5245
refl 5238
law 5247
subst 5241 5237 5161 5246 5248
spec 4285 4866 4291
subst 5236 5238 5162 5249 5250
+ 227 13
+ 101 5252
+ 712 5229
+ 116 5254
= 5255 117
= 5254 1
+ 1 1020
+ 5 4842
= 5259 8
refl 5258
law 5261
subst 5260 1020 4866 4998 5262
spec 5189 5 5196
subst 5257 5258 5232 5263 5264
refl 5253
law 5266
subst 5256 5252 5232 5265 5267
+ 5228 1
+ 116 713
= 5269 5270
+ 1020 1
= 5272 4286
all 5273
spec 23 101 641
spec 5274 227 5275
spec 5271 13 5276
subst 5231 5253 5233 5268 5277
subst 5231 5233 5162 5251 5278
+ 5160 8
+ 5228 18
= 5281 5269
refl 5280
law 5283
subst 5282 8 13 4676 5284
+ 1 18
= 5155 5286
refl 5152
law 5288
subst 5287 1159 5160 5183 5289
subst 5159 5280 5227 5285 5290
subst 5159 5227 5162 5279 5291
subst 5159 5162 5163 5226 5292
subst 5158 102 17 4857 5293
subst 5156 1020 116 4847 5294
mp 5153 5154 5295
intro 5296
mp 5151 641 5297
intro 5298
gen 5299
mp 105 641 5300
intro 5301
dne 5302
mp 5146 641 5303
intro 5304
gen 5305
mp 120 641 5306
intro 5307
dne 5308
intro 5309
intro 5310
gen 5311
gen 5312
gen 5313
gen 5314
mp 134 5141 5315
intro 5316
= 4283 17
spec 1783 8 641
+ 227 18
= 5320 1
= 5320 13
+ 227 17
= 1 5323
refl 1010
law 5325
subst 5324 1010 101 641 5326
subst 1269 101 1010 5327 3855
+ 1 4135
+ 1010 1
+ 5323 5
= 1 5331
= 5331 1
+ 4135 1
+ 17 227
+ 5335 5
= 5336 1
+ 5 1916
spec 32 116 5172
+ 17 1020
= 5340 25
= 697 1919
spec 15 116 641
spec 5342 1 5343
refl 4284
law 5345
subst 5341 117 1916 5344 5346
+ 5335 1
+ 17 697
= 5348 5349
spec 5207 116 5208
spec 5350 1 5351
subst 5337 4284 5338 5347 5352
subst 5337 5338 5329 5339 5353
= 5331 13
spec 5342 5 5343
refl 5330
law 5357
subst 5355 1010 4135 5356 5358
subst 5333 5334 5329 5354 5359
subst 5332 5330 5329 5360 5358
+ 116 13
+ 227 5229
= 5363 1
+ 5 5323
= 5365 8
refl 5219
law 5367
subst 5366 1010 4135 5356 5368
all 5189
spec 34 116 641
spec 5370 1 5371
spec 4288 5 5372
subst 5364 5219 5329 5369 5373
= 5320 697
refl 4283
law 5376
subst 5375 8 13 4676 5377
subst 5321 5362 5329 5374 5378
subst 5321 5329 5330 5361 5379
subst 5322 1010 101 5328 5380
subst 5321 102 17 4857 5381
mp 5318 5319 5382
intro 5383
mp 1785 641 5384
intro 5385
gen 5386
mp 105 641 5387
intro 5388
dne 5389
mp 3591 641 5390
intro 5391
gen 5392
mp 105 641 5393
intro 5394
dne 5395
intro 5396
intro 5397
gen 5398
gen 5399
gen 5400
mp 115 5317 5401
intro 5402
= 1091 1
spec 95 0 641
= 1093 1
subst 5406 5 1 641 1097
mp 5404 5405 5407
intro 5408
intro 5409
gen 5410
gen 5411
mp 100 5403 5412
intro 5413
spec 89 1 641
mp 3 5415 1453
intro 5416
gen 5417
mp 92 5414 5418
intro 5419
= 3834 1
spec 84 0 641
mp 5421 5422 4458
intro 5423
gen 5424
mp 87 5420 5425
intro 5426
* 1017 5
= 5428 1
* 1 18
* 5 1017
= 5431 1
+ 1457 64
+ 3118 928
= 5434 1
+ 70 64
+ 137 928
= 5437 308
spec 66 1 641
spec 65 5 5439
refl 5436
law 5441
subst 5438 64 59 5440 5442
= 5434 929
spec 65 17 5439
refl 5433
law 5446
subst 5444 1457 70 5445 5447
subst 5435 5436 77 5443 5448
* 5 102
+ 3118 59
= 5450 5451
spec 73 17 4204
spec 5452 5 5453
subst 5432 5433 77 5449 5454
* 1017 1
* 1 1017
= 5456 5457
spec 66 18 641
spec 5458 1 5459
subst 5429 5430 77 5455 5460
gen 5461
gen 5462
gen 5463
mp 81 5427 5464
intro 5465
* 17 4346
+ 69 200
= 5467 5468
imp 72 5469
all 5470
* 5 3834
* 5 0
+ 59 5473
= 5472 5474
ind 72
* 17 1091
= 5477 1
= 69 1
+ 59 0
+ 69 0
= 5481 330
= 1 3383
mul0 5
law 5484
refl 5473
law 5486
subst 5483 5473 0 5485 5487
refl 5480
law 5489
subst 5482 0 5473 5488 5490
= 1 5481
add0 59
law 5493
subst 5492 5480 59 5494 5490
subst 5479 5480 5474 5491 5495
= 5477 70
refl 5472
law 5498
subst 5497 3834 1 4458 5499
subst 5478 59 5474 5496 5500
mp 5475 5476 5501
* 101 4363
= 5503 1
* 17 9
* 101 4361
= 5506 1
+ 68 17
* 101 18
+ 5509 101
= 5510 1
+ 71 17
+ 294 137
+ 5513 101
= 5514 1
+ 70 17
+ 69 5516
+ 137 101
+ 294 5518
= 5519 295
mulS 17 1
law 5521
subst 4031 200 5516 5522 4033
refl 5517
law 5524
subst 5520 5516 200 5523 5525
+ 5513 1
+ 294 308
= 5527 5528
+ 1513 1
+ 254 8
= 5530 5531
all 5532
spec 23 69 641
spec 5533 70 5534
spec 5529 17 5535
subst 5515 5517 5468 5526 5536
= 5510 1050
refl 5508
law 5539
subst 5538 68 71 641 5540
subst 5511 5512 5468 5537 5541
mulS 17 8
law 5543
subst 5507 5508 5468 5542 5544
= 5503 340
refl 5467
law 5547
subst 5546 4346 9 4366 5548
subst 5504 5505 5468 5545 5549
intro 5550
gen 5551
mp 5471 5502 5552
gen 5553
gen 5554
mp 75 5466 5555
intro 5556
* 173 5
= 201 5558
imp 65 5559
all 5560
* 1 0
= 5562 48
ind 65
= 5473 1
mul0 1
law 5566
subst 5565 0 48 3863 5567
mp 5563 5564 5568
= 618 1
+ 59 5
+ 69 17
= 5572 1
+ 64 5
* 6 17
= 1 5575
spec 62 1 641
spec 61 5 5577
refl 5558
law 5579
subst 5576 5558 5574 5578 5580
= 5572 42
refl 5571
law 5583
subst 5582 59 64 641 5584
subst 5573 5574 5558 5581 5585
mulS 5 1
law 5587
subst 5570 5571 5558 5586 5588
intro 5589
gen 5590
mp 5561 5569 5591
gen 5592
mp 67 5557 5593
intro 5594
* 6 173
+ 201 173
= 5596 5597
imp 61 5598
all 5599
+ 5562 0
= 2659 5601
ind 61
= 2663 1
+ 5473 0
= 1 5605
add0 5562
law 5607
refl 5601
law 5609
subst 5606 5601 5562 5608 5610
= 1 5473
refl 5562
law 5613
subst 5612 5562 0 5567 5614
subst 1424 5562 5601 5611 5615
subst 5604 0 5601 5616 2667
mp 5602 5603 5617
* 148 6
= 5619 1
+ 1819 148
= 5621 1
+ 60 6
+ 69 5
+ 5624 148
= 5625 1
+ 60 5
s 5627
+ 5624 17
s 5629
= 5630 1
+ 5571 1
s 5632
+ 5572 5
s 5634
= 5635 1
+ 5571 173
+ 5572 6
= 5638 4650
= 1 618
refl 201
law 5641
subst 5640 201 5571 5588 5642
refl 5637
law 5644
subst 5639 5571 201 5643 5645
= 1 5638
addS 5571 1
law 5648
subst 5647 5637 5633 5649 5645
subst 5636 5637 5597 5646 5650
= 5630 173
+ 5624 1
+ 330 5
= 5653 5654
+ 926 1
+ 295 5
= 5656 5657
all 5658
spec 29 59 641
spec 5659 1 5660
spec 5655 5 5661
refl 5628
law 5663
subst 5652 5627 5632 5662 5664
subst 5631 5633 5597 5651 5665
addS 60 5
law 5667
subst 5626 5628 5597 5666 5668
= 5621 4654
subst 5670 58 60 641 2795
subst 5622 5623 5597 5669 5671
mulS 6 1
law 5673
subst 5620 2793 5597 5672 5674
intro 5675
gen 5676
mp 5600 5618 5677
gen 5678
mp 63 5595 5679
intro 5680
* 51 173
= 5682 173
imp 56 5683
all 5684
* 51 0
= 5686 0
ind 56
mul0 51
law 5689
mp 5687 5688 5690
* 51 6
= 5692 1
+ 55 51
+ 3275 51
= 5695 1
+ 55 0
s 5697
+ 3275 0
s 5699
= 5700 1
s 55
s 3275
= 5703 173
refl 5702
law 5705
subst 5704 55 1 641 5706
= 5700 173
add0 55
law 5709
refl 5698
law 5711
subst 5708 5697 55 5710 5712
subst 5701 5702 173 5707 5713
addS 55 0
law 5715
subst 5696 5698 173 5714 5716
mulS 51 1
law 5718
subst 5693 5694 173 5717 5719
intro 5720
gen 5721
mp 5685 5691 5722
mp 57 5681 5723
intro 5724
= 3595 1
+ 5562 1
+ 5473 5
= 5728 1
= 5728 13
refl 5727
law 5731
subst 5730 5562 0 5567 5732
subst 5729 2 1 1453 5733
mulS 1 0
law 5735
subst 5726 5727 1 5734 5736
gen 5737
mp 54 5725 5738
intro 5739
* 0 173
= 5741 0
imp 49 5742
all 5743
* 0 0
= 5745 0
ind 49
mul0 0
law 5748
mp 5746 5747 5749
* 0 6
= 5751 1
+ 48 0
+ 1455 0
= 5754 1
add0 48
law 5756
subst 5755 48 0 641 5757
mulS 0 1
law 5759
subst 5752 5753 0 5758 5760
intro 5761
gen 5762
mp 5744 5750 5763
mp 50 5740 5764
intro 5765
= 102 25
imp 5767 3909
= 117 8
imp 5769 1532
all 5770
spec 40 17 641
spec 5771 5 5772
spec 5768 1 5773
= 124 1
= 4735 1
spec 14 5 4451
subst 5776 13 8 5777 641
subst 5775 42 8 5778 4775
mp 36 5774 5779
intro 5780
gen 5781
gen 5782
gen 5783
mp 47 5766 5784
intro 5785
+ 17 173
= 5787 4346
imp 5788 37
imp 38 5789
all 5790
= 1091 3834
imp 5792 93
ind 38
subst 5406 3834 1 4458 641
subst 271 1091 1 5795 4668
intro 5796
mp 5793 5794 5797
= 4731 9
inj 25 8
law 5800
+ 101 6
= 5802 1
subst 5803 4346 9 4366 641
= 1 5802
addS 17 1
law 5806
refl 5787
law 5808
subst 5805 5787 4731 5807 5809
subst 4733 5787 9 5804 5810
mp 5799 5801 5811
mp 36 641 5812
intro 5813
intro 5814
gen 5815
mp 5791 5798 5816
gen 5817
gen 5818
mp 41 5786 5819
intro 5820
+ 101 18
= 5822 1
+ 1017 5
= 5824 1
+ 5229 1
+ 17 101
+ 5827 1
+ 17 102
= 5828 5829
spec 5207 17 5208
spec 5830 1 5831
= 5824 13
spec 1051 5 1052
refl 19
law 5835
subst 5833 18 5229 5834 5836
subst 5825 5826 31 5832 5837
= 1 5824
+ 1017 1
+ 101 25
= 5840 5841
= 5330 4283
all 5843
spec 23 17 641
spec 5844 5 5845
spec 5842 1 5846
subst 5839 19 20 5847 5836
subst 5823 19 31 5838 5848
gen 5849
gen 5850
gen 5851
mp 35 5821 5852
intro 5853
+ 17 13
+ 124 17
= 1 5856
spec 5844 1 5845
spec 5206 5 5858
refl 26
law 5860
subst 5857 26 5855 5859 5861
= 5822 102
refl 20
law 5864
subst 5863 8 13 4676 5865
subst 5823 5855 26 5862 5866
subst 5825 20 26 5867 5847
gen 5868
gen 5869
gen 5870
mp 30 5854 5871
intro 5872
+ 18 173
+ 17 4346
= 5874 5875
imp 21 5876
all 5877
+ 8 0
+ 5 3834
= 5879 5880
ind 21
+ 18 0
= 5883 1
= 18 25
= 1 1091
refl 3834
law 5887
subst 5886 3834 1 4458 5888
refl 8
law 5890
subst 5885 1 3834 5889 5891
add0 8
law 5893
subst 5884 8 5880 5892 5894
mp 5881 5882 5895
+ 1017 6
= 5897 1
s 19
s 5824
= 5900 1
s 20
s 5822
= 5903 1
+ 17 9
+ 101 4361
= 5906 102
refl 5905
law 5908
subst 5907 9 4346 4369 5909
= 1 5906
addS 17 8
law 5912
subst 5911 5905 5902 5913 5909
subst 5904 5905 5875 5910 5914
= 5900 173
refl 5899
law 5917
subst 5916 19 20 641 5918
subst 5901 5902 5875 5915 5919
addS 18 1
law 5921
subst 5898 5899 5875 5920 5922
intro 5923
gen 5924
mp 5878 5896 5925
gen 5926
gen 5927
mp 24 5873 5928
intro 5929
+ 173 5
= 4346 5931
imp 14 5932
all 5933
= 3834 2
ind 14
+ 0 5
= 1 5937
refl 2
law 5939
subst 5938 2 1 1453 5940
subst 5404 1 2 5941 4458
mp 5935 5936 5942
s 13
+ 6 17
= 1 5945
spec 11 1 641
spec 10 5 5947
refl 5931
law 5949
subst 5946 5931 5944 5948 5950
= 4361 173
refl 9
law 5953
subst 5952 8 13 641 5954
subst 4362 5944 5931 5951 5955
subst 4662 9 5931 5956 4366
intro 5957
gen 5958
mp 5934 5943 5959
gen 5960
mp 16 5930 5961
intro 5962
+ 6 173
s 4346
= 5964 5965
imp 10 5966
all 5967
+ 173 0
= 5969 4455
ind 10
+ 6 0
= 5972 1
subst 4603 1 3834 5889 4625
add0 173
law 5975
subst 5973 173 4455 5974 5976
mp 5970 5971 5977
+ 148 6
= 5979 1
s 7
s 4663
= 5982 1
s 9
s 4361
= 5985 173
refl 5984
law 5987
subst 5986 9 4346 4369 5988
= 5982 173
refl 5981
law 5991
subst 5990 7 9 641 5992
subst 5983 5984 5965 5989 5993
addS 6 1
law 5995
subst 5980 5981 5965 5994 5996
intro 5997
gen 5998
mp 5968 5978 5999
gen 6000
mp 12 5963 6001
intro 6002
+ 0 173
= 6004 173
imp 3 6005
all 6006
+ 0 0
= 6008 0
ind 3
add0 0
law 6011
mp 6009 6010 6012
+ 0 6
= 6014 1
s 2
s 5937
= 6017 173
refl 6016
law 6019
subst 6018 2 1 641 6020
addS 0 1
law 6022
subst 6015 6016 173 6021 6023
intro 6024
gen 6025
mp 6007 6013 6026
mp 4 6003 6027"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((n1 * n2) = n0)) → ((((n1 * n2) = n0) → ((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n0) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = n0) → False)) → False) → ((n3 = n1) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False)))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((n1 * n3) + n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, ((((n1 * n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)) → False)) → False))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (((∃ n3 : Nat, ((n1 * n3) = n0)) → ((n1 * n2) = n0)) ∧ (((n1 * n2) = n0) → (∃ n3 : Nat, ((n1 * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n0)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n0))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n0)) ∧ (n3 = n1)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, ((n1 * n5) = n0)) → ((∃ n5 : Nat, ((n2 * n5) = n0)) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n3) + n5) = n0))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n4) + n5) = n0))))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → (((∃ n4 : Nat, ((n3 + n4) = n2)) → (∃ n4 : Nat, (((n1 * n3) + n4) = n0))) ∧ ((∃ n4 : Nat, (((n1 * n3) + n4) = n0)) → (∃ n4 : Nat, ((n3 + n4) = n2))))))))))) :=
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
